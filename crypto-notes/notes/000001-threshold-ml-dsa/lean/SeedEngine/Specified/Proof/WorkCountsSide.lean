import SeedEngine.Specified.Proof.WorkCountsActs
import SeedEngine.Specified.Proof.ClockTools
/-! The calls of the simulator of the specified engine. -/
noncomputable section
namespace SeedEngine.Specified.Proof
set_option linter.unusedSectionVars false
open Common Finset Function Classical Setting Streaming
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y}

section Loops
variable {Q α : Type} {R : Q → Type} {o : Q → Bool}

theorem forM_calls {k : ℕ} {f : α → Prog Q R Unit} (h : ∀ a, (f a).Calls o k) : ∀ l : List α, (l.forM f).Calls o (l.length * k)
  | [] => trivial
  | a :: l => (h a).bind_le (fun _ => forM_calls h l) (by rw [List.length_cons, Nat.succ_mul, add_comm])

theorem every_free : ∀ (n : ℕ) {β : Fin n → Type} {f : (i : Fin n) → Prog Q R (β i)}, (∀ i, (f i).Calls o 0) →
    (Keyed.every n f).Calls o 0
  | 0, _, _, _ => trivial
  | n + 1, _, _, h => free_seq (h 0) fun _ => free_seq (every_free n fun i => h i.succ) fun _ => trivial

theorem aside_calls {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) n) : (aside ν p).Calls o n := by
  refine .map ((Prog.Calls.serve (k := 1) (fun x T => ?_) h _).mono (one_mul n).le)
  rcases x with x | z
  · rw [one_mul]; exact .map (.call x)
  · simp only [keeps]
    split
    exacts [trivial, .map (.sample _ _)]
end Loops

/-- The call asks for a name. -/
def isName : G.Hash → Bool
  | .name _ => true
  | _ => false

theorem expand_names (z : G.Hash) : (Y.expand z).Calls Sum.isLeft (isName z).toNat := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  · exact .call_one _
  · exact .map (.call_zero rfl _)
  · have page (κ p) : (Y.ask (.page κ p)).Calls Sum.isLeft 0 := .call_zero rfl _
    exact free_seq (.call_zero rfl _) fun κ => .map (every_free _ fun k =>
      (Prog.Calls.each fun p => page (κ k) (Y.first.number k p)).mono (mul_zero _).le)
  · exact .map (.call_zero rfl _)
  · exact .call_zero rfl _

variable {o : G.Both → Bool} (τ : Y.Book)

theorem onward_calls {k : ℕ} (h : ∀ x, (o (.inr (.hash (.name x)))).toNat ≤ k) (z : Y.Raw) :
    (onward τ z).Calls (Sum.elim o fun _ => false) (k * z.isLeft.toNat) := by
  rcases z with x | z
  · exact (Prog.Calls.call _).mono ((h x).trans (mul_one k).ge)
  · cases z <;> first | exact .call_zero rfl _ | trivial

variable (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)

/-- Calls of the code behind the layer for strings are calls of the simulator, where calls of the hash count for names only. -/
theorem inward_calls {o' : G.Both → Bool} (h : ∀ c, (∀ z, c ≠ .inr (.hash z)) → o c → o' c)
    (h' : ∀ x, o (.inr (.hash (.name x))) → o' (.inr (.hash (.name x)))) {c : G.Call} {s : G.Desk × G.Sim} {n : ℕ}
    (hn : ((intake X I c s.1).serve (front X M) s.2).Calls o' n) :
    (inward X I M τ c s).Calls (Sum.elim o fun _ => false) n := by
  refine .map ((Prog.Calls.via (k := 1) (fun x => ?_) hn).mono (one_mul n).le)
  rw [one_mul]
  have rest (x : G.Both) (hx : ∀ z, x ≠ .inr (.hash z)) :
      (call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl x) : Acting Y _).Calls (Sum.elim o fun _ => false) (o' x).toNat :=
    (Prog.Calls.call _).mono (by have := h x hx; cases e : o x <;> simp_all)
  rcases x with u | a
  · exact rest _ nofun
  cases a with
  | hash z =>
    by_cases e : ∃ x, z = .name x
    · obtain ⟨x, rfl⟩ := e
      show ((call (.inl x) : Y.Code _).via (onward τ)).Calls _ _
      rw [via_call]
      exact (Prog.Calls.call _).mono (by have := h' x; cases e : o (.inr (.hash (.name x))) <;> simp_all)
    · have z0 : isName z = false := by cases z <;> first | rfl | exact absurd ⟨_, rfl⟩ e
      have := Prog.Calls.via (onward_calls (o := o) τ (k := 1) fun _ => Bool.toNat_le _) (expand_names (Y := Y) z)
      rw [z0] at this
      exact this.mono (Nat.zero_le _)
  | _ => exact rest _ nofun

/-- The layer for strings makes private replies, and one call of the kind that it got. -/
theorem intake_calls {q : G.Call → Bool} {a k : ℕ} (ha : ∀ P j r e, (I.split P j r e).length * k ≤ a)
    (hk : ∀ i n p y, (q (.aside i n p y)).toNat ≤ k) (c : G.Call) (d : G.Desk) {m : ℕ} (hc : (q c).toNat ≤ m)
    (hr : ∀ i n e y, c = .reply i n e y → ∀ e', (q (.reply i n e' y)).toNat ≤ m) : (intake X I c d).Calls q (a + m) := by
  cases c with
  | reply i n e y =>
    refine .bind ((forM_calls (k := k) (fun x => (Prog.Calls.call _).mono (hk ..)) _).mono ?_) fun _ =>
      .map ((Prog.Calls.call _).mono (hr _ _ _ _ rfl _))
    cases d.runs i n
    exacts [by simp, ha ..]
  | _ => exact .map ((Prog.Calls.call _).mono (hc.trans (Nat.le_add_left _ _)))

/-- The call is a private reply. -/
def isAside : G.Call → Bool
  | .aside .. => true
  | _ => false

/-- The call is a call of the hash. -/
def isHash : G.Call → Bool
  | .hash _ => true
  | _ => false

theorem inward_acts {a : ℕ} (ha : ∀ P j r e, (I.split P j r e).length ≤ a) (c : G.Call) (s : G.Desk × G.Sim) :
    (inward X I M τ c s).Calls (Sum.elim (fun | .inr (.hash _) => false | _ => true) fun _ => false) (8 + 2 * a) := by
  refine inward_calls τ X I M (fun _ _ => id) (fun _ => id) ((Prog.Calls.serve_two (o := isAside) (k := 1) (k' := 7) (m := a + 1) (m' := 0 + 1)
    (fun x s => ?_) ?_ ?_ _).mono (by omega))
  · by_cases hx : ∃ z, x = .hash z
    · obtain ⟨z, rfl⟩ := hx
      exact .map (.call_zero rfl _)
    refine (front_acts (k := 1) (fun _ _ => rfl) (fun _ _ => Bool.toNat_le _) X M (fun z e => hx ⟨z, e⟩) s).mono ?_
    cases x <;> simp [callActs, isAside]
  · exact intake_calls X I (k := 1) (by simpa using ha) (fun _ _ _ _ => le_rfl) c _ (Bool.toNat_le _) fun _ _ _ _ _ _ => Bool.toNat_le _
  · exact intake_calls X I (k := 0) (by simp) (fun _ _ _ _ => le_rfl) c _ (Bool.toNat_le _) fun _ _ _ _ _ _ => Bool.toNat_le _

theorem inward_names (c : G.Call) (s : G.Desk × G.Sim) :
    (inward X I M τ c s).Calls (Sum.elim (fun | .inr (.hash _) => true | _ => false) fun _ => false) (isHash c).toNat := by
  refine inward_calls τ X I M (o' := fun | .inr (.hash z) => isName z | _ => false) (fun x hx => ?_) (fun _ _ => rfl)
    ((Prog.Calls.serve (o := isHash) (k := 1) (m := 0 + (isHash c).toNat) (fun x s => ?_) ?_ _).mono (by omega))
  · rcases x with u | b
    · exact id
    · cases b <;> first | exact id | exact absurd rfl (hx _)
  · by_cases hx : ∃ z, x = .hash z
    · obtain ⟨z, rfl⟩ := hx
      exact .map (.call_one _)
    refine (front_acts (k := 0) (fun z hz => ?_) (fun b hb => ?_) X M (fun z e => hx ⟨z, e⟩) s).mono (by omega)
    · cases z <;> first | rfl | exact absurd rfl (hz _)
    · rcases b with u | b
      · exact le_rfl
      · cases b <;> first | exact le_rfl | exact absurd rfl (hb _)
  · exact intake_calls X I (k := 0) (by simp) (fun _ _ _ _ => le_rfl) c _ le_rfl fun _ _ _ _ e _ => by subst e; exact le_rfl

theorem simulatedCalls : SimulatedCalls := fun G _ Y S X I C F M τ g α A a n h p ha hn hh hp => by
  refine ⟨aside_calls _ (.map (.serve (fun c s => ?_) hn _)),
    aside_calls _ (.map ((Prog.Calls.serve (k := 1) (fun c s => ?_) (hh.or hp) _).mono (one_mul _).le))⟩
  · have step (c : G.Call) := (inward_acts τ X I M ha c s.1).mono (mul_one _).ge
    cases c with
    | run c => cases c <;> first | exact .map (step _) | trivial
    | draw i z => exact .map (step _)
    | fix k => exact .map (step _)
    | read a x => trivial
    | hash z => exact .map ((onward_calls τ (k := 0) (fun _ => le_rfl) z).mono (by simp))
    | clock i k u => exact .map (clocked_calls trivial)
  · rw [one_mul]
    cases c with
    | run c => cases c <;> first | exact .map (inward_names τ X I M _ s.1) | trivial
    | draw i z => exact .map (inward_names τ X I M _ s.1)
    | fix k => exact .map (inward_names τ X I M _ s.1)
    | read a x => trivial
    | hash z => exact .map ((onward_calls τ (k := 1) (fun _ => le_rfl) z).mono ((one_mul _).trans_le (Bool.toNat_le _)))
    | clock i k u => exact .map (clocked_calls trivial)

/-- Marks that count calls on the side of honest parties only. -/
theorem inward_user {q : G.User → Bool} {n : ℕ} (c : G.Call) (s : G.Desk × G.Sim) (h : ∀ u, c.user = some u → (q u).toNat ≤ n) :
    (inward X I M τ c s).Calls (Sum.elim (Sum.elim q fun _ => false) fun _ => false) n := by
  refine inward_calls τ X I M (fun _ _ => id) (fun _ => id) ((Prog.Calls.serve (k := 1) (o := fun x => x.user.elim false q)
    (m := 0 + n) (fun x s => ?_) ?_ _).mono (by omega))
  · rw [one_mul]
    cases e : x.user with
    | none => exact ((Proof.oneSide G).2 X M x s).2.of_le (by rintro (u | b) <;> simp [e])
    | some u =>
      cases e' : q u
      · refine (((Proof.oneSide G).2 X M x s).2.of_le ?_).mono (Nat.zero_le _)
        rintro (u' | b) <;> simp [e]
        rintro a rfl
        simp [a] at e'
      · exact (((Proof.oneSide G).2 X M x s).1.of_le (by rintro (u | b) <;> simp)).mono (by simp [e'])
  · refine intake_calls X I (k := 0) (by simp) (fun _ _ _ _ => le_rfl) c _ ?_ fun _ _ _ _ e _ => by subst e; exact h _ rfl
    cases e : c.user
    exacts [Nat.zero_le _, h _ e]

theorem simulator_user (C : Finset G.Sets) (F : S.short.Fn) (g : S.long.Streams) {q : G.User → Bool} {n : ℕ} (c : S.Act) (s)
    (h : ∀ u, c.user = some u → (q u).toNat ≤ n) :
    (simulator X I C F M τ g c s).Calls (Sum.elim (Sum.elim q fun _ => false) fun _ => false) n := by
  cases c with
  | run c => cases c <;> first | exact .map (inward_user τ X I M _ s.1 h) | trivial
  | draw i z => exact .map (inward_user τ X I M _ s.1 h)
  | fix k => exact .map (inward_user τ X I M _ s.1 nofun)
  | read a x => trivial
  | hash z => exact .map ((onward_calls τ (k := 0) (fun _ => le_rfl) z).mono (by simp))
  | clock i k u => exact .map (clocked_calls trivial)

theorem ownSide : OwnSide := fun G _ Y S X I C F M τ g c s => by
  refine ⟨(simulator_user τ X I M C F g (q := fun _ => true) c s fun _ _ => le_rfl).of_le ?_,
    (simulator_user τ X I M C F g (q := fun u => decide (c.user ≠ some u)) c s fun u e => by simp [e]).of_le ?_, fun g' e hc => ?_⟩
  · rintro ((u | b) | z) <;> simp
  · rintro ((u | b) | z) <;> simp
  · cases c with
    | run c => cases c <;> rfl
    | fix k =>
      have same (u : G.Use) : given C F τ g k (.inl u) = given C F τ g' k (.inl u) := if_congr Iff.rfl (e u) rfl
      exact congrArg (fun t : (u : G.Use) → S.long.Raw u => (fun o => (o.1, o.2, some (s.2.getD k))) <$>
        inward X I M τ (.fix fun P => Answers.table fun u => S.read P u (t u)) s.1) (funext same)
    | read a x => exact absurd rfl (hc a x)
    | clock i n u =>
      have same (k : S.short.Named) : given C F τ g k (.inl u) = given C F τ g' k (.inl u) := if_congr Iff.rfl (e u) rfl
      exact congrArg (fun t : S.short.Named → S.long.Raw u => (·, s) <$>
        clocked S (simStage s.1.2 i n) i u (pure (s.2.elim (Classical.arbitrary _) t))) (funext same)
    | _ => rfl

end SeedEngine.Specified.Proof
