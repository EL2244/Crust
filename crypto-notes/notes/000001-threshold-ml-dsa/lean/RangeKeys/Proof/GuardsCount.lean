import RangeKeys.Proof.GuardsSpy
/-! # The watched calls that the game makes in its own steps -/
noncomputable section
namespace RangeKeys.Guard
open Common Common.Hop ShortLived Classical Finset Function Clash
variable {G : Setting} {Q α β : Type} {R : Q → Type} (E : Fin G.f ↪ Party G)

section Spent
variable {c : Q → ℕ}
theorem spent_mono {p : Prog Q R α} {a b : ℕ} (h : p.Spent c a) (l : a ≤ b) : p.Spent c b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw _ k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem spent_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b m : ℕ} (hp : p.Spent c a) (hf : ∀ x, (f x).Spent c b)
    (l : a + b ≤ m) : (p >>= f).Spent c m := by
  induction p generalizing a m with
  | ret x => exact spent_mono (hf x) (by omega)
  | draw _ k ih => exact fun x => ih x (hp x) l
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem spent_call (x : Q) {m : ℕ} (h : c x ≤ m) : (call x : Prog Q R (R x)).Spent c m := ⟨h, fun _ => trivial⟩
theorem spent_map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : p.Spent c a) : (f <$> p).Spent c a :=
  spent_bind (b := 0) hp (fun _ => trivial) le_rfl
theorem spent_each {n a : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Spent c a) : (each n f).Spent c (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [each_succ]
    exact spent_bind (hf 0) (fun _ => spent_bind (b := 0) (ih fun i => hf i.succ) (fun _ => trivial) le_rfl)
      (by rw [Nat.succ_mul]; omega)
theorem spent_inl {Q' : Type} {R' : Q' → Type} {c' : Q ⊕ Q' → ℕ} {p : Prog Q R α} {a : ℕ} (h : p.Spent (fun x => c' (.inl x)) a) :
    (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Q') (Two R R') _)).Spent c' a := by
  induction p generalizing a with
  | ret x => trivial
  | draw _ k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Spent

/-- The watched calls that a need may take. -/
def needCost : Need G → ℕ
  | .hash _ | .commit .. | .sealed _ | .spare .. => 1 | .test .. => 2 | .openings .. => G.D + 1 | .points _ | .response .. => 0
def cost (w : ℕ) : Need G ⊕ Party G × Bytes → ℕ | .inl y => needCost y | .inr _ => w
theorem spent_two (x : Bytes) (y : Out → Bytes) (z : Out → Out → α) :
    (needHash x >>= fun o => needHash (y o) >>= fun o' => pure (z o o') : Step G α).Spent needCost 2 :=
  ⟨by simp [needCost], fun _ => ⟨by simp [needCost], fun _ => trivial⟩⟩
theorem spent_pads (κ) (π : Plan G) (w ops) : (pads κ π w ops).Spent needCost (G.D * 2) :=
  spent_bind (b := 0) (spent_each fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl
theorem spent_respond (s : State G) (κ l π v c) : (respond s κ l π v c).Spent needCost 0 := by
  unfold respond; split
  · exact spent_map (spent_call _ le_rfl)
  · trivial
theorem act_spent (hN : 1 ≤ G.N) (s : State G) (κ l a) (x : Ask G) : (act s κ l a x).Spent needCost (2 * G.N * G.Λ + 8) := by
  have hD : G.D ≤ G.N := by unfold Setting.D Setting.f; omega
  have wide (π : Plan G) : G.D * 2 ≤ 2 * G.N * G.Λ := by have := (π.deal.key l).pos; nlinarith
  have one : G.Λ ≤ 2 * G.N * G.Λ := by nlinarith
  cases x with
  | deal =>
    simp only [act]; split
    · trivial
    · exact spent_bind (spent_each (a := 1) fun _ => spent_call _ le_rfl) (fun _ =>
        spent_bind (b := 0) (spent_each (a := 0) fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl) (by omega)
  | take i =>
    simp only [act]; split
    · exact spent_bind (b := 0) (spent_each (a := 1) fun _ => spent_call _ le_rfl) (fun _ => trivial) (by omega)
    · trivial
  | give i cm => trivial
  | echoDeal d => trivial
  | spares =>
    simp only [act]; split
    · split
      · refine spent_bind (b := 0) (spent_each fun _ => spent_each (a := 1) fun _ => ?_) (fun _ => trivial) (by nlinarith)
        split
        · exact spent_call _ le_rfl
        · trivial
      · trivial
    · trivial
  | echoPlan π => trivial
  | openKey =>
    simp only [act]; split
    · rename_i π _; split
      · exact spent_map (spent_call _ (by have := wide π; simp only [needCost]; omega))
      · trivial
    · trivial
  | vouch ops terms =>
    simp only [act]; split
    · rename_i π _; split
      · exact spent_bind (b := 0) (spent_pads ..) (fun _ => trivial) (by have := wide π; omega)
      · trivial
    · trivial
  | request v msg sum =>
    simp only [act]; split
    · split
      · exact spent_bind (b := 0) (spent_two ..) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | «open» v =>
    simp only [act]; split
    · rename_i π _ _ _; split
      · exact spent_map (spent_call _ (by have := wide π; simp only [needCost]; omega))
      · trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · rename_i π _ _ _; split
      · cases (s.proc κ l).known v with
        | some c => exact spent_mono (spent_respond ..) (by omega)
        | none =>
          refine spent_bind (b := 2) (spent_pads ..) (fun o => ?_) (by have := wide π; omega)
          cases o with
          | none => trivial
          | some pad =>
            refine spent_bind (b := 0) (spent_two ..) (fun _ => ?_) le_rfl
            split
            · exact spent_respond ..
            · trivial
      · trivial
    · trivial
theorem host_spent (hN : 1 ≤ G.N) (w : ℕ) (a) (x : Move G) (s : State G) :
    (host a x s).Spent (cost w) (2 * G.N * G.Λ + G.N * w + 8) := by
  have : w ≤ G.N * w := Nat.le_mul_of_pos_left _ hN
  cases x with
  | hash y => exact spent_map (spent_call _ (by simp [cost, needCost]))
  | commit e op => exact spent_map (spent_call _ (by simp [cost, needCost]))
  | ask κ l x =>
    simp only [host]; split
    · trivial
    · exact spent_inl (spent_mono (act_spent hN s κ l a x) (by omega))
  | sign i m =>
    simp only [host]; split
    · exact spent_map (spent_call _ (by simp only [cost]; omega))
    · trivial

/-! ## Code of the reduction -/
def watchedLow : ToSigner G ⊕ Own G → Bool | .inl (.hash _) => true | .inl _ => false | .inr z => watched (.inr z)
/-- From each state the code makes at most `n` watched calls. -/
def Cheap (p : Sim G α) (n : ℕ) : Prop := ∀ u, Prog.Calls watchedLow (p u) n
namespace Cheap
theorem bind {p : Sim G α} {f : α → Sim G β} {a b m : ℕ} (hp : Cheap p a) (hf : ∀ x, Cheap (f x) b) (l : a + b ≤ m) :
    Cheap (p >>= f) m := fun u => Prog.Calls.bind_le (hp u) (fun r => hf r.1 r.2) l
theorem pure (x : α) (n) : Cheap (pure x : Sim G α) n := fun _ => trivial
theorem map {p : Sim G α} {f : α → β} {a : ℕ} (hp : Cheap p a) : Cheap (f <$> p) a :=
  fun u => Prog.Calls.bind_le (b := 0) (hp u) (fun _ => trivial) le_rfl
theorem get (n) : Cheap (get : Sim G (Shown G)) n := fun _ => trivial
theorem own (z : Own G) {n} (h : (watched (.inr z)).toNat ≤ n) : Cheap (own z) n := fun _ => ⟨h, fun _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {p p' : Sim G α} {n} (h : Cheap p n) (h' : Cheap p' n) : Cheap (if c then p else p') n := by
  split <;> assumption
theorem each {n a : ℕ} {f : Fin n → Sim G α} (hf : ∀ i, Cheap (f i) a) : Cheap (each n f) (n * a) := by
  induction n with
  | zero => exact pure _ _
  | succ n ih => exact bind (hf 0) (fun _ => bind (ih fun i => hf i.succ) (fun _ => pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
theorem reveal (A) (e : Label G) : Cheap (reveal A e) 1 :=
  bind (get 0) (fun _ => ite (bind (map (own _ le_rfl)) (fun _ => bind (b := 0) (own _ le_rfl) (fun _ _ _ => trivial) le_rfl) le_rfl)
    (pure _ _)) le_rfl
theorem opShare (e : Label G) (l) : Cheap (opShare E e l) 0 :=
  bind (own _ le_rfl) (fun _ => bind (get 0) (fun _ => pure _ 0) le_rfl) le_rfl
theorem vecShare (e : Label G) (l) : Cheap (vecShare E e l) 0 :=
  bind (own _ le_rfl) (fun _ => bind (own _ le_rfl) (fun _ => pure _ 0) le_rfl) le_rfl
theorem side (κ) (π : Plan G) (w l) : Cheap (side E κ π w l) 0 :=
  bind (each (a := 0) fun _ => ite (pure _ _) (vecShare E _ _)) (fun _ => pure _ 0) le_rfl
theorem answerG (e : Label G) (op) : Cheap (answerG e op) 1 := by
  refine bind (b := 1) (get 0) (fun u => ?_) le_rfl
  split
  · exact map (own _ le_rfl)
  · exact bind (own _ le_rfl) (fun _ => bind (own _ le_rfl) (fun _ => pure _ 0) le_rfl) le_rfl
theorem simulated (A) (x : Need G) : Cheap (simulated E A none x) (needCost x) := by
  cases x with
  | hash y => exact fun _ => ⟨le_rfl, fun _ => trivial⟩
  | commit e op => exact answerG e op
  | test e op => exact bind (get 0) (fun _ => ite (map fun u => (answerG e op u).mono one_le_two) (pure _ _)) le_rfl
  | sealed e => exact own _ le_rfl
  | points e => exact map (own _ le_rfl)
  | spare e l =>
    exact bind (reveal A e) (fun _ => bind (opShare E e l) (fun _ => bind (vecShare E e l) (fun _ =>
      bind (own _ le_rfl) (fun _ => bind (get 0) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
  | openings κ π w l =>
    simp only [RangeKeys.simulated, reduceCtorEq, if_false]
    exact bind (map (each (a := 1) fun _ => ite (pure _ _) (reveal A _))) (fun _ => bind (reveal A _)
      (fun _ => each (a := 0) fun _ => ite (pure _ _) (opShare E _ _)) le_rfl) (by simp [needCost])
  | response κ π v l c =>
    simp only [RangeKeys.simulated, reduceCtorEq, if_false]
    exact bind (vecShare E _ _) (fun _ => bind (vecShare E _ _) (fun _ => bind (pure _ 0) (fun _ =>
      bind (side E _ _ _ _) (fun _ => bind (side E _ _ _ _) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
end Cheap
abbrev seen (G : Setting) : Empty ⊕ Cell G → Bool := onSide watched
theorem route_calls (y : ToSigner G ⊕ Own G) : (route (R' := Nothing) y).Calls (seen G) (1 * (watchedLow y).toNat) := by
  rcases y with (_ | _ | _ | _) | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  any_goals trivial
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem hashes_calls {p : P α} {n} (h : p.Calls (fun _ => true) n) :
    (p.via (cellH (G := G) (R' := Nothing))).Calls (seen G) n := by
  simpa using Prog.Calls.via (k := 1) (o' := seen G) (g := cellH) (fun _ => ⟨le_rfl, fun _ => trivial⟩) h
theorem meetS_calls (A) (x : Need G) (u) : (meetS E A x u).Calls (seen G) (needCost x) := by
  have pl : (plain E A x u).Calls (seen G) (needCost x) := by
    simpa [plain] using Prog.Calls.via route_calls (Cheap.simulated E A x u)
  cases x with
  | test e op =>
    have := (Prog.Calls.via route_calls (Cheap.answerG e op u))
    rw [answerG_route] at this
    exact Prog.Calls.map (Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => this.of_map) le_rfl)
  | _ => exact pl
variable {E} {w : ℕ}
theorem spy_own (hG : G.Fit E w) (𝒜 : Adversary G) {n : ℕ} (m : ℕ) (hA : Sends Move.isHash 𝒜 n) :
    (spyGame E).Own Move.isHash (onSide watched) 𝒜 (G.extra w n m) := by
  have fin {β : Type} {p : Under Nothing (Cell.Ans G) β} {k} (h : p.Calls (seen G) k)
      (l : k ≤ 2 * G.N * G.Λ + G.N * w + 10 * m + 8) :
      Law.Spends (seen G) p (2 * G.N * G.Λ + G.N * w + 10 * m + 8) fun _ _ => True :=
    spends_of (h.mono l).law (Hop.leaves_true p)
  refine (owns _ _ _ _ _ _ _ _ (spyGame E) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun _ => ?_, fun x s _ _ => ?_, fun f s _ => ?_⟩
  · exact fin (Prog.Calls.sample_bind fun _ => Prog.Calls.bind (Prog.Calls.each fun _ => hashes_calls hG.calls.1)
      fun _ => Prog.Calls.pure _ 0) (by omega)
  · refine fin (k := 2 * G.N * G.Λ + G.N * w + 8) ?_ (by omega)
    refine (around_host ..) ▸ Prog.Calls.map (calls_of_spent (fun y u => ?_) (host_spent hG.size.1 w _ x _) _)
    rcases y with y | y
    · exact meetS_calls E _ y u
    · exact (hashes_calls (hG.calls.2.1 _ _)).map
  · exact Prog.Calls.law (Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind (Prog.Calls.call_one _)
      fun _ => Prog.Calls.bind (Prog.Calls.call_one _) fun _ => Prog.Calls.pure _ 0) (by omega))
end RangeKeys.Guard
