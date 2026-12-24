import Nunatak.Whole.Proof.Plant
import Nunatak.Engine.Keygen.Proof.Sound.Count
/-! # The counts of calls

What lies outside key generation makes as many calls on runs of each class as the forger does, the reduction to the byte game
makes as many asks of each class as the forger's second stage, and the adversary for one run starts one run. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {O α β γ δ : Type} {RO : O → Type} {X : Runs L}

theorem aside_calls {Z : Type} {RZ : Z → Type} (ν : (z : Z) → PMF (RZ z)) {o : O → Bool} {P : Prog (O ⊕ Z) (Two RO RZ) α} {m : ℕ}
    (h : P.Calls (Sum.elim o fun _ => false) m) : (aside ν P).Calls o m := by
  have := (h.serve (o' := o) (k := 1) (h := keeps ν) (fun x T => by
    rcases x with x | x
    · rw [one_mul]; exact (Prog.Calls.call (o := o) x).map
    · simp only [keeps]; split
      · trivial
      · exact fun _ => trivial) fun _ => none).map (f := Prod.fst)
  rwa [one_mul] at this
theorem calls_inl {Z : Type} {RZ : Z → Type} {o : O → Bool} {o' : Z → Bool} {p : Prog O RO α} {m : ℕ} (h : p.Calls o m) :
    (p.via fun y => call (R := Two RO RZ) (.inl y)).Calls (Sum.elim o o') m := by
  rw [← one_mul m]
  exact h.via (k := 1) fun y => by rw [one_mul]; exact Prog.Calls.call (o := Sum.elim o o') _
/-- The forger's guarded calls make a call of the class `o` only at a call of that class. -/
def Guarded (X : Runs L) (o : X.O → Bool) : Prop := ∀ shut x, (X.guard shut x).Calls o (o x).toNat
/-- The reads of the hand-over make no call of the class `o`. -/
structure Unread (X : Runs L) (o : X.O → Bool) : Prop where
  (share : ∀ k i, (X.share k i).Calls o 0) (bytes : ∀ k i p s, (X.bytes k i p s).Calls o 0) (link : ∀ k i, (X.link k i).Calls o 0)
theorem first_calls {W : World} {o : X.O → Bool} (hg : Guarded X o) {ι : Type} [Nonempty ι] (p : Prog X.O X.RO β) (S : List ℕ)
    {f : ι → β → BothProg X F M W γ} {g : β × List ℕ → Prog X.O X.RO δ}
    (hfg : ∀ b m, (∀ i, (f i b.1).Calls (Sum.elim o fun _ => false) m) → (g b).Calls o m) {m : ℕ}
    (h : ∀ i, ((p.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)) >>= f i).Calls (Sum.elim o fun _ => false) m) :
    (p.serve (fun x opened => (·, (X.opens x).toList ++ opened) <$> X.guard (fun _ => False) x) S >>= g).Calls o m := by
  induction p using Prog.induction_do generalizing m S with
  | hp a => exact hfg (a, S) m h
  | hs β l k ih => exact fun b => ih b S fun i => h i b
  | hc x k ih =>
    simp only [via_bind, via_call, bind_assoc, serve_seq, serve_call, bind_map_left] at h ⊢
    have h1 : (o x).toNat ≤ m := (h (Classical.arbitrary _)).1
    exact (hg _ x).bind_le (fun r => ih r _ fun i => (h i).2 r) (le_of_eq (Nat.add_sub_cancel' h1))
theorem two_calls {W : World} (B : Forger X F M W) {o o₁ : X.O → Bool} {o' : BatchCall F M W → Bool} (k x pk b) {m : ℕ}
    (hg : ∀ y, (X.guard (· = k) y).Calls o₁ (o y).toNat) (h : (B.rest x pk b).Calls (Sum.elim o o') m) :
    (B.two k x pk b).Calls (Sum.elim o₁ o') m := by
  rw [← one_mul m]
  refine h.via (k := 1) fun y => ?_
  rw [one_mul]
  rcases y with y | y
  · exact calls_inl (hg y)
  · exact Prog.Calls.call (o := Sum.elim o₁ o') (R := Two X.RO (BatchReply F M W)) (.inr y)

variable [EarlyRule] (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
  (expandA : Rho → Mat) (C : Wire.Code F M L)
theorem hostOn_calls (o : O → Bool) (a s piece keys x u) : (hostOn (RO := RO) c Fw H expandA C a s piece keys x u).Calls
    (Sum.elim (Sum.elim (Sum.elim o fun _ => false) fun _ => false) fun _ => false) 0 := by
  have e := hostOn_serve c Fw H expandA C (RO := fun _ : Empty => Unit) (RO' := RO) (fun e (_ : Unit) => e.elim) a s piece keys x u ()
  refine Prog.Calls.of_map (f := (·, ())) (e ▸ ?_)
  refine Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun y _ => ?_) (.none _ _) _
  rcases y with ((e | y) | y) | y
  · exact e.elim
  all_goals exact Prog.Calls.call_zero rfl _ |>.map
theorem batches_calls {o : O → Bool} (a s piece keys)
    {p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α} {m : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) m) :
    (batches c Fw H expandA C a s piece keys p).Calls (Sum.elim o fun _ => false) m := by
  rw [batches_eq]
  refine aside_calls _ (aside_calls _ (Prog.Calls.map ?_))
  have := h.serve (k := 1) (h := bothOn c Fw H expandA C a s piece keys)
    (o' := Sum.elim (Sum.elim (Sum.elim o fun _ => false) fun _ => false) fun _ => false) (fun y u => by
      rcases y with y | y
      · rw [one_mul]; exact (Prog.Calls.call (R := Below RO F M L) (.inl (.inl (.inl y)))).map
      · exact hostOn_calls c Fw H expandA C o ..) ((RState.init F M, RandState.init), False)
  rwa [one_mul] at this
omit [EarlyRule] in
theorem alone_calls {o : O → Bool} {p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α} {m : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) m) : (alone H expandA p).Calls o m := by
  refine aside_calls _ (aside_calls _ ?_)
  rw [← one_mul m]
  refine h.via (k := 1) fun y => ?_
  rw [one_mul]
  rcases y with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · exact Prog.Calls.call (R := Two (Two RO (Call.Reply F M)) Wire.Hash.Reply) (.inl (.inl y))
  · exact Empty.elim e
  · exact Prog.Calls.call_zero rfl _
  · exact Prog.Calls.call_zero rfl _
  all_goals trivial
theorem after_calls {o : X.O → Bool} (ho : Unread X o) (strong k)
    {p : Nunatak.Key → Bool → BothProg X F M (.plain H expandA) (Bytes × Sig)} {m : ℕ}
    (h : ∀ pk b, (p pk b).Calls (Sum.elim o fun _ => false) m) : (after c e e' Fw H expandA C strong k p).Calls o m := by
  have z : ∀ {α β : Type} {p : Prog X.O X.RO α} {f : α → Prog X.O X.RO β}, p.Calls o 0 → (∀ a, (f a).Calls o m) →
      (p >>= f).Calls o m := fun hp hf => hp.bind_le hf (by omega)
  rw [after_eq]
  refine z (ho.1 ..) fun u => z (ho.1 ..) fun v => ?_
  rcases u with _ | u <;> rcases v with _ | v
  · trivial
  · exact (alone_calls H expandA (h _ _)).map
  · exact (alone_calls H expandA (h _ _)).map
  refine .ite (Prog.Calls.map (z (bind0 (ho.3 ..) fun _ => bind0 (ho.3 ..) fun _ => trivial) fun keys =>
    z (ho.2 ..) fun _ => z (ho.2 ..) fun _ => ?_)) trivial
  rw [← one_mul m]
  refine (batches_calls c Fw H expandA C _ _ _ _ (h _ _)).serve (fun y f => ?_) _
  rw [one_mul]
  rcases y with y | y | ⟨y, i, j⟩
  · exact (Prog.Calls.call (o := o) y).map
  all_goals exact bind0 (ho.2 ..) fun _ => bind0 (ho.2 ..) fun _ => trivial
theorem outer_calls {o : X.O → Bool} (hg : Guarded X o) (ho : Unread X o) (strong J) (B : Forger X F M (.plain H expandA)) {m : ℕ}
    (h : B.KeyCalls o m) : (outer c e e' Fw H expandA C strong J B).Calls o m :=
  first_calls hg (ι := Nunatak.Key × Bool) B.first [] (f := fun i b => B.rest b.2 i.1 i.2)
    (fun b _ hb => .ite (after_calls c e e' Fw H expandA C ho strong b.1.1 fun pk t => two_calls B _ _ pk t (hg _) (hb (pk, t)))
      (Prog.Calls.pure _ _)) fun i => h i.1 i.2
omit [EarlyRule] in
theorem toBytes_calls {Y S : Type} [Fintype Y] [Nonempty Y] (prf : PairKey → Keygen.Name → Y × Keygen.KRec G)
    (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)) (s₀ : S) {o : BatchCall F M (.plain H expandA) → Bool} (j : ℕ)
    (B : Forger X F M (.plain H expandA)) {m : ℕ} (h : B.BatchCalls o m) (y) :
    ((toBytes c prf expandA front s₀ H j B).rest y).Calls o m := by
  obtain ⟨pk, ⟨⟨k, x⟩, opened⟩, s⟩ := y
  refine .ite (Prog.Calls.map ?_) (Prog.Calls.map ?_)
  · rw [← one_mul m]
    refine (two_calls B k x pk true (o₁ := fun _ => false) (fun _ => .none _ _) (h x pk true)).serve (k := 1) (fun y s => ?_) _
    rcases y with y | y
    · simp only [played_serve]; exact calls_shut ..
    · rw [one_mul]; exact (Prog.Calls.call (o := o) y).map
  · exact (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun y s => by rw [played_serve]; exact calls_shut ..)
      (.none _ _) _).mono (Nat.zero_le _)

/-! ## The runs with ideal links -/
section Linked
omit [EarlyRule]
variable (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G)
theorem guard_cases (shut : ℕ → Prop) (x : RunCall G κ L) : guard shut x = call x ∨ ∃ r, guard shut x = pure r := by
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inl.inr.share => exact .inr ⟨_, rfl⟩
  case inl.inr.batch => exact .inr ⟨_, rfl⟩
  case inr => simp only [guard]; split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
  all_goals exact .inl rfl
theorem guarded_linked (o : RunCall G κ L → Bool) : Guarded (linked G κ L) o := fun shut x => by
  show (guard shut x).Calls o _
  rcases guard_cases shut x with e | ⟨r, e⟩ <;> rw [e]
  · exact Prog.Calls.call x
  · trivial
theorem unread_linked {o : RunCall G κ L → Bool} (h₁ : ∀ k i, o (.inl (.inr (.share k i))) = false)
    (h₂ : ∀ k i p x, o (.inl (.inr (.batch k i p x))) = false) (h₃ : ∀ k i, o (.inl (.inr (.link k i))) = false) :
    Unread (linked G κ L) o :=
  ⟨fun _ _ => .call_zero (h₁ ..) 0, fun _ _ _ _ => .call_zero (h₂ ..) 0, fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩
/-- The starts, the deliveries and the calls of the oracles. -/
abbrev isStart : RunCall G κ L → Bool := (· matches .inl (.inr (.start _)))
abbrev isDeliver : RunCall G κ L → Bool := (· matches .inl (.inr (.deliver ..)))
abbrev isHash : RunCall G κ L → Bool := (· matches .inl (.inl _))
theorem real_length (x : RunCall G κ L) (s) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (realRuns c prf expandA x s) := by
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inr => rfl
  all_goals refine leaves_via ?_ _; simp only [Keygen.host]
  · exact fun _ => rfl
  · exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => List.length_append
  · split
    · rfl
    split
    · rfl
    exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => List.length_set
  · rfl
  · split
    · rfl
    split
    · rfl
    split
    · exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => List.length_set
    · rfl
  · rfl
theorem real_calls (x : RunCall G κ L) (s) :
    (realRuns c prf expandA x s).Calls (fun _ => true) ((isHash x).toNat + 200 * (isDeliver x).toNat) := by
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inr => trivial
  case inl.inl => exact Prog.Calls.map (f := (·, s)) (Prog.Calls.call_one x)
  all_goals
    rw [← one_mul (_ + _)]
    refine Prog.Calls.via (o := fun _ => true) (k := 1) (fun y => ?_) ?_
    · rcases y with y | y
      exacts [Prog.Calls.call_one y, y.elim]
    simp only [Keygen.host]
  · exact fun _ _ _ => trivial
  · split
    · trivial
    refine .ite trivial (Prog.Calls.bind_le (a := 1 * 200) (b := 0) (Prog.Calls.map ?_) (fun _ => trivial) le_rfl)
    refine (Keygen.Sound.step_calls ..).serve (fun y T => ?_) _
    cases y
    case oracle y => exact Prog.Calls.map (Prog.Calls.call_one _)
    case decaps => exact Prog.Calls.map (.ite trivial trivial)
    all_goals first | trivial | exact .ite trivial trivial
  · trivial
  · split
    · trivial
    exact .ite trivial (.ite trivial trivial)
  · trivial
/-- A step of `others` is a step of its own or one ask of the same kind. -/
theorem others_calls (j : ℕ) (x : RunCall G κ L) (s) {o : KeyCall G κ (Raw L) → Bool} {m : ℕ}
    (own : ((realRuns c prf expandA x s).via fun y => call (R := KeyReply G κ (Raw L)) (.inl y)).Calls o m)
    (h₀ : ∀ r, x = .inl (.inr (.start r)) → s.length = j → (o (.inr (.start r))).toNat ≤ m)
    (h₁ : ∀ k i b t, x = .inl (.inr (.deliver k i b t)) → (o (.inr (.deliver 0 i b t))).toNat ≤ m)
    (h₂ : ∀ k i, x = .inl (.inr (.share k i)) → (o (.inr (.share 0 i))).toNat ≤ m)
    (h₃ : ∀ k i p y, x = .inl (.inr (.batch k i p y)) → (o (.inr (.batch 0 i p y))).toNat ≤ m)
    (h₄ : ∀ k i, x = .inl (.inr (.link k i)) → (o (.inr (.link 0 i))).toNat ≤ m) : (others c prf expandA j x s).Calls o m := by
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact own
  all_goals simp only [others]; split; swap; exact own
  · exact ((Prog.Calls.call _).mono (h₀ _ rfl ‹_›)).map
  · exact ((Prog.Calls.call _).mono (h₁ _ _ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₂ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₃ _ _ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₄ _ _ rfl)).map
  · trivial
theorem own_zero {p : Prog (Keygen.Call G κ) Keygen.Call.Reply α} {o : KeyCall G κ (Raw L) → Bool} (h : ∀ y, o (.inl y) = false)
    (m : ℕ) : (p.via fun y => call (R := KeyReply G κ (Raw L)) (.inl y)).Calls o m :=
  (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => .call_zero (h y) _) (.none _ _)).mono (Nat.zero_le _)
theorem others_length (j : ℕ) (x : RunCall G κ L) (s) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (others c prf expandA j x s) := by
  have own := leaves_via (real_length c expandA prf x s) fun y => call (R := KeyReply G κ (Raw L)) (.inl y)
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact own
  all_goals simp only [others]; split; swap; exact own
  · exact fun _ => List.length_append
  all_goals first | rfl | exact fun _ => rfl
theorem others_starts (j : ℕ) (p : RunProg G κ L α) (s) : (p.serve (others c prf expandA j) s).Calls
    (fun x => x matches .inr (.start _)) (if s.length ≤ j then 1 else 0) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih =>
    by_cases h : isStart x ∧ s.length = j
    · refine (calls_bind_leaves (a := 1) (b := 0) (others_calls c expandA prf j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_)
        (others_length c expandA prf j x s) fun r hr => ?_).mono (by simp [h.2])
      any_goals intros; exact Bool.toNat_le _
      have := ih r.1 r.2
      rwa [if_neg (by rw [hr, h.1, h.2]; simp)] at this
    · refine (calls_bind_leaves (a := 0) (others_calls c expandA prf j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_)
        (others_length c expandA prf j x s) fun r hr => (ih r.1 r.2).mono (b := if s.length ≤ j then 1 else 0) ?_).mono
        (by simp)
      · rintro r rfl e; exact absurd ⟨rfl, e⟩ h
      any_goals intros; exact le_rfl
      split <;> split <;> omega
end Linked
/-- The adversary for one run starts one run, delivers as often as the forger, and hashes for the other runs too. -/
theorem oneRun_calls (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (strong j)
    (B : Forger (linked G κ L) F M (.plain H expandA)) {d q : ℕ} (h : B.Generates d q) :
    let A := oneRun c e e' Fw prf expandA H C strong j B
    A.Calls (fun x => x matches .inr (.start _)) 1 ∧ A.Calls (fun x => x matches .inr (.deliver ..)) d ∧
      A.Calls Sum.isLeft (q + 200 * d) := by
  have hd := outer_calls c e e' Fw H expandA C (guarded_linked isDeliver)
    (unread_linked (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) strong {j} B h.1
  have hq := outer_calls c e e' Fw H expandA C (guarded_linked isHash)
    (unread_linked (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) strong {j} B h.2
  refine ⟨((others_starts c expandA prf j _ []).mono (by simp)).map, Prog.Calls.map ?_, Prog.Calls.map ?_⟩
  · rw [← one_mul d]
    refine hd.serve (fun x s => others_calls c expandA prf j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · have := Prog.Calls.serve_sum (o' := Sum.isLeft) (Finset.univ : Finset Bool) (fun b => if b then isHash else isDeliver)
      (fun b => if b then 1 else 200) (h := others c prf expandA j) (fun x s => ?_) (m := fun b => if b then q else d)
      (fun b _ => by cases b; exacts [hd, hq]) []
    · simpa using this
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul]
      refine others_calls c expandA prf j x s ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← one_mul (_ + _)]
        exact (real_calls c expandA prf x s).via (k := 1) fun y => Prog.Calls.call_one _
      all_goals intros; exact Nat.zero_le _
end Nunatak.Whole
