import Aggregate.Statement.QuantumThreshold
import Aggregate.Proof.QuantumPseudo
import Aggregate.Proof.LazyThreshold
/-! The threshold reduction around a quantum program that reads the table. -/
noncomputable section
namespace Aggregate.Silent.Readers
open Classical Common Common.Threshold Function Form _root_.Quantum Aggregate.Quantum Aggregate.Quantum.Tables
open _root_.Quantum.Extract (Ends)
set_option linter.unusedSectionVars false

section General
variable {C V W Q α β : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {A : Q → Type} {ok : Prog Q A V → Prop} {q d n t e : ℕ}
theorem spends_after {p : Prog (Q ⊕ C) (Two A fun _ => V) β} {k : β → Program C V W K Q A α}
    (hp : p.Calls (·.isRight) 0) (hk : ∀ x, Spends ok (k x) q d n t e) : Spends ok (after p k) q d n t e := by
  induction p with
  | ret x => exact hk x
  | draw μ f ih => exact fun x _ => ih x (hp x)
  | ask x f ih =>
    have h : x.isRight.toNat = 0 := Nat.le_zero.1 hp.1
    exact ⟨h.trans_le (Nat.zero_le _), fun r => by rw [h]; exact ih r (by simpa [h] using hp.2 r)⟩
theorem ends_after {S : Regs} {P : α → Prop} (p : Prog Q A β) {k : β → Tree S Q A α} (hk : ∀ x, Ends P (k x)) :
    Ends P (after p k) := by
  induction p with
  | ret x => exact hk x
  | draw μ f ih => exact fun x _ => ih x
  | ask x f ih => exact ih
theorem caps_of_spends {p : Program C V W K Q A α} (hp : Spends ok p q d n t e) : p.Caps (fun _ => false)
    (fun f => (∃ c, f = query c) ∨ ok (others f) ∧ f.Calls (·.isRight) 0) (q + t) (d + e) 0 := by
  induction p generalizing q d n t e with
  | ret a => trivial
  | draw μ k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (hp.2 r)⟩
  | act m op k ih => exact ⟨by convert hp.1, fun i => ih i (hp.2 i)⟩
  | layer l f k ih =>
    rw [Quantum.Spends] at hp
    split_ifs at hp with hf
    · exact ⟨fun c => .inl ⟨c, congrFun hf c⟩, by omega, by omega,
        (ih hp.2.2).mono (fun _ u => u) (by omega) (by omega) le_rfl⟩
    · exact ⟨fun c => .inr (hp.1 c), by omega, by omega, (ih hp.2.2.2).mono (fun _ u => u) (by omega) (by omega) le_rfl⟩
theorem law_or {R : Q → Type} {o₁ o₂ o : Q → Bool} (h : ∀ x, o x → o₁ x ∨ o₂ x) {p : Prog Q R α} {a b} (h₁ : Law.Calls o₁ p a)
    (h₂ : Law.Calls o₂ p b) : Law.Calls o p (a + b) := by
  induction p generalizing a b with
  | ret _ => trivial
  | draw μ k ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx)
  | ask x k ih =>
    have e : (o x).toNat ≤ (o₁ x).toNat + (o₂ x).toNat := by
      have := h x; revert this; cases o x <;> cases o₁ x <;> cases o₂ x <;> simp
    have := h₁.1; have := h₂.1
    exact ⟨by omega, fun r => law_mono (ih r (h₁.2 r) (h₂.2 r)) (by omega)⟩
theorem spends_ok {ok' : Prog Q A V → Prop} (h : ∀ f, ok f → ok' f) {p : Program C V W K Q A α} (hp : Spends ok p q d n t e) :
    Spends ok' p q d n t e := by
  induction p generalizing q d n t e with
  | ret a => trivial
  | draw μ k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
  | act m op k ih => exact ⟨hp.1, fun i => ih i (hp.2 i)⟩
  | layer l f k ih =>
    rw [Quantum.Spends] at hp ⊢
    split_ifs at hp ⊢
    exacts [⟨hp.1, hp.2.1, ih hp.2.2⟩, ⟨fun x => ⟨h _ (hp.1 x).1, (hp.1 x).2⟩, hp.2.1, hp.2.2.1, ih hp.2.2.2⟩]
theorem plain_marks {R : Q → Type} {o o' : Q → Bool} (h : ∀ x, o x → o' x) {f : Prog Q R α} {j} (u : Law.Plain o f j) :
    Law.Plain o' f j := by
  induction f generalizing j with
  | ret _ => trivial
  | draw μ k ih => exact u.elim
  | ask x k ih => exact ⟨h x u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
/-- The calls of two families change places. -/
def swapped {Z Z' : Type} {E : Z → Type} {E' : Z' → Type} : (x : Z ⊕ Z') → Prog (Z' ⊕ Z) (Two E' E) (Two E E' x)
  | .inl z => call (R := Two E' E) (.inr z) | .inr z => call (R := Two E' E) (.inl z)
open Proof in
theorem rom_first {Z Z' : Type} {E : Z → Type} {E' : Z' → Type} (ν : (z : Z ⊕ Z') → PMF (Two E E' z))
    (p : Prog (Z ⊕ Z') (Two E E') α) (f : α → ENNReal) (T) :
    wp (p.serve (rom ν) T) (fun r => f r.1) = wp (((p.via swapped).serve (keeps fun z => ν (.inl z)) fun z => T (.inl z)).serve
      (rom fun z => ν (.inr z)) fun z => T (.inr z)) fun r => f r.1.1 := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.via, serve_draw, wp_draw, ih]
  | ask x k ih =>
    rcases x with x | x <;>
      simp only [Prog.via, swapped, serve_ask, serve_bind, wp_bind, keeps, map_eq, call_bind, serve_ret, wp_ret]
    · cases h : T (.inl x) with
      | some v => exact ih v T
      | none =>
        simp only [sample_bind, serve_draw, serve_ret, wp_draw, wp_ret, ih]
        refine tsum_congr fun v => congrArg _ ?_
        rw [update_at T Sum.inl Sum.inl_injective, update_off T Sum.inr fun _ => Sum.inr_ne_inl]
    · cases h : T (.inr x) with
      | some v => exact ih v T
      | none =>
        simp only [sample_bind, wp_draw, wp_ret, ih]
        refine tsum_congr fun v => congrArg _ ?_
        rw [update_at T Sum.inr Sum.inr_injective, update_off T Sum.inl fun _ => Sum.inl_ne_inr]
theorem unif_sum {Z Z' : Type} {E : Z → Type} {E' : Z' → Type} [Fintype Z] [Fintype Z'] [∀ z, Fintype (E z)]
    [∀ z, Fintype (E' z)] [∀ z, Nonempty (E z)] [∀ z, Nonempty (E' z)] {i : Fintype ((z : Z ⊕ Z') → Two E E' z)} {m}
    (f : ((z : Z ⊕ Z') → Two E E' z) → ENNReal) : ∑' g, @unif _ i m g * f g =
      ∑' c, unif ((z : Z) → E z) c * ∑' d, unif ((z : Z') → E' z) d * f ((Equiv.sumPiEquivProdPi _).symm (c, d)) :=
  (Lazy.Proof.unif_equiv (Equiv.sumPiEquivProdPi (Two E E')).symm f).symm.trans (Lazy.Proof.unif_prod _)
end General

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {W : Type} [Fintype W]
  {K : ℕ} {list encode whole} (M : Model (Game U Y list encode whole)) {α : Type}

theorem advantage_same {A A' : F.Adversary U} (h : ∀ pk T s, Same (A pk T s) (A' pk T s)) :
    advantage A.machine = advantage A'.machine := by
  simp only [advantage, chance_eq, bind_eq, wp_bind, play, Form.Adversary.machine]
  exact congrArg _ (congrArg _ (funext fun keys => congrArg _ (funext fun T => congrArg _ (funext fun s =>
    Same.wp' (Same.serve' (Same.bind' (Same.serve' (h _ T s) _ _) fun _ => Same.refl' _) _ _) _))))
theorem places_local (hL : Y.Local) : Lazy.Local (F := F) fun o => (Y.names o).filterMap Sum.getLeft? := fun T T' o h => by
  have (s : F.Salt) := hL (Y.both T s) (Y.both T' s) o fun z hz => by
    rcases z with β | y
    exacts [h β (List.mem_filterMap.2 ⟨_, hz, rfl⟩), rfl]
  simp only [both_salt] at this
  exact ⟨fun s => (this s).1, (this (Classical.arbitrary _)).2⟩

/-- A routine of reads passes through the relay as it is. -/
theorem passes_reads (pk w) {β : Type} {j} {f : Prog ((Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In)
    (Two (Two Move.Reply Y.Value) fun _ => F.proof.Out) β} (h : Law.Plain Sum.isRight (others f) j)
    (h0 : f.Calls (·.isRight) 0) : ∃ g : Wide U Y β, f.serve (passes M pk) w = (·, w) <$> g ∧
      Law.Plain Sum.isRight (others g) j ∧ g.Calls (·.isRight) 0 := by
  induction f generalizing j with
  | ret a => exact ⟨.ret a, rfl, trivial, trivial⟩
  | draw μ k ih => exact h.elim
  | ask x k ih =>
    rcases x with (x | z) | c
    · exact absurd h.1 (by simp)
    · choose g h1 h2 h3 using fun r => ih r (h.2.2 r) (h0.2 r)
      exact ⟨.ask (.inl (.inr z)) g, congrArg (Prog.ask _) (funext h1), ⟨rfl, h.2.1, h2⟩, le_rfl, h3⟩
    · exact absurd h0.1 (by simp)
/-- The marks of the wide calls, read on the narrow ones. -/
def narrow (o : (F.Call U ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In → Bool) : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool
  | .inl (.inl c) => o (.inl (.inl c)) | .inl (.inr β) => o (.inl (.inr (.inl β))) | .inr x => o (.inr x)
theorem wide_calls {o} {p : Reaching F U α} {m} (h : p.Calls (narrow o) m) : (wide (Y := Y) p).Calls o m :=
  calls_mono (Lazy.Proof.calls_via (c := 1) (fun c => by
    rcases c with (c | β) | x <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h) (one_mul _).le
theorem seize_marks {o : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool} (h0 : ∀ i, o (.inl (.inl (.corrupt i))) = false) (pk)
    (l : List (Fin U)) : ((seize (F := F) pk l).via widen).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    simp only [seize, party, bind_eq, ask_bind, ret_bind, Prog.via, widen, reach, Quantum.via_bind]
    exact ⟨by simp [h0], fun _ => calls_mono (calls_bind (a := 0) (b := 0) ih fun _ => trivial) (by simp)⟩
theorem passes_marks {o : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool} {mark : Move (Game U Y list encode whole) → Bool}
    (h0 : ∀ i, o (.inl (.inl (.corrupt i))) = false)
    (h1 : ∀ x, (o (.inr x)).toNat ≤ (mark (.oracle (.inl (.inl x)))).toNat)
    (h2 : ∀ i m run x, (o (.inl (.inl (.sign i m)))).toNat ≤ (mark (.step i run x)).toNat)
    (h3 : ∀ β, (o (.inl (.inr β))).toNat ≤ (mark (.oracle (.inr β))).toNat)
    (h4 : ∀ l : Hashed F, (o (.inl (.inl (.register l.1)))).toNat ≤ (mark (.oracle (.inl (.inr l)))).toNat) (pk x w) :
    (Silent.passes M pk x w).Calls o (mark x).toNat := by
  rcases x with ((x | l) | β) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact ⟨h1 x, fun _ => trivial⟩
  · exact ⟨h4 l, fun _ => trivial⟩
  · exact ⟨h3 β, fun _ => trivial⟩
  · simp only [Silent.passes]
    split_ifs
    · refine calls_bind (b := 0) ?_ fun _ => trivial
      rcases x with (_ | _ | r | _ | _) | s <;> try trivial
      simp only [respond]
      split_ifs
      · exact ⟨h2 .., fun _ => trivial⟩
      · trivial
    · trivial
  · simp only [Silent.passes]
    split_ifs
    · exact ⟨by simp [h0], fun _ => trivial⟩
    · trivial
  · exact x.elim
theorem last_marks {o : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool} {c} (h : ∀ l, (o (.inl (.inl (.register l)))).toNat ≤ c)
    (y : F.Sub × F.proof.Pf) : ((fun _ => y) <$> salted list (fun l => reach (U := U) (.register l.1)) y.1).Calls o c := by
  unfold salted
  cases list y.1
  · trivial
  · exact ⟨h _, fun _ => trivial⟩

variable {p : Program F.proof.In F.proof.Out W K (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) (Two Move.Reply Y.Value)
  (Forgery (types F U F.Salt))} {q d n t e : ℕ}
theorem served_spends (pk w) (hp : Spends (Law.Plain Sum.isRight · 1) p q d n t e)
    (h0 : Law.Calls (Sum.elim (Sum.elim isRead fun _ => false) fun _ => false) p.skel 0) :
    Spends (Law.Plain Sum.isRight · 1) (p.serve (passes M pk)
      (fun f _ => wide ((fun _ => f.sig) <$> salted list (fun l => reach (.register l.1)) f.sig.1)) w) q d n t e := by
  induction p generalizing q d n t e w with
  | ret a => exact spends_after (wide_calls (last_marks (fun _ => le_rfl) _)) fun _ => trivial
  | draw μ k ih => exact fun x hx => ih x w (hp x hx) (h0 x hx)
  | ask x k ih =>
    rcases x with (x | z) | c
    · exact spends_after (wide_calls (calls_mono (passes_marks M (mark := isRead) (fun _ => rfl) (fun _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ => Nat.zero_le _) (fun _ => le_rfl) pk x w) h0.1))
        fun r => ih r.1 r.2 (hp.2 r.1) (by simpa using h0.2 r.1)
    · exact ⟨hp.1, fun r => ih r w (hp.2 r) (h0.2 r)⟩
    · exact ⟨hp.1, fun r => ih r w (hp.2 r) (h0.2 r)⟩
  | act m op k ih => exact ⟨hp.1, fun i => ih i w (hp.2 i) (h0 i (by simp))⟩
  | layer l f k ih =>
    rw [Quantum.Spends] at hp
    rw [Tree.serve, Quantum.Spends]
    split_ifs at hp with hf
    · subst hf
      rw [if_pos (by rfl)]
      exact ⟨hp.1, hp.2.1, ih w hp.2.2 h0⟩
    · choose g h1 h2 h3 using fun c => passes_reads M pk w (hp.1 c).1 (hp.1 c).2
      have e : (fun c => Prod.fst <$> (f c).serve (passes M pk) w) = g := funext fun c => by
        simp only [h1, map_eq, bind_assoc', ret_bind, Aggregate.bind_ret]
      rw [e, if_neg fun h => hf (funext fun c => absurd (congrFun h c ▸ h3 c).1 (by simp))]
      exact ⟨fun c => (congrFun e c).symm ▸ ⟨h2 c, h3 c⟩, hp.2.1, hp.2.2.1, ih w hp.2.2.2 h0⟩
theorem served_ends {P : F.Sub × F.proof.Pf → Prop} (pk w) (hp : Ends (fun f => P f.sig) p) : Ends P (p.serve (passes M pk)
    (fun f _ => wide ((fun _ => f.sig) <$> salted list (fun l => reach (.register l.1)) f.sig.1)) w) := by
  induction p generalizing w with
  | ret a =>
    simp only [Tree.serve, salted]
    cases list a.sig.1
    exacts [hp, fun _ => hp]
  | draw μ k ih => exact fun x hx => ih x w (hp x hx)
  | ask x k ih => exact ends_after _ fun r => ih r.1 r.2 (hp r.1)
  | act m op k ih => exact fun i => ih i w (hp i)
  | layer l f k ih => exact ih w hp

variable (C : Finset (Fin U)) (A : Mover U Y W K list encode whole) {b : Budget}
theorem reduction_calls (hA : A.Meets b) {o : (F.Call U ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In → Bool}
    {mark : (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In → Bool}
    (h0 : ∀ i, o (.inl (.inl (.corrupt i))) = false) (h1 : ∀ x, o (.inr x) = false)
    (h2 : ∀ i m run x, (o (.inl (.inl (.sign i m)))).toNat ≤ (mark (.inl (.inl (.step i run x)))).toNat)
    (h3 : ∀ z, (o (.inl (.inr z))).toNat ≤ (mark (.inl (.inr z))).toNat)
    (h3' : ∀ β, (o (.inl (.inr (.inl β)))).toNat ≤ (mark (.inl (.inl (.oracle (.inr β))))).toNat)
    (h4 : ∀ l : Hashed F, (o (.inl (.inl (.register l.1)))).toNat ≤ (mark (.inl (.inl (.oracle (.inl (.inr l)))))).toNat)
    {c} (h5 : ∀ l, (o (.inl (.inl (.register l)))).toNat ≤ c) {s} (hs : ∀ x, Law.Calls mark (A.tree x).skel s)
    (pk) : Law.Calls o ((reduction M C A).tree pk).skel (s + c) := by
  refine Tree.Caps.skel (ok := ⊤) (q := b.q + b.t) (d := b.d + b.e) (caps_after.2 (Law.spends_of_calls
    (law_calls (wide_calls (seize_marks h0 pk _))) (Nat.zero_le _) fun st _ hm => Tree.Caps.mono
      (caps_served (k := 1) (n := c) (caps_of_skel (caps_of_spends (hA.2.2.2 _).1) (hs _)) (ends_true _) (fun x w => ?_)
        (fun _ _ _ => law_calls (wide_calls (last_marks h5 _))) (fun _ _ _ => trivial) _) (fun _ u => u) le_rfl le_rfl
        (by omega)))
  rw [one_mul]
  rcases x with (x | z) | c
  · exact law_calls (wide_calls (passes_marks M (mark := fun x => mark (.inl (.inl x))) h0
      (fun x => by simp [narrow, h1]) h2 h3' h4 pk x w))
  · exact ⟨h3 z, fun _ => trivial⟩
  · exact ⟨by simp [h1], fun _ => trivial⟩

theorem wide_back (T s) (p : Reaching F U α) : (wide p).via (fix (Y.both T s)) = p.via (Lazy.fromTable T) := by
  rw [wide, Lazy.Proof.via_via]
  exact congrArg (Prog.via · p) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)
theorem passes_reset (hM : Blind M) (pk s x w) :
    Silent.passes M pk x (reset s w) = (Silent.passes M pk x w).bind fun r => .ret (r.1, reset s r.2) := by
  rcases x with ((x | l) | β) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · rfl
  · rfl
  · rfl
  · have e : (¬ (reset s w).Corrupt i ∧ M.allows (reset s w) i run x ∧ (x.isLeft → ∀ t, ¬ (reset s w).Started i run t)) =
        (¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)) := by rw [(hM s w).1]; rfl
    simp only [Silent.passes, e]
    split_ifs
    · simp only [map_eq, bind_assoc', ret_bind]; rfl
    · rfl
  · have e : (M.corruptible (reset s w) i ∧ ¬ (reset s w).Corrupt i) = (M.corruptible w i ∧ ¬ w.Corrupt i) := by
      rw [(hM s w).2]; rfl
    simp only [Silent.passes, e]
    split_ifs <;> rfl
  · exact x.elim
/-- The calls of the mover in the threshold game. -/
def moves (s : F.Salt) : (x : (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In) →
    Prog (Move (Game U Y list encode whole)) Move.Reply (Two (Two Move.Reply Y.Value) (fun _ => F.proof.Out) x)
  | .inl (.inl m) => call m | .inl (.inr (.inl β)) => call (Move.oracle (Sum.inr β))
  | .inl (.inr (.inr y)) => pure (Y.split s y) | .inr c => call (Move.oracle (Sum.inl (Sum.inl c)))
theorem given_eq (pk s st) : A.given ((pk, s), st) = ((A.tree (pk, st)).shadow A.start).via (moves s) :=
  congrArg (Prog.via · _) (funext fun x => by rcases x with (_ | _ | _) | _ <;> rfl)
theorem serve_passes (hM : Blind M) (pk T s) (r : Prog _ (Two (Two Move.Reply Y.Value) fun _ => F.proof.Out) α) (w) :
    ((r.via (moves s)).serve (Silent.passes M pk) (reset s w)).via (Lazy.fromTable T) =
      ((r.serve (passes M pk) w).via (fix (Y.both T s))).bind fun y => .ret (y.1, reset s y.2) := by
  induction r generalizing w with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b w)
  | ask x k ih =>
    rcases x with (x | β | y) | c
    · simp only [Prog.via, moves, call_bind, serve_ask, passes_reset M hM, passes, Quantum.via_bind, wide_back,
        bind_assoc', ret_bind, ih]
    · exact ih (T β) w
    · exact ih (Y.split s y) w
    · exact congrArg (Prog.ask (Sum.inr c)) (funext fun v => ih v w)

/-! ## The finder -/
/-- The state of the game with the salt `s`. -/
def again (s : F.Salt) (g : Config (Game U Y list encode whole)) : Config (Game U Y list encode whole) :=
  ⟨reset s g.log, g.state, g.shared⟩
theorem answer_reset (hM : Blind M) (s x g) : M.answer x (again s g) = (M.answer x g).bind fun r => .ret (r.1, again s r.2) := by
  rcases x with x | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · rfl
  · have e : (¬ (again s g).log.Corrupt i ∧ M.allows (again s g).log i run x ∧
        (x.isLeft → ∀ t, ¬ (again s g).log.Started i run t)) =
        (¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) := by
      rw [again, (hM s g.log).1]; rfl
    simp only [Model.answer, e]
    split_ifs
    · simp only [bind_eq, pure_eq, bind_assoc', ret_bind]; rfl
    · rfl
  · have e : (M.corruptible (again s g).log i ∧ ¬ (again s g).log.Corrupt i) = (M.corruptible g.log i ∧ ¬ g.log.Corrupt i) := by
      rw [again, (hM s g.log).2]; rfl
    simp only [Model.answer, e]
    split_ifs <;> rfl
  · exact x.elim
theorem answer_calls (x g) : ((M.answer x g).via (route (Y := Y))).Calls Sum.isRight (isRead x).toNat := by
  rcases x with ((x | l) | β) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Lazy.Proof.calls_via (c := 1) (o := fun _ => true) (n := 0) (fun y => ?_) ?_
    · rcases y with (_ | _) | _ <;> exact ⟨by simp, fun _ => trivial⟩
    · simp only [Model.answer]
      split_ifs
      · refine calls_bind (a := 0) (b := 0) (fun _ => trivial) fun _ => calls_bind (a := 0) (b := 0) (calls_serve (o := fun _ => true)
          (fun y z => ?_) (calls_bind (a := 0) (b := 0) (Proof.respond_calls (fun _ => calls_inside _ _) x)
            fun _ => by trivial) _) fun _ => by trivial
        cases y with
        | inl y => exact ⟨le_rfl, fun _ => trivial⟩
        | inr y => exact y.elim
      · trivial
  · simp only [Model.answer]; trivial
  · exact x.elim
/-- The oracles of the game, with the table `T` and the hash `h`. -/
def fixing (T : D.Table) (h : F.proof.In → F.proof.Out) : (x : Oracle F) → Prog (Hashed F) (fun _ => F.Salt) (Answer x)
  | .inl (.inl c) => .ret (h c) | .inl (.inr l) => call l | .inr β => .ret (T β)
theorem serve_answer (hM : Blind M) (T h s) (G : (z : (Place ⊕ Y.J) ⊕ F.proof.In) → Own Y z) (h₁ : ∀ β, G (.inl (.inl β)) = T β)
    (h₂ : ∀ y, G (.inl (.inr y)) = Y.split s y) (h₃ : ∀ c, G (.inr c) = h c)
    (r : Prog _ (Two (Two Move.Reply Y.Value) fun _ => F.proof.Out) α) (g) :
    ((r.via (moves s)).serve M.answer (again s g)).via (fixing T h) =
      ((r.serve (answers M) g).via (Tables.side G)).bind fun y => .ret (y.1, again s y.2) := by
  have e : (fun x => (route x).via (Tables.side G)) = fixing T h := funext fun x => by
    rcases x with (c | l) | β
    exacts [congrArg Prog.ret (h₃ c), rfl, congrArg Prog.ret (h₁ β)]
  induction r generalizing g with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b g)
  | ask x k ih =>
    rcases x with (x | β | y) | c
    · simp only [Prog.via, moves, call_bind, serve_ask, answer_reset M hM, answers, Quantum.via_bind, Lazy.Proof.via_via, e,
        bind_assoc', ret_bind, ih]
    · exact (ih (T β) g).trans (h₁ β ▸ rfl)
    · exact (ih (Y.split s y) g).trans (h₂ y ▸ rfl)
    · exact (ih (h c) g).trans (h₃ c ▸ rfl)
theorem mover_caps (hA : A.Meets b) : Attacker.Caps ⟨_, A.start, A.tree⟩ (Sum.elim (Sum.elim isRead fun _ => true) fun _ => true)
    1 (b.q + b.t) (b.d + b.e) (b.n + b.m) :=
  ⟨hA.1, fun x => caps_spends (spends_ok (fun _ => plain_marks (by rintro (_ | _) h; exacts [(by cases h), rfl])) (hA.2.2.2 x).1)
    (law_or (by rintro ((_ | _) | _) h; exacts [.inr h, .inl rfl, (by cases h)]) (hA.2.2.2 x).2.1 (hA.2.2.1 x))⟩
theorem finds (hM : Blind M) (hA : A.Meets b) : (finding M C A).Caps Sum.isRight 1 (b.q + b.t) (b.d + b.e) (b.n + b.m) ∧
    ∀ k : Keyed (Own Y), k.Wise (2 * (b.q + b.t) + (b.n + b.m)) → collides M C A.given = clashes M C A k := by
  unfold clashes finding
  generalize hc : Code.mk _ _ _ _ = c
  have light : Light c (Sum.elim (Sum.elim isRead fun _ => true) fun _ => true) Sum.isRight (fun _ => True) 0 := by
    subst hc
    refine ⟨fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ => trivial, ?_, fun _ _ _ => trivial, ?_⟩
    · rintro ((x | z) | x) g
      exacts [answer_calls M x g, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
    · rintro ((x | z) | x) g h
      · rcases x with ((x | l) | β) | _ | _ | _ <;> first | cases h | skip
        · exact ⟨call (Sum.inr (Sum.inr x)), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
        · exact ⟨call (Sum.inr (Sum.inl (Sum.inl β))), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      · exact ⟨call (Sum.inr (Sum.inl z)), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      · exact ⟨call (Sum.inr (Sum.inr x)), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  have caps := light.caps (mover_caps A hA) fun _ => ends_true _
  refine ⟨caps, fun k hk => ?_⟩
  rw [collides, Proof.on_tables, Proof.random_wp]
  simp only [bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret]
  rw [keyed_mean (a := fun _ => false) (j := 1) k (right_eq ▸ caps :) (fun _ => rfl) (by rwa [mul_one]) _
    (fun _ _ h => by cases h), tsum_congr fun G => congrArg _ (Same.wp' (Same.serve' (Same.via'
      (inside_same _ c (mover_caps A hA) light.point ()) _) _ _) _), unif_sum, unif_two]
  subst hc
  refine congrArg _ (tsum_congr fun T => congrArg _ ?_)
  rw [rom_first]
  refine (lazy_mean _ (fun r => ind r.1) _ (fun _ => none) _).trans ?_
  have e (h : F.proof.In → F.proof.Out) {β : Type} (p : Prog (Oracle F) Answer β) :
      ((p.via (ans T)).via swapped).via (ans (fill (fun _ => none) h)) = p.via (fixing T h) := by
    simp only [Lazy.Proof.via_via]
    exact congrArg (Prog.via · p) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)
  simp only [e, finder, Model.play, Code.run, bind_eq, pure_eq, map_eq, Quantum.via_bind, Lazy.Proof.via_inside,
    Lazy.Proof.via_ret, sample_bind, Lazy.Proof.via_draw, bind_assoc', ret_bind, draw_bind, serve_bind, serve_inside,
    serve_draw, serve_ret, wp_bind, wp_draw, wp_ret, inside_closed, ← wp_tsum]
  refine congrArg _ (funext fun keys => ?_)
  rw [tsum_congr fun h => congrArg _ (Lazy.Proof.unif_equiv Y.split.symm _).symm]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun g => tsum_congr fun h => (mul_left_comm _ _ _).trans (congrArg _ (congrArg _ ?_))
  rw [given_eq]
  refine Eq.trans (congrArg (fun p => wp (Prog.serve _ p _) _) (serve_answer M hM T h (Y.split.symm g)
    ((Equiv.sumPiEquivProdPi _).symm ((Equiv.sumPiEquivProdPi Y.Value).symm (T, g), h)) (fun _ => rfl)
    (fun y => (congrFun (Y.split.apply_symm_apply g) y).symm) (fun _ => rfl) _
    ⟨⟨(pub keys, Classical.arbitrary _), C.toList.map .corrupt⟩, keys, ()⟩)) ?_
  simp only [serve_bind, serve_ret, wp_bind, wp_ret]
  refine congrArg _ (funext fun a => ?_)
  have m : (@finder.match_1 Γ Place D F U list fun o => List.filterMap Sum.getLeft? (Y.names o)) =
      @finding.match_1 Γ Place D F U Y list := by
    funext _ _ _ x _ _
    rcases x with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
  rw [m]
  rfl

theorem unforgeable : Unforgeable M C A b := by
  intro hL hm hM hA B asks
  have sp (pk) : Spends (Law.Plain Sum.isRight · 1) (B.tree pk) b.q b.d b.n b.t b.e :=
    spends_after (wide_calls (seize_marks (fun _ => rfl) pk _)) fun st => served_spends M pk _ (hA.2.2.2 _).1 (hA.2.2.1 _)
  have lazy := Proof.onDemand list _ encode whole M C A.given (places_local hL) hm
  have f := finds M C A hM hA
  refine ⟨⟨hA.1, hA.2.1, fun pk => ⟨sp pk, reduction_calls M C A hA (c := 0)
      (mark := Sum.elim (Sum.elim isRead fun _ => true) fun _ => false)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => Nat.zero_le _) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun x => law_or (by rintro ((_ | _) | _) h; exacts [.inr h, .inl rfl, (by cases h)]) (hA.2.2.2 x).2.1 (hA.2.2.1 x)) pk,
      ends_after _ fun st => served_ends M pk _ (hA.2.2.2 _).2.2⟩⟩,
    fun s hs => reduction_calls M C A hA (c := 0) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hs,
    fun s hs => reduction_calls M C A hA (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hs,
    fun k hk => ⟨f.2 k hk ▸ lazy.1.trans (add_le_add_left (advantage_same fun pk T s => ?_).le _),
      caps_serves k ⟨f.1.1, fun i => (f.1.2 i).unmark⟩ (fun _ => rfl) fun g _ hf =>
        plain_side (fun _ h => by cases h) g hf (calls_left hf), fun he => f.2 k hk ▸ lazy.2.1 he⟩⟩
  refine Same.symm' (Same.trans' (shadow_given _ (sp pk) _) ?_)
  simp only [B, reduction, Quantum.shadow_after, Quantum.via_bind, wide_back, reduceReading, Lazy.Reader.whole, bind_eq,
    pure_eq]
  refine Same.bind' (Same.refl' _) fun st => ?_
  refine Same.trans' (Same.via' (Same.symm' (same_of_alike (shadow_serve _ (caps_of_spends (hA.2.2.2 (pk, st)).1)
    (fun f hf => stays_of_eq fun w => ?_) _ _))) _) ?_
  · rcases hf with ⟨c, rfl⟩ | hf
    · exact ⟨query c, rfl⟩
    · exact let ⟨g, h, _⟩ := passes_reads M pk w hf.1 hf.2; ⟨g, h⟩
  · have := serve_passes M hM pk T s ((A.tree (pk, st)).shadow A.start) ⟨(pk, Classical.arbitrary _), C.toList.map .corrupt⟩
    rw [reset] at this
    rw [given_eq, this, bind_assoc', Quantum.via_bind]
    simp only [wide_back, ret_bind, map_eq, Quantum.via_bind]
    exact Same.refl' _

theorem finder_claim : Finds M C A b := by
  refine ⟨fun hM hA => ⟨(finds M C A hM hA).1, fun k₀ k hk => ?_⟩, fun header hash code he h64 hc k => ?_⟩
  · have caps := (finds M C A hM hA).1
    have one (k : Keyed (Own Y)) : clashes M C A k = (Env.random fun _ => unif F.Salt).Pr (sample k.ω >>= fun κ =>
        fixSide (k.tab κ) ((fun x => x.1 ≠ x.2 ∧ encode x.1 = encode x.2) <$> (finding M C A).shadow ())) := by
      simp only [Lifting.Prf.fix_map]
      simp only [clashes, shadow_serves, fixSide_via]; rfl
    have two := Lifting.law_same (Lifting.tabled_random (fun _ : Hashed F => unif F.Salt) fun _ => false)
      (p := aside (fun z => unif (Own Y z)) ((finding M C A).shadow ()))
      (p' := .draw k₀.ω fun κ => fixSide (k₀.tab κ) ((finding M C A).shadow ())) fun σ h s hs =>
        independent.1 _ _ _ _ σ _ _ _ _ A.start (fun _ => false) Sum.isRight 1 _ _ _ k₀.ω k₀.tab h s caps.1
          (right_eq ▸ (caps.2 ()).unmark :) (fun _ => rfl) (Lifting.live_of_caps (caps.2 ()) _) (by rwa [mul_one]) hs
    have map {α β : Type} (f : α → β) (p : Prog (Hashed F) (fun _ => F.Salt) α) :
        (Env.random fun _ => unif F.Salt).law (f <$> p) = ((Env.random fun _ => unif F.Salt).law p).map f := by
      simp only [Env.law, map_eq, lawWith_bind, lawWith, PMF.map_bind, PMF.pure_map, PMF.map_comp]; rfl
    have three (f : _ → Prop) : aside (fun z => unif (Own Y z)) (f <$> (finding M C A).shadow ()) =
        f <$> aside (fun z => unif (Own Y z)) ((finding M C A).shadow ()) := by
      simp only [aside, map_eq, serve_bind, serve_ret, bind_assoc', ret_bind]
    rw [Family.gap, ← one k, add_sub_cancel, three, Env.Pr, map, two, ← map, one k₀]
    simp only [Lifting.Prf.fix_map]; rfl
  · subst he
    simp only [clashes, Proof.random_wp, bind_eq, serve_bind, wp_bind, pure_eq, serve_ret, wp_ret]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _))
      (wp_mono _ fun ⟨⟨⟨k, b, m⟩, k', b', m'⟩, _⟩ => ind_mono fun ⟨hne, h⟩ => ?_)
    simp only [Silent.prefixed, List.append_assoc, List.append_cancel_left_eq] at h
    obtain ⟨h1, rfl⟩ := List.append_inj h ((h64 _).trans (h64 _).symm)
    refine ⟨fun e => hne ?_, h1⟩
    cases hc e
    rfl
end Aggregate.Silent.Readers
