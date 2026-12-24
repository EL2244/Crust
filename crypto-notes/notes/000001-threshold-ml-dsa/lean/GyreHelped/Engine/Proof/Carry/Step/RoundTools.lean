import GyreHelped.Engine.Proof.Carry.Plan
import GyreHelped.Engine.Proof.Basic
/-! # Tools for the steps of the hand-off and the rounds

Twins through binds, maps, `each` and `mapM`; the calls of the game's host with shifted streams against the same calls unshifted;
and the middle game's answers of the simulator's calls, one call at a time. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Twins -/

section Twin
variable {Z α α' β β' : Type} {V : Z → Type}
theorem twin_pure {P : α → α' → Prop} {a : α} {b : α'} (h : P a b) :
    TwinD P (pure a : Prog Z V α) (pure b : Prog Z V α') := .ret h
theorem twin_bind {P : α → α' → Prop} {P' : β → β' → Prop} {c : Prog Z V α} {c' : Prog Z V α'} {k : α → Prog Z V β}
    {k' : α' → Prog Z V β'} (h : TwinD P c c') (hk : ∀ a b, P a b → TwinD P' (k a) (k' b)) : TwinD P' (c >>= k) (c' >>= k') := by
  induction h with
  | ret h => exact hk _ _ h
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem twin_map_right {P : α → β' → Prop} {c : Prog Z V α} {c' : Prog Z V α'} (f : α' → β')
    (h : TwinD (fun a b => P a (f b)) c c') : TwinD P c (f <$> c') := by
  induction h with
  | ret h => exact .ret h
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem twin_map_left {P : β → α' → Prop} {c : Prog Z V α} {c' : Prog Z V α'} (f : α → β)
    (h : TwinD (fun a b => P (f a) b) c c') : TwinD P (f <$> c) c' := by
  induction h with
  | ret h => exact .ret h
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem twin_each {n : ℕ} {P : Fin n → α → α' → Prop} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z V α'}
    (h : ∀ i, TwinD (P i) (f i) (f' i)) : TwinD (fun u v => ∀ i, P i (u i) (v i)) (each n f) (each n f') := by
  induction n with
  | zero => exact .ret fun i => i.elim0
  | succ n ih =>
    rw [each_succ, each_succ]
    refine twin_bind (h 0) fun a b hab => twin_bind (ih fun i => h i.succ) fun u v huv => twin_pure fun i => ?_
    exact Fin.cases hab (fun i => huv i) i
theorem twin_mapM {γ : Type} {f : γ → Prog Z V α} {f' : γ → Prog Z V α} (l : List γ)
    (h : ∀ a ∈ l, TwinD (· = ·) (f a) (f' a)) : TwinD (· = ·) (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .ret rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact twin_bind (h a List.mem_cons_self) fun x y hxy =>
      twin_bind (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) fun u v huv => twin_pure (by rw [hxy, huv])
theorem twin_sample {γ : Type} (l : PMF γ) : TwinD (· = ·) (sample l : Prog Z V γ) (sample l) := TwinD.refl' _
end Twin

/-! ## Shifted calls -/

/-- The calls of the game's host, answered with the hand-off's streams shifted by `sh`. -/
def shiftVia (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) :
    (z : Empty ⊕ Oracle p L) → Act p L Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Oracle.Reply z)
  | .inl e => e.elim
  | .inr z => shiftReply sh z <$> call (R := Two (fun _ : Empty => Unit) Oracle.Reply) (.inr z)
theorem hostReal_eq (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
    (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (ω : Table p L) (mv : Move p L) (s : State p L) :
    hostReal H expandA sl sh ω mv s =
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω mv s).via (shiftVia sh) := by
  unfold hostReal
  congr 1

section Calls
variable (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N)
theorem twin_stream (lab : Label p) (g : ℕ) (a : Fin p.M) (j : Fin p.N) :
    TwinD (fun u v : Layer.Share L p.N => u = v + sh lab g a j)
      ((ask (Q := Empty) (R := fun _ => Unit) (.stream lab g a j)).via (shiftVia sh)) (ask (.stream lab g a j)) :=
  .ask fun _ => .ret rfl
theorem via_g (y : GIn p L) : (ask (Q := Empty) (R := fun _ => Unit) (.g y)).via (shiftVia sh) = ask (.g y) := rfl
theorem via_pad1 (d : Bare.D1 (Name p)) : (ask (Q := Empty) (R := fun _ => Unit) (.pad1 d)).via (shiftVia sh) = ask (.pad1 d) := rfl
theorem via_pad2 (d : Bare.D2 (Name p)) : (ask (Q := Empty) (R := fun _ => Unit) (.pad2 d)).via (shiftVia sh) = ask (.pad2 d) := rfl
theorem via_pad3 (d : Bare.D3 (Name p)) : (ask (Q := Empty) (R := fun _ => Unit) (.pad3 d)).via (shiftVia sh) = ask (.pad3 d) := rfl
/-- The change of a signer's share under the shift: the shifts from the honest senders, weighted at the lane. -/
def shareShift (a : Name p) (j : Fin p.N) : Layer.Share L p.N :=
  Deal.handoffHeld a.1.req.senders (fun b => if b ∈ p.Ch then 0 else sh a.1 a.2.1 b j) a.2.2
/-- A signer's share under the shift is its share unshifted plus `shareShift`. -/
theorem twin_shareOf (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    TwinD (fun u v : Layer.Share L p.N => u = v + shareShift sh a j)
      ((shareOf (Q := Empty) (R := fun _ => Unit) a j named).via (shiftVia sh)) (shareOf a j named) := by
  unfold shareOf
  rw [via_bind, via_each]
  refine twin_bind (twin_each (P := fun b (u v : Layer.Share L p.N) => b ∈ a.1.req.senders →
    u = v + if b ∈ p.Ch then 0 else sh a.1 a.2.1 b j) fun b => ?_) fun u v h => twin_pure ?_
  · by_cases hb : b ∈ a.1.req.senders
    · by_cases hc : b ∈ p.Ch
      · simp only [if_pos hb, if_pos hc, via_pure]
        exact twin_pure fun _ => (add_zero _).symm
      · simp only [if_pos hb, if_neg hc]
        exact (twin_stream sh a.1 a.2.1 b j).mono fun u v e _ => e
    · simp only [if_neg hb, via_pure]
      exact twin_pure fun h => absurd h hb
  · unfold shareShift Deal.handoffHeld
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b hb => by rw [h b hb, smul_add]
end Calls

/-- The digest of a message under a fixed hash. -/
def muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
theorem digest_pure {Q : Type} {R : Q → Type} (H : Bytes → Out) (pk : PK) (msg : Bytes) :
    digest (fun x => (pure (H x) : Prog Q R Out)) pk msg = pure (muOf H pk msg) := rfl

/-! ## The middle game's answers, one call at a time -/

section Mid
variable (H : Bytes → Out) (expandA : Rho → Mat) (A : Mat) (sec : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ}
  (hs : Fin n → Bare.Draw)
theorem serve_shareOf (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) (u : Bare.State (Name p) L p.N) :
    (shareOf (Q := BareQ H expandA p L) (R := BareR H expandA p L) a j named).serve (midCall H expandA A sec pk K₀ hs) u =
      (·, u) <$> shareOf (Q := Empty) (R := fun _ => Unit) a j named := by
  rw [serve_midCall H expandA A sec pk K₀ hs _ (shareOf_noOuter a j named), shareOf_relabel]
theorem serve_bare (y : Bare.Ask (Name p) L p.N) (u : Bare.State (Name p) L p.N) :
    (bare H expandA y).serve (midCall H expandA A sec pk K₀ hs) u = partiesU H A sec pk K₀ hs y u := by
  unfold bare
  rw [serve_call]
  rfl
end Mid
end GyreHelped.Engine.Rounds
