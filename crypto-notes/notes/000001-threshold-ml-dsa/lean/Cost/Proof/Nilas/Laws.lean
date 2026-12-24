import Cost.Proof.Nilas.Certify
import Nilas.Proof.Steps.All
import Nilas.Proof.Numbered
import Common.Tools.Prog
import Common.Ladder.Proof.Published
/-! # The player as an adversary of the game, the cap on Offers, and private functions as further oracles -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open _root_.Nilas.Plan (Numbered via_leaves lmono host_leaves)
variable {P : Params} {L : ℕ} {Q Q' α β σ κ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## The player -/
theorem serve_rival (H : κ → (x : Move P (stock L)) → σ → Prog Q' R' (x.Reply × σ)) (k : κ) (p : Prog (Move P (stock L)) Seen α) : ∀ s : σ,
    p.serve (fun x s => (fun y => (seen x y.1, s.1, y.2)) <$> H s.1 x s.2) (k, s) =
      (fun r => (r.1, k, r.2)) <$> (p.via fun x => seen x <$> call x).serve (H k) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact fun s => (bind_bind ..).trans ((congrArg _ (funext fun y : x.Reply × σ => ih _ y.2)).trans (bind_bind ..).symm)
theorem calls_rival {o : Move P (stock L) → Bool} : ∀ {p : Prog (Move P (stock L)) Seen α} {n}, p.Calls o n → (p.via fun x => seen x <$> call x).Calls o n
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b => calls_rival (h b)
  | .ask _ _, _, h => ⟨h.1, fun r => calls_rival (h.2 _)⟩
theorem moves_rival {A : Player L P} {x : Caps} (h : Capped A x) : Moves P (stock L) (rival A) x.qS x.U x.m := fun i =>
  ⟨calls_rival (h i).1, calls_rival (h i).2.1, via_leaves _ _ (lmono (h i).2.2.2.2 fun _ u => u.1)⟩
theorem bounds_rival {A : Player L P} {v : Rules} (h : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle (rival A) := by
  let up (x : Move P (stock L)) := Gyre.up' (Move.Reply (P := P) (I := stock L)) x
  let Λ := Gyre.hosted (R := Seen) (R' := Move.Reply (P := P) (I := stock L)) (fun i : (Rho × Mat) × List (stock L).PK => pure (i, ()))
    (fun x s => (fun r => (seen x r, s)) <$> call x) fun (o : Output (stock L)) _ => pure o
  have e : Λ.run A = rival A := funext fun i => (Gyre.run_hosted ..).trans (by
    change ((A i).serve _ ()).bind _ = (A i).via _
    induction A i with
    | ret a => rfl
    | draw l f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg _ (funext fun r => ih _))
  have u : v.under id 0 = v := by simp only [Rules.under, Gains.under, id, mul_zero, add_zero]
  rw [← e, ← u]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ Λ _ _ _ (fun x s hx => ⟨seen x <$> up x, rfl, fun k => ⟨hx, le_rfl, fun _ => trivial⟩⟩) ⟨()⟩ A v 0 (fun i => ?_) h
  change Λ.Mine _ _ (A i) () 0
  induction A i with
  | ret a => trivial
  | draw l f ih => exact fun b _ => ih b
  | ask x f ih =>
    change ite _ _ _
    split_ifs with hx
    · exact ih
    · have e : onBelow (Z := Empty) Move.isOracle (.inl x) = false := Bool.eq_false_iff.2 hx
      exact ⟨(congrArg Bool.toNat e).le, fun r => by rw [Nat.zero_sub]; exact ih _⟩

/-! ## The cap on Offers -/
theorem bind_leaves {F : α → Prop} {f f' : α → Prog Q R β} (h : ∀ a, F a → f a = f' a) : ∀ {p : Prog Q R α}, Leaves F p → p.bind f = p.bind f'
  | .ret a, u => h a u
  | .draw l _, u => congrArg (Prog.draw l) (funext fun b => bind_leaves h (u b))
  | .ask x _, u => congrArg (Prog.ask x) (funext fun b => bind_leaves h (u b))
theorem serve_capped {U : ℕ} {h h' : (x : Move P (stock L)) → State P (stock L) → Full P (stock L) (x.Reply × State P (stock L))}
    (e : ∀ x g, g.next + x.isOffer.toNat ≤ U → h' x g = h x g)
    (l : ∀ x g, Numbered g → Leaves (fun r => Numbered r.2 ∧ r.2.next ≤ g.next + x.isOffer.toNat) (h x g)) :
    ∀ (p : Prog (Move P (stock L)) Move.Reply α) g k, p.Calls Move.isOffer k → Numbered g → g.next + k ≤ U → p.serve h' g = p.serve h g
  | .ret _, _, _, _, _, _ => rfl
  | .draw _ f, g, k, c, n, u => congrArg _ (funext fun b => serve_capped e l (f b) g k (c b) n u)
  | .ask x f, g, k, c, n, u => by
    have := c.1
    rw [Prog.serve, Prog.serve, e x g (by omega)]
    exact bind_leaves (fun r v => serve_capped e l (f r.1) r.2 _ (c.2 _) v.1 (by have := v.2; omega)) (l x g n)
theorem capped_eq {U : ℕ} (a) (x : Move P (stock L)) (g) (h : g.next + x.isOffer.toNat ≤ U) : capped U a x g = host P (stock L) a x g := by
  cases x <;> first | rfl | exact if_neg (by simp [Move.isOffer] at h; omega)

/-! ## Private functions as further oracles -/
section
variable {X M Z : Type} {Y : X → Type} {N : M → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
def left (V : Z → Type) (x : X) : Prog (X ⊕ Z) (Two Y V) (Y x) := call (R := Two Y V) (.inl x)
/-- The host h, beside further oracles that it passes on. -/
def beside (V : Z → Type) (h : (x : M) → σ → Prog X Y (N x × σ)) : (x : M ⊕ Z) → σ → Prog (X ⊕ Z) (Two Y V) (Two N V x × σ)
  | .inl x, s => (h x s).via (left V) | .inr z, s => (·, s) <$> call (R := Two Y V) (.inr z)
theorem keeps_left (p : Prog X Y α) (T) : (p.via (left V)).serve (keeps ν) T = p.bind fun a => .ret (a, T) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem keeps_beside (h : (x : M) → σ → Prog X Y (N x × σ)) (p : Prog (M ⊕ Z) (Two N V) α) : ∀ s T,
    (p.serve (beside V h) s).serve (keeps ν) T = ((p.serve (keeps ν) T).serve h s).bind fun r => .ret ((r.1.1, r.2), r.1.2) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw l k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    intro s T
    cases x with
    | inl x =>
      refine (Common.serve_seq ..).trans ((congrArg (Prog.bind · _) (keeps_left ν (h x s) T)).trans ((bind_bind ..).trans ?_))
      exact (congrArg _ (funext fun r : N x × σ => ih r.1 r.2 T)).trans (bind_bind ..).symm
    | inr z =>
      change (keeps ν (.inr z) T).bind _ = (((keeps ν (.inr z) T).bind _).serve h s).bind _
      simp only [keeps]
      cases T z with
      | some v => exact ih v s T
      | none => exact congrArg _ (funext fun v => ih v s _)
theorem aside_beside {γ : Type} (p : Prog X Y β) (B : β → Prog (M ⊕ Z) (Two N V) α) (h : β → (x : M) → σ → Prog X Y (N x × σ)) (s : β → σ)
    (q : β → α × σ → Prog X Y γ) :
    aside ν (p.via (left V) >>= fun y => (B y).serve (beside V (h y)) (s y) >>= fun r => (q y r).via (left V)) =
      p >>= fun y => (aside ν (B y)).serve (h y) (s y) >>= q y := by
  simp only [aside, Common.serve_seq, keeps_left, keeps_beside, Common.serve_map]
  simp only [Law.map_eq, bind_eq, bind_bind]
  refine congrArg _ (funext fun y => ?_)
  change ((Prog.serve (keeps ν) (B y) fun _ => none).serve (h y) (s y)).bind _ = Prog.bind _ _
  exact congrArg (Prog.bind _) (funext fun r => Sim.bind_ret _)
end
end Cost.Nilas
