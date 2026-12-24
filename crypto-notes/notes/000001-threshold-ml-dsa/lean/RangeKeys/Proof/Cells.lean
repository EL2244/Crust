import RangeKeys.Proof.Plan
import Common.Hops.Proof.On
import Common.Hops.Proof.Basic
import Common.OracleGames.Proof.Move
import Common.Tools.Prog
/-! # The run of the common frame as a program on needs, and tables read through cells -/
noncomputable section
namespace RangeKeys.Reshare
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q Q' Q'' Z Z' σ τ I' α' α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type}

/-- A part of a host's state that never changes may stand outside. -/
theorem serve_const (H : τ → (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (c : τ) (s : σ) :
    p.serve (fun x (u : τ × σ) => (fun r => (r.1, u.1, r.2)) <$> H u.1 x u.2) (c, s) =
      (fun r => (r.1, c, r.2)) <$> p.serve (H c) s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
theorem around_flat (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h : Bytes → Under R' V Out) (start : σ)
    (meet : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α') (𝒜 : Adversary G) (i : I') :
    (around ν src h start meet last).run 𝒜 i = aside ν (do
      let a ← src i; let k ← each G.N fun _ => G.Γ.keygen.via h
      let r ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).serve (meetAll h meet a.2 k) start
      last a (fun j => (k j).1) r.1.1 r.1.2) := by
  unfold Layer.run
  congr 1
  refine (Law.bind_assoc (src i) _ _).trans (congrArg (Prog.bind (src i)) (funext fun a =>
    (Law.bind_assoc (each G.N fun _ => G.Γ.keygen.via h) _ _).trans (congrArg (Prog.bind _) (funext fun k => ?_))))
  refine (congrArg (· >>= fun r : Forgery G × ((Rho × Mat) × Pairs G) × State G × σ =>
      last r.2.1.1 (fun j => (r.2.1.2 j).1) r.1 r.2.2.1)
    (serve_const (fun c : (Rho × Mat) × Pairs G => Law.nest (host c.1) (meetAll h meet c.1.2 c.2))
      (𝒜 (a, fun j => (k j).1)) (a, k) (.empty, start))).trans ?_
  rw [serve_serve_pair, bind_map_left, bind_map_left]
  rfl

/-- The whole run after the matrix is drawn, as a program on needs. -/
def onNeeds (byMu : Bool) (𝒜 : Adversary G) (a : Rho × Mat) : Step G Bool := do
  let k ← each G.N fun _ => G.Γ.keygen.via needHash
  let r ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via fun x => match x with
    | .inl y => call y
    | .inr y => (G.Γ.sign (k y.1).2 y.2).via needHash
  (fun x => decide (Core byMu a r.1 x r.2)) <$> (facts a (fun j => (k j).1) r.1).via needHash
/-- A layer whose way to meet needs keeps no state. -/
theorem judged_still (ν : (z : Z) → PMF (V z)) (h : Bytes → Under R' V Out) (m : Mat → (x : Need G) → Under R' V x.Ans)
    (hm : ∀ A x, m A (.hash x) = h x) (b : Bool) (𝒜 : Adversary G) :
    (judged ν h () (fun A x u => (·, u) <$> m A x) b).run 𝒜 () =
      aside ν (sample (unif (Rho × Mat)) >>= fun a => (onNeeds b 𝒜 a).via (m a.2)) := by
  rw [judged, around_flat]
  refine congrArg _ (congrArg _ (funext fun a => ?_))
  have e : (fun x => (needHash x).via (m a.2)) = h := funext fun x => (via_call ..).trans (hm ..)
  simp only [onNeeds, Hop.via_bind, Hop.via_map, via_each, via_via, e]
  refine congrArg _ (funext fun k => ?_)
  have e' : meetAll h (fun A x (u : Unit) => (·, u) <$> m A x) a.2 k = fun x u => (·, u) <$>
      (match x with
        | .inl y => call y
        | .inr y => (G.Γ.sign (k y.1).2 y.2).via needHash : Step G (Below G x)).via (m a.2) := by
    funext x u
    rcases x with y | y
    · exact congrArg ((·, u) <$> ·) (via_call (m a.2) y).symm
    · simp only [meetAll, via_via, e]
  rw [e', serve_still, bind_map_left]

/-- Private oracles of a program whose other calls are answered on oracles join these oracles. -/
def beside (ans : (x : Q) → Prog Z V (R x)) : (y : Q ⊕ Z') → Prog (Z ⊕ Z') (Two V V') (Two R V' y)
  | .inl x => (ans x).via fun z => call (Sum.inl z)
  | .inr z => call (Sum.inr z)
theorem via_aside (ν' : (z : Z') → PMF (V' z)) (ans : (x : Q) → Prog Z V (R x)) (p : Prog (Q ⊕ Z') (Two R V') α) :
    (aside ν' p).via ans = aside ν' (p.via (beside ans)) := by
  rw [aside, aside, Hop.via_map, Hop.via_serve, serve_via]
  congr 2
  funext y T
  rcases y with x | z
  · have : (fun z T => (call (Sum.inl z) : Prog (Z ⊕ Z') (Two V V') _).serve (keeps ν') T) = fun z T => (·, T) <$> call z :=
      funext fun z => funext fun T => serve_call ..
    rw [beside, serve_via, this, serve_still, via_self, keeps, Hop.via_map, via_call]
  · rw [beside, serve_call]
    simp only [keeps]
    split <;> rfl
theorem lazy_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' p) (fun _ => none) = lazy (laws ν ν') p fun _ => none := by
  rw [aside, moved]
  congr 1
  · funext z; cases z <;> rfl
  · funext z; cases z <;> rfl

/-- Each point may be read from cells of its own, by a routine that has its distribution on fresh cells. -/
theorem lazy_via_cells {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (tr : (z : Z) → Prog Z' V' (V z))
    (own : Z' → Z → Prop) (one : ∀ y z z', own y z → own y z' → z = z') (still : ∀ z, NoDraw (tr z))
    (inside : ∀ z T, ∀ r ∈ (lazyT ν' (tr z) T).support, ∀ y, ¬ own y z → r.2 y = T y)
    (fresh : ∀ z T, (∀ y, own y z → T y = none) → lazy ν' (tr z) T = ν z) (p : Prog Z V α) :
    lazy ν' (p.via tr) (fun _ => none) = lazy ν p fun _ => none := by
  suffices h : ∀ (T : Tab V) (T' : Tab V'), (∀ z v, T z = some v → ∀ T'', Ext T' T'' → lazyT ν' (tr z) T'' = .pure (v, T'')) →
      (∀ z, T z = none → ∀ y, own y z → T' y = none) → lazy ν' (p.via tr) T' = lazy ν p T from
    h _ _ (fun _ _ e => by simp at e) fun _ _ _ _ => rfl
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw l k ih => exact fun T T' a b => congrArg l.bind (funext fun x => ih x T T' a b)
  | ask z k ih =>
    intro T T' a b
    have e : lazy ν' ((Prog.ask z k).via tr) T' = (lazyT ν' (tr z) T').bind fun r => lazy ν' ((k r.1).via tr) r.2 :=
      lazy_bind ..
    rw [e]
    cases hz : T z with
    | some v => rw [a z v hz T' (Ext.refl _), PMF.pure_bind, lazy_ask_some k hz]; exact ih v T T' a b
    | none =>
      rw [lazy_ask_none k hz, ← fresh z T' (b z hz), lazy_eq_map, PMF.bind_map]
      refine bind_congr_on fun r hr => ih r.1 _ r.2 (fun z' v e T'' x => ?_) fun z' e y o => ?_
      · by_cases c : z' = z
        · subst c
          rw [update_self] at e
          exact Option.some.inj e ▸ again (still z') hr x
        · rw [update_of_ne c] at e
          exact a z' v e T'' ((grows _ _ r hr).trans x)
      · have c : z' ≠ z := by rintro rfl; simp at e
        rw [update_of_ne c] at e
        rw [inside z T' r hr y fun o' => c (one y z' z o o')]
        exact b z' e y o
/-- A routine whose calls all go to marked cells changes no other cell. -/
theorem lazyT_inside {ν : (z : Z) → PMF (V z)} {S : Z → Prop} {p : Prog Z V α} (h : p.Calls (fun z => decide (¬ S z)) 0) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, ∀ y, ¬ S y → r.2 y = T y := by
  induction p generalizing T with
  | ret a => intro r hr y _; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; rw [hr]
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (h b) T r hb
  | ask z k ih =>
    intro r hr y hy
    have hz : S z := by simpa using h.1
    have hk (v) : (k v).Calls (fun z => decide (¬ S z)) 0 := by simpa using h.2 v
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (hk v) T r hr y hy
    | none =>
      rw [lazyT_ask_none k e] at hr
      obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [ih v (hk v) _ r hv y hy, update_of_ne (by rintro rfl; exact hy hz)]
/-- Routines with one distribution at a fixed table answer a program alike. -/
theorem fixed_via_congr (g : (z : Z) → V z) {h h' : (x : Q) → Prog Z V (R x)} (e : ∀ x, fixed g (h x) = fixed g (h' x))
    (p : Prog Q R α) : fixed g (p.via h) = fixed g (p.via h') := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih =>
    exact (fixed_bind g (h x) _).trans ((congrArg₂ PMF.bind (e x) (funext ih)).trans (fixed_bind g (h' x) _).symm)
end RangeKeys.Reshare
