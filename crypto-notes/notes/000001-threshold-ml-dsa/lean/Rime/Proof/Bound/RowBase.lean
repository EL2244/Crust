import Common.Hops.Proof.Eval
import Common.Hops.Proof.SolverShape
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Common
variable {I Q α I' Q' α' I'' Q'' α'' T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

theorem added_of {Z : Type} {V : Z → Type} (ls : Lasts) {o : Q → Bool} {o' : Q' → Bool}
    {ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)} {j : ℕ} (hj : 1 ≤ j) (h : Coded o o' ans j) : Added o o' ans j :=
  fun G _ code => let ⟨side, a, b⟩ := h G code; ⟨side, a, (ls.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).1⟩

theorem _root_.Common.Hop.Shaped.comp' (tl : Tools) (ls : Lasts) {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''}
    {data : L.σ → T} {data' : L'.σ → T'} {fits fits' c c' w m w' j adds} (hj : 1 ≤ j)
    (h : ShapedAbove L o o' data fits c w m j adds) (h' : Shaped L' o' o'' data' fits' c' w' j adds) :
    Shaped (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun d => fits d.1 ∧ fits' d.2) (fun k => c (c' k))
      (w * max 1 (c' 1) + (m + 1) * w') j adds := by
  obtain ⟨ans, Inv, r, s, t, f, a⟩ := h
  obtain ⟨ans', Inv', r', s', f', a'⟩ := h'
  refine ⟨_, _, (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.1 _ _ _ _ _ L' o'' data' ans' c' r',
    tl.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c' Inv Inv' w m w' (tl.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c' r').1 s t s',
    fun x hx => ⟨f _ hx.1, f' _ hx.2⟩, fun ha G _ code => ?_⟩
  obtain ⟨side, i, b⟩ := (a ha).1 G code
  obtain ⟨side', i', b'⟩ := a' ha G code
  refine ⟨codes side side', fun u z v => ?_, ((ls.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).2 _ _ _ _ _ o'' _ side' ans').1 b'⟩
  rcases z with z | z
  · exact i u z v
  · refine i' (fun y hy => ?_) z v
    obtain ⟨x, hx, e⟩ := (a ha).2 y hy
    exact e ▸ u x hx

theorem _root_.Common.Hop.Shaped.solver' (tl : Tools) (_ : Lasts) {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w k adds}
    (h : Shaped L o o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (hk : adds → 2 ≤ k) (_ : adds → ∀ y, o' y)
    (one : adds → c (k + 1) < 2 * (k + 1) := by first | exact False.elim | (intro _; beta_reduce; (try simp only [id]); omega)) :
    Solver L o o' F data fits k w adds := by
  obtain ⟨ans, Inv, r, s, f, a⟩ := h
  subst hc
  refine ⟨hF, ans, c, rfl, r, fun ha t x hx => weigh_once (r.weigh t x _ hx) (one ha),
    fun i A q d n => ⟨fun N hA hN => ?_, fun ha code u v hA => ?_⟩⟩
  · rw [hF]; exact ((tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.2 fits Inv w N i f s).2 A q d n hA hN
  obtain ⟨side, i', b⟩ := a ha _ code
  have inj : ∀ y, Reached o ans y → Injective (codes (fun y => code (R' y)) side y) := fun
    | .inl y, hy => v (.inl y) hy
    | .inr z, hz => i' u z (v (.inr z) hz)
  have mk : ∀ y, Reached o ans y → Sum.elim o' (fun _ => true) y = true := fun y ⟨t, x, hx, e⟩ =>
    ends_called (b t x hx) fun g => e (Law.calls_map.1 g)
  have m : (A.wrap (L.wrap fits ans data i)).Meets (fun _ => false)
      (Ends (decide <| Reached o ans ·) (codes (fun y => code (R' y)) side) · (c 1)) q d 0 :=
    Quantum.wrap_meets (L.wrap fits ans data i) hA fun g t ⟨x, hx, e⟩ => by
      have : Prod.fst <$> g.serve L.host t = code (R x) <$> ans (data t) x := by
        subst e
        show Prod.fst <$> (L.host x t).bind _ = _
        rw [r.host t x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
      exact this ▸ ends_on (b (data t) x hx) fun y e => decide_eq_true ⟨data t, x, hx, fun g => e (Law.calls_map.2 g)⟩
  obtain ⟨B, e, h1, h2, h3, h4⟩ := unrollLast _ _ _ _ _ _ _ _ q d 0 _ (hk ha) (fun y hy => inj y (of_decide_eq_true hy)) m.1 m.2
  have still {σ : Type} (host : ∀ y, σ → PMF (Two R' L.V y × σ)) (t) (p : Quantum.Still (Sum.elim o' fun _ => true) host) :=
    h4 () σ host t fun y z hy => p y z (mk y (of_decide_eq_true hy))
  refine ⟨B, e, side, fun y hy => ⟨mk y hy, inj y hy⟩, ⟨h1, h2⟩, h3 (), fun N hN => ((h3 ()).calls_iff _).2 ?_, fun _ => still,
    fun ν K => lazy_of_fixed tl.tables ν fun g => ?_⟩
  · refine (congrArg (Law.Calls _ · _) ((Quantum.skel_after _ _).trans (congrArg (Prog.bind (L.first i))
      (funext fun y => Quantum.skel_served L.host L.last (A.tree y.1) y.2)))).mpr ?_
    refine Law.calls_bind.2 ((((tl.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s i).add _).imp fun y j ⟨l, p, e⟩ => e ▸ ?_)
    exact mine_calls (fun x t hx => ⟨_, r.host t x hx, (Pass.weigh_plain (r.weigh _ x 1 hx)).calls⟩) p (hA.2 y.1).skel
  · exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((Quantum.fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (still _ _ fun y _ _ => ⟨g y, rfl⟩)) (Quantum.fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
end Rime.Bound
