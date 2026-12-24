import Common.Hops.Statement.Solver
import Common.Hops.Proof.SolveSteps
import Common.Hops.Proof.Table
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.SolverBase
import Common.Hops.Proof.PassWeigh
/-! # `Solver` from the shape of a layer -/
noncomputable section
namespace Common.Hop
open Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- What `Solver` needs of its layer. -/
def Shaped (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ) (w j : ℕ)
    (adds : Prop) : Prop :=
  ∃ ans Inv, L.Reads o o' data ans c ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w ∧ (∀ s, Inv s → fits (data s)) ∧
    (adds → Added o o' ans j)
/-- What a layer above another needs. -/
def ShapedAbove (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ) (w m j : ℕ)
    (adds : Prop) : Prop :=
  ∃ ans Inv, L.Reads o o' data ans c ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w ∧ L.Steps o (onBelow (!o' ·)) Inv m ∧
    (∀ s, Inv s → fits (data s)) ∧ (adds → Coded o o' ans j ∧ ∀ y, o' y → ∃ x, o x ∧ R x = R' y)

theorem added_of {Z : Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
    {ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)} {j : ℕ} (hj : 1 ≤ j) (h : Coded o o' ans j) : Added o o' ans j :=
  fun G _ code => let ⟨side, a, b⟩ := h G code; ⟨side, a, (lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).1⟩

theorem Shaped.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''}
    {data : L.σ → T} {data' : L'.σ → T'} {fits fits' c c' w m w' j adds} (hj : 1 ≤ j)
    (h : ShapedAbove L o o' data fits c w m j adds) (h' : Shaped L' o' o'' data' fits' c' w' j adds) :
    Shaped (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun d => fits d.1 ∧ fits' d.2) (fun k => c (c' k))
      (w * max 1 (c' 1) + (m + 1) * w') j adds := by
  obtain ⟨ans, Inv, r, s, t, f, a⟩ := h
  obtain ⟨ans', Inv', r', s', f', a'⟩ := h'
  refine ⟨_, _, (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.1 _ _ _ _ _ L' o'' data' ans' c' r',
    Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c' Inv Inv' w m w' (Made.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c' r').1 s t s',
    fun x hx => ⟨f _ hx.1, f' _ hx.2⟩, fun ha G _ code => ?_⟩
  obtain ⟨side, i, b⟩ := (a ha).1 G code
  obtain ⟨side', i', b'⟩ := a' ha G code
  refine ⟨codes side side', fun u z v => ?_, ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).2 _ _ _ _ _ o'' _ side' ans').1 b'⟩
  rcases z with z | z
  · exact i u z v
  · refine i' (fun y hy => ?_) z v
    obtain ⟨x, hx, e⟩ := (a ha).2 y hy
    exact e ▸ u x hx

theorem spends_mono {c : Q → Bool} {p : Prog Q R α} {n n' : ℕ} {P : α → Prop} (h : Law.Spends c p n fun a _ => P a) (l : n ≤ n') :
    Law.Spends c p n' fun a _ => P a := by
  induction p generalizing n n' with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Shaped.mono {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits fits' c w w' j adds}
    (h : Shaped L o o' data fits c w j adds) (l : w ≤ w') (f : ∀ d, fits d → fits' d) : Shaped L o o' data fits' c w' j adds := by
  obtain ⟨ans, Inv, r, s, g, a⟩ := h
  exact ⟨ans, Inv, r, ⟨fun i => spends_mono (s.first i) l, fun x t hx ht => spends_mono (s.host x t hx ht) l,
    fun b t ht => Law.calls_mono (s.last b t ht) l⟩, fun t ht => f _ (g t ht), a⟩

section
open Quantum
/-- `Solver` for the named routine `ans`. -/
def SolverBy (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (k w : ℕ) (adds : Prop) :
    Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (adds → ∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) 1) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (adds → ∀ code : (β : Type) → β → A.S.V, (∀ x, o x → Injective (code (R x))) →
      (∀ y, Reached o ans y → Injective (code (Two R' L.V y))) → A.Usual o (fun x => code (R x)) q d h →
      ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V) (side : ∀ z, L.V z → A.S.V),
        let enc := codes (fun y => code (R' y)) side
        (∀ y, Reached o ans y → m y ∧ Injective (enc y)) ∧
        B.Meets (fun _ => false) (Once (decide <| Reached o ans ·) fun y r => e (enc y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel (P.tree ()).skel ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Two R' L.V y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
        ∀ (ν : ∀ y, PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true)
end
theorem solverBy {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w ans Inv} {adds : Prop}
    (r : L.Reads o o' data ans c) (s : L.Steps o (Sum.elim o' fun _ => true) Inv w) (f : ∀ s, Inv s → fits (data s))
    (a : adds → Added o o' ans (c 1)) (hF : ∀ A, F A = L.run A) (hk : adds → 2 ≤ c 1)
    (one : adds → c (c 1 + 1) < 2 * (c 1 + 1)) : SolverBy L o o' F data fits ans (c 1) w adds := by
  refine ⟨hF, c, rfl, r, fun ha t x hx => weigh_once (r.weigh t x _ hx) (one ha),
    fun i A q d n => ⟨fun N hA hN => ?_, fun ha code u v hA => ?_⟩⟩
  · rw [hF]; exact ((Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.2 fits Inv w N i f s).2 A q d n hA hN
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
    fun ν K => lazy_of_fixed Moment.tables ν fun g => ?_⟩
  · refine (congrArg (Law.Calls _ · _) ((Quantum.skel_after _ _).trans (congrArg (Prog.bind (L.first i))
      (funext fun y => Quantum.skel_served L.host L.last (A.tree y.1) y.2)))).mpr ?_
    refine Law.calls_bind.2 ((((Pass.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s i).add _).imp fun y j ⟨l, p, e⟩ => e ▸ ?_)
    exact mine_calls (fun x t hx => ⟨_, r.host t x hx, (Pass.weigh_plain (r.weigh _ x 1 hx)).calls⟩) p (hA.2 y.1).skel
  · exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((Quantum.fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (still _ _ fun y _ _ => ⟨g y, rfl⟩)) (Quantum.fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
theorem SolverBy.solver {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits ans k w adds}
    (h : SolverBy L o o' F data fits ans k w adds) : Solver L o o' F data fits k w adds := ⟨h.1, ans, h.2⟩
theorem Shaped.solver {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w k adds}
    (h : Shaped L o o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (hk : adds → 2 ≤ k)
    (one : adds → c (k + 1) < 2 * (k + 1) := by first | exact False.elim | (intro _; beta_reduce; (try simp only [id]); omega)) :
    Solver L o o' F data fits k w adds := by
  obtain ⟨ans, Inv, r, s, f, a⟩ := h
  subst hc
  exact (solverBy r s f a hF hk one).solver
end Common.Hop
