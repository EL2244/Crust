import Refine.Glaze.Proof.Steered.Run
import Refine.Glaze.Proof.Bytes.Mean
/-! # The mean over streams and tables -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed drawn)
variable {Y : Setup} {α : Type}

/-- A typed table for streams and a table, read point by point, on which the game on bytes is the typed game. -/
structure Typing (Y : Setup) where
  Φ : (Spot → Flow) × Y.Tables → Y.Tables
  meas : Measurable Φ
  hash : ∀ t x, Φ t (.inl (.inl x)) = t.2 (.inl (.inl x))
  near : ∀ h g g' z, g z = g' z → Φ (h, g) z = Φ (h, g') z
  good : ∀ᵐ t ∂both₆ Y, Y.Drawn (Φ t) ∧ (∀ a, (∀ l r, a ≠ .tree l r) → argued (Φ t) a = argued (reread t.1 t.2) a) ∧ (∀ (K : Calls Y) B, ReadsAll ((K.X (reread t.1 t.2) B).over t.1) (Φ t) K.φ B) ∧
    ∀ (K K' : Funs Y) (A : Reader Y), K'.X (Φ t) = (K.over t.1).X t.2 →
      winsBytes K A t = winsTold K' (Φ t) fun x => (A x).via (answered fun y => string Y.L (t.1 y) 0)

abbrev Flags (Y : Setup) := ((Watch Y × Prop) × Notes Y) × Config Y.S
def flagWorld [Ear Y] (φ : Form) (k : Public) (x : Y.Point ⊕ Move Y) (u : Flags Y) : OnPoints Y (Tells Y x × Flags Y) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (flagging φ k x u.1.1).serve (front φ k) u.1.2).serve Y.model.answer u.2
def flagOpen [Ear Y] (φ : Form) (k : Public) : (y : Asked Y) → Flags Y → OnBoth Y (Shown₆ Y y × Flags Y)
  | .inl (.inl z), u => raise (flagWorld φ k (.inl z.1) u)
  | .inl (.inr y), u => (·, u) <$> call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inr y)
  | .inr m, u => raise (flagWorld φ k (.inr m) u)
/-- The flag, with the adversary's streams left open. -/
theorem flag_opened [Ear Y] (φ : Form) (A : Reader Y) : ∃ Q : OnBoth Y Prop, ∀ g b,
    fixed (paired g b) Q = fixed g (flagged φ fun x => (A x).via (answered b)) := by
  refine ⟨raise Y.S.setup >>= fun d => (fun r => r.2.1.1.2) <$> (A (inputOf (S := Y.S) Y.C d)).serve (flagOpen φ d.1.1)
    ((({}, False), {}), ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩), fun g b => ?_⟩
  have up {β : Type} (p : OnPoints Y β) : fixed (paired g b) (raise p) = fixed g p := fixed_through (fun _ => rfl) p
  have run (k) (p : Prog (Asked Y) (Shown₆ Y) (Bytes × Bytes)) : ∀ u, fixed (paired g b) (p.serve (flagOpen φ k) u) =
      fixed g ((p.via (answered b)).serve (flagWorld φ k) u) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q c ih => exact fun u => congrArg q.bind (funext fun x => ih x u)
    | ask y c ih =>
      intro u
      have : fixed (paired g b) (flagOpen φ k y u) = fixed g ((answered b y).serve (flagWorld φ k) u) := by
        rcases y with (z | y) | m
        · exact (up _).trans (by rw [answered, Common.serve_call])
        · rfl
        · exact (up _).trans (by rw [answered, Common.serve_call])
      refine (fix_bind _ (flagOpen φ k y u) _).trans ?_
      rw [this, show (Prog.ask y c).via (answered b) = answered b y >>= fun r => (c r).via (answered b) from rfl, Common.serve_seq, fix_bind]
      exact congrArg _ (funext fun r => ih _ _)
  rw [flagged, fix_bind, fix_bind, up]
  refine congrArg _ (funext fun d => ?_)
  rw [fix_map, run, ← fix_map, Common.serve_serve_pair (p := Prog.via _ _), Common.serve_map, Common.serve_serve_pair (p := Prog.via _ _)]
  simp only [Functor.map_map]
  rfl
theorem answered_calls {o : Asked Y → Bool} {o' : Y.Point ⊕ Move Y → Bool} (h1 : ∀ z, o' (.inl z.1) = o (.inl (.inl z))) (h2 : ∀ m, o' (.inr m) = o (.inr m))
    (b) {p : Prog (Asked Y) (Shown₆ Y) α} {n} (c : Common.Law.Calls o p n) : Common.Law.Calls o' (p.via (answered b)) n := by
  refine Common.Law.calls_mono (Common.Hop.calls_via (k := 1) c fun y => ?_) (by omega)
  rcases y with (z | y) | m
  exacts [⟨by rw [h1, Nat.one_mul], fun _ => trivial⟩, trivial, ⟨by rw [h2, Nat.one_mul], fun _ => trivial⟩]
theorem Sights.via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {bad : (z : Z) → V z → Prop} {bad' : (z : Z') → V' z → Prop}
    {τ : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, Sights bad' (bad z) (τ z)) {E : α → Prop} {p : Prog Z V α} (s : Sights bad E p) : Sights bad' E (p.via τ) := by
  induction p with
  | ret a => exact s
  | draw l k ih => exact fun b => ih b (s b)
  | ask z k ih => exact (h z).bind fun v n => ih v ((s v).resolve_left n)
theorem flag_mean [Ear Y] (T : Typing Y) (row : Y.ρ ∈ rows) (φ : Form) {n : ℕ} (cost : Costs (Y := Y) φ n) (A : Reader Y) {q M : ℕ}
    (hA : ∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M) :
    let F (t : (Spot → Flow) × Y.Tables) := fixed (T.Φ t) (flagged φ fun x => (A x).via (answered fun y => string Y.L (t.1 y) 0)) True
    Measurable F ∧ ∫⁻ t, F t ∂both₆ Y ≤ 1 / 2 ^ 400 * (q + (n + 2 ^ 19) * M : ℕ) := by
  intro F
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  obtain ⟨Q, hQ⟩ := flag_opened φ A
  letI (y : Y.Point ⊕ Spot) : MeasurableSpace (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := ⊤
  haveI (y : Y.Point ⊕ Spot) : DiscreteMeasurableSpace (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := ⟨fun _ => trivial⟩
  haveI (y : Y.Point ⊕ Spot) : Countable (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := by cases y <;> infer_instance
  have mF : Measurable F := by
    rw [show F = fun t => fixed (paired (T.Φ t) fun y => string Y.L (t.1 y) 0) Q True from funext fun t => by rw [hQ]]
    refine (measurable_fixed Q True).comp (Measurable.of_eval fun y => ?_)
    rcases y with z | y
    · exact (measurable_pi_apply z).comp T.meas
    · exact measurable_to_countable' fun x => measurable_fst (string_meas _ y x)
  refine ⟨mF, ?_⟩
  rw [lintegral_prod _ mF.aemeasurable]
  refine (lintegral_mono fun h => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  let D : Set Y.Point := {z | atHash z}
  have mh : Measurable fun g => F (h, g) := mF.comp measurable_prodMk_left
  rw [← Cells.map_mix _ D, lintegral_map mh (Cells.measurable_mix D), lintegral_prod_symm (fun p => F (h, Cells.mix D p)) (mh.comp (Cells.measurable_mix D)).aemeasurable]
  refine (lintegral_mono fun g₂ => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  let τ (z : Y.Point) : OnPoints Y (Streams.Hashes₅ Y.N z) := if atHash z then call z else pure (T.Φ (h, g₂) z)
  let P := (flagged φ fun x => (A x).via (answered fun y => string Y.L (h y) 0)).via τ
  have e (g₁ : Y.Tables) : F (h, Cells.mix D (g₁, g₂)) = fixed g₁ P True := by
    refine congrArg (fun p : PMF Prop => p True) (fixed_through (fun z => ?_) _).symm
    unfold τ
    split
    · rename_i c
      obtain ⟨x, rfl⟩ : ∃ x, z = .inl (.inl x) := by rcases z with (_ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases c
      rw [T.hash]
      exact congrArg PMF.pure (if_pos c).symm
    · exact congrArg PMF.pure (T.near _ _ _ _ (if_neg ‹_›).symm)
  simp only [e]
  refine (lazy_eq_lintegral (ν := Streams.oracles Y.N) P True fun _ => none).ge.trans (rare_le (bad := Rare) (o := atHash) (fun z => ?_) P _ _ nofun
    ((flagged_sights φ _).via fun z => ?_) (Common.Law.calls_mono (Common.Hop.calls_via (k := 1) (flagged_calls row φ cost _ fun x =>
      ⟨answered_calls (fun _ => rfl) (fun _ => rfl) _ (hA x).1, answered_calls (fun _ => rfl) (fun _ => rfl) _ (hA x).2⟩) fun z => ?_) (by omega)))
  · rcases z with (_ | _) | _
    · exact short_mass.trans (by simp [atHash])
    all_goals exact le_of_eq_of_le (by simp [Rare, Common.ind, Common.mean]) zero_le
  · unfold τ
    split
    · exact .call z
    · rename_i c
      rcases z with (_ | _) | _ <;> first | exact (c rfl).elim | exact not_false
  · unfold τ
    split
    · exact ⟨by rw [Nat.one_mul], fun _ => trivial⟩
    · trivial

theorem chance_add {F₁ F₂ : Funs Y} {A : Reader Y} {F : (Spot → Flow) × Y.Tables → ENNReal} (mF : Measurable F) {n : ℕ}
    (le : ∫⁻ t, F t ∂both₆ Y ≤ 1 / 2 ^ 400 * (n : ℕ)) (ae : ∀ᵐ t ∂both₆ Y, winsBytes F₁ A t ≤ winsBytes F₂ A t + F t) :
    chanceBytes F₁ A ≤ chanceBytes F₂ A + n / 2 ^ 400 := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  obtain ⟨N, sub, mN, null⟩ := exists_measurable_superset_of_null (ae_iff.1 ae)
  have top {w : (Spot → Flow) × Y.Tables → ENNReal} (b : w ≤ fun _ => 1) : (⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : w ≤ u),
      ∫⁻ t, u t ∂both₆ Y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ b).trans (by simp))))
  have fin : (1 / 2 ^ 400 * (n : ℕ) : ENNReal) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
  have val : (1 / 2 ^ 400 * (n : ℕ) : ENNReal).toReal = n / 2 ^ 400 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_pow]; norm_num; ring
  unfold chanceBytes
  have t1 := top (w := winsBytes F₂ A) fun _ => PMF.coe_le_one _ _
  rw [← val, ← ENNReal.toReal_add t1 fin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, fin⟩) ?_
  simp only [ENNReal.iInf_add]
  refine le_iInf fun u => le_iInf fun mu => le_iInf fun lu => (iInf_le _ fun t => if t ∈ N then 1 else u t + F t).trans
    ((iInf_le _ (Measurable.ite mN measurable_const (mu.add mF))).trans ((iInf_le _ fun t => ?_).trans ?_))
  · dsimp only
    split
    · exact PMF.coe_le_one _ _
    · exact (not_not.1 fun c => ‹t ∉ N› (sub c)).trans (add_le_add (lu t) le_rfl)
  · rw [lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 null).mono fun t ht => if_neg ht), lintegral_add_left mu]
    exact add_le_add le_rfl le
/-- The functions K at one table of streams, as functions that read the typed table g. -/
def Calls.at (K : Calls Y) (t : (Spot → Flow) × Y.Tables) (g : Y.Tables) (reads : ∀ B, ReadsAll ((K.X (reread t.1 t.2) B).over t.1) g K.φ B) : Calls Y :=
  ⟨⟨K.φ, fun g' B => if g' = g then (K.X (reread t.1 t.2) B).over t.1 else K.X g' B⟩, fun g' B d => by
    dsimp only
    split
    · rename_i e; rw [e]; exact reads B
    · exact K.reads g' B d⟩
theorem Calls.at_eq (K : Calls Y) (t g reads B) : (K.at t g reads).X g B = (K.X (reread t.1 t.2) B).over t.1 := if_pos rfl
theorem patched_at (K : Calls Y) (t g reads B) : (K.at t g reads).patched.X g B = (K.patched.X (reread t.1 t.2) B).over t.1 := by
  simp only [Calls.patched, Funs.steeredBy, Calls.at_eq]
  exact congrArg (fun s => ({ (K.X (reread t.1 t.2) B).over t.1 with steer := s } : Outer)) (by funext k mu x; simp only [patched, Calls.at_eq]; rfl)

end Refine.Glaze.Play
