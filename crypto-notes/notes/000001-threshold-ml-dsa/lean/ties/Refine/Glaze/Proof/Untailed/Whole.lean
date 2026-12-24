import Refine.Glaze.Proof.Untailed.Shorter
import Refine.Glaze.Proof.Pairs.Main
/-! # The bound on whole streams -/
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
open Common (via_bind via_map via_each via_pure via_via via_call via_sample serve_seq serve_map serve_call serve_sample)
variable {Y : Setup} {n : ℕ}

theorem first_string {L : ℕ} (l : L ≤ n) (f : Flow) : (firstOf n (string n f 0) : Fin L → Fin 256) = string L f 0 :=
  funext fun j => dif_pos (j.isLt.trans_le l)
theorem unif_cut {L : ℕ} (l : L ≤ n) : (Common.unif (Fin n → Fin 256)).map (firstOf n) = Common.unif (Fin L → Fin 256) := by
  let Φ (p : (Fin n → Fin 256) × (Fin L → Fin 256)) : (Fin n → Fin 256) × (Fin L → Fin 256) :=
    (fun j => if h : j.val < L then p.2 ⟨j, h⟩ else p.1 j, firstOf n p.1)
  have inv : Involutive Φ := fun p => Prod.ext (funext fun j => by
    simp only [Φ, firstOf]
    split
    exacts [dif_pos j.isLt, rfl]) (funext fun j => (dif_pos (j.isLt.trans_le l)).trans (dif_pos j.isLt))
  have e := congrArg (PMF.map Prod.snd) (Common.unif_map_equiv inv.toPerm)
  rw [PMF.map_comp, Common.unif_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp, Function.comp_def] at e
  exact ((congrArg _ (funext fun a => PMF.map_const _ (firstOf n a))).symm.trans e).trans
    ((congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _))
theorem via_same {Q α : Type} {A : Q → Type} (p : Prog Q A α) : p.via call = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem map_sample {Q α β γ : Type} {A : Q → Type} (l : PMF α) (g : α → β) (f : β → γ) :
    ((fun a => f (g a)) <$> sample l : Prog Q A γ).Same (f <$> sample (l.map g)) := (Prog.Same.sample_map l g fun b => pure (f b)).symm
theorem sum_parts (L : ℕ) (l : List Spot) (E : Set (Spot → Flow)) :
    ∑' x, streams (E ∩ {h | l.map (fun y => string L (h y) 0) = x}) = streams E := by
  have := measure_iUnion₀ (μ := streams.restrict E) (f := fun x => {h : Spot → Flow | l.map (fun y => string L (h y) 0) = x})
    (fun a b e => (Set.disjoint_left.2 fun _ u v => e (u.symm.trans v)).aedisjoint) fun x => (list_meas L l x).nullMeasurableSet
  rw [show (⋃ x, {h : Spot → Flow | l.map (fun y => string L (h y) 0) = x}) = Set.univ from
    Set.eq_univ_of_forall fun h => Set.mem_iUnion.2 ⟨_, rfl⟩, Measure.restrict_apply_univ] at this
  rw [this]
  exact tsum_congr fun x => by rw [Measure.restrict_apply (list_meas L l x), Set.inter_comm]
theorem leading_apply {E : Set (Spot → Flow)} (e : streams E ≠ 0) (L l x) :
    leading L l E x = streams (E ∩ {h | l.map (fun y => string L (h y) 0) = x}) / streams E := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  refine congrFun (congrArg _ (dif_pos (ENNReal.summable.hasSum_iff.2 ?_))) x
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, sum_parts]
  exact ENNReal.mul_inv_cancel e (measure_ne_top _ _)
theorem leading_cut {L : ℕ} (l : L ≤ n) (s : List Spot) (E : Set (Spot → Flow)) : (leading n s E).map (List.map (firstOf n)) = leading L s E := by
  by_cases e : streams E = 0
  · have no (L : ℕ) : leading L s E = .pure [] := dif_neg fun h => by
      have z : (fun x : List (Fin L → Fin 256) => streams (E ∩ {h | s.map (fun y => string L (h y) 0) = x}) / streams E) = fun _ => 0 :=
        funext fun x => by rw [measure_mono_null Set.inter_subset_left e, ENNReal.zero_div]
      rw [z] at h; exact zero_ne_one (hasSum_zero.unique h)
    rw [no, no, PMF.pure_map]; rfl
  ext x
  rw [PMF.map_apply, leading_apply e, ← sum_parts n s, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  have cut (h : Spot → Flow) : s.map (fun y => string L (h y) 0) = (s.map fun y => string n (h y) 0).map (firstOf n) := by
    simp only [List.map_map, Function.comp_def, first_string l]
  split
  · rename_i c
    rw [leading_apply e, div_eq_mul_inv]
    congr 2; ext h
    exact ⟨fun u => ⟨⟨u.1, by rw [Set.mem_setOf, cut, u.2, c]⟩, u.2⟩, fun u => ⟨u.1.1, u.2⟩⟩
  · rename_i c
    rw [Set.eq_empty_of_forall_notMem (s := _ ∩ _) fun h u => c (by rw [← u.1.2, cut, u.2]), measure_empty, zero_mul]
theorem leading_pure {E : Set (Spot → Flow)} (e : streams E ≠ 0) {L l x} (h : ∀ f ∈ E, l.map (fun y => string L (f y) 0) = x) :
    leading L l E = .pure x := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  ext u
  rw [leading_apply e, PMF.pure_apply]
  split
  · rename_i c
    rw [c, Set.inter_eq_left.2 (show E ⊆ {h | l.map (fun y => string L (h y) 0) = x} from h), ENNReal.div_self e (measure_ne_top _ _)]
  · rename_i c
    rw [Set.eq_empty_of_forall_notMem (s := _ ∩ _) fun f v => c (v.2.symm.trans (h f v.1)), measure_empty, ENNReal.zero_div]
theorem spots_up (z : Y.Point) : spots (Y := Y.longer n) z = spots z := by
  rcases z with (_ | (z | z) | z) | z <;> (try cases z) <;> rfl
theorem behind_cut (l : Y.L ≤ n) (z : Y.Point) (v) : (behind (Y := Y.longer n) z v).map (List.map (firstOf n)) = behind z (cutTo n z v) := by
  by_cases c : ∃ seed b, z = .inr (.commit seed b)
  · obtain ⟨seed, b, rfl⟩ := c
    rw [behind, leading_cut l, behind, spots_up]
    by_cases hb : b.2.2 < 2 ^ 16
    swap; · congr 1; exact Set.ext fun h => ⟨fun _ _ _ c => (hb c).elim, fun _ _ _ c => (hb c).elim⟩
    let y : Spot := ("glaze/commit", Glaze.strings [str seed, str b.1, two b.2.1, two b.2.2])
    have sp : spots (Y := Y) (.inr (.commit seed b)) = [y] := if_pos hb
    have ex (m : ℕ) (u) : {h | Exact (Y := Y.longer m) h (.inr (.commit seed b)) u} = (fun h => h y) ⁻¹' {f | string m f 0 = u} := Set.ext fun h =>
      ⟨fun e => (e (Outer.over ⟨default, default, default, default, default, default, default, default⟩ h) (fun _ _ => rfl) hb).symm,
        fun e X hX _ => e.symm.trans (congrArg (string m · 0) (hX y ((spots_up (n := m) _).trans sp ▸ List.mem_singleton_self y)).symm)⟩
    have pos (m : ℕ) (u) : streams ((fun h => h y) ⁻¹' {f | string m f 0 = u}) ≠ 0 := by
      have e : {f | string m f 0 = u} = gives (fun f i => some (string m f i, i + m)) 0 u := Set.ext fun f => by simp [gives]
      rw [e, streams_at y (gives_meas (law_string m).near 0 u), (law_string m).mass]
      exact PMF.mem_support_uniformOfFintype u
    rw [ex n, show {h | Exact h (.inr (.commit seed b)) _} = _ from ex Y.L _, sp]
    exact (leading_pure (pos n v) (L := Y.L) (l := [y]) (x := [firstOf n v]) fun h e => congrArg (· :: []) ((first_string l _).symm.trans (congrArg _ e))).trans
      (leading_pure (pos Y.L _) (L := Y.L) (l := [y]) (x := [firstOf n v]) fun h e => congrArg (· :: []) e).symm
  · rw [behind, leading_cut l, behind, spots_up]
    congr 1
    rcases z with (_ | (z | z) | z) | z <;> (try cases z) <;> first | rfl | exact (c ⟨_, _, rfl⟩).elim
def Memo.shorter (t : (Place (Y.longer n) → Option (List (Fin n → Fin 256))) × (Spot → Option (Fin n → Fin 256))) :
    (Place Y → Option (List (Fin Y.L → Fin 256))) × (Spot → Option (Fin Y.L → Fin 256)) :=
  (fun c => (t.1 c).map (List.map (firstOf n)), fun y => (t.2 y).map (firstOf n))
theorem place_up (c : Place Y) : Place.spots (Y := Y.longer n) c = c.spots := by
  rcases c with ((_ | (z | z) | z) | z) | _ <;> (try cases z) <;> rfl
theorem drawn_up (l : Y.L ≤ n) (c : Place Y) : (List.map (firstOf n) <$> Place.drawn (Y := Y.longer n) c).Same (c.drawn.via (upListener n)) := by
  have one {α β γ : Type} {Q} {A : Q → Type} (p : Prog Q A γ) (d : γ → PMF α) (f : α → β) :
      (f <$> (p >>= fun v => sample (d v))).Same (p >>= fun v => sample ((d v).map f)) := by
    rw [map_bind]
    exact .right _ fun v => ((Prog.Same.sample_map (d v) f pure).trans (.of_eq (bind_pure_comp ..))).symm.trans (.of_eq (bind_pure _))
  rcases c with z | seed
  · refine (one _ _ _).trans (.of_eq ?_)
    simp only [Place.drawn, via_bind, via_call, via_sample, upListener, bind_map_left, behind_cut l]
  · refine (one _ _ _).trans (.of_eq ?_)
    simp only [Place.drawn, via_bind, via_each, via_call, via_sample, leading_cut l, place_up]
    rfl
theorem filling_up (l : Y.L ≤ n) (x : Asked Y) (t) : ((fun r => (r.1, Memo.shorter r.2)) <$>
    (x.back n <$> call (R := Shown₆ (Y.longer n)) (x.longer n)).serve filling t).Same ((filling x (Memo.shorter t)).via (upListener n)) := by
  rcases x with (z | y) | (_ | _) <;> try exact .refl _
  rw [serve_map, serve_call, Functor.map_map]
  simp only [Asked.longer, filling]
  rw [show (anyOf fun c : Place (Y.longer n) => y ∈ Place.spots (Y := Y.longer n) c) = anyOf fun c : Place Y => y ∈ c.spots from
    congrArg anyOf (funext fun c => congrArg (y ∈ ·) (place_up (Y := Y) c))]
  cases anyOf fun c : Place Y => y ∈ c.spots with
  | some c =>
    have fin (x : List (Fin n → Fin 256)) : ((firstOf n (x.getD (c.spots.idxOf y) 0) : Fin Y.L → Fin 256), Memo.shorter (Y := Y) (update t.1 c (some x), t.2)) =
        ((x.map (firstOf n)).getD (c.spots.idxOf y) 0, update (Memo.shorter t).1 c (some (x.map (firstOf n))), (Memo.shorter t).2) := by
      refine Prod.ext ?_ (Prod.ext (funext fun d => ?_) rfl)
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases x[c.spots.idxOf y]?
        exacts [funext fun j => dif_pos (j.isLt.trans_le l), rfl]
      · by_cases e : d = c
        · subst e; simp [Memo.shorter]
        · simp [Memo.shorter, update_of_ne e]
    simp only [map_bind, map_pure, via_bind, via_pure, Asked.back, place_up c]
    simp only [fin]
    rcases e : t.1 c with _ | x
    · rw [show (Memo.shorter (Y := Y) t).1 c = none from congrArg (Option.map _) e]
      exact .trans (.of_eq (bind_map_left (List.map (firstOf n)) (Place.drawn (Y := Y.longer n) c) fun a =>
        pure (a.getD (c.spots.idxOf y) 0, update (Memo.shorter t).1 c (some a), (Memo.shorter t).2)).symm) ((drawn_up l c).left _)
    · rw [show (Memo.shorter (Y := Y) t).1 c = some (x.map (firstOf n)) from congrArg (Option.map _) e]; rfl
  | none =>
    have fin (x : Fin n → Fin 256) : Memo.shorter (Y := Y) (t.1, update t.2 y (some x)) =
        ((Memo.shorter t).1, update (Memo.shorter t).2 y (some (firstOf n x))) := by
      refine Prod.ext rfl (funext fun d => ?_)
      by_cases e : d = y
      · subst e; simp [Memo.shorter]
      · simp [Memo.shorter, update_of_ne e]
    simp only [Functor.map_map, via_map, Asked.back, fin]
    rcases e : t.2 y with _ | x
    · rw [show (Memo.shorter (Y := Y) t).2 y = none from congrArg (Option.map _) e, Option.elim_none, Option.elim_none, via_sample,
        ← unif_cut l]
      exact map_sample _ (firstOf n) fun x => (x, (Memo.shorter t).1, update (Memo.shorter t).2 y (some x))
    · rw [show (Memo.shorter (Y := Y) t).2 y = some (firstOf n x) from congrArg (Option.map _) e]; rfl

def privately (Y : Setup) : (y : Common.Threshold.Move Y.S) → ((z : Streams.Ora₅ Y.G) → Option (Streams.Ans Y.N z)) →
    Prog (Common.Threshold.Move (Draws.scheme (Γ := Y.G) (routine Y.ρ Y.shape).draws)) Common.Threshold.Move.Reply
      (y.Reply × ((z : Streams.Ora₅ Y.G) → Option (Streams.Ans Y.N z)))
  | .oracle (.inl y), T => (·, T) <$> call (R := Common.Threshold.Move.Reply) (.oracle y)
  | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Streams.law Y.N z)) fun v => pure (v, T)
  | .step i run y, T => (·, T) <$> call (R := Common.Threshold.Move.Reply (S := (Draws.scheme (Γ := Y.G) (routine Y.ρ Y.shape).draws))) (.step i run y)
  | .ideal c y, T => (·, T) <$> call (R := Common.Threshold.Move.Reply (S := (Draws.scheme (Γ := Y.G) (routine Y.ρ Y.shape).draws))) (.ideal c y)
  | .corrupt _, T => pure (none, T)
theorem unstreamed_eq {α : Type} (B : Adversary Y.S α) (x) : Streams.unstreamed B x = Prod.fst <$> (B x).serve (privately Y) fun _ => none :=
  congrArg (Prod.fst <$> (B x).serve · _) (funext fun y => by rcases y with (y | z) | _ | _ | _ <;> rfl)
theorem unstreamed_up (l : Y.L ≤ n) {α : Type} (B : Adversary Y.S α) (B' : Adversary (Y.longer n).S α) (e : ∀ x, (B' x).Same ((B x).via (upModel n))) (x) :
    (Streams.unstreamed B' x).Same (Streams.unstreamed B x) := by
  rw [unstreamed_eq B, unstreamed_eq (Y := Y.longer n) B']
  refine (((e x).serve _ _).map _).trans ((serve_sim (upModel n) call (privately Y) (privately (Y.longer n))
    (fun T z => (T z).map (cutTo n (.inr z))) (fun y T => ?_) (B x) _).trans (.of_eq (via_same _)))
  rw [via_same]
  rcases y with (y | z) | _ | _ | _ <;> try exact .refl _
  have fin (v) : (fun y => (update T z (some v) y).map (cutTo (Y := Y) n (.inr y))) =
      update (fun y => (T y).map (cutTo (Y := Y) n (.inr y))) z (some (cutTo (Y := Y) n (.inr z) v)) :=
    funext fun d => by
      by_cases e : d = z
      · subst e; simp
      · simp [update_of_ne e]
  simp only [upModel, serve_map, serve_call, Functor.map_map, privately]
  rcases e : T z with _ | v
  · simp only [Option.map_none, Option.elim_none, Functor.map_map, fin]
    rw [show Streams.law Y.N z = (Streams.law (Y.longer n).N z).map (cutTo n (.inr z)) by
      cases z
      case commit => exact (unif_cut l).symm
      all_goals exact (PMF.map_id _).symm]
    exact map_sample _ (cutTo (Y := Y) n (.inr z)) fun v => (v, update (fun y => (T y).map (cutTo (Y := Y) n (.inr y))) z (some v))
  · rfl

theorem bounded_draws (fair : Fair) (tabled : Tabled) (fresh : Streams.Fresh) (B : Adversary Y.S (Forgery (types Y.G))) (U : PieceSet Y.ρ) (j)
    (sp : Y.G.Specified Y.n) (hU : Y.C ⊆ U.1) (sharp : Y.shape.Sharp Y.ρ) (tot : Y.n.total ≤ 2 ^ 180)
    (c : ∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (B x) Y.n.q ∧ Common.Law.Calls (!·.isOracle) (B x) Y.n.qM) :
    Bounded B U j ((routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr (Streams.unstreamed B) + (Y.n.q + Y.n.qM) / 2 ^ 256) := by
  obtain ⟨-, f2⟩ := fresh Y.G (routine Y.ρ Y.shape) Y.N Y.C Y.n Y.Qr B (fair _ _ _ _ _ _ ⟨_, sp.row, rfl⟩).1 c
  have finer : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 44 := by
    have e : (2⁻¹ : ℝ) ^ 44 = 2 ^ (-44 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), inv_pow]; norm_num
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have meets := Fixed.Meets.mono (tabled _ sp.row _ sharp) (by positivity) finer
  have any := (Fixed.Main.sampledPrinted Y.G (routine Y.ρ Y.shape) Y.C).1 meets Y.n Y.Qr U j _ sp hU f2 tot
  have few (h7) := (Fixed.Main.sampledPrinted Y.G (routine Y.ρ Y.shape) Y.C).2 (tabled _ sp.row _ sharp) h7 Y.n Y.Qr U j _ sp hU f2 tot
  refine ⟨?_, fun h7 => ?_, (bounded_adv fair tabled fresh B U j sp hU sharp tot c).2.2⟩ <;> unfold printed solving₅ <;> dsimp only at any few ⊢
  exacts [by linarith, by linarith [few h7]]

end Refine.Glaze.Play
