import Refine.Aggregate.Proof.Layers.Last
import Refine.Aggregate.Proof.Layers.Layers
open Aggregate.Reader Refine.Aggregate.Math.Layers aggregate_verify aggregate_verify.outer.keccak_layers aggregate_verify.outer.lincheck

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
open Aggregate.Iop.Fields (E2)
open Aggregate.Iop.WordReading (reads list)

def FrontOk {F : Type} (φ : F → E2) (ly : Layout) (x : Front F) (y : (ℕ → E2) × (Fin 64 → E2)) : Prop :=
  x.rho.length = ly.mu ∧ tab φ x.rho.val = y.1 ∧ x.slices.val.map φ = List.ofFn y.2

variable {F T : Type} {I : subfield.Fe F} {φ : F → E2} {J : FrontTx T F}
  {g : Compile.Cell Srt → Val} {Rep : T → Tx → Prop} {ly : Layout}

theorem check_eq (b : Bool) (w : base.Check) :
    base.check b w = ok (if b then .Ok () else .Err (.Check w)) := by
  cases b <;> simp [base.check]

theorem tab_of_map {E : Type} [Zero E] {φ : F → E} {l : List F} {n : ℕ} {p : ℕ → E} (h : l.map φ = (List.range n).map p) :
    l.length = n ∧ ∀ i < n, tab φ l i = p i :=
  ⟨by simpa using congrArg List.length h, fun i hi => by simp [tab, pt, h, hi]⟩

theorem bottom_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (lay : base.Layout)
    (hl : LayoutOk lay ly) (m : outer.keccak_layers.Form F) (f : Keccak.Form E2) (hm : FormOk φ ly m f) :
    bottom I J s lay m ⦃ r s' => Meets Rep (FrontOk φ ly) r s' ((Ref.lincheck ly f).on g t) ⦄ := by
  have hf := fits_small hl.fits
  generalize hO : Act.on _ g t = O
  rw [Ref.lincheck, Act.on_bind] at hO
  unfold bottom
  refine spec_bind (sizes_of_spec lay hl) ?_
  rintro _ ⟨sz, rfl, hs⟩
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨p1, p2, p3, p4⟩ := bitOrder_parts ly.lu ly.lf (onU ly f.r) (onB ly f.r) (onJ ly f.r)
  rw [← hm.rho] at p1 p2 p3 p4
  have hlu := hs.lu
  have hlf := hs.lf
  have hlb := hs.lb
  have hlen : m.rho.length = ly.lu + 1 + ly.lf := by simpa using p1
  step as ⟨ru, hru, hrul⟩
  step as ⟨rj, hrj⟩
  step as ⟨i, hi⟩
  step as ⟨rb, hrb, hrbl⟩
  have hu : ru.val.map φ = (List.range ly.lu).map (onU ly f.r) := by rw [← p2, hru, hlu]; simp
  have hj : φ rj = onJ ly f.r := by
    rw [hrj, tab_getElem φ, hlu, tab, pt, List.getD_eq_getElem?_getD, p3]; rfl
  have hb := tab_of_map (φ := φ) (l := rb.val) (p := onB ly f.r) (n := ly.lf) (by rw [← p4, hrb, hi, hlu]; simp)
  have hsm : ∀ x ∈ words φ (alloc.vec.Vec.deref m.carried).val, Math.Layers.Small x := by rw [deref_val, hm.car]; exact hm.small
  refine spec_bind (constants_spec h m.rz _ hsm) ?_
  intro ck hck
  refine spec_bind (add_constants_spec h sz hs rj rb ck m.claim hb.1) ?_
  intro c0 hc0
  rw [hck, deref_val, hm.car, hj, hm.claim, knownLoop_eq ly f _ _ _ hm.small
    (fun _ _ w _ => Finset.sum_congr rfl fun z _ => by rw [Math.Layers.eqv_congr hm.rz])
    (fun c hc => by rw [if_pos hc]; exact Finset.sum_congr rfl fun b _ => Math.Layers.eqv_congr hb.2 b)] at hc0
  step as ⟨n, hn⟩
  have h1 := column_rounds_spec h hJ s t ht c0 n
  rw [hc0, hn, hlf] at h1
  step with h1 as ⟨r, s1, c1, hm'⟩
  clear h1
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨r, o, t1, rfl, ho, ⟨hc1, hrl, hr⟩, ht1⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  step as ⟨rc, hrc, hrcl⟩
  step as ⟨sb, hsb, hsbl⟩
  have hx := (read_slices_spec (I := I) hJ s1 t1 ht1)
  step with hx as ⟨r', s2, hm'⟩
  clear hx
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨sl, y, t2, rfl, ho, hsl, ht2⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  have h6 : rc.length = 6 := hrcl
  refine spec_bind (eq_array_spec h 64#usize rc (by omega) (by rw [h6]; rfl)) ?_
  intro ec hec
  have hec' : ∀ c < 64, tab φ ec.val c = eqv 6 o.2 c := fun c hc => by
    rw [hec c hc, h6]
    exact Math.Layers.eqv_congr (fun b hb => by rw [hrc, tab_slice φ _ _ _ _ (by simpa using hb), hr]; simp) c
  refine spec_bind (kind_weights_spec h sz hs rj rb sb hb.1 (by scalar_tac)) ?_
  intro q hq
  have hq' : ∀ k < 8, tab φ q.val k = qb ly f o.2 k := fun k hk => by
    rw [hq k hk, hj, ← byKind_eq ly f o.2 _ (fun _ _ => rfl) k hk]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => Finset.prod_congr rfl fun i hi => ?_)
    rw [hb.2 i (Finset.mem_range.1 hi), hsb, tab_drop, hr]
  have hsll : sl.val.length = 64 := by simpa using congrArg List.length hsl
  refine spec_bind (corr_spec h m.rz _ (by simp [deref_val, hsll])) ?_
  intro rr hrr
  have hrr' : ∀ d : Fin 64, tab φ rr.val d = shifted f y d := fun d => by
    rw [hrr d d.2]
    exact corr_eq f y _ _ hm.rz (fun z => by rw [deref_val, tab, hsl, pt_ofFn, pt0, dif_pos z.2]) d
  step as ⟨own, col, hown, hcol⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (lane_sum_spec h _ q ec own col (by simp)) ?_
  intro a ha
  step as ⟨r0, hr0⟩
  refine spec_bind (carried_sum_spec h _ q ec hsm) ?_
  intro b hb'
  step as ⟨c, hc⟩
  step as ⟨lhs, hlhs⟩
  have hsum : φ lhs = lastSum ly f o.2 y := by
    rw [hlhs, ha, hc, hb', hr0, tab_getElem φ, deref_val, hm.car]
    exact Math.Layers.lastSum_eq ly f o.2 y _ _ _ _ _ _ (tables_of f y _ _ _ (fun _ _ => rfl) hm.gam hrr') hown hcol hm.small hq' hec'
  step as ⟨ok', hok⟩
  rw [hsum, hc1] at hok
  rw [check_eq]
  by_cases e : lastSum ly f o.2 y = o.1
  swap
  · have : ok' = false := by simpa [e] using hok
    simp only [e, if_false, Option.bind_none] at hO
    subst hO
    simp only [this, Bool.false_eq_true, if_false, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [e, if_true, Option.bind_some] at hO
  simp only [hok.2 e, if_true, branch_ok, bind_tc_ok]
  have hul : ru.val.length = ly.lu := hrul.trans hlu
  have hrl' : r.val.length = 6 + ly.lf := hrl
  have h6' : rc.val.length = 6 := h6
  have hsb' : sb.val.length = ly.lf := by rw [hsb, List.length_drop, hrl']; omega
  have hmax : 100 ≤ Usize.max := by clear * -; scalar_tac
  clear * - h hf hlu hlb hu hul hrl' h6' hsb' hrc hsb hr hsl ht2 hO hmax
  step as ⟨i2, hi2⟩
  (step as ⟨i3, hi3⟩) <;> try omega
  refine spec_bind (extend_spec _ (alloc.vec.Vec.new F) ru (fun x _ => h.clone x) (by simp)) ?_
  intro v1 hv1
  have hv1' : v1.val = ru.val := by simpa using hv1
  refine spec_bind (extend_spec _ _ rc (fun x _ => h.clone x)
    (by show v1.val.length + rc.val.length ≤ _; rw [hv1']; omega)) ?_
  intro v2 hv2
  refine spec_bind (extend_spec _ _ sb (fun x _ => h.clone x)
    (by show v2.val.length + sb.val.length ≤ _; rw [hv2, hv1', List.length_append]; omega)) ?_
  intro v3 hv3
  step as ⟨i4, hi4⟩
  (step as ⟨i5, hi5⟩) <;> try omega
  step as ⟨z, hz⟩
  refine spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ (h.clone z)) ?_
  intro v4 hv4
  have hmu : i5.val = ly.mu := by omega
  have hv3' : v3.val = ru.val ++ r.val := by
    rw [hv3, hv2, hv1', hrc, hsb, List.append_assoc]; simp
  subst hO
  refine (spec_ok _).2 ⟨⟨by simp [hv4, hmu], ?_, hsl⟩, ht2⟩
  funext i
  have hrm : r.val.map φ = (List.range (6 + ly.lf)).map o.2 := by rw [map_eq_range, hr, hrl']
  have : v4.val.map φ = (List.range ly.lu).map (onU ly f.r) ++ (List.range (6 + ly.lf)).map o.2 ++
      List.replicate (ly.mu - (ly.lu + (6 + ly.lf))) 0 := by
    rw [hv4, hv3', hmu, List.resize, ← hu, ← hrm]
    simp [hul, hrl', hz, List.take_of_length_le (show (ru.val ++ r.val).length ≤ ly.mu by simp; omega)]
  rw [tab, this]
  exact point_getD ly f o.2 _ i

theorem front_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (lay : base.Layout)
    (hl : LayoutOk lay ly) :
    front I J s lay ⦃ r s' => Meets Rep (FrontOk φ ly) r s' ((Ref.step3 ly).on g t) ⦄ := by
  unfold front
  have e : Ref.step3 ly = (Ref.top ly >>= fun f => [4, 3, 2, 1, 0].foldlM (fun f i => Ref.lower ly i f) f) >>=
      Ref.lincheck ly := by rw [Ref.step3, bind_assoc]
  rw [e, Act.on_bind]
  have hx := (layers_spec h hJ s t ht lay hl)
  step with hx as ⟨r, s1, hm'⟩
  clear hx
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨m, f, t1, rfl, ho, hm, ht1⟩
  · simp only [ho, Option.bind_none, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, branch_ok, bind_tc_ok]
  exact bottom_spec h hJ s1 t1 ht1 lay hl m f hm

end Refine.Aggregate.Layers
