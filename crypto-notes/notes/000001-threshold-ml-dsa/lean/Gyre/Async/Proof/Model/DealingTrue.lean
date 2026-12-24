import Gyre.Async.Proof.Model.DealingAlg
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {s : Sid P A} {i : ℕ} {keys : List (List A)} {sh : Share A} {H : Header P A}

theorem headLeaves_of_pass (hG : c.Good) (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) {l : ℕ}
    {key item : List A} (hp : c.pass s i H l key item = true) :
    c.boundKey s H l = key ∧ c.itemFrom s i H l (Ctx.headLeaves s H l) = item := by
  obtain ⟨-, -, hkey, hitem, hroot⟩ := pass_spec hp
  have hhl : Ctx.headLeaves s H l = (s.members.take (s.f + 1)).map
      (c.mkLeaf s i H.prev H.N l key item) := by
    have hsz := sized hr
    rw [Ctx.headLeaves, hroot, Ctx.mkRoot, List.map_take,
      List.take_append_of_le_length (by rw [List.length_map]; change s.f + 1 ≤ s.m; omega)]
  have hsz := sized hr
  refine rebuild_of_leaves hr hkey hitem ?_ (fun lf hlf => ?_) ?_ fun lf hlf => ?_
  · rw [hhl, List.map_map]
    exact (List.map_id'' (fun _ => rfl) _).symm ▸ members_nodup.sublist (List.take_sublist _ _)
  · rw [hhl] at hlf
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hlf
    exact List.mem_of_mem_take hh
  · rw [hhl, List.length_map, List.length_take]
    exact min_eq_left (by change s.f + 1 ≤ s.m; omega)
  · rw [hhl] at hlf
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hlf
    exact ⟨rfl, rfl⟩

theorem passer_of_pass (hG : c.Good) (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) {l : ℕ}
    {key item : List A} (hp : c.pass s i H l key item = true) :
    l ∈ c.passers s i H ∧ ∀ v, c.boundPt s i H l v = c.ptFrom s i H l key item v := by
  obtain ⟨hk, hit⟩ := headLeaves_of_pass hG hr hm hp
  refine ⟨List.mem_filter.2 ⟨(pass_spec hp).2.1, ?_⟩, fun v => ?_⟩
  · unfold Ctx.boundKey at hk
    unfold Ctx.rebuilds
    rw [hk, hit]
    exact hp
  · unfold Ctx.boundPt
    rw [hk, hit]

theorem passer_spec {l : ℕ} (hl : l ∈ c.passers s i H) : l ∈ s.members ∧ l ≠ i := by
  have h := List.mem_filter.1 hl
  exact ⟨h.1, (pass_spec h.2).1⟩

theorem passers_nodup (H : Header P A) : (c.passers s i H).Nodup := members_nodup.filter _

theorem truePt_isPoly (H : Header P A) (v : Val) : IsPoly K s.f (fun x => c.truePt s x i H v) := by
  have h := interp_isPoly c.I ((c.passers s i H).take (s.f + 1)) (fun l => c.boundPt s i H l v)
  refine h.mono ?_
  simp only [List.length_take]
  omega

theorem HonestWith.passers_length (hH : HonestWith c s i H keys sh) (hG : c.Good) :
    s.f < (c.passers s i H).length := by
  obtain ⟨hnd, hmem⟩ := cyc_spec hH.mem
  have hle := (List.subperm_of_subset hnd fun l hl => (passer_of_pass hG hH.ros hH.many
    (honest_pass hG hH ((hmem l).1 hl).1 ((hmem l).1 hl).2)).1).length_le
  rw [cyc_length hH.mem] at hle
  have h1 := sized hH.ros
  have h2 := hH.many
  omega

theorem HonestWith.boundPt (hH : HonestWith c s i H keys sh) (hG : c.Good) {l : ℕ} (hl : l ∈ c.passers s i H)
    {v : Val} (hv : v ∈ c.layout s H.prev) : c.boundPt s i H l v = c.dealPt s i H.prev H.N keys sh v l := by
  obtain ⟨hls, hli⟩ := passer_spec hl
  rw [(passer_of_pass hG hH.ros hH.many (honest_pass hG hH hls hli)).2 v]
  exact hH.ptFrom hv

theorem HonestWith.truePt (hH : HonestWith c s i H keys sh) (hG : c.Good) {v : Val} (hv : v ∈ c.layout s H.prev)
    (x : ℕ) : c.truePt s x i H v = c.dealPt s i H.prev H.N keys sh v x := by
  have hlen := hH.passers_length hG
  unfold Ctx.truePt
  rw [interp_congr c.I (v' := fun l => c.dealPt s i H.prev H.N keys sh v l)
    (fun l hl => hH.boundPt hG (List.mem_of_mem_take hl) hv)]
  refine interp_of_isPoly c.I ((passers_nodup _).sublist (List.take_sublist _ _))
    (fun l hl => le_N hH.ros (members_bounds (passer_spec (List.mem_of_mem_take hl)).1).2) (dealPt_isPoly hH.hN v) ?_ x
  rw [List.length_take]
  omega

def Sound (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) : Prop :=
  (∀ l ∈ c.passers s i H, ∀ v ∈ c.layout s H.prev, c.boundPt s i H l v = c.truePt s l i H v) ∧
    c.Claims s i H.prev (c.truePt s 0 i H)

theorem claims_congr {prev : List Shape} {x y : Val → A} (h : ∀ v ∈ c.layout s prev, x v = y v)
    (hx : c.Claims s i prev x) : c.Claims s i prev y := by
  intro hp k hk
  rw [← h (.opn k) (by simp [Ctx.layout, hp, hk]), ← h (.share k) (by simp [Ctx.layout, hp, hk])]
  exact hx hp k hk

theorem HonestWith.sound (hH : HonestWith c s i H keys sh) (hG : c.Good) : Sound c s i H :=
  ⟨fun l hl v hv => by rw [hH.boundPt hG hl hv, hH.truePt hG hv],
    claims_congr (x := c.dealTot s i H.prev H.N keys sh)
      (fun v hv => by rw [hH.truePt hG hv, dealPt_zero hH.ros hH.hN]) (claims_dealTot hH.hshare)⟩

theorem sound_of_noLuck (hl : ¬ c.Lucky s i H) (hp : s.f < (c.passers s i H).length) : Sound c s i H := by
  unfold Ctx.Lucky at hl
  push Not at hl
  exact ⟨(hl hp).1, (hl hp).2.1⟩

theorem tight_of_noLuck (hl : ¬ c.Lucky s i H) (hp : s.f < (c.passers s i H).length) : ¬ c.FalseLeaf s i H :=
  fun k => hl ⟨hp, Or.inr (Or.inr k)⟩

theorem sound_pass (hG : c.Good) (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hS : Sound c s i H) {l : ℕ}
    {key item : List A} (hp : c.pass s i H l key item = true) {v : Val} (hv : v ∈ c.layout s H.prev) :
    c.ptFrom s i H l key item v = c.truePt s l i H v := by
  obtain ⟨hl, hb⟩ := passer_of_pass hG hr hm hp
  rw [← hb v]
  exact hS.1 l hl v hv

theorem hashedKey_of_agree {l : ℕ} {k : A} (h : c.agree s i H l k = true) : Ctx.hashedKey s H l = k := by
  rw [Ctx.hashedKey, (agree_spec h).1]
  rfl

theorem hashedKey_of_pass {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) :
    key.headD 0 = Ctx.hashedKey s H l := by
  rw [Ctx.hashedKey, pass_key hp]
  rfl

theorem HonestWith.tight (hH : HonestWith c s i H keys sh) (hG : c.Good) : ¬ c.FalseLeaf s i H := by
  rintro ⟨l, h, lf, hok, -, hne⟩
  obtain ⟨hl, hli, -⟩ := leafOk_spec hok
  have hp := honest_pass hG hH hl hli
  rw [stub_root (hH.rootOf hl hli) (leafOk_stubOk hok), ← hashedKey_of_pass hp] at hne
  refine hne (Slices.slice_congr c s H.prev (fun v hv => ?_) h)
  rw [hH.truePt hG hv, ← hH.ptFrom hv]
  exact (add_sub_cancel_left _ _).symm

theorem HonestWith.notLucky (hH : HonestWith c s i H keys sh) (hG : c.Good) : ¬ c.Lucky s i H := by
  rintro ⟨-, ⟨l, hl, v, hv, k⟩ | k | k⟩
  · exact k ((hH.sound hG).1 l hl v hv)
  · exact k (hH.sound hG).2
  · exact hH.tight hG k

theorem true_leaf (hT : ¬ c.FalseLeaf s i H) {l h : ℕ} {lf : Leaf P A} {k : A}
    (hok : c.leafOk Faults.none s i H l h lf = true) (ha : c.agree s i H l k = true) :
    lf.frag = c.slice s H.prev (fun v => c.truePt s l i H v - c.stream s H.b i l [k] (.point v)) h := by
  by_contra hne
  rw [← hashedKey_of_agree ha] at hne ha
  exact hT ⟨l, h, lf, hok, ha, hne⟩

theorem fromSlices_unsent {l : ℕ} {hs : List ℕ} {vec : ℕ → List A}
    (hok : ∀ h ∈ hs, c.sliceOk s i H l (vec h) = true) {v : Val} (hv : l ∈ Ctx.strPositions s i H.N v) :
    c.fromSlices s H.prev hs vec v = 0 := by
  unfold Ctx.fromSlices
  cases e : (c.cols s H.prev).zipIdx.find? fun y => decide (some v ∈ y.1) with
  | none => rfl
  | some y =>
    have hy := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    have hvy : some v ∈ y.1 := by simpa using List.find?_some e
    have hcol : y.1 ∈ c.cols s H.prev := List.mem_of_getElem? hy
    have hlt : y.2 < (c.cols s H.prev).length := (List.getElem?_eq_some_iff.1 hy).1
    have hz : ∀ h ∈ hs, (vec h).getD y.2 0 = (0 : A →ₗ[K] A) 0 := fun h hh => by
      have k := hok h hh
      simp only [Ctx.sliceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, Option.any_eq_true] at k
      have hl2 : y.2 < (vec h).length := by omega
      have hm : (y.1, (vec h)[y.2]) ∈ (c.cols s H.prev).zip (vec h) :=
        List.mem_of_getElem? (i := y.2) (List.getElem?_zip_eq_some.2 ⟨hy, List.getElem?_eq_getElem hl2⟩)
      rcases k.2 _ hm with ⟨o, ho, v', rfl, hn⟩ | k0
      · exact absurd (by rw [Ctx.strPositions, ← Slices.cols_sent c s H.prev hcol hvy ho]; exact hv) hn
      · rw [List.getD_eq_getElem _ _ hl2]
        exact k0
    rw [Option.map_some, Option.getD_some, Slices.coeff_congr c.I hz, Slices.coeff_map c.I hs 0 (fun _ => 0)]
    rfl

theorem sound_rebuilt (hr : c.committeeOk s.committee = true) (hT : ¬ c.FalseLeaf s i H) {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.leavesOk Faults.none s i H l lvs = true) (ha : c.agreeOn s i H l lvs = true) {v : Val}
    (hv : v ∈ c.layout s H.prev) :
    c.ptFrom s i H l (c.keyFrom s lvs) (c.itemFrom s i H l lvs) v = c.truePt s l i H v := by
  obtain ⟨hnd, hlen, hall⟩ := leavesOk_spec hok
  have hin : ∀ lf ∈ lvs, lf.h ∈ s.members := fun lf hlf => (leafOk_spec (hall lf hlf)).2.2.1
  have hfr := fun lf hlf => true_leaf hT (hall lf hlf) ha
  have es : c.stream s H.b i l [(c.keyFrom s lvs).headD 0] (.point v) = c.stream s H.b i l (c.keyFrom s lvs) (.point v) :=
    rfl
  unfold Ctx.ptFrom Ctx.itemAt
  split
  · rename_i hs
    have h1 := Slices.fromSlices_slice c s H.prev hr (hs := lvs.map (·.h)) hnd
      (fun h hh => by obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hh; exact members_bounds (hin lf hlf)) (by simpa using hlen)
      (fun v => c.truePt s l i H v - c.stream s H.b i l [(c.keyFrom s lvs).headD 0] (.point v)) hv
    rw [fromSlices_unsent (i := i) (l := l) (fun h hh => by
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hh
      rw [← hfr lf hlf]
      exact (leafOk_total (hall lf hlf)).1) hs, es] at h1
    rw [add_zero]
    exact (sub_eq_zero.1 h1.symm).symm
  · rename_i hs
    have hm : v ∈ c.itemVals s i H.prev H.N l := List.mem_filter.2 ⟨hv, by simpa using hs⟩
    rw [itemFrom_slices hr hnd hin hlen hfr, getD_map_idxOf _ _ hm, es]
    exact add_sub_cancel _ _

theorem sound_relay (hr : c.committeeOk s.committee = true) (hT : ¬ c.FalseLeaf s i H) {r l : ℕ} {hs : List ℕ} {k : ℕ → A}
    {lf : ℕ → Leaf P A} (hset : memberSet s hs = true) (hlen : hs.length = s.f + 1)
    (hall : ∀ h ∈ hs, c.leafOk Faults.none s i H h r (lf h) = true ∧ c.agree s i H h (k h) = true) :
    c.atPosition s.f (c.cols s H.prev).length hs (fun h => List.zipWith (· + ·) (lf h).frag
      (c.slice s H.prev (fun v => c.stream s H.b i h [k h] (.point v)) r)) l =
      c.slice s H.prev (c.truePt s l i H) r := by
  obtain ⟨hnd, hin⟩ := memberSet_spec.1 hset
  have e : c.truePt s l i H = fun v => c.I.interp hs (fun h => c.truePt s h i H v) l := funext fun v =>
    (interp_of_isPoly c.I hnd (fun h hh => le_N hr (members_bounds (hin h hh)).2) (truePt_isPoly H v) (by omega) l).symm
  refine Slices.ext_getD (by simp [Ctx.atPosition, Slices.slice_length]) fun u hu => ?_
  rw [Ctx.atPosition, List.length_map, List.length_range] at hu
  rw [Ctx.atPosition, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range,
    List.take_of_length_le (by omega), e, Slices.slice_interp]
  refine congrFun (interp_congr c.I fun h hh => ?_) l
  rw [true_leaf hT (hall h hh).1 (hall h hh).2, ← Slices.slice_add]
  exact congrArg (fun x => (c.slice s H.prev x r).getD u 0) (funext fun v => sub_add_cancel _ _)

theorem decode_relays (hr : c.committeeOk s.committee = true) {prev : List Shape} {hs : List ℕ} {vec : ℕ → List A}
    {x : Val → A} (hset : memberSet s hs = true) (hlen : hs.length = 2 * s.f + 1)
    (hdeg : c.onDeg s.f (c.cols s prev).length hs vec = true)
    (hon : ∀ r ∈ hs, c.honest s r = true → vec r = c.slice s prev x r) {v : Val} (hv : v ∈ c.layout s prev) :
    c.fromSlices s prev (hs.take (s.f + 1)) vec v = x v := by
  obtain ⟨hnd, hin⟩ := memberSet_spec.1 hset
  simp only [Ctx.onDeg, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hdeg
  have h1 := corrupt_le hr (a := hs.filter fun j => !c.honest s j) (hnd.filter _)
    (fun j hj => members_positions (hin j (List.mem_filter.1 hj).1)) fun j hj => by simpa using (List.mem_filter.1 hj).2
  have h2 := List.length_eq_length_filter_add (l := hs) fun j => c.honest s j
  have all : ∀ r ∈ hs, vec r = c.slice s prev x r := fun r hr' => by
    refine Slices.ext_getD (by rw [(hdeg r hr').1, Slices.slice_length]) fun u hu => ?_
    rw [(hdeg r hr').1] at hu
    have hp : IsPoly K s.f (c.I.interp (hs.take (s.f + 1)) fun h => (vec h).getD u 0) :=
      (interp_isPoly c.I _ _).mono (by rw [List.length_take]; omega)
    have := isPoly_ext c.I hp (Slices.slice_isPoly_place c s prev x u) (nodes := hs.filter fun j => c.honest s j)
      (hnd.filter _) (fun j hj => le_N hr (members_bounds (hin j (List.mem_filter.1 hj).1)).2) (by omega)
      fun j hj => by
        rw [← (hdeg j (List.mem_filter.1 hj).1).2 u hu, hon j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2]
    rw [(hdeg r hr').2 u hu]
    exact congrFun this r
  rw [Slices.fromSlices_congr c s prev (vec' := c.slice s prev x) fun r hr' => all r (List.mem_of_mem_take hr')]
  exact Slices.fromSlices_slice c s prev hr (hnd.sublist (List.take_sublist _ _))
    (fun h hh => members_bounds (hin h (List.mem_of_mem_take hh))) (by rw [List.length_take]; omega) x hv

end Dealing

end Gyre.Async
