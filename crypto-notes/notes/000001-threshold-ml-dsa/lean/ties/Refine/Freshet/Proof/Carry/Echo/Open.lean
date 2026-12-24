import Refine.Freshet.Proof.Carry.Echo.Parts
/-! # The opening: the reply and the next state -/
noncomputable section
namespace Refine.Freshet.Whole.Echo
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length lagrange_length)
open Refine.RangeKeys.Bridge (ofFn_get flatten_get flatten_length cut_flatten flatMap_range blend_get blend_length)

/-- The state after the opening, and the values that it sends. -/
def openState (O : Oracles) (g : Group) (x : PlanEchoed) : Prepare.Opened :=
  let e := x.earlier.earlier; let s := e.session; let sh := s.shape; let h := e.held; let base := x.earlier.base
  ⟨s, h.links, h.digests, x.earlier.sorted, base, x.plan, x.digest, (List.range sh.keys).flatMap fun k =>
      List.ofFn (x.plan.makers.map fun i => vecAt h.high[i - 1]! (g.s.width * x.earlier.sorted[i - 1]!.keys[k]!) g.s.groups).sum,
    (List.range (sh.nonces g x.plan.passing.length)).map (x.nonce O g),
    g.s.parties.map fun i => if i ∈ base then cut h.low[i - 1]! (sh.locksAt g) (36 * sh.views) else [],
    if s.me ∈ base then h.rows else [e.column g base s.me]⟩
def openVals (g : Group) (x : PlanEchoed) : Vals :=
  let sh := x.earlier.earlier.session.shape; let h := x.earlier.earlier.held
  ((List.range sh.keys).flatMap fun k => x.plan.makers.flatMap fun i => cut h.low[i - 1]! (sh.openingsAt g + 17 * x.earlier.sorted[i - 1]!.keys[k]!) 17) ++
    x.plan.passing.flatMap fun i => cut h.low[i - 1]! (sh.masterAt g) 17
theorem open_eq (O : Oracles) (g : Group) (x : PlanEchoed) (tags : Bytes) : x.open O g tags = (fun _ => (openState O g x, pack (openVals g x))) <$>
    (x.earlier.earlier.session.on g >>= fun _ => x.earlier.earlier.held.links.hold O g x.digest tags) := by
  unfold PlanEchoed.open
  dsimp only
  cases x.earlier.earlier.session.on g with
  | error => rfl
  | ok => cases x.earlier.earlier.held.links.hold O g x.digest tags <;> rfl
theorem parties_get {α : Type} [Inhabited α] {s : Spec.Setting} (f : ℕ → α) {b : ℕ} (hb : b < s.n) : (s.parties.map f)[b]! = f (b + 1) := by
  rw [getElem!_pos _ _ (by simpa [Spec.Setting.parties] using hb)]
  simp only [Spec.Setting.parties, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm 1 b]

variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {mm : Members} {κ : Fin Y.U} {l : Party Y} {t : Kept Y} {m : Dealing.State Y.G}
theorem partyAt_succ (j : Party Y) : partyAt Y (j.val + 1) = some j := dif_pos ⟨Nat.succ_pos _, j.isLt⟩
/-- What the opening reads of a process that has echoed the plan π. -/
structure Ready (T : Y.Table) (a : Rho × Mat) (g : Group) (κ : Fin Y.U) (l : Party Y) (N : Party Y → Notes Y) (p : Dealing.Process Y.G) (π : Dealing.Plan Y.G)
    (z x : PlanEchoed) : Prop where
  (held : HeldRel T a g κ l N p z.earlier.earlier.held x.earlier.earlier.held)
  (session : SessionRel g κ l (N l) x.earlier.earlier.session) (rising : Y.s.Rising x.earlier.earlier.counted)
  (same : z.earlier.earlier.session = x.earlier.earlier.session ∧ z.earlier.sorted = x.earlier.sorted ∧ z.earlier.base = x.earlier.base ∧
    z.plan = x.plan ∧ z.digest = x.digest)
  (base : x.earlier.base = x.earlier.earlier.counted.take Y.s.t) (plan : PlanIs x π.deal π) (ok : π.Ok)
  (deal : ∀ i : Party Y, (i ∈ π.deal.counted ↔ i.val + 1 ∈ x.earlier.earlier.counted) ∧ (i ∈ π.deal.counted →
    (N l).got i = some (π.deal.hd i, π.deal.cm i) ∧ (∀ c, (π.deal.key i c).val < Y.shape.keyLots ∧ x.earlier.sorted[i.val]!.keys[c.val]! = π.deal.key i c) ∧
      ∀ n < Y.G.ny, x.earlier.sorted[i.val]!.kept[n]! = π.deal.kept i n))

variable {N : Party Y → Notes Y} {p : Dealing.Process Y.G} {π : Dealing.Plan Y.G} {z x : PlanEchoed}
variable (ok : Y.Ok) (h : Ready T a (Y.group mm a) κ l N p π z x)
include h
theorem Ready.maker (c j) : π.Kd c j ∈ π.deal.counted := by obtain ⟨i, e⟩ := h.ok.2 c j; exact e ▸ h.ok.1 i
theorem Ready.got {i} (hi : i ∈ π.deal.counted) : (N l).got i ≠ none := by rw [((h.deal i).2 hi).1]; nofun
include ok
theorem Ready.sizes : Oracle.Sizes Y (Y.group mm a) x.earlier.earlier.session.shape := by rw [h.session]; exact Oracle.sizes ok rfl κ
/-- The reply is the sum of the model's reply and the reduction's. -/
theorem Ready.reply : Adds ((List.ofFn fun c => flat fun j => let e := π.place (.inl c) j
      if e.1 ∈ Y.C then 0 else ((p.got e.1).map fun t => t.2.2.1.op e.2).getD 0).flatten ++ z.plan.passing.flatMap fun i => .ofFn (((partyAt Y i).map
      fun i => if i ∈ π.deal.counted ∧ i ∉ Y.C then ((p.got i).map fun t => t.2.2.1.master).getD 0 else 0).getD 0))
    (openVals (Y.group mm a) z) (openVals (Y.group mm a) x) := by
  obtain ⟨s1, s2, -, s4, -⟩ := h.same
  have zs := h.sizes ok
  have z0 := Oracle.sizes_shape ok (g := Y.group mm a) rfl
  have low : 17 * Y.lots + 17 * Y.shape.keyLots + 17 ≤ Y.shape.low (Y.group mm a) := by rw [← z0.locksAt, Shape.low]; omega
  simp only [openVals, s1, s2, s4, zs.keys, zs.openingsAt, zs.masterAt, flatMap_range]
  refine .append (.flatten fun c => ?_) (.flatMap fun i hi => ?_)
  · rw [h.plan.2.2.1 c, List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]
    refine .flatten fun j => ?_
    obtain ⟨k1, k2⟩ := ((h.deal _).2 (h.maker c j)).2.1 c
    simp only [comp, Nat.add_sub_cancel, k2]
    exact low_adds ok rfl h.held (h.got (h.maker c j)) (by omega) (·.op _) fun u m k => lowOf_op ok u m _ k1 k
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (h.plan.2.1 ▸ hi)
    have := low_adds ok rfl h.held (h.got (h.ok.1 j)) low (·.master) (lowOf_master ok)
    simp only [partyAt_succ, Option.map_some, Option.getD_some, h.ok.1 j, true_and, ite_not, Nat.add_sub_cancel]
    exact this
theorem Ready.keys (c : Fin Y.K) : cut (openState Y.O (Y.group mm a) x).keys (Y.s.width * c) Y.s.width =
    addVals (.ofFn (keyPart p π c)) (cut (openState Y.O (Y.group mm a) z).keys (Y.s.width * c) Y.s.width) := by
  obtain ⟨s1, s2, -, s4, -⟩ := h.same
  have gp : (Y.group mm a).s.groups = Y.G.views.Gp := rfl
  have wd : (Y.group mm a).s.width = Y.s.width := rfl
  simp only [openState, s1, s2, s4, (h.sizes ok).keys, flatMap_range]
  rw [gp, wd, cut_flatten _ (fun _ => List.length_ofFn.trans Oracle.width_eq) c, cut_flatten _ (fun _ => List.length_ofFn.trans Oracle.width_eq) c,
    ← (Adds.ofFn _ _).2, h.plan.2.2.1 c, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, keyPart, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [comp, Nat.add_sub_cancel, (((h.deal _).2 (h.maker c j)).2.1 c).2]
  exact high_adds h.held (h.got (h.maker c j)) _
theorem Ready.count : x.earlier.earlier.session.shape.nonces (Y.group mm a) x.plan.passing.length = π.size := by
  rw [Shape.nonces, (h.sizes ok).views, (h.sizes ok).kept, h.plan.2.1, List.length_ofFn]; rfl
omit ok in
theorem Ready.place {v : Fin Y.G.V} (hv : v.val < π.size) (j : Fin (Y.s.f + 1)) :
    place (Y.group mm a) x.earlier.sorted x.plan.passing v j = ((π.place (.inr v) j).1.val + 1, (π.place (.inr v) j).2.val) := by
  have h1 : v.val + 1 ≤ (π.r + 1) * Y.G.ny / (Y.s.f + 1) := (lt_min_iff.1 hv).2
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.succ_mul] at h1
  have room : (v.val * (Y.s.f + 1) + j.val) / (π.r + 1) < Y.G.ny := by
    have := j.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.mul_comm Y.G.ny]
    simp only [Nat.succ_eq_add_one] at *; omega
  have e : x.plan.passing[(v.val * (Y.s.f + 1) + j.val) % (π.r + 1)]! = (π.place (.inr v) j).1.val + 1 := by
    rw [h.plan.2.1]; exact ofFn_get _ (Fin.ofNat (π.r + 1) _)
  have len : x.plan.passing.length = π.r + 1 := by rw [h.plan.2.1, List.length_ofFn]
  unfold Prepare.place
  dsimp only
  rw [len, show (Y.group mm a).s.f = Y.s.f from rfl, e, Nat.add_sub_cancel]
  exact congrArg _ (((h.deal _).2 (h.ok.1 _)).2.2 _ room)
theorem Ready.nonces (v : Fin Y.G.V) (hv : v.val < π.size) : (openState Y.O (Y.group mm a) x).nonces[v.val]! =
    addVals (.ofFn (noncePart p π v)) (openState Y.O (Y.group mm a) z).nonces[v.val]! := by
  obtain ⟨s1, s2, -, s4, s5⟩ := h.same
  have gp : (Y.group mm a).s.groups = Y.G.views.Gp := rfl
  have wd : (Y.group mm a).s.width = Y.s.width := rfl
  simp only [openState, s1, s4, h.count ok, range_map_get _ hv, PlanEchoed.nonce, s2, s5]
  rw [gp, wd, show (Y.group mm a).s.f = Y.s.f from rfl, ← (Adds.ofFn _ _).2, Finset.sum_range, Finset.sum_range, noncePart]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_add_distrib (ι := Fin (Y.s.f + 1))))
  simp only [h.place hv j, Nat.add_sub_cancel]
  rw [high_adds h.held (h.got (i := (π.place (.inr v) j).1) (h.ok.1 _)), rot_add, h.plan.2.2.2.2 v j]
omit ok in
theorem Ready.mem_base (b : Party Y) : b.val + 1 ∈ x.earlier.base ↔ b ∈ π.deal.base :=
  h.base ▸ (Columns.mem_base h.rising (fun i => (h.deal i).1) b).symm
omit ok in
theorem Ready.sorted : x.earlier.base = (π.deal.base.sort (· ≤ ·)).map (·.val + 1) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (h.base ▸ h.rising.1.sublist (List.take_sublist _ _))
    (List.pairwise_map.2 (π.deal.base.sortedLT_sort.pairwise.imp fun e => Nat.succ_lt_succ e)) fun i => ?_
  rw [h.base, Columns.base_iff h.rising fun i => (h.deal i).1]
  simp only [List.mem_map, Finset.mem_sort]
theorem Ready.columns (b : Party Y) : (openState Y.O (Y.group mm a) x).columns[b.val]! = (if b ∈ π.deal.base then rowVals (p.pt b) else []) ∧
    (openState Y.O (Y.group mm a) z).columns[b.val]! = (if b ∈ π.deal.base then rowVals (if b ∈ Y.C then p.pt b else 0) else []) := by
  obtain ⟨s1, -, s3, -⟩ := h.same
  have zs := h.sizes ok
  simp only [openState, s1, s3, parties_get (s := (Y.group mm a).s) _ b.isLt, h.mem_base, zs.views, zs.locksAt, Nat.add_sub_cancel]
  by_cases hb : b ∈ π.deal.base
  · have := rows_parts ok rfl h.held (h.got (Finset.mem_filter.1 hb).1)
    rw [(Oracle.sizes_shape ok (g := Y.group mm a) rfl).locksAt] at this
    simp only [if_pos hb]
    exact ⟨this.2.1, this.2.2.1⟩
  · simp only [if_neg hb, and_self]
theorem Ready.rows (hl : l ∉ π.deal.base) : (openState Y.O (Y.group mm a) x).rows = [rowVals fun v c => p.column π.deal v c (Y.G.x l)] ∧
    (openState Y.O (Y.group mm a) z).rows =
      [blend (rowsAt (openState Y.O (Y.group mm a) z).columns x.earlier.base) (lagrange (points x.earlier.base) (l.val + 1 : ℕ)) 0 (36 * Y.G.V)] := by
  obtain ⟨s1, -, s3, -⟩ := h.same
  have zs := h.sizes ok
  have me : x.earlier.earlier.session.me = l.val + 1 := by rw [h.session]
  have iff := Columns.base_iff h.rising fun i => (h.deal i).1
  rw [← h.base] at iff
  simp only [openState, DealEchoed.column, s1, s3, me, h.mem_base, if_neg hl, zs.views, zs.locksAt]
  refine ⟨congrArg ([·]) (Columns.blend_rowVals ok (h.base ▸ (h.rising.1.imp Nat.ne_of_lt).sublist (List.take_sublist _ _)) iff (fun b hb => ?_) l),
    congrArg ([·]) (list_ext! (by simp only [blend_length]) fun k hk => ?_)⟩
  · have := rows_parts ok rfl h.held (h.got (Finset.mem_filter.1 hb).1)
    rw [(Oracle.sizes_shape ok (g := Y.group mm a) rfl).locksAt] at this
    exact this.1
  · rw [blend_length] at hk
    rw [blend_get _ _ _ hk, blend_get _ _ _ hk, lagrange_length, Sharing.points_length]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    obtain ⟨b, hb, e⟩ := (iff _).1 (List.getElem_mem hj)
    rw [rowsAt, rowsAt, getElem!_pos (List.map _ _) j (by simpa using hj), getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map,
      List.getElem_map, ← e, Nat.add_sub_cancel, parties_get (s := (Y.group mm a).s) _ b.isLt, if_pos ((h.mem_base b).2 hb), Nat.add_sub_cancel,
      Nat.zero_add, cut_get _ _ _ _ hk]

end Refine.Freshet.Whole.Echo
