import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramPackedModel
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Refine.MoulinMajorityFull.Prog.Round moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
namespace Prog
variable {c : program.Program} {m : Prog}

def FormsIs (c : program.Program) (fs : List (ℕ × ℕ)) (nl : ℕ) : Prop :=
  c.claims.val.map (fun r => (r.len.val, r.per.val)) = fs ∧ c.received.val = nl
variable {fs : List (ℕ × ℕ)} {nl : ℕ}

theorem flatMap_getD {α β : Type} (l : List α) (g : α → List β) (d : β) {f : ℕ} (hf : f < l.length) (i : ℕ)
    (hi : i < (g l[f]).length) :
    (l.flatMap g).getD (((l.take f).map fun a => (g a).length).sum + i) d = (g l[f]).getD i d := by
  have e : l.flatMap g = (l.take f).flatMap g ++ (g l[f] ++ (l.drop (f + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop f l, List.drop_eq_getElem_cons hf]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.getD_append_right _ _ _ _ (by simp [List.length_flatMap]), List.length_flatMap, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]

theorem FormsIs.claimAt (h : Is c m) (hf : FormsIs c fs nl) {f i : ℕ} (hl : f < fs.length) (hi : i < (fs.getD f (0, 0)).1) :
    ∃ r, c.claims.val[f]? = some r ∧ (m.claimAt fs f i).shape = (cw m.lists r).getD i ([], none, false) := by
  have hl' : f < c.claims.val.length := by rw [← hf.1, List.length_map] at hl; exact hl
  have hfs : fs.getD f (0, 0) = ((c.claims.val[f]).len.val, (c.claims.val[f]).per.val) := by
    rw [← hf.1, List.getD_eq_getElem _ _ (by simpa using hl')]; simp
  rw [hfs] at hi
  refine ⟨_, List.getElem?_eq_getElem hl', ?_⟩
  have hlen : ∀ r : program.Claims, (cw m.lists r).length = r.len.val := fun r => by simp [cw]
  have hstart : formStart fs f = ((c.claims.val.take f).map fun r => (cw m.lists r).length).sum := by
    simp only [formStart, ← hf.1, ← List.map_take, List.map_map, hlen]; rfl
  have e := flatMap_getD c.claims.val (cw m.lists) ([], none, false) hl' i (by rw [hlen]; exact hi)
  rw [h.claims, ← hstart] at e
  rw [← e, Prog.claimAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m.claims[formStart fs f + i]? <;> rfl

theorem rec_shape_mem (h : Is c m) {r : program.Claims} (hr : r ∈ c.claims.val) {k : ℕ} (hk : k < r.len.val) :
    ∃ x ∈ m.claims, x.shape = (cw m.lists r)[k]'(by simp [cw, hk]) := by
  have hmem : (cw m.lists r)[k]'(by simp [cw, hk]) ∈ m.claims.map CW.shape := by
    rw [← h.claims]; exact List.mem_flatMap.2 ⟨r, hr, List.getElem_mem _⟩
  obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hmem
  exact ⟨x, hx, hxs⟩
theorem rec_pair_ready (h : Is c m) {r : program.Claims} (hr : r ∈ c.claims.val) {k j : ℕ} (hk : k < r.len.val)
    (hj : j < r.per.val) :
    m.wait ((wv r.x).get m.lists (r.per.val * k + j)) = false ∧ m.wait ((wv r.y).get m.lists (r.per.val * k + j)) = false := by
  obtain ⟨x, hx, hxs⟩ := rec_shape_mem h hr hk
  have e : x.pairs = ((cw m.lists r)[k]'(by simp [cw, hk])).1 := by rw [← hxs]; rfl
  have : ((wv r.x).get m.lists (r.per.val * k + j), (wv r.y).get m.lists (r.per.val * k + j)) ∈ x.pairs := by
    rw [e]; simp only [cw, List.getElem_map, List.getElem_range]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  exact (h.ready x hx).1 _ this
theorem rec_add_ready (h : Is c m) {r : program.Claims} (hr : r ∈ c.claims.val) {k : ℕ} (hk : k < r.len.val)
    (hv : r.v.len.val ≠ 0) : m.wait ((wv r.v).get m.lists k) = false := by
  obtain ⟨x, hx, hxs⟩ := rec_shape_mem h hr hk
  have e : x.add = ((cw m.lists r)[k]'(by simp [cw, hk])).2.1 := by rw [← hxs]; rfl
  refine (h.ready x hx).2 _ ?_
  rw [e]; simp [cw, hv]

theorem forms_rec (hf : FormsIs c fs nl) {f : ℕ} (hl : f < fs.length) :
    ∃ hl' : f < c.claims.val.length, fs.getD f (0, 0) = ((c.claims.val[f]).len.val, (c.claims.val[f]).per.val) := by
  have hl' : f < c.claims.val.length := by rw [← hf.1, List.length_map] at hl; exact hl
  exact ⟨hl', by rw [← hf.1, List.getD_eq_getElem _ _ (by simpa using hl')]; simp⟩

theorem per_spec (hf : FormsIs c fs nl) (f : Usize) (hl : f.val < fs.length) :
    c.per f ⦃ r => r.val = per fs f.val ⦄ := by
  have hl' : f.val < c.claims.val.length := by rw [← hf.1, List.length_map] at hl; exact hl
  unfold program.Program.per
  step with alloc.vec.Vec.index_usize_spec as ⟨r, hr⟩
  simp only [usize_of_u32, per, ← hf.1]
  rw [List.getD_eq_getElem _ _ (by simpa using hl')]
  simp [hr]

theorem forms_waiting_spec (h : Is c m) (hf : FormsIs c fs nl) :
    c.forms_waiting ⦃ r => r.val.map (fun a => ((a.val.getD 0 0#usize).val, (a.val.getD 1 0#usize).val)) = formsWaiting fs nl ⦄ := by
  have hle := h.landed.1
  unfold program.Program.forms_waiting program.Program.forms_waiting_loop
  step as ⟨i1, hi1⟩
  refine Loop.range_loop _ c.claims.val.length (fun j (F : alloc.vec.Vec (Array Usize 2#usize)) => c.received.val ≤ j ∧
    F.val.map (fun a => ((a.val.getD 0 0#usize).val, (a.val.getD 1 0#usize).val)) =
      ((c.claims.val.take j).drop c.received.val).map fun r => (r.len.val, r.x.len.val)) _ _ _ (by simp) hle
      ⟨le_rfl, by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro i it it' F hi e ⟨ha, hI⟩
    unfold program.Program.forms_waiting_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have hi'' : i.val < alloc.vec.Vec.length c.claims := hi
    step with alloc.vec.Vec.index_usize_spec as ⟨r1, hr1⟩
    simp only [Std.lift, bind_tc_ok]
    step with alloc.vec.Vec.index_usize_spec as ⟨r2, hr2⟩
    step as ⟨n, hn⟩
    have hroom : F.val.length < Usize.max := by
      have := congrArg List.length hI
      simp at this
      scalar_tac
    step as ⟨F', hF'⟩
    refine ⟨F', rfl, by omega, ?_⟩
    rw [hF', List.map_append, hI, take_drop_succ _ _ _ ha hi]
    simp [hr1, hr2, hn]
  · intro it F e ⟨ha, hI⟩
    unfold program.Program.forms_waiting_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    refine ⟨F, rfl, ?_⟩
    rw [hI, List.take_of_length_le le_rfl, formsWaiting, ← hf.1, ← hf.2, ← List.map_drop, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have := (h.recs r (List.mem_of_mem_drop hr)).1
    simp [this, Nat.mul_comm]
theorem product_spec (h : Is c m) (hd : m.follows = false) (hf : FormsIs c fs nl) (f i p : Usize) (hl : f.val < fs.length)
    (hi : i.val < (fs.getD f.val (0, 0)).1) (hp : p.val < per fs f.val) :
    c.product f i p ⦃ r => (∀ ys, r.val.map fpOf = [(m.product ys fs f.val i.val p.val).1, (m.product ys fs f.val i.val p.val).2]) ∧
      ∀ x ∈ r.val, FpOk x ⦄ := by
  obtain ⟨hl', hfs⟩ := forms_rec hf hl
  obtain ⟨r, hr, hshape⟩ := FormsIs.claimAt h hf hl hi
  rw [List.getElem?_eq_getElem hl', Option.some.injEq] at hr
  subst hr
  rw [hfs] at hi
  simp only [per, hfs] at hp
  have hmem : c.claims.val[f.val] ∈ c.claims.val := List.getElem_mem _
  obtain ⟨q1, q2, q3, q4⟩ := recOk_of h hd hmem
  have hat : (c.claims.val[f.val]).per.val * i.val + p.val < (c.claims.val[f.val]).per.val * (c.claims.val[f.val]).len.val :=
    calc _ < (c.claims.val[f.val]).per.val * i.val + (c.claims.val[f.val]).per.val := by omega
      _ = (c.claims.val[f.val]).per.val * (i.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  obtain ⟨x1, x2, x3, x4⟩ := q2 _ (Nat.zero_le _) hat
  obtain ⟨y1, y2, y3, y4⟩ := q3 _ (Nat.zero_le _) hat
  have hdl : (alloc.vec.Vec.deref c.lists).val = c.lists.val := by simp [alloc.vec.Vec.deref]
  have hpok := pts_ok h hd
  unfold program.Program.product
  have hf'' : f.val < alloc.vec.Vec.length c.claims := hl'
  step with alloc.vec.Vec.index_usize_spec as ⟨r1, hr1⟩
  step with alloc.vec.Vec.index_usize_spec as ⟨r2, hr2⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  simp only [deref_eq, bind_tc_ok]
  subst hr1 hr2
  simp only [usize_of_u32] at ha1
  have hat' : a2.val = (c.claims.val[f.val]).per.val * i.val + p.val := by rw [ha2, ha1]
  have x3' : (c.claims.val[f.val]).x.listed.val ≠ 0 → (c.claims.val[f.val]).x.at.val + a2.val < (alloc.vec.Vec.deref c.lists).val.length :=
    fun e => by rw [hdl, hat']; simpa using x3 e
  have y3' : (c.claims.val[f.val]).y.listed.val ≠ 0 → (c.claims.val[f.val]).y.at.val + a2.val < (alloc.vec.Vec.deref c.lists).val.length :=
    fun e => by rw [hdl, hat']; simpa using y3 e
  step with wire_spec _ _ a2 (by rw [hat']; exact x1) (by rw [hat']; exact x2) x3' as ⟨w1, hw1⟩
  rw [hdl, hat'] at hw1
  have hw1' : w1.val < alloc.vec.Vec.length (c.points : alloc.vec.Vec field.Fp) := by rw [hw1]; exact x4
  step with alloc.vec.Vec.index_usize_spec as ⟨e1, he1⟩
  step with wire_spec _ _ a2 (by rw [hat']; exact y1) (by rw [hat']; exact y2) y3' as ⟨w2, hw2⟩
  rw [hdl, hat'] at hw2
  have hw2' : w2.val < alloc.vec.Vec.length (c.points : alloc.vec.Vec field.Fp) := by rw [hw2]; exact y4
  step with alloc.vec.Vec.index_usize_spec as ⟨e2, he2⟩
  have hw1p : w1.val < (pts c).length := by rw [hw1]; exact x4
  have g1 : e1 = (pts c).getD w1.val 0#u64 := by rw [he1, List.getD_eq_getElem _ _ hw1p]; rfl
  have hw2p : w2.val < (pts c).length := by rw [hw2]; exact y4
  have g2 : e2 = (pts c).getD w2.val 0#u64 := by rw [he2, List.getD_eq_getElem _ _ hw2p]; rfl
  have hl2 : c.lists.val.map (·.val) = m.lists := h.lists
  obtain ⟨rd1, rd2⟩ := rec_pair_ready h hmem hi hp
  obtain ⟨-, -, -, -, r5⟩ := h.recs _ hmem
  have hwx := (r5 (c.claims.val[f.val]).x (by simp)).2 _ x1
  have hwy := (r5 (c.claims.val[f.val]).y (by simp)).2 _ y1
  have hprod : ∀ ys, m.product ys fs f.val i.val p.val = (m.val (m.path ys) ((wv (c.claims.val[f.val]).x).get m.lists
      ((c.claims.val[f.val]).per.val * i.val + p.val)), m.val (m.path ys) ((wv (c.claims.val[f.val]).y).get m.lists
      ((c.claims.val[f.val]).per.val * i.val + p.val))) := by
    intro ys
    have e := congrArg (fun s => s.1) hshape
    simp only [CW.shape] at e
    have hi2 : i.val < (cw m.lists (c.claims.val[f.val])).length := by simp [cw]; exact hi
    rw [List.getD_eq_getElem _ _ hi2] at e
    simp only [cw, List.getElem_map, List.getElem_range] at e
    simp only [Prog.product, e]
    rw [List.getD_eq_getElem _ _ (by simpa using hp)]
    simp
  refine ⟨fun ys => ?_, ?_⟩
  · rw [hprod ys]
    show [fpOf e1, fpOf e2] = _
    simp only [g1, g2, hw1, hw2, hl2]
    rw [point_val h hd hwx rd1 ys, point_val h hd hwy rd2 ys]
  · intro x hx
    change x ∈ [e1, e2] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hpok _ (by rw [g1, List.getD_eq_getElem _ _ hw1p]; exact List.getElem_mem _)
    · exact hpok _ (by rw [g2, List.getD_eq_getElem _ _ hw2p]; exact List.getElem_mem _)

theorem added_at_spec (h : Is c m) (hd : m.follows = false) (hf : FormsIs c fs nl) (f i : Usize) (hl : f.val < fs.length)
    (hi : i.val < (fs.getD f.val (0, 0)).1) :
    c.added_at f i ⦃ r => (∀ ys, fpOf r = m.addedAt ys fs f.val i.val) ∧ FpOk r ⦄ := by
  obtain ⟨hl', hfs⟩ := forms_rec hf hl
  obtain ⟨r, hr, hshape⟩ := FormsIs.claimAt h hf hl hi
  rw [List.getElem?_eq_getElem hl', Option.some.injEq] at hr
  subst hr
  rw [hfs] at hi
  have hmem : c.claims.val[f.val] ∈ c.claims.val := List.getElem_mem _
  obtain ⟨q1, -, -, q4⟩ := recOk_of h hd hmem
  unfold program.Program.added_at
  have hf'' : f.val < alloc.vec.Vec.length c.claims := hl'
  step with alloc.vec.Vec.index_usize_spec as ⟨r1, hr1⟩
  subst hr1
  have hR : Reads (c.lists.val.map (·.val)) (c.claims.val[f.val]).v i.val (i.val + 1) (pts c).length ∨
      (c.claims.val[f.val]).v.len.val = 0 := q4.imp (fun q t h1 h2 => q t (Nat.zero_le _) (by omega)) id
  step with added_spec c _ i q1 hR (pts_ok h hd) as ⟨g, g1, g2⟩
  refine ⟨fun ys => ?_, g1⟩
  rw [g2]
  have hl2 : c.lists.val.map (·.val) = m.lists := h.lists
  have hi2 : i.val < (cw m.lists (c.claims.val[f.val])).length := by simp [cw]; exact hi
  rw [List.getD_eq_getElem _ _ hi2] at hshape
  simp only [cw, List.getElem_map, List.getElem_range] at hshape
  have ea : (m.claimAt fs f.val i.val).add = (if (c.claims.val[f.val]).v.len.val = 0 then none
      else some ((wv (c.claims.val[f.val]).v).get m.lists i.val)) := congrArg (fun s => s.2.1) hshape
  have el : (m.claimAt fs f.val i.val).less = decide ((c.claims.val[f.val]).less.val = 1) := congrArg (fun s => s.2.2) hshape
  simp only [addVal, Prog.addedAt, Prog.added, ea, el, hl2]
  by_cases e0 : (c.claims.val[f.val]).v.len.val = 0
  · simp [e0]
  · simp only [e0, if_false]
    obtain ⟨-, -, -, -, r5⟩ := h.recs _ hmem
    have hwv := (r5 (c.claims.val[f.val]).v (by simp)).2 i.val (by
      rcases (h.recs _ hmem).2.2.1 with e | e
      · exact absurd e e0
      · rw [e]; exact hi)
    rw [point_val h hd hwv (rec_add_ready h hmem hi e0) ys]
    by_cases e1 : (c.claims.val[f.val]).less.val = 1 <;> simp [e1]
end Prog
end Refine.MoulinMajorityFull
