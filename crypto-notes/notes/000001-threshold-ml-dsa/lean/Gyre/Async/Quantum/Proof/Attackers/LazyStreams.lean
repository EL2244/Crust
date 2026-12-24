import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {c : C L} {s : Sd L} {u w μ₀ μ n m : ℕ}

theorem cols_mem {prev col v} (h : col ∈ c.cols s prev) (hv : some v ∈ col) : v ∈ c.layout s prev := by
  simp only [Ctx.cols, List.mem_flatMap, List.mem_map] at h
  obtain ⟨vs, hvs, k, -, rfl⟩ := h
  obtain ⟨g, -, e⟩ := List.mem_map.1 hv
  have hm := List.mem_of_getElem? e
  simp only [Ctx.parts, List.mem_cons, List.not_mem_nil, or_false] at hvs
  simp only [Ctx.layout, List.mem_append]
  rcases hvs with rfl | rfl | rfl
  · rw [List.mem_singleton.1 hm]; exact .inr (List.mem_map.2 ⟨_, by simp, rfl⟩)
  · rcases List.mem_append.1 hm with a | a
    · exact .inl (.inl a)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 a
      exact .inr (List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_of_lt (List.mem_range.1 hk)), rfl⟩)
  · exact .inl (.inr hm)
theorem colVals_congr {prev} {x y : Val → V L} (e : ∀ v ∈ c.layout s prev, x v = y v) :
    c.colVals s prev x = c.colVals s prev y :=
  List.map_congr_left fun _ hc => List.map_congr_left fun
    | none, _ => rfl
    | some v, hv => e v (cols_mem hc hv)
theorem total_congr {W prev} {x y : Val → V L} (e : ∀ v ∈ c.layout s prev, x v = y v) :
    c.total W s prev x = c.total W s prev y := by unfold Ctx.total; rw [colVals_congr e]
theorem members_le (hz : Sized c u w s) : s.members.length ≤ 128 :=
  (List.length_filter_le _ _).trans (by simpa [Sid.positions] using hz.n)
theorem sup_le (hz : Sized c u w s) (prev) : (Val.mask 60 :: c.layout s prev).length ≤ u := hz.layout prev
omit [Field L] [Algebra Fq L] in
theorem nOk_spec {i N} (h : nOk s i N = true) : (∀ j ∈ N, j ∈ s.members) ∧ N.length = s.f := by
  simp only [nOk, memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.2, h.2.1⟩
theorem colVals_rd (hz : Sized c u w s) (prev) {x : ((i : ι) → X i) → Val → V L} (hx : ∀ v, Rd 1 fun t => x t v) :
    Rd u fun t => c.colVals s prev (x t) := by
  simpa using Rd.list (k := u) (fun v _ => hx v) (hz.layout prev).le fun _ _ e => colVals_congr e
theorem Rd.guard {β : Type} {p : Bool} {f : ((i : ι) → X i) → β} {b : β} (h : p = true → Rd n f)
    (e : p = false → ∀ t, f t = b) : Rd n f := by
  cases p
  · exact Rd.of_all fun t t' => (e rfl t).trans (e rfl t').symm
  · exact h rfl

namespace Rds
variable {ok : Sd L → Prop} {o : ((i : ι) → X i) → C L} (h : Rds ok c μ₀ μ o)
include h
theorem point (b i l k v) : Rd 1 fun t => (tab c (o t)).stream s b i l k (.point v) := h.strm _ _ _ _ _ _
theorem ptFrom (i H j key item v) : Rd 1 fun t => (tab c (o t)).ptFrom s i H j key item v :=
  (h.point H.b i j key v).comp fun a => a + c.itemAt s i H.prev H.N j item v
theorem weighs (i H) : Rd μ₀ fun t => (tab c (o t)).weighs s i H := h.colW _ _ _ _ _
theorem points (hz : Sized c u w s) (i H j key item) :
    Rd u fun t => (c.layout s H.prev).map ((tab c (o t)).ptFrom s i H j key item) := by
  simpa using Rd.map (k := u) (fun v _ => h.ptFrom i H j key item v) (hz.layout H.prev).le
theorem slice (hz : Sized c u w s) (prev b i l k r) :
    Rd u fun t => c.slice s prev (fun v => (tab c (o t)).stream s b i l k (.point v)) r :=
  (colVals_rd hz prev fun v => h.point b i l k v).comp fun cs => cs.map (evalCol · r)
theorem agree (hz : Sized c u w s) (i H j k) : Rd (u + 2 * μ₀) fun t => (tab c (o t)).agree s i H j k := by
  refine ((((colVals_rd hz H.prev fun v => h.point (s := s) H.b i j [k] v).pair (h.weighs (s := s) i H)).pair
    (h.coefW s i H.prev H.N H.roots)).factor fun t t' e => ?_).mono (by omega)
  have e1 : (tab c (o t)).colVals s H.prev (fun v => (tab c (o t)).stream s H.b i j [k] (.point v)) =
    (tab c (o t')).colVals s H.prev (fun v => (tab c (o t')).stream s H.b i j [k] (.point v)) := congrArg (·.1.1) e
  have e2 : (tab c (o t)).weighs s i H = (tab c (o t')).weighs s i H := congrArg (·.1.2) e
  have e3 : (tab c (o t)).coefW s i H.prev H.N H.roots = (tab c (o t')).coefW s i H.prev H.N H.roots := congrArg (·.2) e
  unfold Ctx.agree Ctx.score Ctx.total
  rw [e1, e2, e3]; rfl
theorem totalOk (hz : Sized c u w s) (i H j key item) : Rd (u + 3 * μ₀) fun t => (tab c (o t)).totalOk s i H j key item :=
  (Rd.comp₂ (fun W b => decide (c.totalAt s i H j = some (c.total W s H.prev (c.itemAt s i H.prev H.N j item)) ∧
    (H.shown.getD 3 []).length = s.f + 1) && b) (h.weighs i H) (h.agree hz i H j _)).mono (by omega)
theorem leafOk (i H) : Rd μ₀ fun t => (tab c (o t)).leafOk .none s i H :=
  (h.weighs i H).comp fun W l k lf => stubOk .none s i H l k lf && c.sliceOk s i H l lf.frag &&
    (c.totalAt s i H l).any fun tot => Faults.none .leafAnyTotal || decide (weighCols W lf.frag = evalCol tot k)
theorem leavesOk (i H j lvs) : Rd μ₀ fun t => (tab c (o t)).leavesOk .none s i H j lvs :=
  (h.leafOk (s := s) i H).factor fun t t' e => by unfold Ctx.leavesOk; rw [e]
theorem evs (hs : ok s) (i prev N ro ms) (hN : N.length ≤ 128) {β : Type} {z : ((i : ι) → X i) → β} (hz : Rd n z)
    {x : ((i : ι) → X i) → ℕ → Val → V L}
    (e : ∀ t t', z t = z t' → ∀ j, ∀ v ∈ .mask 60 :: c.layout s prev, x t j v = x t' j v) :
    Rd (n + 3 * if c.honest s i then μ else μ₀) fun t k j => if k < 3 then ((o t).forms s i prev N ro ms k).ev (x t j) else 0 := by
  have f := Rd.map (L := List.range 3) (k := 3) (fun k _ => h.forms s i prev N ro ms k hs hN) (by simp)
  refine (hz.pair f).factor fun t t' p => funext₂ fun k j => ?_
  split
  · rename_i hk
    have q := List.map_inj_left.1 (congrArg Prod.snd p) k (List.mem_range.2 hk)
    rw [Form.ev, Form.ev, h.formsDealt t s i prev N ro ms k _ _ (e t t' (congrArg Prod.fst p) j), q]
  · rfl
theorem pass (hs : ok s) (hz : Sized c u w s) (i H j key item) :
    Rd (2 * u + 3 * μ₀ + 3 * if c.honest s i then μ else μ₀) fun t => (tab c (o t)).pass s i H j key item := by
  refine Rd.guard (p := nOk s i H.N) (b := false) (fun hn => ?_) fun hn t => by simp [Ctx.pass, hn]
  have hN : H.N.length ≤ 128 := by have := (nOk_spec hn).2; have := hz.f; omega
  have a := Rd.map (k := u) (fun v _ => h.ptFrom (s := s) i H j key item v) (sup_le hz H.prev)
  have b := h.evs hs i H.prev H.N H.roots H.masked hN a (x := fun t _ => (tab c (o t)).ptFrom s i H j key item)
    fun t t' p _ => List.map_inj_left.1 p
  refine ((h.totalOk hz i H j key item).pair b).factor (fun t t' p => ?_) |>.mono (by omega)
  have p1 := congrArg Prod.fst p
  have p2 : ∀ k ∈ List.range 3, ((tab c (o t)).forms s i H.prev H.N H.roots H.masked k).ev ((tab c (o t)).ptFrom s i H j key item) =
      ((tab c (o t')).forms s i H.prev H.N H.roots H.masked k).ev ((tab c (o t')).ptFrom s i H j key item) := fun k hk => by
    have := congrFun₂ (congrArg Prod.snd p) k 0
    simp only [if_pos (List.mem_range.1 hk)] at this
    exact this
  unfold Ctx.pass
  dsimp only at p1
  rw [p1]
  congr 2
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun k hk => by rw [p2 k hk]; rfl
end Rds
end Gyre.Async.Quantum.Lazy
