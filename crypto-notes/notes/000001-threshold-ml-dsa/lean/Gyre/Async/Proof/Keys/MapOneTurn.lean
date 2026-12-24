import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Keys.MapOneAlg
import Gyre.Async.Proof.Model.OutputList
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out}
variable {c : Ctx Fq (V L) ℕ} {s : Sd L} {η : Shape} {vals : List (Step × List (V L))} {x x' : Wire → V L} {k j : ℕ}

def ownAt (p : Game.Setup L) (η : Shape) (x : Wire → V L) (n : ℕ) : Fq := p.sc (x (ownWire η n) 0)
theorem at0_scal (n : ℕ) : at0 η (scal p (onFirst x)) n = ownAt p η x n := by
  simp [at0, scal, ownAt, ownWire, Plan.wireAt, Plan.placeIn, onFirst]
theorem ownAt_first (n : ℕ) : ownAt p η (onFirst x) n = ownAt p η x n := at0_scal n
abbrev bit0 (p : Game.Setup L) (s : Sd L) : ℕ := p.counts.start1 s 0 false .bits
theorem one_circ_prods : (p.circuit u H).prods = (p.whole u H).prods ∧ (p.circuit u H).mode = (p.whole u H).mode ∧
    (p.circuit u H).pack = p.roots.pack ∧ (p.circuit u H).bits = Plan.bitsForm p.counts p.roots ∧
    (p.circuit u H).coef = fun s η k g => .pk 1 (p.counts.places1 s η (.coef k g)) := by
  unfold Setup.circuit
  generalize p.whole u H = b
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ofFn_app {α : Type} {n : ℕ} {f g : Fin n → α} (l : List α) (h : ∀ i, f i = g i) :
    List.ofFn f ++ l = List.ofFn g ++ l := by rw [funext h]
def prodVals (p : Game.Setup L) (s : Sd L) (vals : List (Step × List (V L))) (k : ℕ) (a : ℕ → Fq) : List Fq :=
  let bits := (List.range (p.counts.nbits s)).map fun i => a (bit0 p s + i) * a (bit0 p s + i)
  if s.hd.kind ≠ .keygen then bits
  else if k = 0 then List.ofFn (fun i : Fin 5640 => a (2 * i) * a (2 * i) - a (2 * i + 1)) ++ bits
  else List.ofFn fun i : Fin 5640 => a (2 * i) * (opened0 p vals i + a (2 * i + 1))
theorem preVals_key (hc : c.circ = p.circuit u H) (hs : s.hd.kind ≠ .sign) :
    c.preVals s η vals k x = (prodVals p s vals k (ownAt p η x)).map (algebraMap Fq (V L)) := by
  have e : (p.products s η vals k).map (fun y => Sc.ev (scal p (onFirst x)) y.1 *
      Sc.ev (scal p (onFirst x)) y.2.1 - Sc.ev (scal p (onFirst x)) y.2.2) = prodVals p s vals k (ownAt p η x) := by
    have hb : (bitProducts p s η).map (fun y => Sc.ev (scal p (onFirst x)) y.1 *
        Sc.ev (scal p (onFirst x)) y.2.1 - Sc.ev (scal p (onFirst x)) y.2.2) = (List.range (p.counts.nbits s)).map
        fun i => ownAt p η x (bit0 p s + i) * ownAt p η x (bit0 p s + i) := by
      rw [bitProducts, List.map_map]
      exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, ev_own, at0_scal, map_zero, sub_zero]; rfl
    have h2 (i : Fin 5640) := congrFun (ev_slotSq (p := p) (η := η) (vals := vals) (scal p (onFirst x))) i
    simp only [Function.comp_apply, at0_scal] at h2
    rw [products_eq, prodVals]
    by_cases h1 : s.hd.kind ≠ .keygen
    · rw [if_pos h1, if_pos h1]
      exact hb
    rw [if_neg h1, if_neg h1]
    by_cases h0 : k = 0
    · rw [if_pos h0, if_pos h0, List.map_append, hb, List.map_ofFn]
      exact ofFn_app _ fun i => by simp only [Function.comp_apply, slotA, ev_own, at0_scal]
    · rw [if_neg h0, if_neg h0, List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => by simp only [Function.comp_apply, h2, slotA, ev_own, at0_scal, map_zero, sub_zero])
  rw [Ctx.preVals, hc, one_circ_prods.1, one_circ_prods.2.1, mode_eq, if_neg hs, if_pos rfl, prods_eq, if_neg hs, ← e, List.map_map,
    List.map_map]
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, lift_ev, map_sub, map_mul]
theorem one_scalars_getD (f : ℕ) (l : List Fq) (i : ℕ) :
    (p.scalars (padded f (l.map (algebraMap Fq (V L))))).getD i 0 = l.getD i 0 := by
  have e (xs : List (V L)) : (p.scalars xs).getD i 0 = p.sc (xs.getD i 0 0) := by
    simp only [Setup.scalars, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i]? <;> simp
  rw [e, Output.padded_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [sc_alg]
omit [Field L] [Algebra Fq L] in
theorem valsAt_mem {st : Step} (h : st ∈ vals.map (·.1)) : (st, valsAt vals st) ∈ vals := by
  induction vals with
  | nil => cases h
  | cons y l ih =>
    by_cases e : st = y.1
    · simp [valsAt, List.lookup, e]
    · have : (st == y.1) = false := by simpa using e
      simp only [valsAt, List.lookup, this] at ih ⊢
      exact List.mem_cons_of_mem _ (ih (by simpa [e] using h))
theorem reads_pre (hc : c.circ = p.circuit u H) (hs : s.hd.kind ≠ .sign) (hk : k < p.counts.nsteps s) :
    c.circ.reads s η (.pre k) = (List.range k).map .pre := by rw [hc, reads_eq, if_neg hs]; exact if_pos hk
theorem getD_ofFn' {n : ℕ} (f : Fin n → Fq) (l : List Fq) (i : Fin n) : (List.ofFn f ++ l).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_ofFn]
  simp
section True
variable (hc : c.circ = p.circuit u H) (hk : s.hd.kind = .keygen)
include hc hk
theorem true_zero (hv : ∀ y ∈ vals, c.PreOn s η x y.1 y.2) (h0 : .pre 0 ∈ vals.map (·.1)) (i : Fin 5640) :
    opened0 p vals i + ownAt p η x (2 * i + 1) = ownAt p η x (2 * i) * ownAt p η x (2 * i) := by
  have := hv _ (valsAt_mem h0)
  unfold opened0
  generalize valsAt vals (.pre 0) = xs at this ⊢
  cases this with
  | @pre _ vals' _ _ _ hx =>
    obtain rfl : xs = _ := hx
    rw [preVals_key hc (by simp [hk]), one_scalars_getD, prodVals, if_neg (by simp [hk]), if_pos rfl, getD_ofFn', sub_add_cancel]
theorem true_one (hv : ∀ y ∈ vals, c.PreOn s η x y.1 y.2) (h1 : .pre 1 ∈ vals.map (·.1)) (i : Fin 5640) :
    cubes p vals i = ownAt p η x (2 * i) * (ownAt p η x (2 * i) * ownAt p η x (2 * i)) := by
  have := hv _ (valsAt_mem h1)
  unfold cubes
  generalize valsAt vals (.pre 1) = xs at this ⊢
  cases this with
  | @pre _ vals' _ hr hv' hx =>
    obtain rfl : xs = _ := hx
    rw [reads_pre hc (by simp [hk]) (by rw [nsteps_keygen p hk]; omega)] at hr
    rw [preVals_key hc (by simp [hk]), one_scalars_getD, prodVals, if_neg (by simp [hk]), if_neg (by omega),
      ← true_zero hc hk hv' (by simp [hr]), ← List.append_nil (List.ofFn _), getD_ofFn']
end True

structure Turned (p : Game.Setup L) (s : Sd L) (a a' : ℕ → Fq) : Prop where
  slot : s.hd.kind = .keygen → ∀ i < 5640, ∃ r : Fin 3, a' (2 * i) = Key.ω ^ r.val * a (2 * i) ∧
    a' (2 * i + 1) = a (2 * i + 1) + ((Key.ω ^ r.val) ^ 2 - 1) * a (2 * i) ^ 2
  bit : ∀ i < p.counts.nbits s, a' (bit0 p s + i) * a' (bit0 p s + i) = a (bit0 p s + i) * a (bit0 p s + i)
section Turn
variable (hc : c.circ = p.circuit u H) (hs : s.hd.kind ≠ .sign) (ht : Turned p s (ownAt p η x) (ownAt p η x'))
include hc hs ht
theorem preVals_turn (hk : k < p.counts.nsteps s) (hr : vals.map (·.1) = c.circ.reads s η (.pre k))
    (hv : ∀ y ∈ vals, c.PreOn s η x y.1 y.2) : c.preVals s η vals k x' = c.preVals s η vals k x := by
  rw [preVals_key hc hs, preVals_key hc hs]
  refine congrArg (List.map _) ?_
  have hb : ((List.range (p.counts.nbits s)).map fun i => ownAt p η x' (bit0 p s + i) * ownAt p η x' (bit0 p s + i)) =
      (List.range (p.counts.nbits s)).map fun i => ownAt p η x (bit0 p s + i) * ownAt p η x (bit0 p s + i) :=
    List.map_congr_left fun i hi => ht.bit i (List.mem_range.1 hi)
  rw [prodVals, prodVals]
  by_cases h1 : s.hd.kind ≠ .keygen
  · rw [if_pos h1, if_pos h1]
    exact hb
  rw [if_neg h1, if_neg h1]
  by_cases h2 : k = 0
  · rw [if_pos h2, if_pos h2, hb]
    refine ofFn_app _ fun i => ?_
    obtain ⟨r, e1, e2⟩ := ht.slot (not_not.1 h1) i i.2
    rw [e1, e2]
    ring
  · have hg := not_not.1 h1
    rw [if_neg h2, if_neg h2]
    obtain rfl : k = 1 := by rw [nsteps_keygen p hg] at hk; omega
    rw [reads_pre hc hs hk] at hr
    refine congrArg List.ofFn (funext fun i => ?_)
    obtain ⟨r, e1, e2⟩ := ht.slot hg i i.2
    have h0 := true_zero hc hg hv (by simp [hr]) i
    have h3 := Key.cube_moves r (ownAt p η x (2 * i))
    rw [e1, e2, ← add_assoc, h0]
    linear_combination h3
theorem preOn_turn {st xs} (h : c.PreOn s η x st xs) : (∀ k, st = .pre k → k < p.counts.nsteps s) → c.PreOn s η x' st xs := by
  induction h with
  | @pre k vals xs hr hv hx ih =>
    intro hk
    have hk := hk k rfl
    refine .pre hr (fun y hy => ih y hy fun i e => ?_) (hx.trans (congrArg _ (preVals_turn hc hs ht hk hr hv).symm))
    have := List.mem_map_of_mem (f := (·.1)) hy
    rw [hr, reads_pre hc hs hk, e] at this
    obtain ⟨i', h1, h2⟩ := List.mem_map.1 this
    cases h2
    exact (List.mem_range.1 h1).trans hk
end Turn

def bitAt (p : Game.Setup L) (s : Sd L) (vals : List (Step × List (V L))) (k j : ℕ) (a : ℕ → Fq) (y : ℕ) : Fq :=
  (((p.counts.kept s vals)[p.counts.bitNo s k j y]?).map fun w => a (bit0 p s + w.2) * p.roots.slope w.1).getD 0 + 2⁻¹
theorem opening_eq (hc : c.circ = p.circuit u H) :
    (c.newChunk s η vals x k j).2 = vec fun y : Fin 3584 => bitAt p s vals k j (ownAt p η x) y := by
  rw [vec_eq_sum p, ← Finset.sum_range fun y => bitAt p s vals k j (ownAt p η x) y • p.ways.unit y]
  simp only [Ctx.newChunk, hc, one_circ_prods.2.2.2.1, Plan.bitsForm, Form.ev, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bitAt, add_smul]
  refine congrArg₂ (· + ·) ?_ rfl
  cases (p.counts.kept s vals)[p.counts.bitNo s k j y]? with
  | none => simp
  | some w =>
    simp only [Option.map_some, Option.getD_some, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smulRight_apply,
      smul_smul]
    exact congrArg (fun z => (z * _) • _) (ownAt_first _)
def coefAt (p : Game.Setup L) (s : Sd L) (k g : ℕ) (a : ℕ → Fq) : V L :=
  vec fun i : Fin 1280 => if i.1 < p.counts.clen k then a (p.counts.start1 s 0 false (.coef k g) + i) else 0
theorem clen_le (k : ℕ) : p.counts.clen k ≤ 1280 := by
  show (if k < 2 then 5 * 256 else 256 + 12) ≤ 1280
  split_ifs <;> omega
theorem coef_eq (hc : c.circ = p.circuit u H) (D : Stmts ℕ (V L)) (pt) (g : ℕ) :
    let x := c.wires .none s ⟨[D], [], none, []⟩ pt
    x (c.coefWire s η k g) = coefAt p s k g (ownAt p η x) := by
  intro x
  have h1 : ∀ q ∈ p.counts.places1 s η (.coef k g), 1 ≤ q.1 ∧ q.1 ≤ (Ctx.countedAll .none s [D]).length := fun q hq => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨le_rfl, le_rfl⟩
  rw [Ctx.coefWire, hc, one_circ_prods.2.2.2.2]
  show c.wire .none s _ (Ctx.countedAll .none s [D]) pt (.pk 1 (p.counts.places1 s η (.coef k g))) = _
  rw [Values.wire_pk, if_pos h1, Plan.Sizes.places1, Plan.fill_inTurn (W := p.roots) (by rw [hc]; exact one_circ_prods.2.2.1), coefAt, vec_eq_sum p,
    ← Finset.sum_range fun i => (if i < p.counts.clen k then ownAt p η x (p.counts.start1 s 0 false (.coef k g) + i)
      else 0) • p.ways.unit i]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (clen_le k)) (fun i hi => ?_) fun i hi => ?_
  · rw [if_neg fun h : i < p.counts.clen k => (Finset.mem_sdiff.1 hi).2 (Finset.mem_range.2 h), zero_smul]
  · rw [if_pos (show i < p.counts.clen k from Finset.mem_range.1 hi)]
    rfl
end Gyre.Async.Coupling
