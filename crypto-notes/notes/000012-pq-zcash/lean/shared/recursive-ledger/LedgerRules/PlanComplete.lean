import LedgerRules.LightHost
import LedgerRules.LiveCell
/-! Completeness, whole plan: the witnesses of a well-laid plan meet V and S. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)

theorem mapM_idx {α β : Type} {g : α → Option β} {l : List α} {qs : List β} (h : l.mapM g = some qs) :
    qs.length = l.length ∧ ∀ (k : Nat) b, qs[k]? = some b → ∃ a, l[k]? = some a ∧ g a = some b := by
  induction l generalizing qs with
  | nil => cases h; simp
  | cons a r ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨by simp [(ih ht).1], fun k c m => ?_⟩
    cases k with
    | zero => cases m; exact ⟨a, rfl, hb⟩
    | succ k => exact (ih ht).2 k c m
theorem mapM_isSome {α β : Type} {g : α → Option β} {l : List α} (h : ∀ a ∈ l, (g a).isSome = true) :
    (l.mapM g).isSome = true := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (.head _))
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (ih fun b m => h b (.tail _ m))
    simp [List.mapM_cons, hb, ht]
def chunk {α : Type} (all : List α) (k : Nat) : List α := (all.drop (k * P.C)).take P.C
theorem chunk_sub {α : Type} (all : List α) (k) : chunk P all k ⊆ all :=
  fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)
theorem chunk_le {α : Type} (all : List α) (k) : (chunk P all k).length ≤ P.C := by simp [chunk]; omega
theorem chunk_succ {α : Type} (all : List α) (k) : chunk P all (k+1) = chunk P (all.drop P.C) k := by
  simp [chunk, Nat.add_mul, Nat.add_comm]
theorem chunk_map {α β : Type} (f : α → β) (all : List α) (k) : chunk P (all.map f) k = (chunk P all k).map f := by
  simp [chunk]
theorem take_flatten {α : Type} (L : List (List α)) (all : List α) (h : all.length ≤ L.length * P.C)
    (e : ∀ (k : Nat) l, L[k]? = some l → ∃ j, l = chunk P all k ++ j ∧ (P.C ≤ (chunk P all k).length → j = [])) :
    L.flatten.take all.length = all := by
  induction L generalizing all with
  | nil => have : all = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
           simp [this]
  | cons l L ih =>
    obtain ⟨j, rfl, hj⟩ := e 0 l rfl
    simp only [chunk, Nat.zero_mul, List.drop_zero] at hj ⊢
    by_cases c : all.length ≤ P.C
    · simp [List.take_of_length_le c]
    · have := ih (all.drop P.C) (by simp [Nat.add_mul] at h ⊢; omega) fun k l m => by rw [← chunk_succ]; exact e (k+1) l m
      rw [hj (by simp; omega), List.append_nil, List.flatten_cons, List.take_append, List.take_of_length_le (by simp; omega)]
      rw [List.length_drop] at this
      rw [List.length_take, Nat.min_eq_left (by omega), this, List.take_append_drop]
theorem flatten_chunks {α : Type} (L : List (List α)) (all : List α) (h : all.length ≤ L.length * P.C)
    (e : ∀ (k : Nat) l, L[k]? = some l → l = chunk P all k) : L.flatten = all := by
  induction L generalizing all with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using h)).symm
  | cons l L ih =>
    have := ih (all.drop P.C) (by simp [Nat.add_mul] at h ⊢; omega) fun k l m => by rw [← chunk_succ]; exact e (k+1) l m
    rw [List.flatten_cons, this, e 0 l rfl]; simp [chunk]
variable {P} in
theorem cells_ge (h : 0 < P.C) (n) : n ≤ P.cells n * P.C := by
  have := Nat.div_add_mod (n + P.C - 1) P.C; have := Nat.mod_lt (n + P.C - 1) h
  unfold Par.cells; rw [Nat.mul_comm]; omega
variable {P} in
theorem cells_le (h : 0 < P.C) (n) : P.cells n ≤ n ∧ (0 < n → 0 < P.cells n) := by
  unfold Par.cells
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 ?_), fun p => Nat.div_pos (by omega) h⟩
  have := Nat.le_mul_of_pos_right n h; rw [Nat.succ_mul]; omega

theorem sub_fee {w : U} {fee} (h : fee ≤ w.toNat) : UInt64.ofNat (w.toNat - fee) = w - .ofNat fee := by
  have := w.toNat_lt; rw [← UInt64.toNat_inj, UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat']; omega
def Plan.lks (p : Plan W) : List (Link W U Bool) := p.q.cells.map (·.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi))
def Plan.rho (p : Plan W) : W := o.H DomainTagNumber.r [p.dr.tr, p.dr.gr]
structure CellOk (p : Plan W) (all : List (Item W)) (f : W × W × U × U) (k : Nat) (c : Cell W) (pv : Link W U Bool) : Prop where
  acts : c.acts = (chunk P all k).map (·.1)
  blinds : ∃ ex, c.blinds = (chunk P all k).map (·.2.1) ++ ex ∧ ex.length = P.C - (chunk P all k).length
  rho : c.rho = p.rho o ∧ pv.rho = p.rho o
  fee : c.fee = if k + 1 = p.q.cells.length then some f else none
  s : c.s = (chunk P all k).foldl Item.run (pv.s - if k = 0 then p.q.hd.vbal else 0) -
    if k + 1 = p.q.cells.length then f.2.2.1 else 0
  owed : c.owed = ((if k = 0 then p.q.hd.coin == 0 else pv.owed) && !(chunk P all k).any (·.2.2.2))
/-- what [dLife] asks -/
def Life (P : Par) (t x1 : U) : Prop := P.win = 0 ∨ t ≠ 0 ∨ x1 ≠ 0 - 1
theorem Life.ends {W} {P : Par} {q : SReq W} {x1} (h : Life P q.hd.till x1) (w : ∀ c ∈ q.cells, c.x1 = x1) (n : q.cells ≠ []) : (P.win == 0 || q.ends) = true := by
  obtain ⟨c, m⟩ := List.exists_mem_of_ne_nil _ n
  simp only [SReq.ends, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true]
  exact h.imp_right (·.imp_right fun e => ⟨c, m, w c m ▸ e⟩)
/-- the layout of a plan with actions all, fee slot f = (pk, rcm, w, cap), last index x1 -/
structure Laid (p : Plan W) (nk : Nat → W) (all : List (Item W)) (f : W × W × U × U) (x1 : U) : Prop where
  lo : p.q.lo = 0
  conds : p.q.conds = []
  n : p.q.hd.n.toNat = all.length ∧ 0 < all.length ∧ all.length ≤ P.maxN
  len : p.q.cells.length = P.cells all.length
  hx : ∃ raw : List (Raw W), all = raw.map (Raw.res nk) ∧ p.hx = (List.range p.q.cells.length).map fun k => (chunk P raw k).map (·.2.2)
  As : p.q.hd.As = (p.lks o P).map (·.cell (val o) P)
  prev : (p.lks o P).getLast? = some p.prev
  cell : ∀ (k : Nat) c pv, p.q.cells[k]? = some c → (p.prev :: p.lks o P)[k]? = some pv → CellOk o P p all f k c pv
  paid : p.prev.owed = false
  cu : (p.q.hd.coin != 0) = true → p.dr.gr = p.q.hd.u o
  vbal : p.q.hd.vbal ≤ P.MAX ∨ 0 - p.q.hd.vbal ≤ P.MAX
  branch : p.q.hd.branch = P.branch
  w : f.2.2.2 ≤ f.2.2.1 ∧ f.2.2.1 ≤ P.MAX
  win : ∀ c ∈ p.q.cells, c.x1 = x1
  on : ∀ c, P.off c = false
  nw : p.nw = true
  memo : p.q.hd.memo.length < 65536 ∧ p.q.hd.coin < 2 ^ 256
  life : Life P p.q.hd.till x1
/-- a plain plan: no virtual action -/
structure PlanOk (p : Plan W) (nk : Nat → W) (all : List (Item W)) (f : W × W × U × U) (x1 : U) (rg : Prop := True) : Prop
    extends Laid o P p nk all f x1 where
  item : ∀ a ∈ all, ItemOk o P p.au (p.rho o) p.dr.gr a rg
  douts : p.dr.acts = [] ∨ p.dr.outs.Perm ((all.filter (!·.1.sp)).map (·.1.nt))
  tau : p.q.tau = none ∨ (p.q.tau = some p.au ∧ ∀ a ∈ all, a.1.sp = false)

def paOf (find : W → Option (Path W Bool)) (a : Item W) : Path W Bool := (fnd o P find a).getD []
/-- what the history builder is asked for a cell -/
def psOf (au : W) (find : W → Option (Path W Bool)) (l : List (Item W)) (ex : List W) : Ps W :=
  (posLs o P au (paOf o P find) l ex).map fun y => (y.sp, y.mkk (val o) P, y.b (val o) P)
theorem psOf_length (au find l ex) : (psOf o P au find l ex).length = l.length + ex.length := by simp [psOf, posLs]
theorem psOf_filter (au find l ex) : (psOf o P au find l ex).filter (·.1) =
    (l.filter (·.1.sp)).map fun a => (true, a.key o P au, birth o P ((find (a.1.nt.cm o)).getD [])) := by
  simp only [psOf, posLs, List.map_append, List.map_map, List.filter_append, List.filter_map]
  rw [(List.filter_eq_nil_iff (l := ex)).2 (fun _ _ => by simp [idle]), List.map_nil, List.append_nil]
  refine List.map_congr_left fun a m => ?_
  have s : a.1.sp = true := (List.mem_filter.1 m).2
  simp [mkPos_sp, mkPos_key _ s, s, Pos.b, mkPos_path, birth, paOf, fnd]
theorem psOf_mem {au find l ex q} (m : q ∈ psOf o P au find l ex) (s : q.1 = true) :
    ∃ a ∈ l, a.1.sp = true ∧ q.2 = (a.key o P au, birth o P ((find (a.1.nt.cm o)).getD [])) := by
  have : q ∈ (psOf o P au find l ex).filter (·.1) := List.mem_filter.2 ⟨m, s⟩
  rw [psOf_filter] at this
  obtain ⟨a, ma, rfl⟩ := List.mem_map.1 this
  exact ⟨a, (List.mem_filter.1 ma).1, (List.mem_filter.1 ma).2, rfl⟩
/-- the witnesses of cell k -/
def witOf (p : Plan W) (an : Anc W) (find : W → Option (Path W Bool)) (sig rows : Rows W) (k : Nat) (c : Cell W)
    (pv : Link W U Bool) (l : List (Item W)) (ex : List W) : VWit W U Bool × SWit W U Bool :=
  let lo : U := .ofNat p.q.lo; let hi : U := .ofNat p.q.hi
  let f := c.fee.getD (zero o, zero o, 0, 0); let cu := k == 0 && p.q.hd.coin != 0; let cl := cu || l.any (·.2.2.2)
  (⟨.ofNat (P.x an.n), an.rt, an.hr, an.sp, alOf o P c.z lo hi, c.rho, if cl then p.dr.tr else zero o, if cl then p.dr.gr else zero o,
    k == 0, cu, c.x1, posLs o P p.au (paOf o P find) l ex, pv, kOf (val o) f.2.1 f.1, f.2.2.1, f.2.2.2, rows⟩,
   ⟨p.au, alOf o P c.z lo hi, (c.link o P p.au lo hi).rest (val o) P, c.blinds, lo, hi, sig⟩)

variable {o P Hs Au} {p : Plan W} {nk : Nat → W} {all : List (Item W)} {f : W × W × U × U} {x1 : U}
section
variable (h : Laid o P p nk all f x1)
include h
theorem Laid.lenHx : p.hx.length = p.q.cells.length := by obtain ⟨_, _, e⟩ := h.hx; simp [e]
theorem Laid.zip {k : Nat} {y} (m : (p.q.cells.zip (p.hx.zip ((p.lks o P).zip (p.prev :: p.lks o P)))).zipIdx[k]? = some y) :
    ∃ c pv, ∃ l : List (Raw W), p.q.cells[k]? = some c ∧ (p.prev :: p.lks o P)[k]? = some pv ∧ chunk P all k = l.map (Raw.res nk) ∧
      y = ((c, l.map (·.2.2), c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi), pv), k) := by
  obtain ⟨⟨c, hx, lk, pv⟩, i⟩ := y
  simp only [List.getElem?_zipIdx, Option.map_eq_some_iff, List.getElem?_zip_eq_some] at m
  obtain ⟨_, ⟨a, b, c', d⟩, e⟩ := m
  cases e
  obtain ⟨raw, e, hx⟩ := h.hx
  refine ⟨_, _, chunk P raw k, a, d, by rw [e, chunk_map], ?_⟩
  have l := (List.getElem?_eq_some_iff.1 a).1
  rw [hx] at b; simp only [Plan.lks, List.getElem?_map, a] at c'
  simp only [List.getElem?_map, List.getElem?_range l] at b
  cases b; cases c'; simp
theorem Laid.hi : p.q.hi = p.q.cells.length := by simp [SReq.hi, h.lo]
theorem Laid.lenAs : p.q.hd.As.length = p.q.cells.length := by simp [h.As, Plan.lks]
theorem Laid.cells_pos (hP : P.Ok) : 0 < p.q.cells.length ∧ p.q.cells.length < 2 ^ 16 := by
  have := cells_le hP.C.1 all.length; have := h.n; have := hP.sum.2; have := h.len; omega
theorem Laid.cellA {k : Nat} {c} (hc : p.q.cells[k]? = some c) :
    p.q.hd.As[k]? = some ((c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)).cell (val o) P) := by
  simp [h.As, Plan.lks, hc]
theorem Laid.prevA {k : Nat} {pv} (hp : (p.prev :: p.lks o P)[k]? = some pv) :
    p.q.hd.As.getD ((if k = 0 then p.q.hd.As.length else k) - 1) (zero o) = pv.cell (val o) P := by
  have := h.prev
  rw [List.getD_eq_getElem?_getD, h.As]
  cases k with
  | zero => cases hp; rw [List.getLast?_eq_getElem?] at this; simp [this]
  | succ k => have hp : (p.lks o P)[k]? = some pv := hp
              simp [hp]
theorem Laid.has {k} (l : k < p.q.cells.length) : ∃ c pv, p.q.cells[k]? = some c ∧ (p.prev :: p.lks o P)[k]? = some pv :=
  ⟨_, _, List.getElem?_eq_getElem l, List.getElem?_eq_getElem (by simp [Plan.lks]; omega)⟩
theorem Laid.fee (hP : P.Ok) : p.q.fee = some f := by
  have := h.cells_pos hP
  obtain ⟨c, pv, hc, hp⟩ := h.has (k := p.q.cells.length - 1) (by omega)
  rw [SReq.fee, List.getLast?_eq_getElem?, hc, Option.bind_some, (h.cell _ c pv hc hp).fee, if_pos (by omega)]
theorem Laid.flat (hP : P.Ok) : p.q.cells.flatMap (·.acts) = all.map (·.1) := by
  rw [List.flatMap_def]
  refine flatten_chunks P _ _ (by simpa [h.len] using cells_ge hP.C.1 _) fun k l m => ?_
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ m)
  obtain ⟨_, pv, hc', hp⟩ := h.has (List.getElem?_eq_some_iff.1 hc).1
  rw [chunk_map, (h.cell k c pv hc hp).acts]
omit h in
/-- the change note at fee 0 -/
def Plan.change (o : Ops W) (p : Plan W) (f : W × W × U × U) : Note W :=
  ⟨f.1, p.q.hd.As.getD (p.q.cells.length - 1) (zero o), f.2.1, f.2.2.1⟩
theorem Laid.chg (hP : P.Ok) : p.q.chg o P = some (p.change o f) := by
  rw [SReq.chg, h.fee hP, u_on o hP.on, h.hi]; rfl
theorem Laid.shut : Laid o P (p.shut o) nk all f x1 :=
  { h with cell := fun k c pv a b => let t := h.cell k c pv a b; ⟨t.acts, t.blinds, t.rho, t.fee, t.s, t.owed⟩ }
/-- the checks of a cell that do not read its positions; ps: any positions -/
theorem Laid.cell_R (hP : P.Ok) {an : Anc W} {find sig ws} {x fee : Nat} (xe : x = P.x an.n) (hx : .ofNat (P.x an.n) ≤ x1)
    (hfee : fee ≤ f.2.2.2.toNat) (hs : sig.map Row.shape = Au.shape ∧ P.ok (Au.met (val o) p.au (p.q.msg o P) sig) = true)
    {k : Nat} {c pv ex rows ps} (hc : p.q.cells[k]? = some c) (hp : (p.prev :: p.lks o P)[k]? = some pv)
    (hb : c.blinds = (chunk P all k).map (·.2.1) ++ ex) (hl : ex.length = P.C - (chunk P all k).length) :
    let w := witOf o P p an find sig rows k c pv (chunk P all k) ex; let v := { w.1 with pos := ps }
    let y := (p.body o P Hs x fee ws).vpub o P (an.word o P) k
    (v.shape P Hs = true → v.link (val o) P y = c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi) →
      v.clr (val o) y = (v.cu || (chunk P all k).any (·.2.2.2)) → P.ok ((y.g.zip ps).flatMap (Pos.cks (val o) P Hs v)) = true →
      P.ok (Hs.chk (val o) v.hr v.e ((y.on.zip ps).map fun q => ((val o).and q.1 (q.2.key (val o) P v.e).1, (q.2.key (val o) P v.e).2))
        rows) = true → R o P Hs Au (.v y) (.v [] v) = some []) ∧
    R o P Hs Au (.s ((p.body o P Hs x fee ws).spub o P k)) (.s w.2) = some (Au.ports (val o) p.au (p.q.msg o P) sig) := by
  have ok := h.cell k c pv hc hp
  have kl := (List.getElem?_eq_some_iff.1 hc).1
  have cp := h.cells_pos hP
  have cl := chunk_le P all k
  have hA : (p.body o P Hs x fee ws).As.getD k (zero o) = (c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)).cell (val o) P := by
    rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD (zero o)) (h.cellA hc)
  refine ⟨fun sh lk cr pc ck => ?_, ?_⟩
  · simp only [R, unlift, Option.bind_some]
    rw [if_pos]
    simp only [Bool.and_eq_true]
    refine ⟨⟨by simp [Body.vpub], sh⟩, ?_⟩
    · show P.ok (V (val o) P Hs ((p.body o P Hs x fee ws).vpub o P (an.word o P) k) _) = true
      rw [V, ok_append, ok_append, lk, cr, pc]
      simp only [Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, ck⟩
      have la : (p.body o P Hs x fee ws).As.length = p.q.cells.length := h.lenAs
      have hAp : (p.body o P Hs x fee ws).As.getD ((if k = 0 then p.q.cells.length else k) - 1) (zero o) = pv.cell (val o) P := by
        rw [← la]; exact h.prevA hp
      have cF : (p.body o P Hs x fee ws).cmF = (atFee (p.change o f) fee).cm o := by simp only [Plan.body, h.chg hP]; rfl
      have fe : (p.body o P Hs x fee ws).fee = .ofNat fee := rfl
      have xx : (p.body o P Hs x fee ws).x = .ofNat (P.x an.n) := by rw [xe]; rfl
      have co : (p.body o P Hs x fee ws).coin = p.q.hd.coin := rfl
      have uu : (p.body o P Hs x fee ws).toHd.u o = p.q.hd.u o := rfl
      have wn := h.win c (List.mem_of_getElem? hc)
      have f1 : UInt64.ofNat fee ≤ f.2.2.2 := by
        have := f.2.2.2.toNat_lt; rw [UInt64.le_iff_toNat_le]; simp; omega
      have cu := h.cu
      simp only [Par.ok, hP.on, List.all_cons, List.all_nil, Chk.ok, Bool.false_or, Bool.and_true, Bool.and_eq_true, Body.vpub, Hd.prev,
        witOf, hA, la, hAp, cF, fe, xx, co, uu, u_on o hP.on, wn, ok.fee, ok.rho.1, ok.rho.2]
      refine ⟨by simp [Anc.word], by simp, by simp, by simp, by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases k with
        | zero => cases hp; simp [val, h.paid]
        | succ k => simp
      · generalize (k == 0 && p.q.hd.coin != 0 || (chunk P all k).any (·.2.2.2)) = b
        cases b <;> simp [Plan.rho, val]
      · cases q : (k == 0 && p.q.hd.coin != 0)
        · rfl
        · rw [Bool.and_eq_true] at q; simpa using cu q.2
      · cases k == 0 <;> simp
      · simp [val, Alg.le, hx]
      · split <;> simp [val, Alg.le, h.w.2]
      · split <;> simp [val, Alg.le, h.w.1]
      · by_cases l : k + 1 = p.q.cells.length <;> simp [l, val, Alg.le, f1]
      · by_cases l : k + 1 = p.q.cells.length
        · have : p.q.hd.As.getD (p.q.cells.length - 1) (zero o) = (c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)).cell (val o) P := by
            rw [show p.q.cells.length - 1 = k by omega]; exact hA
          simp only [l, beq_self_eq_true, if_true, Note.cm, atFee, Plan.change, this, Option.getD_some,
            sub_fee (Nat.le_trans hfee (UInt64.le_iff_toNat_le.1 h.w.1))]
          simp [val]
        · simp [l]
  · have ms : (witOf o P p an find sig rows k c pv (chunk P all k) ex).2.msg (val o) P ((p.body o P Hs x fee ws).spub o P k) =
        p.q.msg o P := rfl
    simp only [R, hP.on, ms]
    rw [if_pos]; · rfl
    rw [S, ok_append, ms]
    simp only [Par.ok, hP.on, List.all_cons, List.all_nil, Chk.ok, Bool.false_or, Bool.and_true, Bool.and_eq_true, Hd.spub, witOf, hA]
    refine ⟨⟨by simp [hb]; omega, by simp [hs.1]⟩, ⟨by simp [Link.cell, Cell.link], by simp [val, Alg.le, h.lo], ?_⟩, ?_⟩
    · simp only [val, h.hi, Alg.tt, UInt64.lt_iff_toNat_lt]; simp; omega
    · simpa [Par.ok, hP.on, Chk.ok] using hs.2
end
variable {rg} (h : PlanOk o P p nk all f x1 rg) {an : Anc W} {find hist sig ws}
include h
theorem PlanOk.pos_some {k c pv ex} {l : List (Raw W)} (ok : CellOk o P p all f k c pv) (el : chunk P all k = l.map (Raw.res nk))
    (hb : c.blinds = (chunk P all k).map (·.2.1) ++ ex) {ps e} : c.pos o P p.au e nk (l.map (·.2.2)) find = some ps ↔
      (∀ a ∈ chunk P all k, fnd o P find a = some (paOf o P find a)) ∧ ps = posLs o P p.au (paOf o P find) (chunk P all k) ex := by
  rw [pos_eq o P h.on _ _ _ _ _ ex _ (el ▸ ok.acts) (el ▸ hb) fun a m => ok.rho.1 ▸ h.item a (chunk_sub P all k (el ▸ m)),
    Option.map_eq_some_iff, ← el]
  simp only [mapM_some _ (fun a => mkPos o P p.au a []), Option.getD_map, Option.isSome_map]
  have : ∀ a, (fnd o P find a).isSome = true ↔ fnd o P find a = some (paOf o P find a) := fun a => by
    unfold paOf; cases fnd o P find a <;> simp
  simp only [this]
  exact ⟨fun ⟨_, ⟨a, b⟩, e⟩ => ⟨a, by rw [← e, b]; rfl⟩, fun ⟨a, b⟩ => ⟨_, ⟨a, rfl⟩, b.symm⟩⟩
theorem PlanOk.wits_inv (e : p.wits o P nk an find hist sig = some ws) : ws.length = p.q.cells.length ∧
    ∀ (k : Nat) w, ws[k]? = some w → ∃ c pv ex rows, p.q.cells[k]? = some c ∧ (p.prev :: p.lks o P)[k]? = some pv ∧
      c.blinds = (chunk P all k).map (·.2.1) ++ ex ∧ ex.length = P.C - (chunk P all k).length ∧
      (∀ a ∈ chunk P all k, fnd o P find a = some (paOf o P find a)) ∧
      hist (psOf o P p.au find (chunk P all k) ex) = some rows ∧ w = witOf o P p an find sig rows k c pv (chunk P all k) ex := by
  obtain ⟨l, e⟩ := mapM_idx e
  refine ⟨by rw [l]; simp [h.lenHx], fun k w m => ?_⟩
  obtain ⟨y, hy, e⟩ := e k w m
  obtain ⟨c, pv, rw, hc, hp, el, rfl⟩ := h.zip hy
  have ok := h.cell k c pv hc hp
  obtain ⟨ex, hb, hl⟩ := ok.blinds
  obtain ⟨ps, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rows, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨fa, rfl⟩ := (h.pos_some ok el hb).1 e1
  rw [posL_key] at e2
  refine ⟨c, pv, ex, rows, hc, hp, hb, hl, fa, e2, ?_⟩
  cases e
  have cu : (k == 0 && p.q.hd.coin != 0 && p.dr.gr == p.q.hd.u o) = (k == 0 && p.q.hd.coin != 0) := by
    cases q : p.q.hd.coin != 0 <;> simp [h.cu, q]
  simp only [witOf, cu, el, List.any_map, h.nw, Bool.and_true]; rfl
/-- the witnesses exist when every leaf is found and every cell's history is answered -/
theorem PlanOk.wits_some (hf : ∀ a ∈ all, (fnd o P find a).isSome = true)
    (hh : ∀ k ex, k < p.q.cells.length → ex.length = P.C - (chunk P all k).length →
      (hist (psOf o P p.au find (chunk P all k) ex)).isSome = true) : (p.wits o P nk an find hist sig).isSome = true := by
  refine mapM_isSome fun y m => ?_
  obtain ⟨k, hy⟩ := List.getElem?_of_mem m
  obtain ⟨c, pv, rw, hc, hp, el, rfl⟩ := h.zip hy
  have ok := h.cell k c pv hc hp
  obtain ⟨ex, hb, hl⟩ := ok.blinds
  have e1 := (h.pos_some (find := find) (e := .ofNat (P.x an.n)) ok el hb).2 ⟨fun a m => by
    have := hf a (chunk_sub P all k m); unfold paOf; cases q : fnd o P find a <;> simp_all, rfl⟩
  obtain ⟨rows, e2⟩ := Option.isSome_iff_exists.1 (hh k ex (List.getElem?_eq_some_iff.1 hc).1 hl)
  unfold psOf at e2
  simp only [e1, Option.bind_eq_bind, Option.bind_some, posL_key, e2]; rfl
/-- the body shows, action by action, (nf_x, nf_(x+1)) or (cm, psi) -/
theorem PlanOk.pairs (hP : P.Ok) (e : p.wits o P nk an find hist sig = some ws) (x fee) :
    (p.body o P Hs x fee ws).pairs = all.map (Item.pair o P Hs p.au (.ofNat (P.x an.n))) := by
  obtain ⟨l, e⟩ := h.wits_inv e
  show List.take _ _ = _
  rw [h.n.1, List.flatMap_def, ← List.length_map (Item.pair o P Hs p.au (.ofNat (P.x an.n)))]
  refine take_flatten P _ _ (by simpa [l, h.len] using cells_ge hP.C.1 _) fun k t m => ?_
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ m)
  obtain ⟨c, pv, ex, rows, hc, hp, hb, hl, fa, _, rfl⟩ := e k w hw
  have ok := h.cell k c pv hc hp
  refine ⟨ex.map fun b => ((idle o P p.au b).g0 (val o) P Hs (p.rho o) (.ofNat (P.x an.n)),
    (idle o P p.au b).g1 (val o) P Hs (p.rho o) (.ofNat (P.x an.n))), ?_, ?_⟩
  · simp only [witOf, posLs, List.map_append, List.map_map, chunk_map, ok.rho.1]
    congr 1
    exact List.map_congr_left fun a m => mkPos_g Hs hP.on (h.item a (chunk_sub P all k m)) _ _
  · intro q
    have : ex = [] := List.eq_nil_of_length_eq_zero (by rw [chunk_map, List.length_map] at q; omega)
    rw [this]; rfl
theorem PlanOk.acts (hP : P.Ok) (sp : Bool) : p.q.acts sp = (all.filter (·.1.sp == sp)).map (·.1.nt) := by
  rw [SReq.acts, h.flat hP, List.filter_map, List.map_map,
    List.filter_congr (q := (·.1.sp == sp)) fun a m => by simp [(h.item a m).nv]]; rfl
theorem PlanOk.outs (hP : P.Ok) : p.outs.Perm ((all.filter (!·.1.sp)).map (·.1.nt)) := by
  unfold Plan.outs; split
  · rw [h.acts hP]; simp
  · next c => exact h.douts.resolve_left (by simpa using c)
theorem PlanOk.shut : PlanOk o P (p.shut o) nk all f x1 rg := ⟨h.toLaid.shut, h.item, .inl rfl, h.tau⟩
theorem PlanOk.vpub_g (hP : P.Ok) (e : p.wits o P nk an find hist sig = some ws) (x fee anc k) {ex : List W}
    (hl : ex.length = P.C - (chunk P all k).length) :
    ((p.body o P Hs x fee ws).vpub o P anc k).g = gL o P Hs p.au (.ofNat (P.x an.n)) (chunk P all k) ex := by
  simp only [Body.vpub, h.pairs hP e, gL]
  have cl := chunk_le P all k
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < P.C
  · have q : (chunk P all k)[i]? = all[k * P.C + i]? := by simp [chunk, List.getElem?_take, c]
    simp only [List.getElem?_map, List.getElem?_range c, Option.map_some, ← q]
    by_cases d : i < (chunk P all k).length
    · rw [List.getElem?_append_left (by simpa using d)]; simp [List.getElem?_eq_getElem d]
    · rw [List.getElem?_append_right (by simpa using d), List.getElem?_eq_none (by omega), List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem PlanOk.link (hP : P.Ok) (e : p.wits o P nk an find hist sig = some ws) (x fee anc) {k : Nat} {c pv ex rows}
    (hc : p.q.cells[k]? = some c) (hp : (p.prev :: p.lks o P)[k]? = some pv)
    (hb : c.blinds = (chunk P all k).map (·.2.1) ++ ex) (hl : ex.length = P.C - (chunk P all k).length) :
    (witOf o P p an find sig rows k c pv (chunk P all k) ex).1.link (val o) P ((p.body o P Hs x fee ws).vpub o P anc k) =
      c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi) := by
  have ok := h.cell k c pv hc hp
  rw [link_eq hP.on (gr := p.dr.gr) (rg := rg) (h.vpub_g hP e x fee anc k hl) rfl
    fun a m => by simpa only [witOf, ok.rho.1] using h.item a (chunk_sub P all k m)]
  have la : (p.body o P Hs x fee ws).As.length = p.q.cells.length := h.lenAs
  have vb : (p.body o P Hs x fee ws).vbal = p.q.hd.vbal := rfl
  simp only [Cell.link, Cell.as, as_eq o P _ c _ ok.acts fun a m => (h.item a (chunk_sub P all k m)).nv]
  simp only [witOf, Body.vpub, la, vb, ok.fee, ok.acts, ok.s, ok.owed, hb, hl, List.length_map]
  congr 1
  · by_cases l : k + 1 = p.q.cells.length <;> simp [l]
  · by_cases l : k + 1 = p.q.cells.length <;> simp [l]
  · cases k with
    | zero => simp [bne]
    | succ k => simp
/-- completeness of V and S; no property of the hash is used -/
theorem PlanOk.wits_R (hP : P.Ok) (e : p.wits o P nk an find hist sig = some ws) {x fee : Nat} (xe : x = P.x an.n)
    (hf : ∀ y q, find y = some q → q.length = P.dI + P.dH ∧ (val o).climb DomainTagNumber.nd y q = an.rt)
    (hh : ∀ k ex rows, k < p.q.cells.length → ex.length = P.C - (chunk P all k).length →
      hist (psOf o P p.au find (chunk P all k) ex) = some rows → rows.map Row.shape = Hs.shape ∧
      P.ok (Hs.chk (val o) an.hr (.ofNat (P.x an.n)) (psOf o P p.au find (chunk P all k) ex) rows) = true)
    (hx : .ofNat (P.x an.n) ≤ x1) (hfee : fee ≤ f.2.2.2.toNat)
    (hs : sig.map Row.shape = Au.shape ∧ P.ok (Au.met (val o) p.au (p.q.msg o P) sig) = true)
    {k : Nat} {w} (m : ws[k]? = some w) (hrg : rg := by trivial) :
    R o P Hs Au (.v ((p.body o P Hs x fee ws).vpub o P (an.word o P) k)) (.v [] w.1) = some [] ∧
    R o P Hs Au (.s ((p.body o P Hs x fee ws).spub o P k)) (.s w.2) =
      some (Au.ports (val o) p.au (p.q.msg o P) sig) := by
  obtain ⟨c, pv, ex, rows, hc, hp, hb, hl, fa, hr, rfl⟩ := (h.wits_inv e).2 k w m
  have ok := h.cell k c pv hc hp
  have cl := chunk_le P all k
  have hg := h.vpub_g (Hs := Hs) hP e x fee (an.word o P) k hl
  have hi : ∀ a ∈ chunk P all k, ItemOk o P p.au (witOf o P p an find sig rows k c pv (chunk P all k) ex).1.rho p.dr.gr a rg :=
    fun a m => by simpa only [witOf, ok.rho.1] using h.item a (chunk_sub P all k m)
  obtain ⟨sh, ck⟩ := hh k ex rows (List.getElem?_eq_some_iff.1 hc).1 hl hr
  refine (h.cell_R (find := find) (rows := rows) hP xe hx hfee hs hc hp hb hl).imp_left fun t => t ?_ (h.link hP e x fee _ hc hp hb hl)
    (clr_eq hP.on hg rfl hi) (pos_cks hP.on hg rfl hi hrg (fun t => by simp [witOf, t]) fa fun y q z => (hf y q z).2)
    ((congrArg (fun t => P.ok (Hs.chk _ _ _ t rows)) (hist_arg (w := (witOf o P p an find sig rows k c pv _ ex).1) hg rfl)).trans ck)
  simp only [VWit.shape, witOf, sh, posLs, Bool.and_eq_true, List.all_append, List.all_map, List.all_eq_true]
  refine ⟨⟨by simp; omega, fun a m => ?_, fun b _ => by simp [idle, noPath, noRow_shape]⟩, by simp⟩
  have := fa a m
  simp only [Function.comp, mkPos_path, beq_iff_eq, Bool.and_eq_true]
  refine ⟨?_, noRow_shape o P⟩
  unfold fnd at this
  split at this
  · exact (hf _ _ this).1
  · rw [← Option.some.inj this]; simp [noPath]
end LedgerRules.ChainCircuits
