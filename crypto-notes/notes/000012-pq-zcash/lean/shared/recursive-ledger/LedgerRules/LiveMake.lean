import LedgerRules.PlanComplete
/-! Build lays out a good plan; when it answers. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)

theorem chunks_eq {α : Type} (c : Nat) (all : List α) : chunks P.C c all = (List.range c).map (chunk P all) := by
  induction c generalizing all with
  | zero => rfl
  | succ c ih =>
    rw [chunks, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [chunk]
    · exact List.map_congr_left fun k _ => (chunk_succ P all k).symm
theorem chunks_map {α β : Type} (g : α → β) (c : Nat) (l : List α) : (chunks P.C c l).map (·.map g) = chunks P.C c (l.map g) := by
  simp [chunks_eq, chunk_map]
theorem insBy_perm {α : Type} (f : α → W) (x : α) (l : List α) : (insBy o f x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y r ih => unfold insBy; split
                   · exact (ih.cons y).trans (.swap ..)
                   · exact .refl _
theorem srt_perm {α : Type} (f : α → W) (l : List α) : (l.foldr (insBy o f) []).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons y r ih => exact (insBy_perm o f y _).trans (ih.cons y)
theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h <;> simp_all <;> omega
def Item.net (a : Item W) : Int := if a.1.sp then a.1.nt.v.toNat else -a.1.nt.v.toNat
theorem run_net (l : List (Item W)) (s : U) :
    ((l.foldl Item.run s).toNat - s.toNat - (l.map Item.net).sum : Int) % 2 ^ 64 = 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a r ih =>
    have := ih (Item.run s a)
    have e : ((Item.run s a).toNat - s.toNat - a.net : Int) % 2 ^ 64 = 0 := by
      have := s.toNat_lt; have := a.1.nt.v.toNat_lt
      unfold Item.run Item.net; split
      · rw [UInt64.toNat_add]; omega
      · rw [UInt64.toNat_sub]; omega
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; omega
section
variable (co : Nat → W) (rho : W) (x1 : U) (f : W × W × U × U)
omit f in
/-- mkCells on items -/
def mkCI (fee : Option (W × W × U × U)) : Nat → U → Bool → List (List (Item W)) → List (Cell W)
  | _, _, _, [] => []
  | j, s, ow, l :: r =>
    let f := if r.isEmpty then fee else none
    let s := l.foldl Item.run s - (f.map (·.2.2.1)).getD 0
    let ow := ow && !l.any (·.2.2.2)
    ⟨l.map (·.1), l.map (·.2.1) ++ (List.range (P.C - l.length)).map (fun i => co (8 * i + 6)), co (8 * j + 5), rho, s, x1, ow, f⟩ ::
      mkCI fee (j + 1) s ow r
theorem mkCells_eq (nk j s ow) (ls : List (List (Raw W))) :
    mkCells P co rho x1 (some f) j s ow ls = mkCI P co rho x1 (some f) j s ow (ls.map (·.map (Raw.res nk))) := by
  induction ls generalizing j s ow with
  | nil => rfl
  | cons l r ih =>
    simp only [mkCells, mkCI, ih, List.map_cons, List.isEmpty_map, List.foldl_map, List.any_map, List.map_map, List.length_map]; rfl
theorem mkCells_length (j s ow ls) : (mkCI P co rho x1 (some f) j s ow ls).length = ls.length := by
  induction ls generalizing j s ow <;> simp [mkCI, *]
theorem mkCells_idx (j s ow ls) (k : Nat) (c) (h : (mkCI P co rho x1 (some f) j s ow ls)[k]? = some c) :
    ∃ l pv, ls[k]? = some l ∧ ((s, ow) :: (mkCI P co rho x1 (some f) j s ow ls).map fun c => (c.s, c.owed))[k]? = some pv ∧
      c.acts = l.map (·.1) ∧ (∃ ex, c.blinds = l.map (·.2.1) ++ ex ∧ ex.length = P.C - l.length) ∧ c.rho = rho ∧
      c.x1 = x1 ∧ c.fee = (if k + 1 = ls.length then some f else none) ∧
      c.s = l.foldl Item.run pv.1 - (if k + 1 = ls.length then f.2.2.1 else 0) ∧ c.owed = (pv.2 && !l.any (·.2.2.2)) := by
  induction ls generalizing j s ow k with
  | nil => cases h
  | cons l r ih =>
    cases k with
    | zero =>
      cases h
      refine ⟨l, _, rfl, rfl, rfl, ⟨_, rfl, by simp⟩, rfl, rfl, ?_, ?_, rfl⟩ <;> cases r <;> simp
    | succ k =>
      obtain ⟨l', pv, a, b, c⟩ := ih _ _ _ k h
      exact ⟨l', pv, a, b, by simpa using c⟩
theorem mkCells_last (j s ow ls c) (h : (mkCI P co rho x1 (some f) j s ow ls).getLast? = some c) :
    c.s = ls.flatten.foldl Item.run s - f.2.2.1 ∧ c.owed = (ow && !ls.flatten.any (·.2.2.2)) := by
  induction ls generalizing j s ow with
  | nil => cases h
  | cons l r ih =>
    cases r with
    | nil => cases h; rw [List.flatten_singleton]; exact ⟨rfl, rfl⟩
    | cons l' r =>
      rw [mkCI, mkCI, List.getLast?_cons_cons, ← mkCI] at h
      have := ih _ _ _ h
      rw [List.flatten_cons, List.foldl_append, List.any_append, this.1, this.2]
      simp [Bool.and_assoc]
end
variable {P} in
theorem lay (hP : P.Ok) (co : Nat → W) (x1 m : U) (f : W × W × U × U) (hd : Hd W) (au tmp : W) (d : Draft W) (all : List (Item W))
    (prev tau cells n) {nk raw} (er : all = raw.map (Raw.res nk)) (hn : n = all.length)
    (hc : cells = mkCI P co (o.H DomainTagNumber.r [d.tr, d.gr]) x1 (some f) 0 (m - hd.vbal) (hd.coin == 0) (chunks P.C (P.cells n) all))
    (hp : (cells.map (·.link o P au 0 (.ofNat cells.length))).getLast? = some prev)
    (n1 : hd.n.toNat = all.length ∧ 0 < all.length ∧ all.length ≤ P.maxN)
    (clr : hd.coin = 0 → all.any (·.2.2.2) = true)
    (cu : (hd.coin != 0) = true → d.gr = hd.u o)
    (bal : ((all.map Item.net).sum - f.2.2.1.toNat - hd.vbal.toNat : Int) % 2 ^ 64 = 0)
    (vbal : hd.vbal ≤ P.MAX ∨ 0 - hd.vbal ≤ P.MAX) (br : hd.branch = P.branch) (w : f.2.2.2 ≤ f.2.2.1 ∧ f.2.2.1 ≤ P.MAX)
    (me : hd.memo.length < 65536 ∧ hd.coin < 2 ^ 256) (li : Life P hd.till x1) :
    Laid o P ⟨d, ⟨{ hd with As := (cells.map (·.link o P au 0 (.ofNat cells.length))).map (·.cell (val o) P) }, 0, cells, [], tau⟩, au, tmp,
      (chunks P.C (P.cells n) raw).map (·.map (·.2.2)), prev, true⟩ nk all f x1 := by
  subst hn
  have len : cells.length = P.cells all.length := by rw [hc, mkCells_length, chunks_eq]; simp
  have lk : ∀ a b e, Plan.lks o P ⟨d, ⟨a, 0, cells, [], tau⟩, au, tmp, b, e, true⟩ = cells.map (·.link o P au 0 (.ofNat cells.length)) := by
    intros; simp [Plan.lks, SReq.hi]
  have fl : (chunks P.C (P.cells all.length) all).flatten = all := flatten_chunks P _ _
    (by simpa [chunks_eq] using cells_ge hP.C.1 _) fun k l e => by
      rw [chunks_eq] at e; obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ e)
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a; simp at a; rw [a]
  obtain ⟨cl, hl, rfl⟩ := Option.map_eq_some_iff.1 (List.getLast?_map ▸ hp)
  have last := mkCells_last P _ _ _ _ _ _ _ _ _ (hc ▸ hl)
  rw [fl] at last
  have idx := fun (k : Nat) c (h : cells[k]? = some c) => mkCells_idx P _ _ _ _ _ _ _ _ k c (hc ▸ h)
  have rh : ∀ c ∈ cells, c.rho = o.H DomainTagNumber.r [d.tr, d.gr] ∧ c.x1 = x1 := fun c m => by
    obtain ⟨k, h⟩ := List.getElem?_of_mem m
    obtain ⟨_, _, _, _, _, _, a, b, _⟩ := idx k c h; exact ⟨a, b⟩
  have ring : cl.s = m := by
    have := run_net all (m - hd.vbal)
    have := m.toNat_lt; have := hd.vbal.toNat_lt; have := f.2.2.1.toNat_lt; have := (all.foldl Item.run (m - hd.vbal)).toNat_lt
    rw [last.1, ← UInt64.toNat_inj]; simp only [UInt64.toNat_sub] at *; omega
  refine ⟨rfl, rfl, n1, len, ⟨raw, er, by simp [chunks_eq, len]⟩, by rw [lk], by rw [lk]; exact hp, fun k c pv h g => ?_, ?_, cu,
    vbal, br, w, fun c m => (rh c m).2, hP.on, rfl, me, li⟩
  · obtain ⟨l, pw, a, b, c1, c2, c3, _, c4, c5, c6⟩ := idx k c h
    have kl := (List.getElem?_eq_some_iff.1 h).1
    rw [chunks_eq] at a c4 c5
    simp only [List.length_map, List.length_range, ← len, List.getElem?_map, List.getElem?_range kl, Option.map_some,
      Option.some.injEq] at a c4 c5
    subst a
    rw [lk] at g; rw [← hc] at b
    cases k with
    | zero =>
      cases g; cases b
      exact ⟨c1, c2, ⟨c3, (rh _ (List.mem_of_getLast? hl)).1⟩, c4, by rw [c5, ← ring]; rfl, c6⟩
    | succ k =>
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ (show (cells.map _)[k]? = some pv from g))
      have b : (cells.map fun c => (c.s, c.owed))[k]? = some pw := b
      simp only [List.getElem?_map, hd', Option.map_some, Option.some.injEq] at b
      subst b
      exact ⟨c1, c2, ⟨c3, (rh _ (List.mem_of_getElem? hd')).1⟩, c4, by rw [c5]; simp [Cell.link], c6⟩
  · show cl.owed = false
    rw [last.2]; by_cases z : hd.coin = 0 <;> simp [z, clr]

theorem zipIdx_fst {α β : Type} (g : α → β) (l : List α) (k) : (l.zipIdx k).map (fun y => g y.1) = l.map g := by
  induction l generalizing k <;> simp [*]
theorem filterMap_ite {α β : Type} (l : List α) (F : α → Option β) (c : α → Bool) (g : α → β)
    (h : ∀ a ∈ l, F a = if c a then some (g a) else none) : l.filterMap F = (l.filter c).map g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.filterMap_cons, h a (.head _), List.filter_cons, ih fun b m => h b (.tail _ m)]
    cases c a <;> rfl
theorem range_join {α : Type} (L : List (Option α)) : ((List.range L.length).filterMap fun i => (L[i]?).join) = L.filterMap id := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons, List.filterMap_map, ← ih]; rfl
theorem filter_tf {α : Type} (l : List α) : l.filter (fun _ => true) = l ∧ l.filter (fun _ => false) = [] := by
  induction l <;> simp [*]
theorem mem_zip1 {α : Type} {l : List α} {y} (m : y ∈ l.zipIdx) : y.1 ∈ l := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m)
def sumO (l : List (W × Nat × W)) : Int := (l.map fun y => (y.2.1 : Int)).sum
theorem sumO_filter (l : List (W × Nat × W)) (p) : 0 ≤ sumO (l.filter p) ∧ sumO (l.filter p) ≤ sumO l := by
  induction l with
  | nil => simp [sumO]
  | cons a r ih => unfold sumO at *; rw [List.filter_cons]; split <;> simp <;> omega
theorem sumO_mem {l : List (W × Nat × W)} {y} (m : y ∈ l) : y.2.1 ≤ sumO l := by
  induction l with
  | nil => cases m
  | cons a r ih =>
    have := sumO_filter r fun _ => true
    unfold sumO at *; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := ih m; omega
theorem ofInt_toNat (z : Int) : ((ofInt z).toNat : Int) = z % 2 ^ 64 := by unfold ofInt; simp; omega
theorem sum_neg {α : Type} (l : List α) (g : α → Int) : (l.map fun a => -g a).sum = -(l.map g).sum := by
  induction l <;> simp [*]; omega

/-! Closing a draft. -/
def Draft.items (d : Draft W) (nk : Nat → W) : List (Item W) := (d.acts.filterMap id).map (Raw.res nk)
def Draft.all (d : Draft W) (nk : Nat → W) (ord : List Nat) : List (Item W) := (ord.filterMap fun i => (d.acts[i]?).join).map (Raw.res nk)
def coin2 (ck y : W) (i : Nat) : W := o.H DomainTagNumber.co [ck, y, (val o).n (.ofNat i)]
def Draft.co (d : Draft W) (ord : List Nat) : Nat → W := coin2 o d.ck (o.H DomainTagNumber.dig (d.rc.getD d.ck :: ord.map fun i : Nat => o.num i))
def Draft.fee (d : Draft W) (ord : List Nat) : W × W × U × U := (d.chg, d.rc.getD (d.co o ord 0), d.w, d.cap)
structure DraftL (d : Draft W) (nk : Nat → W) : Prop where
  n : d.hd.n.toNat = (d.items nk).length ∧ 0 < (d.items nk).length ∧ (d.items nk).length ≤ P.maxN
  clr : d.hd.coin = 0 → (d.items nk).any (·.2.2.2) = true
  cu : (d.hd.coin != 0) = true → d.gr = d.hd.u o
  bal : (((d.items nk).map Item.net).sum - d.w.toNat - d.hd.vbal.toNat : Int) % 2 ^ 64 = 0
  vbal : d.hd.vbal ≤ P.MAX ∨ 0 - d.hd.vbal ≤ P.MAX
  br : d.hd.branch = P.branch
  rho : d.rho = o.H DomainTagNumber.r [d.tr, d.gr]
  w : d.cap ≤ d.w ∧ d.w ≤ P.MAX
  memo : d.hd.memo.length < 65536 ∧ d.hd.coin < 2 ^ 256
  life : Life P d.hd.till d.x1
structure DraftOk (d : Draft W) (nk : Nat → W) (rg : Prop := True) : Prop extends DraftL o P d nk where
  item : ∀ a ∈ d.items nk, ItemOk o P d.au (o.H DomainTagNumber.r [d.tr, d.gr]) d.gr a rg
section
variable {o P Au} {d : Draft W} {rg : Prop} {low : W → U} {ord : List Nat} {nk : Nat → W}
theorem Draft.all_perm (h : ord.Perm (List.range d.acts.length)) : (d.all nk ord).Perm (d.items nk) :=
  ((h.filterMap _).trans (.of_eq (range_join _))).map _
theorem DraftOk.outs (h : DraftOk o P d nk rg) : d.outs = ((d.items nk).filter (!·.1.sp)).map (·.1.nt) := by
  rw [← filterMap_ite (d.items nk) (fun y => if y.1.sp || y.1.vr.isSome then none else some y.1.nt) _ _ fun a m => by
    rw [(h.item a m).nv]; cases a.1.sp <;> rfl, Draft.items, List.filterMap_map, List.filterMap_filterMap]; rfl
theorem close_laid (hP : P.Ok) (h : DraftL o P d nk) {p} (c : d.close o P Au low ord = some p) :
    Laid o P p nk (d.all nk ord) (d.fee o ord) d.x1 ∧ p.dr = { d with hd.memo := [] } ∧ (d.all nk ord).Perm (d.items nk) ∧
    p.q.hd = { d.hd with As := p.q.hd.As } ∧ p.tmp = d.co o ord 2 ∧ p.au = p.q.tau.getD d.au ∧
    p.q.tau = if (d.all nk ord).all (fun y => y.1.vr.isNone && !y.1.sp) then some (Au.au o p.tmp) else none := by
  unfold Draft.close at c
  obtain ⟨_, g, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨prev, hp, c⟩ := Option.bind_eq_some_iff.1 c
  have pm : (d.all nk ord).Perm (d.items nk) := Draft.all_perm (by simpa [guard, List.isPerm_iff] using g)
  have ln := pm.length_eq
  cases c
  exact ⟨lay o hP (d.co o ord) d.x1 (low (d.co o ord 1)) _ d.hd _ (d.co o ord 2) { d with hd.memo := [] } _ prev _ _ _
    rfl (h.n.1.trans ln.symm) ((mkCells_eq P _ d.rho _ _ nk ..).trans (by rw [chunks_map, h.rho]; rfl)) hp (ln ▸ h.n)
    (fun z => pm.any_eq ▸ h.clr z) h.cu (perm_sum (pm.map _) ▸ h.bal) h.vbal h.br h.w h.memo h.life, rfl, pm, rfl, rfl, rfl,
    by simp only [Draft.all, List.all_map]; rfl⟩
theorem close_ok (hP : P.Ok) (h : DraftOk o P d nk rg) {p} (c : d.close o P Au low ord = some p) :
    PlanOk o P p nk (d.all nk ord) (d.fee o ord) d.x1 rg ∧ p.dr = { d with hd.memo := [] } ∧ (d.all nk ord).Perm (d.items nk) ∧
    p.q.hd = { d.hd with As := p.q.hd.As } ∧ p.tmp = d.co o ord 2 ∧
    (((∃ a ∈ d.items nk, a.1.sp = true) ∧ p.q.tau = none ∧ p.au = d.au) ∨
      ((∀ a ∈ d.items nk, a.1.sp = false) ∧ p.q.tau = some p.au ∧ p.au = Au.au o p.tmp)) := by
  obtain ⟨l, dr, pm, hd, tm, au, ta⟩ := close_laid hP h.toDraftL c
  have key : ∀ (ha : p.au = d.au ∨ ∀ a ∈ d.all nk ord, a.1.sp = false) ta, PlanOk o P p nk (d.all nk ord) (d.fee o ord) d.x1 rg :=
    fun ha ta => ⟨l, fun a m => by
      have k := h.item a (pm.mem_iff.1 m)
      rw [Plan.rho, dr]; exact ⟨k.v, fun s => ha.elim (· ▸ k.pk s) fun q => absurd (q a m) (by simp [s]), k.psi, k.clr, k.nv⟩,
      .inr (by rw [dr]; exact (show d.outs.Perm _ from h.outs ▸ ((pm.filter _).map _).symm)), ta⟩
  split at ta
  · next t =>
    have s : ∀ a ∈ d.all nk ord, a.1.sp = false := fun a m => by have := List.all_eq_true.1 t a m; simp at this; exact this.2
    rw [ta] at au; have au : p.au = Au.au o p.tmp := au
    exact ⟨key (.inr s) (.inr ⟨au ▸ ta, s⟩), dr, pm, hd, tm, .inr ⟨fun a m => s a (pm.mem_iff.2 m), au ▸ ta, au⟩⟩
  · next t =>
    have s : ∃ a ∈ d.items nk, a.1.sp = true := Classical.byContradiction fun q => t (List.all_eq_true.2 fun a m => by
      have m := pm.mem_iff.1 m
      rw [(h.item a m).nv]; cases e : a.1.sp; rfl; exact (q ⟨a, m, e⟩).elim)
    rw [ta] at au
    exact ⟨key (.inl au) (.inl ta), dr, pm, hd, tm, .inl ⟨s, ta, au⟩⟩
/-- close answers for every permutation -/
theorem close_some (hP : P.Ok) (n : 0 < d.hd.n.toNat) (g : ord.Perm (List.range d.acts.length)) :
    (d.close o P Au low ord).isSome = true := by
  have := (cells_le hP.C.1 _).2 n
  simp only [Draft.close, guard, List.isPerm_iff.2 g, if_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [Option.isSome_bind, Option.any_eq_true]
  refine ⟨_, List.getLast?_eq_some_getLast ?_, rfl⟩
  rw [← List.length_pos_iff]; simpa [mkCells_eq P _ _ _ _ fun _ => d.ck, mkCells_length, chunks_eq] using this
theorem shuffle_perm : (d.shuffle o).Perm (List.range d.acts.length) := srt_perm o _ _
end

/-! The parts of draft, named. -/
section
variable (low : W → U) (live : W → Bool) (ks : Acct → PK W) (nk : Nat → W) (x : Nat) (q : Req (Note W) W) (z : W)
abbrev VActs (W : Type) := List (W × Row W U Bool)
def bCk (vs : VActs W := []) (lane : W := zero o) : W := o.H DomainTagNumber.ck [(ks (0, 0)).hk, z, o.H DomainTagNumber.dig (parW o P ++
  o.H DomainTagNumber.dig ((ks (0, 0)).au :: lane :: vs.map fun y => P.vt.a (val o) y.1 y.2) :: o.H DomainTagNumber.mm q.memo :: q.chg ::
  o.num q.ext.coin :: (val o).pk (ofInt q.pub) (.ofNat q.cap) (.ofNat x) (.ofNat q.ext.till) :: (val o).n (.ofNat q.ins.length) ::
  q.ins.map (·.2.cm o) ++ q.outs.flatMap fun y => [y.1, o.num y.2.1, y.2.2])]
def coin (ck : W) (i : Nat) : W := o.H DomainTagNumber.co [ck, (val o).n (.ofNat i)]
def bTot : Int := sumV (q.ins.map (·.2)) - q.pub
def bFold (y : W × Nat × W) : Bool :=
  P.own && bTot q ≤ P.MAX.toNat && y.1 == q.chg && !(q.ins.isEmpty && q.outs.all (·.1 == q.chg))
def bOuts : List (W × Nat × W) := q.outs.filter (!bFold P q ·)
def bW : Int := bTot q - sumO (bOuts P q)
def bN : Nat := q.ins.length + (bOuts P q).length
def bGuard (k : Nat) : Bool := q.cap + sumO q.outs == bTot q && bW P q ≤ P.MAX.toNat && q.pub.natAbs ≤ P.MAX.toNat &&
  0 < bN P q + k && q.ins.length + q.outs.length + k ≤ P.maxN && (bOuts P q).all (·.2.1 ≤ P.MAX.toNat) && (q.ins.map (·.2.cm o)).Nodup &&
  q.ins.all (fun y => live ((ks y.1).mkk o P y.2)) &&
  x + P.win.toNat + 1 < UInt64.size && q.ext.coin < 2 ^ 256 && q.ext.till < 2 ^ 32 && q.memo.length ≤ 32768
def bHd (k : Nat) (lane : W) : Hd W := ⟨.ofNat (bN P q + k), [], ofInt q.pub, P.branch, .ofNat q.ext.till, q.ext.coin, lane, q.memo⟩
def bX1 (t : Nat) : U := if P.win = 0 ∨ UInt64.ofNat t ≠ 0 then 0 - 1 else .ofNat x + P.win
theorem life_x1 {P : Par} {x t} (h : x + P.win.toNat + 1 < 2 ^ 64) : Life P (.ofNat t) (bX1 P x t) := by
  unfold bX1; split
  · next c => exact c.imp_right .inl
  · refine .inr (.inr fun e => ?_)
    have := congrArg UInt64.toNat e; rw [show (0 - 1 : U).toNat = 2 ^ 64 - 1 by decide] at this
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at this; omega
def bLeast : Option W := q.ins.head?.map (·.2.cm o)
def bGr : Option W := if q.ext.coin = 0 then bLeast o q else some ((bHd P q 0 (zero o)).u o)
variable (co : Nat → W) (gr : W)
def bSp (y : (Acct × Note W) × Nat) : Raw W :=
  (⟨true, y.1.2, co (4 * y.2 + 4), none⟩, (ks y.1.1).bl, zero o, y.1.1.2, q.ext.coin == 0 && y.1.2.cm o == gr)
def bPsi (i : Nat) : W := u (val o) P .i_psi (o.H DomainTagNumber.pad [u (val o) P .i_pad_rho (o.H DomainTagNumber.r [co 0, gr]), co (4 * i + 2)])
def bOu (y : (W × Nat × W) × Nat) : Raw W :=
  (⟨false, ⟨y.1.1, bPsi o P co gr y.2, o.H DomainTagNumber.rcm [y.1.2.2, bPsi o P co gr y.2], .ofNat y.1.2.1⟩, co (4 * y.2 + 1), none⟩,
    co (4 * y.2 + 3), co (4 * y.2 + 2), 0, false)
def bO : List (Option (Raw W)) := q.outs.zipIdx.map fun y => if bFold P q y.1 then none else some (bOu o P co gr y)
def bVt (y : W × Row W U Bool) : Raw W := (⟨false, ⟨zero o, zero o, zero o, 0⟩, zero o, some y.2⟩, y.1, zero o, 0, false)
def bDraft (vs : VActs W) (lane ck gr : W) : Draft W :=
  ⟨bHd P q vs.length lane, (q.ins.zipIdx.map fun y => some (bSp o ks q (coin o ck) gr y)) ++ bO o P q (coin o ck) gr ++
    vs.map (some <| bVt o ·), ck, (ks (0, 0)).au, coin o ck 0, gr, o.H DomainTagNumber.r [coin o ck 0, gr], q.chg, ofInt (bW P q), .ofNat q.cap,
    bX1 P x q.ext.till, none⟩
theorem draft_eq (vs lane) : draft o P live ks x q z vs none lane =
    if bGuard o P live ks x q vs.length then (bGr o P q).map (bDraft o P ks x q vs lane (bCk o P ks x q z vs lane)) else none := by
  let jp : W → Option (Draft W) := fun gr => pure (bDraft o P ks x q vs lane (bCk o P ks x q z vs lane) gr)
  show (guard (bGuard o P live ks x q vs.length = true) >>= fun _ => if q.ext.coin = 0 then
    bLeast o q >>= jp else some ((bHd P q 0 (zero o)).u o) >>= jp) = _
  rw [bGr]
  cases bGuard o P live ks x q vs.length
  · rfl
  · simp only [guard, if_true]; split
    · cases bLeast o q <;> rfl
    · rfl
def bKept : List ((W × Nat × W) × Nat) := q.outs.zipIdx.filter (!bFold P q ·.1)
theorem bO_map {β : Type} (g : Raw W → β) : (bO o P q co gr).filterMap (·.map g) = (bKept P q).map fun y => g (bOu o P co gr y) := by
  rw [bO, List.filterMap_map]
  exact filterMap_ite _ _ _ _ fun y _ => by simp only [Function.comp]; cases bFold P q y.1 <;> rfl
theorem bKept_fst : (bKept P q).map (·.1) = bOuts P q := by
  have := List.filter_map (f := Prod.fst) (p := (!bFold P q ·)) (l := q.outs.zipIdx)
  rw [List.zipIdx_map_fst] at this; exact this.symm
def iSp (y : (Acct × Note W) × Nat) : Item W := (bSp o ks q co gr y).res nk
def iOu (y : (W × Nat × W) × Nat) : Item W := (bOu o P co gr y).res nk
def bReal : List (Item W) := q.ins.zipIdx.map (iSp o ks nk q co gr) ++ (bKept P q).map (iOu o P nk co gr)
theorem bItems (vs lane ck) : (bDraft o P ks x q vs lane ck gr).items nk =
    bReal o P ks nk q (coin o ck) gr ++ vs.map fun y => (bVt o y).res nk := by
  have e := bO_map o P q (coin o ck) gr id
  simp only [Option.map_id, id] at e
  rw [Draft.items, bDraft, List.filterMap_append, List.filterMap_append, List.filterMap_map, List.filterMap_map, List.map_append,
    List.map_append, bReal]
  congr 1
  · congr 1
    · exact (congrArg _ (congrFun List.filterMap_eq_map' _)).trans List.map_map
    · exact (congrArg _ e).trans List.map_map
  · exact (congrArg _ (congrFun List.filterMap_eq_map' _)).trans List.map_map
/-- what the request says of actions all under account au, head hd, fee slot f, coin key ck, root gr -/
structure Asked (ck au gr : W) (hd : Hd W) (all : List (Item W)) (f : W × W × U × U) : Prop where
  ins : ((all.filter (·.1.sp)).map fun a => (a.1.nt, a.key o P au)).Perm (q.ins.map fun y => (y.2, (ks y.1).mkk o P y.2))
  outs : ((all.filter (!·.1.sp)).map fun a => (a.1.nt.pk, a.1.nt.v.toNat)).Perm ((bOuts P q).map fun y => (y.1, y.2.1))
  salt : ∃ l : List Nat, l.Sublist (List.range q.outs.length) ∧
    ((all.filter (!·.1.sp)).map (·.2.2.1)).Perm (l.map fun i => coin o ck (4 * i + 2))
  root : hd.coin = 0 → ∃ y ∈ q.ins, gr = y.2.cm o
  hd : toInt hd.vbal = q.pub ∧ hd.memo = q.memo ∧ hd.coin = q.ext.coin ∧ hd.till.toNat = q.ext.till
  fee : f.1 = q.chg ∧ f.2.2.2.toNat = q.cap ∧ f.2.2.1.toNat = sumV (q.ins.map (·.2)) - sumO (bOuts P q) - q.pub
  bal : q.cap + sumO q.outs + q.pub = sumV (q.ins.map (·.2))
  nodup : (q.ins.map (·.2.cm o)).Nodup
  win : x + P.win.toNat + 1 < 2 ^ 64
  size : all.length ≤ q.ins.length + q.outs.length ∧ q.ins.length + q.outs.length ≤ P.maxN
/-- what draft makes of a request -/
structure Drafted (d : Draft W) (rg : Prop := True) : Prop extends Asked o P ks x q d.ck d.au d.gr d.hd (d.items nk) (d.fee o []) where
  ok : DraftOk o P d nk rg
  au : d.au = (ks (0, 0)).au ∧ d.x1 = bX1 P x q.ext.till
/-- what draft and close make of a request; ck is the draft's coin key -/
structure Built (ck : W) (p : Plan W) (all : List (Item W)) (f : W × W × U × U) (rg : Prop := True) : Prop
    extends Asked o P ks x q ck p.au p.dr.gr p.q.hd all f where
  ok : PlanOk o P p nk all f (bX1 P x q.ext.till) rg
  au : (q.ins ≠ [] ∧ p.q.tau = none ∧ p.au = (ks (0, 0)).au) ∨
    (q.ins = [] ∧ p.q.tau = some p.au ∧ p.au = Au.au o p.tmp ∧ ∃ y, p.tmp = coin2 o ck y 2)
variable {o P Au low live ks nk x q z}
/-- the keys of the inputs are those that the prover is given -/
abbrev Keyed (o : Ops W) (P : Par) (ks : Acct → PK W) (nk : Nat → W) (q : Req (Note W) W) : Prop :=
  ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P ∧ (ks y.1).au = (ks (0, 0)).au ∧ nk y.1.2 = (ks y.1).nk
theorem draft_gen (hP : P.Ok) {d vs lane} {rg : Prop} (h : draft o P live ks x q z vs none lane = some d)
    (hi : Keyed o P ks nk q) (hv : rg → ∀ y ∈ q.ins, y.2.v ≤ P.MAX) :
    ∃ l, d.items nk = l ++ vs.map (fun y => (bVt o y).res nk) ∧ Asked o P ks x q d.ck d.au d.gr d.hd l (d.fee o []) ∧ DraftL o P d nk ∧
      (∀ a ∈ l, ItemOk o P d.au (o.H DomainTagNumber.r [d.tr, d.gr]) d.gr a rg) ∧ d.au = (ks (0, 0)).au ∧ d.x1 = bX1 P x q.ext.till := by
  rw [draft_eq] at h
  split at h
  case isFalse => cases h
  next g =>
  obtain ⟨gr, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  generalize bCk o P ks x q z vs lane = ck
  have pi := bItems o P ks nk x q gr vs lane ck
  generalize hco : coin o ck = co at pi
  generalize pm : bReal o P ks nk q co gr = l at pi
  replace pm : l = q.ins.zipIdx.map (iSp o ks nk q co gr) ++ (bKept P q).map (iOu o P nk co gr) := pm.symm
  simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, UInt64.size] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g0⟩, g4⟩, g5⟩, g6⟩, gl⟩, g7⟩, g8⟩, g9⟩, gm⟩ := g
  have mx : 2 * P.MAX.toNat < 2 ^ 64 := by have := hP.sum.1; rw [Nat.add_mul] at this; omega
  have s1 : l.filter (·.1.sp) = q.ins.zipIdx.map (iSp o ks nk q co gr) := by
    simp [pm, List.filter_map, Function.comp_def, iSp, iOu, Raw.res, bSp, bOu, filter_tf]
  have s2 : l.filter (!·.1.sp) = (bKept P q).map (iOu o P nk co gr) := by
    simp [pm, List.filter_map, Function.comp_def, iSp, iOu, Raw.res, bSp, bOu, filter_tf]
  have ln : l.length = bN P q := by rw [pm, bN, ← bKept_fst]; simp
  have so : sumO (bOuts P q) ≤ sumO q.outs := (sumO_filter _ _).2
  have kv : ∀ y ∈ bKept P q, (UInt64.ofNat y.1.2.1).toNat = y.1.2.1 ∧ y.1.2.1 ≤ P.MAX.toNat := fun y m => by
    have := g5 y.1 (bKept_fst P q ▸ List.mem_map_of_mem m); simp; omega
  have ov : ∀ {β : Type} (g : W → Nat → β), (((bKept P q).map (iOu o P nk co gr)).map (·.1.nt)).map (fun a => g a.pk a.v.toNat) =
      (bOuts P q).map fun y => g y.1 y.2.1 := fun g => by
    rw [← bKept_fst, List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun y m => by simp only [Function.comp, iOu, Raw.res, bOu, (kv y m).1]
  have sv : sumV (((bKept P q).map (iOu o P nk co gr)).map (·.1.nt)) = sumO (bOuts P q) := congrArg List.sum (ov fun _ v => (v : Int))
  have wv := ofInt_toNat (bW P q); have pv := ofInt_toNat q.pub
  have cv : (UInt64.ofNat q.cap).toNat = q.cap := by unfold bW at g2; simp; omega
  have net : (l.map Item.net).sum = sumV (q.ins.map (·.2)) - sumO (bOuts P q) := by
    rw [pm, List.map_append, List.sum_append, ← sv, sumV, sumV, List.map_map, List.map_map, List.map_map, List.map_map, List.map_map,
      ← zipIdx_fst _ q.ins 0, Int.sub_eq_add_neg, ← sum_neg]; rfl
  have au : ∀ y ∈ q.ins, (ks (0, 0)).au = (ks y.1).au := fun y m => (hi y m).2.1.symm
  have nk' : bN P q ≤ q.ins.length + q.outs.length := Nat.add_le_add_left (List.length_filter_le _ _) _
  have rt : q.ext.coin = 0 → ∃ y ∈ q.ins, gr = y.2.cm o := fun c => by
    rw [bGr, if_pos c] at hg
    obtain ⟨y, m, e⟩ := Option.map_eq_some_iff.1 hg
    exact ⟨y, List.mem_of_head? m, e.symm⟩
  have ok : DraftL o P (bDraft o P ks x q vs lane ck gr) nk := by
    refine ⟨?_, fun c => ?_, fun c => ?_, ?_, ?_, rfl, rfl, ?_, ⟨Nat.lt_of_le_of_lt gm (by decide), g8⟩, life_x1 g7⟩
    · have := hP.sum.2
      rw [pi, List.length_append, List.length_map, ln]; simp only [bDraft, bHd, UInt64.toNat_ofNat']; omega
    · obtain ⟨y, m, r⟩ := rt c
      obtain ⟨i, e⟩ := List.getElem?_of_mem m
      have c : q.ext.coin = 0 := c
      exact List.any_eq_true.2 ⟨_, pi ▸ List.mem_append_left _ (pm ▸ List.mem_append_left _
        (List.mem_map_of_mem (a := (y, i)) (List.mem_zipIdx_iff_getElem?.2 e))), by simp [iSp, Raw.res, bSp, c, r]⟩
    · have c : (q.ext.coin != 0) = true := c
      rw [bGr, if_neg (by simpa using c)] at hg; exact (Option.some.inj hg).symm
    · show (_ - (ofInt _).toNat - (ofInt _).toNat : Int) % _ = 0
      have : ∀ vs : VActs W, ((vs.map fun y => (bVt o y).res nk).map Item.net).sum = 0 := fun vs => by
        induction vs with
        | nil => rfl
        | cons _ _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih]; rfl
      rw [pi, List.map_append, List.sum_append, this, net, wv, pv, bW, bTot]; omega
    · show ofInt q.pub ≤ _ ∨ 0 - ofInt q.pub ≤ _
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_zero]; omega
    · show UInt64.ofNat q.cap ≤ ofInt _ ∧ ofInt _ ≤ _
      simp only [UInt64.le_iff_toNat_le, cv]; unfold bW at *; omega
  refine ⟨l, pi, ⟨.of_eq ?_, .of_eq ?_, ⟨(bKept P q).map (·.2), ?_, .of_eq ?_⟩, rt, ⟨?_, rfl, rfl, ?_⟩, ⟨rfl, cv, ?_⟩,
    by unfold bTot at g1; omega, g6, g7, Nat.le_trans (Nat.le_of_eq ln) nk', by omega⟩, ok, fun a m => ?_, rfl, rfl⟩
  · rw [s1, List.map_map, ← zipIdx_fst _ q.ins 0]
    exact List.map_congr_left fun y m => by
      simp only [Function.comp, bDraft, au _ (mem_zip1 m), PK.mkk, ← (hi _ (mem_zip1 m)).2.2]; rfl
  · rw [s2, ← ov Prod.mk, List.map_map (l := List.map _ _)]; rfl
  · rw [List.range_eq_range', ← List.zipIdx_map_snd]; exact List.filter_sublist.map _
  · rw [s2, ← hco, List.map_map, List.map_map]; rfl
  · show toInt (ofInt q.pub) = _
    unfold toInt; split <;> omega
  · show (UInt64.ofNat _).toNat = _
    simp; omega
  · show ((ofInt _).toNat : Int) = _
    unfold bW bTot at *; omega
  · rcases List.mem_append.1 (pm ▸ m) with m | m <;> obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    · obtain ⟨a, b, c⟩ := hi _ (mem_zip1 my)
      refine ⟨fun r => hv r _ (mem_zip1 my), fun _ => ?_, nofun, fun t => ⟨rfl, ?_⟩, rfl⟩
      · simpa only [PK.pk, u_on o hP.on, PK.hd, iSp, Raw.res, bSp, bDraft, b, c, if_true] using a
      · simp only [iSp, Raw.res, bSp, Bool.and_eq_true, beq_iff_eq] at t; exact t.2.symm
    · have := kv y my
      refine ⟨fun _ => ?_, nofun, fun _ => by simp only [iOu, Raw.res, bOu, bPsi, u_on o hP.on, bDraft, hco]; rfl, nofun, rfl⟩
      rw [UInt64.le_iff_toNat_le]; simp only [iOu, Raw.res, bOu]; omega
theorem draft_ok (hP : P.Ok) {d lane} {rg : Prop} (h : draft o P live ks x q z [] none lane = some d)
    (hi : Keyed o P ks nk q) (hv : rg → ∀ y ∈ q.ins, y.2.v ≤ P.MAX) : Drafted o P ks nk x q d rg := by
  obtain ⟨l, e, a, b, c, u⟩ := draft_gen hP h hi hv
  cases (List.append_nil _).symm.trans e.symm
  exact ⟨a, ⟨b, c⟩, u⟩
theorem Drafted.close (hP : P.Ok) {d ord p rg} (h : Drafted o P ks nk x q d rg) (c : d.close o P Au low ord = some p) :
    Built o P Au ks nk x q d.ck p (d.all nk ord) (d.fee o ord) rg := by
  obtain ⟨ok, dr, pm, hd, tm, au⟩ := close_ok hP h.ok c
  have ln := h.ins.length_eq
  obtain ⟨l, sl, sa⟩ := h.salt
  refine ⟨⟨?_, ((pm.filter _).map _).trans h.outs, ⟨l, sl, ((pm.filter _).map _).trans sa⟩, by rw [hd, dr]; exact h.root, hd ▸ h.hd,
    h.fee, h.bal, h.nodup, h.win, pm.length_eq ▸ h.size⟩, h.au.2 ▸ ok, ?_⟩
  · refine ((pm.filter _).map _).trans (.trans (.of_eq ?_) h.ins)
    rcases au with ⟨_, _, e⟩ | ⟨s, _⟩
    · rw [e]
    · rw [List.filter_eq_nil_iff.2 fun a m => by simp [s a m]]; rfl
  · refine au.imp (fun ⟨⟨a, m, s⟩, t, e⟩ => ⟨fun c => ?_, t, e.trans h.au.1⟩) fun ⟨s, t, e⟩ => ⟨?_, t, e, _, tm⟩
    · have := List.length_pos_of_mem (List.mem_filter (p := (·.1.sp)).2 ⟨m, s⟩); simp only [c, List.length_map, List.length_nil] at ln; omega
    · rw [List.filter_eq_nil_iff.2 fun a m => by simp [s a m]] at ln
      exact List.eq_nil_of_length_eq_zero (by simpa using ln.symm)
theorem Built.shut {ck p all f rg} (h : Built o P Au ks nk x q ck p all f rg) : Built o P Au ks nk x q ck (p.shut o) all f rg :=
  ⟨h.toAsked, h.ok.shut, h.au⟩
/-- a plan holds its draft -/
theorem close_dr {d : Draft W} {ord p} (c : d.close o P Au low ord = some p) : { p.dr with hd.memo := p.q.hd.memo } = d := by
  obtain ⟨_, _, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨_, _, c⟩ := Option.bind_eq_some_iff.1 c
  cases c; rfl
theorem build_ok' (hP : P.Ok) {d ord p lane} {rg : Prop} (h : draft o P live ks x q z [] none lane = some d)
    (c : d.close o P Au low ord = some p)
    (hi : Keyed o P ks nk q) (hv : rg → ∀ y ∈ q.ins, y.2.v ≤ P.MAX) :
    Built o P Au ks nk x q d.ck p (d.all nk ord) (d.fee o ord) rg := (draft_ok hP h hi hv).close hP c
theorem draft_ck {d vs lane} (h : draft o P live ks x q z vs none lane = some d) : d.ck = bCk o P ks x q z vs lane := by
  rw [draft_eq] at h; split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h
/-- with the inputs in range, the plan is in range -/
theorem Built.range {ck p all f} {rg : Prop} (h : Built o P Au ks nk x q ck p all f rg) (r : rg) : Built o P Au ks nk x q ck p all f :=
  ⟨h.toAsked, { h.ok with item := fun a m => { h.ok.item a m with v := fun _ => (h.ok.item a m).v r } }, h.au⟩
/-- a draft closes under every permutation of its actions -/
theorem draft_close (hP : P.Ok) {d vs lane} (h : draft o P live ks x q z vs none lane = some d) :
    d.acts.length = q.ins.length + q.outs.length + vs.length ∧
    ∀ ord, ord.Perm (List.range d.acts.length) → (d.close o P Au low ord).isSome = true := by
  rw [draft_eq] at h
  split at h
  case isFalse => cases h
  next g =>
  obtain ⟨gr, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq] at g
  have nk' : bN P q ≤ q.ins.length + q.outs.length := Nat.add_le_add_left (List.length_filter_le _ _) _
  have := hP.sum.2
  exact ⟨by simp [bDraft, bO]; omega, fun _ => close_some hP (by simp only [bDraft, bHd, UInt64.toNat_ofNat']; omega)⟩
/-- draft answers on every balanced request in range that has a spend or a coin (games pay, spend) -/
theorem draft_some {lane} (k : 0 < q.ins.length + q.outs.length ∧ q.ins.length + q.outs.length ≤ P.maxN)
    (bal : q.cap + sumO q.outs + q.pub = sumV (q.ins.map (·.2))) (v : q.pub.natAbs ≤ P.MAX.toNat ∧ q.cap + sumO q.outs ≤ P.MAX.toNat)
    (nd : (q.ins.map (·.2.cm o)).Nodup) (lv : ∀ y ∈ q.ins, live ((ks y.1).mkk o P y.2) = true) (hm : q.memo.length ≤ 32768)
    (hx : x + P.win.toNat + 1 < 2 ^ 64) (he : q.ext.coin < 2 ^ 256 ∧ q.ext.till < 2 ^ 32) (r : q.ins ≠ [] ∨ q.ext.coin ≠ 0) :
    (draft o P live ks x q z [] none lane).isSome = true := by
  rw [draft_eq]
  have so := sumO_filter q.outs (!bFold P q ·)
  have n0 : 0 < bN P q := by
    unfold bN
    by_cases c : q.ins = []
    · by_cases d : q.outs.all (·.1 == q.chg) = true
      · rw [bOuts, List.filter_eq_self.2 fun y _ => by simp only [bFold, c, d]; simp]; exact k.1
      · obtain ⟨y, m, e⟩ : ∃ y ∈ q.outs, y.1 ≠ q.chg := by simpa using d
        have : y ∈ bOuts P q := List.mem_filter.2 ⟨m, by simp [bFold, e]⟩
        have := List.length_pos_of_mem this; omega
    · have := List.length_pos_iff.2 c; omega
  rw [if_pos, Option.isSome_map]
  · unfold bGr; split
    · next c =>
      have l := List.length_pos_iff.2 (r.resolve_right (· c))
      rw [bLeast, Option.isSome_map, List.isSome_head?, ← List.length_pos_iff]; exact l
    · rfl
  · have : (bOuts P q).length ≤ q.outs.length := List.length_filter_le _ _
    simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, UInt64.size]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, v.1⟩, n0⟩, k.2⟩, fun y m => ?_⟩, nd⟩, lv⟩, hx⟩, he.1⟩, he.2⟩, hm⟩
    · unfold bTot; omega
    · unfold bW bTot bOuts; omega
    · have := sumO_mem (List.mem_filter.1 m).1; omega
section
variable {ord : List Nat} {m} (h : ord.Perm (.range (q.ins.length + m)))
include h
theorem wired_ins : (wired q ord).1.ins.Perm q.ins := by
  refine (h.filterMap _).trans (.of_eq ?_)
  have : ∀ l : List (Acct × Note W), (List.range l.length).filterMap (l[·]?) = l := fun l => by
    induction l with
    | nil => rfl
    | cons a r ih => rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]; exact congrArg (a :: ·) ih
  rw [List.range_add, List.filterMap_append, this, List.filterMap_eq_nil_iff.2 (by simp), List.append_nil]
theorem wired_ord : (wired q ord).2.Perm (.range (q.ins.length + m)) := by
  have a := h.filter (· < q.ins.length); have b := h.filter (!· < q.ins.length)
  rw [List.range_add, List.filter_append, (List.filter_eq_self (l := .range _)).2 (by simp),
    (List.filter_eq_nil_iff (l := .map _ _)).2 (by simp), List.append_nil] at a
  rw [List.range_add, List.filter_append, (List.filter_eq_nil_iff (l := .range _)).2 (by simp),
    (List.filter_eq_self (l := .map _ _)).2 (by simp), List.nil_append] at b
  refine ((List.filter_append_perm (· < q.ins.length) ord).symm.map _).trans ?_
  rw [List.map_append, List.range_add]
  refine .append (.of_eq (List.ext_getElem (by simpa using a.length_eq) fun i l _ => ?_)) (.trans (.of_eq ?_) b)
  · have l : i < (ord.filter (· < q.ins.length)).length := by simpa using l
    rw [List.getElem_map, if_pos (by simpa using (List.mem_filter.1 (List.getElem_mem l)).2), List.getElem_range]
    exact (a.nodup_iff.2 List.nodup_range).idxOf_getElem i l
  · exact (List.map_congr_left fun i m => if_neg (by simpa using (List.mem_filter.1 m).2)).trans (List.map_id _)
end
section
variable {l : List (Acct × Note W)} (h : l.Perm q.ins)
include h
theorem sumV_perm : sumV (l.map (·.2)) = sumV (q.ins.map (·.2)) := perm_sum ((h.map _).map _)
theorem bTot_perm : bTot { q with ins := l } = bTot q := congrArg (· - q.pub) (sumV_perm h)
theorem bOuts_perm : bOuts P { q with ins := l } = bOuts P q := by
  unfold bOuts bFold; rw [bTot_perm h, ← h.isEmpty_eq]
/-- the order of the inputs in a request does not matter -/
theorem Built.perm {ck p all f rg} (b : Built o P Au ks nk x { q with ins := l } ck p all f rg) : Built o P Au ks nk x q ck p all f rg :=
  ⟨⟨b.ins.trans (h.map _), bOuts_perm h ▸ b.outs, b.salt, fun c => let ⟨y, m, e⟩ := b.root c; ⟨y, h.mem_iff.1 m, e⟩, b.hd,
    bOuts_perm h ▸ sumV_perm h ▸ b.fee, sumV_perm h ▸ b.bal, (h.map _).nodup_iff.1 b.nodup, b.win, h.length_eq ▸ b.size⟩, b.ok,
    b.au.imp (And.imp_left fun n e => n (e ▸ h).eq_nil) (And.imp_left fun (e : l = []) => (e ▸ h).symm.eq_nil)⟩
theorem draft_perm {vs lane} (g : (draft o P live ks x q z vs none lane).isSome = true) :
    (draft o P live ks x { q with ins := l } z vs none lane).isSome = true := by
  rw [draft_eq] at g ⊢
  have e : bGuard o P live ks x { q with ins := l } vs.length = bGuard o P live ks x q vs.length := by
    rw [Bool.eq_iff_iff]
    simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq]
    simp only [bW, bN, bOuts_perm h, bTot_perm h, h.length_eq, h.all_eq, (h.map _).nodup_iff]
  rw [e]; split at g
  · rw [if_pos ‹_›]; simp only [Option.isSome_map, bGr, bLeast] at g ⊢
    split at g
    · rw [if_pos ‹_›]; simp only [Option.isSome_map, List.isSome_head?] at g ⊢; exact fun e => g (e ▸ h).symm.eq_nil
    · rw [if_neg ‹_›]; rfl
  · cases g
end
theorem build_ok (hP : P.Ok) {p lane} {rg : Prop} (h : build o P Au low live ks x q z [] lane = some p) (hi : Keyed o P ks nk q)
    (hv : rg → ∀ y ∈ q.ins, y.2.v ≤ P.MAX) : ∃ ck all f, Built o P Au ks nk x q ck p all f rg := by
  obtain ⟨d0, a0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  have pm := wired_ins ((draft_close (Au := Au) (low := low) hP a0).1 ▸ shuffle_perm (o := o) (d := d0))
  exact ⟨_, _, _, (build_ok' hP a c' (fun y m => hi y (pm.mem_iff.1 m)) fun r y m => hv r y (pm.mem_iff.1 m)).shut.perm pm⟩
theorem build_some (hP : P.Ok) {vs lane} (h : (draft o P live ks x q z vs none lane).isSome = true) :
    (build o P Au low live ks x q z vs lane).isSome = true := by
  obtain ⟨d0, e0⟩ := Option.isSome_iff_exists.1 h
  have s := shuffle_perm (o := o) (d := d0)
  rw [(draft_close (Au := Au) (low := low) hP e0).1, Nat.add_assoc] at s
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (draft_perm (wired_ins s) h)
  obtain ⟨l, c⟩ := draft_close (Au := Au) (low := low) hP e
  have e : draft o P live ks x (wired q (d0.shuffle o)).1 z vs none lane = some d := e
  simp only [build, e0, e, Option.bind_eq_bind, Option.bind_some, Option.isSome_map]
  exact c _ (by rw [l, (wired_ins s).length_eq, Nat.add_assoc]; exact wired_ord s)
/-- the sweep request -/
theorem draft_sweep {a m} (hi : q.ins = [(a, m)]) (ho : q.outs = []) (hp : q.pub = m.v.toNat) (hc : q.cap = 0)
    (hv : m.v ≤ P.MAX) (hn : 0 < P.maxN) (lv : live ((ks a).mkk o P m) = true) (hm : q.memo.length ≤ 32768) (hx : x + P.win.toNat + 1 < 2 ^ 64)
    (he : q.ext.coin < 2 ^ 256 ∧ q.ext.till < 2 ^ 32) : (draft o P live ks x q z).isSome = true := by
  have hv := UInt64.le_iff_toNat_le.1 hv
  exact draft_some (by simp [hi, ho]; omega) (by simp [hi, ho, hp, hc, sumO, sumV]) (by simp [ho, hp, hc, sumO, hv]) (by simp [hi])
    (by simpa [hi] using lv) hm hx he (.inl (by simp [hi]))
theorem window (h : x + P.win.toNat + 1 < 2 ^ 64) {e t : Nat} (w : P.win = 0 ∨ e ≤ x + P.win.toNat) : .ofNat e ≤ bX1 P x t := by
  have := (UInt64.ofNat e).toNat_lt
  unfold bX1; simp only [UInt64.le_iff_toNat_le]
  split
  · exact Nat.le_of_lt_succ this
  · next c => have w := w.resolve_left (c ∘ .inl); simp only [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
end
end LedgerRules.ChainCircuits
