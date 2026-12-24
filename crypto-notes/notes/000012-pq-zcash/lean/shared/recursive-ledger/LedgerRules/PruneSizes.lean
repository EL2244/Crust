import LedgerRules.FaithfulPayGames
import LedgerRules.StateSize
import LedgerRules.LiveLaw
import LedgerRules.LiveDuty
/-! Game prune: sizes of state, store, plans, packs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {mde : Mode} {E : Env W}
  {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)}

theorem sum_mono {α} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a r ih => have := h a (.head _); have := ih fun b m => h b (.tail _ m); simp; omega
theorem sum_len {α β} (l : List α) (g : α → List β) (a b) :
    (l.map fun x => a * (g x).length + b).sum = a * (l.flatMap g).length + b * l.length := by
  induction l with
  | nil => simp
  | cons x r ih => simp only [map_cons, sum_cons, ih, flatMap_cons, length_append, length_cons, Nat.mul_add]; omega
theorem size_dl {α} (f : α → Doc W) (l : List α) : (dl f l).size = (l.map fun a => max 1 (f a).size).sum := by
  rw [dl, size_list, map_map]; rfl
theorem dl_le {α} {f : α → Doc W} {l : List α} (k) (h : ∀ a ∈ l, (f a).size ≤ k + 1) : (dl f l).size ≤ (k + 1) * l.length :=
  size_dl f l ▸ sum_le l _ _ fun a m => by have := h a m; omega
theorem size_dn (x : U) : (dn x : Doc W).size = 1 := size_nat x.toNat_lt
theorem size_db (b : Bool) : (db b : Doc W).size = 1 := by cases b <;> exact size_nat (by decide)
theorem size_w (x : W) : (Doc.w x).size = 1 := rfl
theorem size_big {n : Nat} (h : n < 2 ^ 256) : (Doc.n n : Doc W).size ≤ 4 := by
  have : n.log2 < 256 := by
    by_cases c : n = 0
    · simp [c]
    · exact (Nat.log2_lt c).2 h
  simp [Doc.size]; omega
theorem size_note (n : Note W) : (dNote n).size = 4 := by simp only [dNote, Doc.size, size_dn, size_ws]; rfl
macro "sz" : tactic => `(tactic| simp only [size_list, size_dl dn, size_ws, size_dn, size_db, size_w, size_note, map_cons, map_nil, sum_cons,
  sum_nil, length_cons, length_nil, Nat.max_self])
theorem size_act {a : Act W} (h : a.vr = none) : (dAct a).size = 7 := by rw [dAct, h]; sz; rfl
theorem size_hx {y : HX W} (h : y.2.1 < 2 ^ 256) : (dHX y).size ≤ 6 := by have := size_big (W := W) h; rw [dHX]; sz; omega
theorem size_hd {h : Hd W} (c : h.coin < 2 ^ 256) : (dHd h).size ≤ 9 + max 1 h.As.length + max 1 h.memo.length := by
  have := size_big (W := W) c; rw [dHd]; sz; omega
theorem size_pairs (l : List (W × W)) : (dl (fun g => .ws [g.1, g.2]) l).size = 2 * l.length := by
  rw [size_dl]; induction l <;> simp [size_ws] at * <;> omega
theorem size_dBody (b : Body W) : 2 * b.pairs.length + 4 ≤ (dBody b).size ∧ (dBody b).size ≤ (dHd b.toHd).size + 2 * b.pairs.length + 5 := by
  rw [dBody]; sz; rw [size_pairs]; omega
theorem size_blk (b : Blk W) : (b.flatten.map fun y => (dBody y.1).size).sum ≤ (dl dPack b).size := by
  rw [size_dl]
  induction b with
  | nil => simp
  | cons k r ih =>
    have : (k.map fun y => (dBody y.1).size).sum ≤ (dPack k).size :=
      Nat.le_trans (sum_mono fun y _ => by rw [dEnt]; sz; omega) (Nat.le_of_eq (size_dl dEnt k).symm)
    simp only [flatten_cons, map_append, sum_append, map_cons, sum_cons]; omega
theorem size_txs (b : Blk W) : 2 * (b.view o P).pairs.length + 4 * b.flatten.length ≤ (b.flatten.map fun y => (dBody y.1).size).sum := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (sum_mono fun y _ => (size_dBody y.1).1)
  rw [sum_len]; simp [Blk.view]

/-! Plans. -/
/-- what a plan keeps of its draft -/
structure Slim (p : Plan W) (k : Nat) : Prop where
  hd : p.dr.hd.As = [] ∧ p.dr.hd.memo = [] ∧ p.dr.hd.coin < 2 ^ 256
  acts : p.dr.acts.length ≤ k ∧ ∀ y, some y ∈ p.dr.acts → y.1.vr = none ∧ y.2.2.2.1 < 2 ^ 256
  hx : ∀ h ∈ p.hx.flatten, h.2.1 < 2 ^ 256
theorem Slim.shut {p : Plan W} {k} (h : Slim p k) : Slim (p.shut o) k := ⟨h.hd, ⟨Nat.zero_le _, nofun⟩, h.hx⟩
theorem close_slim {Au live ks x q z d ord p} (h : draft o P live ks x q z = some d) (ix : ∀ y ∈ q.ins, y.1.2 < 2 ^ 256)
    (c : d.close o P Au low ord = some p) : Slim p (q.ins.length + q.outs.length) := by
  rw [draft_eq] at h
  split at h
  case isFalse => cases h
  next g =>
  obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq] at g
  have k : ∀ y, some y ∈ (bDraft o P ks x q [] (zero o) (bCk o P ks x q z) gr).acts → y.1.vr = none ∧ y.2.2.2.1 < 2 ^ 256 := fun y m => by
    simp only [bDraft, bO, map_nil, append_nil, mem_append, mem_map] at m
    rcases m with ⟨u, m, e⟩ | ⟨u, _, e⟩
    · cases e; exact ⟨rfl, ix _ (mem_zip1 m)⟩
    · split at e <;> cases e; exact ⟨rfl, Nat.two_pow_pos _⟩
  obtain ⟨_, _, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨_, _, c⟩ := Option.bind_eq_some_iff.1 c
  cases c
  refine ⟨⟨rfl, rfl, g.1.1.2⟩, ⟨by simp [bDraft, bO], k⟩, fun h m => ?_⟩
  simp only [chunks_eq, mem_flatten, mem_map] at m
  obtain ⟨_, ⟨_, ⟨j, _, rfl⟩, rfl⟩, m⟩ := m
  obtain ⟨y, my, rfl⟩ := mem_map.1 m
  obtain ⟨i, _, e⟩ := mem_filterMap.1 (chunk_sub P _ j my)
  exact (k y (mem_of_getElem? (Option.join_eq_some_iff.1 e))).2
theorem size_plan (hP : P.Ok) {p : Plan W} {nk all f x1 rg k} (h : PlanOk o P p nk all f x1 rg) (s : Slim p k) (l : all.length ≤ k) :
    (dSReq p.q).size ≤ (dPlan p).size ∧ (dPlan p).size ≤ 80 + 64 * k + p.q.hd.memo.length := by
  have c1 := (cells_le hP.C.1 all.length).1
  have c2 : P.cells all.length * P.C ≤ all.length + P.C - 1 := Nat.div_mul_le_self _ _
  have c3 := h.cells_pos hP; have := h.n; have := hP.C; have ln := h.len
  have d1 := size_hd s.hd.2.2; have d2 := size_hd h.memo.2
  rw [s.hd.1, s.hd.2.1] at d1; rw [h.lenAs] at d2
  have d3 := dl_le (f := fun a : Option (Raw W) => dl (fun y => .list [dAct y.1, .w y.2.1, dHX y.2.2]) a.toList) (l := p.dr.acts) 13
    fun a m => by
      cases a with
      | none => exact Nat.zero_le _
      | some y => have := size_act (s.acts.2 y m).1; have := size_hx (s.acts.2 y m).2; rw [size_dl, Option.toList]; sz; omega
  have d4 : (dl dCell p.q.cells).size ≤ 7 * all.length + (P.C + 10) * p.q.cells.length := by
    rw [size_dl, ← length_map (as := all) (·.1), ← h.flat hP, ← sum_len]
    refine sum_mono fun c m => ?_
    obtain ⟨j, hc⟩ := getElem?_of_mem m
    obtain ⟨_, pv, _, hp⟩ := h.has (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨ex, hb, hl⟩ := (h.cell j c pv hc hp).blinds
    have := chunk_le P all j
    have b : c.blinds.length = P.C := by rw [hb]; simp; omega
    have := dl_le (f := dAct) (l := c.acts) 6 fun a ma => by
      obtain ⟨i, mi, rfl⟩ := mem_map.1 (h.flat hP ▸ mem_flatMap.2 ⟨c, m, ma⟩ : a ∈ all.map (·.1))
      exact Nat.le_of_eq (size_act (h.item i mi).nv)
    have := dl_le (f := fun f : W × W × U × U => .list [.w f.1, .w f.2.1, dn f.2.2.1, dn f.2.2.2]) (l := c.fee.toList) 3
      fun _ _ => by sz; omega
    have := c.fee.length_toList_le
    rw [dCell]; sz; omega
  have d5 : (dl (dl dHX) p.hx).size ≤ 6 * all.length + 1 * p.q.cells.length := by
    obtain ⟨raw, er, hx⟩ := h.hx
    have : p.hx.flatMap id = raw.map (·.2.2) := flatMap_id.trans (flatten_chunks P _ _
      (by simpa [h.lenHx, ln, er] using cells_ge hP.C.1 _) fun j t m => by
        rw [hx, getElem?_map] at m
        obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 m
        obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a; simp at a; rw [a, chunk_map])
    rw [size_dl, ← h.lenHx, show all.length = (p.hx.flatMap id).length by simp [this, er], ← sum_len]
    exact sum_mono fun t m => by
      have := dl_le (f := dHX) (l := t) 5 fun a ma => size_hx (s.hx a (mem_flatten.2 ⟨t, m, ma⟩))
      simp only [id]; omega
  have := p.dr.rc.length_toList_le; have := p.q.tau.length_toList_le; have := s.acts.1
  have cc : (P.C + 10) * p.q.cells.length ≤ all.length + P.C - 1 + 10 * all.length := by rw [Nat.add_mul, Nat.mul_comm P.C, ln]; omega
  have d6 : (dSReq p.q).size ≤ 12 + 19 * k + P.C + p.q.hd.memo.length := by
    rw [dSReq, h.conds, h.lo]; sz
    rw [size_nat (by decide), size_dl _ []]; sz; omega
  have d7 : (dDraft p.dr).size ≤ 22 + 14 * k := by
    rw [dDraft]; sz; simp only [length_nil] at d1
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.max_le.2 ⟨Nat.le_add_left 1 _, Nat.le_succ_of_le d3⟩) _) _) _) _) _) (by omega)
  rw [dPlan, dLink]; sz; omega
section
variable (hP : P.Ok) {Au ks nk x q ck p all f rg} (b : Built o P Au ks nk x q ck p all f rg)
include hP b
theorem Built.made_le : (p.outs ++ (p.q.chg o P).toList.map (atFee · 0)).length ≤ q.ins.length + q.outs.length + 4 := by
  have := (b.ok.outs hP).length_eq; have := length_filter_le (!·.1.sp) all; have := b.size.1; have := (p.q.chg o P).length_toList_le
  simp only [length_append, length_map] at *; omega
theorem Built.plan_le (s : Slim p (q.ins.length + q.outs.length)) :
    ∀ y ∈ [dPlan p, dSReq p.q], y.size ≤ 4 * P.dH + 16 + 64 * (1 + q.ins.length + q.outs.length) + q.memo.length := by
  have sz := size_plan hP b.ok s b.size.1
  rw [b.hd.2.1] at sz; simp only [forall_mem_cons]; exact ⟨by omega, by omega, nofun⟩
theorem Built.pack_le {an find hist sig ws e fee n a} (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    (dPack [(p.body o P Hs e fee ws, n, a)]).size ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have := (cells_le hP.C.1 all.length).1; have := b.size.1
  show max 1 (dEnt _).size + 0 ≤ _
  rw [dEnt]; sz; rw [size_nat l]; omega
end
theorem plan_slim (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv pt
  have ix := fun y m => ix _ (funded_pk hP i fu y m).1
  rw [k.same.2.2.1]
  cases cl : x.closed
  · rw [k.opn cl]; exact close_slim a ix c
  · obtain ⟨_, _, _, j, _⟩ := k.join cl
    rw [jn] at j; split at j
    · obtain ⟨_, c', e⟩ := Option.map_eq_some_iff.1 j; exact e ▸ (close_slim a ix c').shut
    · cases j
theorem plan_sigs (i : Inv E w G) {r x} (h : w.plan? r = some x) : x.sigs.length ≤ 1 := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  cases e : x.txid with
  | none => simp [k.idle e]
  | some id =>
    obtain ⟨_, D, pr, _⟩ := k.press id e
    obtain ⟨y, s, q⟩ := Option.map_eq_some_iff.1 pr.sign
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp

/-! State and store. -/
theorem wch_chain' {ls i n} (h : Wch E w ls i n) : Chain o P Hs n.chain n.st := by
  induction h with
  | nil => exact .nil
  | @cons _ _ n l _ _ _ _ _ _ _ a _ _ _ _ _ _ ih =>
    obtain ⟨s, b, e⟩ := Option.map_eq_some_iff.1 a
    cases e; refine .cons ih ?_
    cases q : apply o P Hs n.st l.blk <;> rw [q] at b <;> cases b; rfl
def wt (ch : List (Blk W)) : Nat := (ch.map fun b => 1 + ((b.flatten.map (·.1)).map fun x => (dBody x).size).sum).sum
theorem wt_ge (ch : List (Blk W)) : ch.length + 2 * (acts (views o P ch)).length ≤ wt ch ∧ (leaves o P ch).flatten.length ≤ wt ch ∧
    wt ch ≤ (ch.map fun b => 1 + (dl dPack b).size).sum := by
  induction ch with
  | nil => simp [wt, acts, views, leaves]
  | cons b r ih =>
    have := size_txs (o := o) (P := P) b; have := size_blk b; have := leaves_length (o := o) (P := P) (ms := []) b
    simp only [wt, acts, views, leaves, reverse_cons, map_append, map_cons, map_nil, flatMap_append, flatMap_cons, flatMap_nil,
      flatten_append, flatten_cons, flatten_nil, length_append, length_cons, sum_cons, append_nil, map_map, Function.comp_def] at *
    omega
/-- what the slot declares to the game -/
structure DeclP (law : Law o P Hs) : Prop where
  kept : Hs.kept = law.back + 1 ∧ 0 < law.back
  size : law.size.1 ≤ 2 * (P.dH - P.lgE) + 5 ∧ law.size.2 ≤ 16
  store : ∀ vs : List (View W), (Hs.store o vs).length ≤ 8 * (vs.length + 2 * (acts vs).length)
theorem size_state (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) {ch s} (c : Chain o P Hs ch s) :
    (dSt Hs.doc s).size ≤ 4 * P.dH + 16 + 8 * wt (ch.take (ch.length - ((ch.length - 1) / P.E + 1 - Hs.kept) * P.E)) := by
  have h := c.spec hP law.toSound
  have n : s.n = ch.length := by simpa using h.n
  have a := h.size hP; have b := (h.ancs_len law.toSound).1; have e := law.small h.run
  have q : (ch.length - 1) / P.E ≤ ch.length / P.E := Nat.div_le_div_right (by omega)
  have k := d.kept; have := d.size; have := hP.d.1
  have l1 := Nat.mul_le_mul_right P.E (show (ch.length - 1) / P.E + 1 - Hs.kept ≤ ch.length / P.E - law.back by omega)
  have l2 := Nat.mul_le_mul_right P.E (show ch.length / P.E - law.back ≤ ch.length / P.E - 1 by omega)
  rw [n] at b; rw [views_length] at e
  generalize ((ch.length - 1) / P.E + 1 - Hs.kept) * P.E = m at *
  generalize (ch.length / P.E - law.back) * P.E = m' at *
  have g := (wt_ge (o := o) (P := P) (ch.take (ch.length - m))).1
  have v : views o P (ch.take (ch.length - m)) = (views o P ch).drop m := by simp only [views, ← map_drop, drop_reverse]
  have u : (acts ((views o P ch).drop m')).length ≤ (acts ((views o P ch).drop m)).length := by
    rw [← take_append_drop (m' - m) (drop m _), drop_drop, show m + (m' - m) = m' by omega]; simp [acts]
  have := Nat.mul_le_mul d.size.2 u
  rw [v, length_take] at g; omega
theorem size_store (law : Law o P Hs) (d : DeclP law) {ch s} (c : Chain o P Hs ch s) :
    ((arch o P Hs ch).store o P Hs).length ≤ 16 * wt ch := by
  have g := wt_ge (o := o) (P := P) ch
  have := d.store (views o P ch)
  have := Nat.div_le_self (ch.length - 1 - P.lag) P.E
  simp only [Arch.store, length_append, length_map, length_range, c.arch.2.1, c.arch.2.2, views_length, Par.x] at *
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (length_filterMap_le ..) _) _) (by omega)
theorem arch_n (hP : P.Ok) (law : Sound o P Hs) {ch : List (Blk W)} {j : Nat} {an} (e : (arch o P Hs ch).ancs[j]? = some an) : an.n < 2 ^ 64 := by
  have c := (archOk hP law ch).spec
  have := c.anc.le e; have := (c.anc.opn j an e).1; have := c.room; have := c.n
  have : 2 ^ P.dH ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hP.d.2
  omega
variable {two : Bool} {R : Nat}
theorem sum_swap {α β} (l : List α) (f : Nat → α → Option β) (n k) (h : ∀ a, ((range n).map fun w => (f w a).toList.length).sum ≤ k) :
    ((range n).map fun w => (l.filterMap (f w)).length + 1).sum ≤ n + k * l.length := by
  have add : ∀ (f g : Nat → Nat) (r : List Nat), (r.map fun w => f w + g w).sum = (r.map f).sum + (r.map g).sum := fun f g r => by
    induction r <;> simp [*]; omega
  induction l with
  | nil => simpa using sum_le (range n) (fun _ => 1) 1 fun _ _ => Nat.le_refl _
  | cons a r ih =>
    have := h a
    rw [map_congr_left (g := fun w => (f w a).toList.length + ((r.filterMap (f w)).length + 1)) fun w _ => by
      rw [filterMap_cons]; cases f w a <;> simp; omega, add, length_cons, Nat.mul_add]; omega
theorem pick_two (t n) (g : Nat × W × W) : ((range n).map fun w => (pick P two t w g).toList.length).sum ≤
    (if g.1 < n then 1 else 0) + if g.1 + 1 < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (pick P two t n g).toList.length ≤ if g.1 = n ∨ g.1 + 1 = n then 1 else 0 := by
      unfold pick; split; simp; split; simp [*]; split <;> simp [*]
    simp only [range_succ, map_append, sum_append, map_cons, map_nil, sum_cons, sum_nil]
    split at ih <;> split at ih <;> split at this <;> split <;> split <;> omega
theorem hGap_prune (hP : P.Ok) (ho hn hl) : DeclP (hGap_law o two hP R ho hn hl) where
  kept := ⟨(hGap_decl o two hP ho hn hl).2.1, by simp only [hGap_law]; omega⟩
  size := ⟨(hGap_decl o two hP ho hn hl).2.2.1, Nat.le_trans (hGap_decl o two hP ho hn hl).2.2.2.1 (by decide)⟩
  store vs := by
    have := sum_swap (hfrom 0 vs) (fun w a => pick P two a.1 w a.2) (P.x vs.length - two.toNat) 2 fun a =>
      Nat.le_trans (pick_two ..) (by split <;> split <;> omega)
    have := Nat.div_le_self (vs.length - 1 - P.lag) P.E
    have e : ((hGap P two R).store o vs).length = ((range (P.x vs.length - two.toNat)).map fun w => (setOf P two vs w).length + 1).sum := by
      simp only [hGap, length_flatMap, length_map, length_zipIdx, gaps, length_zip, length_cons, length_append, length_nil, length_sortW,
        Nat.zero_add, Nat.min_self]
      rw [zipIdx_fst fun l : List W => l.length + 1, map_map]; rfl
    simp only [e, PrunedWindows.setOf_eq, setFrom, length_reverse, PrunedWindows.hfrom_length, Par.x] at *; omega
end LedgerRules.ChainCircuits
