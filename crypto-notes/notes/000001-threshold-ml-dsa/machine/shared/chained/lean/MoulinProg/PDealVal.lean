import MoulinProg.PBasic
import Model.PE.OnW
/-! The packed deal by positions. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {p : Nat} [FermatPrime p] {G S : List Place} {dg wd cnt d k : Nat} {i j : Place}
/-- The polynomial of dealer i in dealing d on the side G, and its correction for j. -/
noncomputable def dpoly (G : List Place) (dg : Nat) (st : Place → Place → Nat → Zp p) (i : Place) (d : Nat) : Zp p → Zp p :=
  dealPoly (ptZ p) G (openSet G dg d) i fun j => st i j d
noncomputable def dcorr (G : List Place) (dg : Nat) (st : Place → Place → Nat → Zp p) (i : Place) (d : Nat) (j : Place) : Zp p :=
  Packed.corr (ptZ p) G (openSet G dg d) (fun a b => st a b d) i j
theorem dcorr_eq (st : Place → Place → Nat → Zp p) : dcorr G dg st i d j = dpoly G dg st i d (ptZ p j) - st i j d := rfl
theorem bang_inj (hG : G.Nodup) {a b : Nat} (ha : a < G.length) (hb : b < G.length) : G[a]! = G[b]! ↔ a = b := by
  rw [getElem!_pos G a ha, getElem!_pos G b hb]; exact List.getElem_inj hG
theorem bang_mem (hk : k < G.length) : G[k]! ∈ G := by rw [getElem!_pos G k hk]; exact List.getElem_mem _
theorem bang_idx (hi : i ∈ G) : G.idxOf i < G.length ∧ G[G.idxOf i]! = i :=
  ⟨List.idxOf_lt_length_of_mem hi, by rw [getElem!_pos G _ (List.idxOf_lt_length_of_mem hi)]; exact List.getElem_idxOf _⟩
theorem map_bang (G : List Place) : (List.range G.length).map (G[·]!) = G :=
  List.ext_getElem (by simp) fun n h1 h2 => by rw [List.getElem_map, List.getElem_range, getElem!_pos G n h2]
theorem lsum_pos {F : Type} [Lean.Grind.CommRing F] (G : List Place) (f : Place → F) :
    lsum G f = lsum (List.range G.length) fun k => f G[k]! := by rw [← lsum_map (List.range G.length) (G[·]!) f, map_bang]
theorem filter_pos (G : List Place) (q : Place → Bool) : G.filter q = ((List.range G.length).filter fun k => q G[k]!).map (G[·]!) := by
  have := List.filter_map (p := q) (f := fun k : Nat => G[k]!) (l := List.range G.length)
  rw [map_bang] at this; exact this
theorem mem_map_bang (hG : G.Nodup) (hk : k < G.length) {l : List Nat} (hl : ∀ x ∈ l, x < G.length) : G[k]! ∈ l.map (G[·]!) ↔ k ∈ l :=
  ⟨fun h => by obtain ⟨x, hx, e⟩ := List.mem_map.1 h; rwa [← (bang_inj hG (hl x hx) hk).1 e], fun h => List.mem_map.2 ⟨k, h, rfl⟩⟩
theorem run_lt {n t l x : Nat} (hl : l ≤ n) (h : x ∈ Index.run n t l) : x < n := ((Index.mem_run t hl).1 h).1
theorem open_eq (G : List Place) (dg d : Nat) :
    openSet G dg d = (Index.run G.length (d % G.length) (G.length - dg - 1)).map (G[·]!) := by
  have e : Index.run G.length (d % G.length) (G.length - dg - 1) = Index.run G.length d (G.length - dg - 1) :=
    List.map_congr_left fun t _ => Nat.mod_add_mod _ _ _
  rw [e]
  refine List.map_congr_left fun x hx => ?_
  have := run_lt (by omega) hx
  rw [getElem!_pos G x this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
theorem corr_eq (hG : G.Nodup) {me : Nat} (hm : (i ∈ G ∧ me = G.idxOf i) ∨ (i ∉ G ∧ G.length ≤ me)) :
    corrSet G (openSet G dg d) i = (Index.corrected G.length (G.length - dg - 1) (d % G.length) me).map (G[·]!) := by
  rw [open_eq]
  unfold corrSet Index.corrected
  rcases hm with ⟨hi, rfl⟩ | ⟨hi, h⟩
  · obtain ⟨a, b⟩ := bang_idx hi
    have m := mem_map_bang hG a (l := Index.run G.length (d % G.length) (G.length - dg - 1)) fun x hx => run_lt (by omega) hx
    rw [b] at m
    rw [if_pos hi, if_neg (Nat.not_le.2 a)]
    by_cases c : G.idxOf i ∈ Index.run G.length (d % G.length) (G.length - dg - 1)
    · rw [if_pos c, if_pos (m.2 c), List.filter_map]
      refine congrArg _ (List.filter_congr fun x hx => ?_)
      have := bang_inj hG (run_lt (by omega) hx) a
      rw [b] at this
      simp only [Function.comp, ne_eq, this]
    · rw [if_neg c, if_neg fun h => c (m.1 h), List.map_tail]
  · rw [if_neg hi, if_pos h]
theorem corrected_lt {n op t me x : Nat} (ho : op ≤ n) (h : x ∈ Index.corrected n op t me) : x < n := run_lt ho (Index.corrected_in_open ho h)
theorem mem_open (hG : G.Nodup) (hk : k < G.length) : G[k]! ∈ openSet G dg d ↔ rank G.length k d < G.length - dg - 1 := by
  rw [open_eq, mem_map_bang hG hk fun x hx => run_lt (by omega) hx, Index.mem_run _ (by omega), rank_mod]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
theorem open_sub : j ∈ openSet G dg d → j ∈ G := fun h => by
  rw [open_eq] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact bang_mem (run_lt (by omega) hx)
/-- me is the position of i in G, or at least the length of G. -/
theorem mem_corr (hG : G.Nodup) (hk : k < G.length) {me : Nat} (hm : (i ∈ G ∧ me = G.idxOf i) ∨ (i ∉ G ∧ G.length ≤ me)) :
    G[k]! ∈ corrSet G (openSet G dg d) i ↔ k ∈ Index.corrected G.length (G.length - dg - 1) (d % G.length) me := by
  rw [corr_eq hG hm, mem_map_bang hG hk fun x hx => corrected_lt (by omega) hx]
theorem fix_eq (hG : G.Nodup) {me : Nat} (hm : (i ∈ G ∧ me = G.idxOf i) ∨ (i ∉ G ∧ G.length ≤ me)) :
    Packed.fixSet G (openSet G dg d) i = (Index.fixing G.length (G.length - dg - 1) (d % G.length) me).map (G[·]!) := by
  unfold Packed.fixSet Index.fixing
  rw [filter_pos]
  refine congrArg _ (List.filter_congr fun x hx => ?_)
  have hx := List.mem_range.1 hx
  have e : G[x]! = i ↔ x = me := by
    rcases hm with ⟨hi, rfl⟩ | ⟨hi, h⟩
    · have := bang_inj hG hx (bang_idx hi).1
      rwa [(bang_idx hi).2] at this
    · exact ⟨fun e => absurd (e ▸ bang_mem hx) hi, fun e => by omega⟩
  simp only [mem_corr hG hx hm, ne_eq, e]
/-- A share as a sum over the positions of S. -/
theorem pshare_eq (hS : S.Nodup) (hj : j ∈ S) (st : Place → Place → Nat → Zp p) (got : List (Zp p)) (n : Nat) :
    pshare (ptZ p) S G dg wd cnt st got j n = lsum (List.range S.length) (fun k => ptZ p S[k]! ^ (n % wd) *
      if S[k]! = j then dpoly G dg st j (n / wd) (ptZ p j) else st S[k]! j (n / wd)) +
      if j ∈ openSet G dg (n / wd) then got.getD ((summed G dg wd cnt j).idxOf n) 0 else 0 := by
  rw [← lsum_pos S fun a => ptZ p a ^ (n % wd) * if a = j then dpoly G dg st j (n / wd) (ptZ p j) else st a j (n / wd),
    Packed.lsum_split_at hS hj, if_pos rfl, lsum_congr (l := S.filter (· ≠ j)) (g := fun a => ptZ p a ^ (n % wd) * st a j (n / wd)) fun a ha => by
      rw [if_neg (by simpa using (List.mem_filter.1 ha).2)]]
  rfl
theorem pshare_got (st : Place → Place → Nat → Zp p) (got : List (Zp p)) (n : Nat) : pshare (ptZ p) S G dg wd cnt st got j n =
    pshare (ptZ p) S G dg wd cnt st [] j n + if j ∈ openSet G dg (n / wd) then got.getD ((summed G dg wd cnt j).idxOf n) 0 else 0 := by
  unfold pshare Packed.share
  split
  · rw [List.getD_nil]; grind
  · grind
theorem summed_eq (hG : G.Nodup) {me : Nat} (hm : (j ∈ G ∧ me = G.idxOf j) ∨ (j ∉ G ∧ G.length ≤ me)) :
    summed G dg wd cnt j = (List.range cnt).filter fun v => me < G.length ∧ rank G.length me (v / wd) < G.length - dg - 1 := by
  refine List.filter_congr fun v _ => ?_
  rcases hm with ⟨hi, rfl⟩ | ⟨hi, h⟩
  · have := mem_open (dg := dg) (d := v / wd) hG (bang_idx hi).1
    rw [(bang_idx hi).2] at this
    simp only [this, (bang_idx hi).1, true_and]
  · have a : j ∉ openSet G dg (v / wd) := fun c => hi (open_sub c)
    have b : ¬ me < G.length := by omega
    simp only [a, b, false_and]
theorem sum_bits {α : Type} (L : List α) (a : α → Nat) (q : α → Bool) :
    (L.map fun j => a j + if q j then 1 else 0).sum = (L.map a).sum + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h : q x <;> simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, h] <;> simp <;> omega
theorem count_le {α : Type} (L : List α) (q : α → Nat → Bool) (op : Nat) (h : ∀ d, (L.filter (q · d)).length ≤ op) (N : Nat) :
    (L.map fun j => ((List.range N).filter (q j)).length).sum ≤ N * op := by
  induction N with
  | zero =>
    have z : ∀ L : List α, (L.map fun _ => 0).sum = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.map_cons, List.sum_cons, ih]
    exact Nat.le_trans (Nat.le_of_eq (z L)) (Nat.zero_le _)
  | succ N ih =>
    rw [List.map_congr_left (g := fun j => ((List.range N).filter (q j)).length + if q j N then 1 else 0) fun j _ => by
      rw [List.range_succ, List.filter_append, List.length_append]; cases h : q j N <;> simp [h], sum_bits L _ (q · N), Nat.succ_mul]
    have := h N; omega
theorem corrs_le (hG : G.Nodup) (hd : dg + 2 ≤ G.length) (st : Place → Place → Nat → Zp p) :
    (corrs (ptZ p) G dg wd cnt st i).length ≤ Index.cdiv cnt wd * (G.length - dg - 1) := by
  unfold corrs
  rw [List.length_flatMap]
  simp only [List.length_map]
  refine count_le G (fun j ι => decide (j ∈ corrSet G (openSet G dg ι) i)) _ (fun ι => ?_) _
  have hm : ∃ me, (i ∈ G ∧ me = G.idxOf i) ∨ (i ∉ G ∧ G.length ≤ me) := by
    by_cases c : i ∈ G
    · exact ⟨_, .inl ⟨c, rfl⟩⟩
    · exact ⟨_, .inr ⟨c, Nat.le_refl _⟩⟩
  obtain ⟨me, hm⟩ := hm
  have l := Index.corrected_length (op := G.length - dg - 1) (ι % G.length) me (m' := G.length) (by omega)
  have c := Index.length_filter_compl (Index.corrected_nodup (op := G.length - dg - 1) (ι % G.length) me (m' := G.length) (by omega))
    fun x hx => corrected_lt (by omega) hx
  have s := (List.filter_append_perm (fun x => decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    (List.range G.length)).length_eq
  rw [List.length_append, List.length_range, List.filter_congr (p := fun x => !decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    (q := fun x => decide (x ∉ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me)) fun x _ => by simp] at s
  rw [filter_pos, List.length_map, List.filter_congr (q := fun x => decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    fun x hx => by simp only [mem_corr hG (List.mem_range.1 hx) hm]]
  split at l <;> omega
/-- The place of value n of a deal among the values of Comb: gap places are left free from base on. -/
def spot (base gap n : Nat) : Nat := if n < base then n else n + gap
section
variable {R : Par} (hp : R.pk) (hR : R.Ok) (s : Strm)
include hp hR
/-- The targets of the masks, slot by slot. -/
noncomputable def tgt (R : Par) (s : Strm) (i : Place) (x : Nat) : FP :=
  let T := R.task
  if x < T.κ * T.nmx then Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun e => dpoly R.places T.fb (s.p (.point false)) i (T.c * (x / T.κ / T.c) + e % T.c) (slP (e / T.c)))
    (T.c * (x % T.κ) + x / T.κ % T.c)
  else dpoly R.S R.f (s.p (.point true)) i (x - T.κ * T.nmx) 0
noncomputable def zpoly (R : Par) (s : Strm) (i : Place) (d : Nat) : FP → FP :=
  maskPoly ptP slP R.places i (fun j => s.p (.deal false) i j d) (if d < R.task.nmx + R.task.nun then tgt R s i (R.task.κ * d) else 0)
omit hp hR in
theorem cover_a (T : Task) : T.nmx ≤ a0 T ∧ T.κ * T.nun ≤ a1 T := by
  have w := T.wd_pos
  have h0 := Index.le_mul_cdiv T.n0 w
  have h1 := Index.le_mul_cdiv T.n1 w
  refine ⟨Nat.le_of_mul_le_mul_left (c := T.wd) (Nat.le_trans ?_ h0) w, Nat.le_of_mul_le_mul_left (c := T.wd) (Nat.le_trans ?_ h1) w⟩
  · unfold Task.n0; omega
  · rw [← Nat.mul_assoc]; unfold Task.n1; omega
theorem tgt_eq (d : D R.task) {g : Nat} (hg : g < R.task.κ) : (R.lay []).X.T d g ((R.lay []).X.dp (R.strms (vw s)) i) =
    if d.1 < R.task.nmx + R.task.nun then tgt R s i (R.task.κ * d.1 + g) else 0 := by
  obtain ⟨c0, c1⟩ := cover_a R.task
  have tw := (task_eq hp hR).2.2.2.2.2.2.2.1
  unfold tgt
  simp only [Packed.Layout.X]
  by_cases h : d.1 < R.task.nmx
  · rw [if_pos h, if_pos (by omega), if_pos (Index.divmod_lt hg h), Index.divmod_div _ hg, Index.divmod_mod _ hg]
    refine congrArg (fun u => Packed.mix 8 _ u _) (funext fun e => ?_)
    have x : R.task.c * (d.1 / R.task.c) + e % R.task.c < a0 R.task :=
      Nat.lt_of_lt_of_le (Index.divmod_lt (Nat.mod_lt _ R.task.c_pos) (Index.div_lt_of_lt_mul' h)) c0
    simp only [Packed.unit, Packed.Sys.dp, A0, Par.lay, Par.strms, Nat.mod_eq_of_lt x]
    rfl
  · rw [if_neg h]
    by_cases h' : d.1 < R.task.nmx + R.task.nun
    · have e : R.task.κ * d.1 = R.task.κ * R.task.nmx + R.task.κ * (d.1 - R.task.nmx) := by rw [← Nat.mul_add]; congr 1; omega
      have x : R.task.κ * (d.1 - R.task.nmx) + g < a1 R.task := Nat.lt_of_lt_of_le (Index.divmod_lt hg (by omega)) c1
      rw [if_pos h', if_pos h', if_neg (by omega), show R.task.κ * d.1 + g - R.task.κ * R.task.nmx = R.task.κ * (d.1 - R.task.nmx) + g by omega]
      simp only [Packed.Sys.dp, A1, Par.lay, Par.strms, Nat.mod_eq_of_lt x, tw]
      rfl
    · rw [if_neg h', if_neg h']
theorem zp_eq (d : D R.task) : (R.lay []).X.zp (R.strms (vw s)) d i = zpoly R s i d.1 := by
  unfold Packed.Sys.zp zpoly
  rw [tgt_eq hp hR s d R.task.κ_pos]
  rfl
omit hp hR in
theorem flat_tab {α : Type} (n m : Nat) (hm : 0 < m) (F : Nat → Nat → α) :
    (List.finRange n).flatMap (fun d => tab m (F d.1)) = tab (n * m) fun x => F (x / m) (x % m) := by
  have e : (List.finRange n).map (·.1) = List.range n := List.ext_getElem (by simp) fun k h1 h2 => by simp
  suffices h : (List.range n).flatMap (fun d => tab m (F d)) = tab (n * m) fun x => F (x / m) (x % m) by
    rw [← h, ← e, List.flatMap_map]
  clear e
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simp only [tab, List.range_add, List.map_append, List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    have ht := List.mem_range.1 ht
    simp only [Function.comp]
    rw [Nat.mul_comm n m, Index.divmod_div _ ht, Index.divmod_mod _ ht]
theorem pDeal_eq : R.pDeal (vw s) i = ⟨corrs ptP R.places R.task.fb R.task.wd R.task.n0 (s.p (.point false)) i ++
      corrs ptP R.S R.f R.task.wd R.task.n1 (s.p (.point true)) i ++ tab (nD R.task * (R.task.κ - 1)) fun x =>
        zpoly R s i (x / (R.task.κ - 1)) (slP (x % (R.task.κ - 1) + 1)) -
          if x / (R.task.κ - 1) < R.task.nmx + R.task.nun then tgt R s i (R.task.κ * (x / (R.task.κ - 1)) + (x % (R.task.κ - 1) + 1)) else 0,
    corrs ptQ R.S R.f R.task.wd R.task.n2 (s.q (.point true)) i⟩ := by
  have k := (task_eq hp hR).2.2.1
  have k2 := R.task.hκ
  rw [← flat_tab (nD R.task) (R.task.κ - 1) (by omega) fun d g => zpoly R s i d (slP (g + 1)) -
    if d < R.task.nmx + R.task.nun then tgt R s i (R.task.κ * d + (g + 1)) else 0]
  unfold Par.pDeal
  simp only [← k]
  congr 3
  funext d
  refine List.map_congr_left fun g hg => ?_
  have hg := List.mem_range.1 hg
  unfold Packed.Sys.offs
  rw [zp_eq hp hR s d, tgt_eq hp hR s d (by omega)]
  rfl
theorem zAt_eq (hi : i ∈ R.places) {n : Nat} (hn : n < R.task.wd * nD R.task) : R.zAt (vw s) i n =
    lsum (List.range R.places.length) fun k => ptP R.places[k]! ^ (n % R.task.wd) *
      if R.places[k]! = i then zpoly R s i (n / R.task.wd) (ptP i) else s.p (.deal false) R.places[k]! i (n / R.task.wd) := by
  have x : n / R.task.wd % nD R.task = n / R.task.wd := Nat.mod_eq_of_lt (Index.div_lt_of_lt_mul' hn)
  rw [← lsum_pos R.places fun a => ptP a ^ (n % R.task.wd) *
    if a = i then zpoly R s i (n / R.task.wd) (ptP i) else s.p (.deal false) a i (n / R.task.wd)]
  unfold Par.zAt Packed.Sys.zsh
  rw [zp_eq hp hR s]
  simp only [D0, Par.strms, x]
  rfl
/-- The values on S and on W: dealt values at their spots, and returned shares between. -/
theorem onS_dealt (tr : List Reply) {n : Nat} (hn : n < R.task.n0) : R.onS (vw s) i tr (spot (base R.task) (nS R.task - base R.task) n) =
    pshare ptP R.places R.places R.task.fb R.task.wd R.task.n0 (s.p (.point false)) (tr.headD .nil).prv.gS i n := by
  have a : base R.task + 8 = R.task.n0 ∧ base R.task ≤ nS R.task := by have := n0_eq R.task; unfold nS Packed.Lay.base; omega
  have e : Packed.Layout.srcN R.task (spot (base R.task) (nS R.task - base R.task) n) = some n := by
    unfold spot Packed.Layout.srcN
    by_cases c : n < base R.task
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg (by omega), if_neg (by omega)]; congr 1; omega
  unfold Par.onS
  simp only [e]
  rfl
theorem onW_dealt (tr : List Reply) {n : Nat} (hn : n < R.task.n1) : R.onW (vw s) i tr (spot (baseW R.task) (nW R.task - baseW R.task) n) =
    pshare ptP R.places R.S R.f R.task.wd R.task.n1 (s.p (.point true)) (tr.headD .nil).prv.gW.p i n := by
  have a : baseW R.task ≤ nW R.task := by unfold nW; omega
  have e : Packed.Layout.srcWN R.task (spot (baseW R.task) (nW R.task - baseW R.task) n) = some n := by
    unfold spot Packed.Layout.srcWN
    by_cases c : n < baseW R.task
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg (by omega), if_neg (by omega)]; congr 1; omega
  exact E2E.PE.onW_some e
/-- The place among the returned shares at which those of round n start. -/
def rb (T : Task) (n : Nat) : Nat := if n ≤ 3 then 0 else 2 * T.R + lb T n - if 6 < n then T.b else 0
theorem rb_succ {n : Nat} (h3 : 3 ≤ n) (h10 : n ≤ 10) : rb R.task (n + 1) = rb R.task n + R.toS n ∧ base R.task + rb R.task 11 = nS R.task := by
  refine ⟨?_, by simp only [rb, lb, nS, PM]; simp; omega⟩
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rb, lb, Par.toS, Task.cnt, Task.zr] <;> omega
theorem rb_mono {m n : Nat} (h : m ≤ n) (h11 : n ≤ 11) : rb R.task m ≤ rb R.task n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    by_cases c : m = n + 1
    · rw [c]
    · by_cases c' : n < 3
      · rw [show rb R.task m = 0 from if_pos (by omega)]; exact Nat.zero_le _
      · have := ih (by omega) (by omega); have := (rb_succ hp hR (n := n) (by omega) (by omega)).1; omega
theorem rb_cover {n y : Nat} (h11 : n ≤ 11) (h : y < rb R.task n) : ∃ m t, 3 ≤ m ∧ m < n ∧ t < R.toS m ∧ y = rb R.task m + t := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases c : n < 3
    · rw [show rb R.task (n + 1) = 0 from if_pos (by omega)] at h; omega
    · have e := (rb_succ hp hR (n := n) (by omega) (by omega)).1
      by_cases c' : y < rb R.task n
      · obtain ⟨m, t, a, b, d⟩ := ih (by omega) c'; exact ⟨m, t, a, by omega, d⟩
      · exact ⟨n, y - rb R.task n, by omega, by omega, by omega, by omega⟩
omit hp hR in
theorem flat_get {α : Type} (F : Nat → List α) {N r t : Nat} (hr : r < N) (ht : t < (F r).length) (d : α) :
    ((List.range N).flatMap F).getD (((List.range r).flatMap F).length + t) d = (F r).getD t d := by
  obtain ⟨k, rfl⟩ : ∃ k, N = r + (k + 1) := ⟨N - r - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, Nat.add_zero, List.getElem?_append_left ht, List.getD_eq_getElem?_getD]
omit hp hR in
theorem length_returned {F : Type} [Lean.Grind.Field F] (G : List Place) (c f : Nat) (got : List F) (j : Place) : (returned G c f got j).length = c := by
  simp [returned, tab]
omit hp hR in
theorem returned_nil (G : List Place) (c f t : Nat) (j : Place) : (returned G c f ([] : List FP) j).getD t 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (returned G c f ([] : List FP) j)[t]? with
  | none => rfl
  | some y =>
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    show (if _ then _ else _) = _
    split <;> rfl
theorem onS_back (tr : List Reply) {n t : Nat} (h3 : 3 ≤ n) (h10 : n ≤ 10) (ht : t < R.toS n) :
    R.onS (vw s) i tr (base R.task + rb R.task n + t) = (returned R.places (R.toS n) R.f (tr.getD (n - 2) .nil).prv.gS i).getD t 0 := by
  have a := (rb_succ hp hR h3 h10).1
  have b := (rb_succ hp hR h3 h10).2
  have c := rb_mono hp hR (m := n + 1) (n := 11) (by omega) (by omega)
  have e : Packed.Layout.srcN R.task (base R.task + rb R.task n + t) = none := by
    unfold Packed.Layout.srcN; rw [if_neg (by omega), if_pos (by omega)]
  have l : ∀ r, r ≤ 8 → ((List.range r).flatMap fun r => returned R.places (R.toS (r + 3)) R.f (tr.getD (r + 1) .nil).prv.gS i).length
      = rb R.task (r + 3) := fun r hr => by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
        length_returned, (rb_succ hp hR (n := r + 3) (by omega) (by omega)).1]
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  unfold Par.onS
  simp only [e]
  rw [show base R.task + rb R.task (r + 3) + t - base R.task = rb R.task (r + 3) + t by omega, ← l r (by omega),
    flat_get _ (by omega) (by rw [length_returned]; exact ht)]
  rfl
theorem onW_back (tr : List Reply) {t : Nat} (ht : t < R.task.κ * R.task.b) :
    R.onW (vw s) i tr (baseW R.task + t) = (returned R.S (R.task.κ * R.task.b) R.f (tr.getD 4 .nil).prv.gW.p i).getD t 0 := by
  have e : Packed.Layout.srcWN R.task (baseW R.task + t) = none := by
    unfold Packed.Layout.srcWN; rw [if_neg (by omega), if_pos (by unfold nW; omega)]
  simp only [E2E.PE.onW_none e, Par.toW, if_true, Nat.add_sub_cancel_left, ← (task_eq hp hR).2.2.1]
omit hp hR in
theorem head_snoc {tr : List Reply} (x : Reply) (h1 : 1 ≤ tr.length) : (tr ++ [x]).headD .nil = tr.headD .nil := by
  cases tr with
  | nil => cases h1
  | cons a l => rfl
omit hp hR in
theorem getD_snoc {tr : List Reply} (x : Reply) {k : Nat} (h : k ≠ tr.length) : (tr ++ [x]).getD k .nil = tr.getD k .nil := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases c : k < tr.length
  · rw [List.getElem?_append_left c]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem back_of {n : Nat} (h1 : base R.task ≤ n) (h2 : n < nS R.task) :
    ∃ m t, 3 ≤ m ∧ m ≤ 10 ∧ t < R.toS m ∧ n = base R.task + rb R.task m + t ∧ rb R.task (m + 1) = rb R.task m + R.toS m := by
  have b := (rb_succ hp hR (n := 3) (by omega) (by omega)).2
  obtain ⟨m, t, a, c, d, e⟩ := rb_cover hp hR (n := 11) (y := n - base R.task) (by omega) (by omega)
  exact ⟨m, t, a, by omega, d, by omega, (rb_succ hp hR a (by omega)).1⟩
/-- One more reply changes only the shares that it returns. -/
theorem onS_snoc {tr : List Reply} (x : Reply) (h1 : 1 ≤ tr.length) {n : Nat}
    (hn : tr.length ≤ 8 → n < base R.task + rb R.task (tr.length + 2) ∨ base R.task + rb R.task (tr.length + 3) ≤ n) :
    R.onS (vw s) i (tr ++ [x]) n = R.onS (vw s) i tr n := by
  by_cases c : base R.task ≤ n ∧ n < nS R.task
  · obtain ⟨m, t, a, b, d, rfl, e⟩ := back_of hp hR c.1 c.2
    rw [onS_back hp hR s _ a b d, onS_back hp hR s _ a b d, getD_snoc x fun q => ?_]
    have := hn (by omega)
    rw [show tr.length + 2 = m by omega, show tr.length + 3 = m + 1 by omega] at this
    omega
  · have e : ∃ m, Packed.Layout.srcN R.task n = some m := by
      unfold Packed.Layout.srcN
      by_cases c' : n < base R.task
      · exact ⟨_, if_pos c'⟩
      · exact ⟨_, by rw [if_neg c', if_neg (by omega)]⟩
    obtain ⟨m, e⟩ := e
    unfold Par.onS
    simp only [e, head_snoc x h1]
theorem onS_zero {tr : List Reply} {n : Nat} (h1 : base R.task + rb R.task (tr.length + 2) ≤ n) (h2 : n < nS R.task) (h9 : tr.length ≤ 9) :
    R.onS (vw s) i tr n = 0 := by
  obtain ⟨m, t, a, b, d, rfl, e⟩ := back_of hp hR (by omega) h2
  have : tr.length ≤ m - 2 := Nat.le_of_not_lt fun c => by
    have := rb_mono hp hR (m := m + 1) (n := tr.length + 2) (by omega) (by omega); omega
  rw [onS_back hp hR s _ a b d, List.getD_eq_getElem?_getD (l := tr), List.getElem?_eq_none this]
  exact returned_nil ..
theorem onW_snoc {tr : List Reply} (x : Reply) (h1 : 1 ≤ tr.length) {n : Nat} (hn : tr.length = 4 → n < baseW R.task ∨ nW R.task ≤ n) :
    R.onW (vw s) i (tr ++ [x]) n = R.onW (vw s) i tr n := by
  cases e : Packed.Layout.srcWN R.task n with
  | some m => simp only [E2E.PE.onW_some e, head_snoc x h1]
  | none =>
    have c : baseW R.task ≤ n ∧ n < nW R.task := by
      unfold Packed.Layout.srcWN at e
      split at e
      · cases e
      · split at e
        · omega
        · cases e
    simp only [E2E.PE.onW_none e, getD_snoc x (k := 4) fun q => by have := hn q.symm; omega]
theorem onW_zero {tr : List Reply} {n : Nat} (h1 : baseW R.task ≤ n) (h2 : n < nW R.task) (h4 : tr.length ≤ 4) : R.onW (vw s) i tr n = 0 := by
  have := onW_back hp hR s (i := i) tr (t := n - baseW R.task) (by unfold nW at h2; omega)
  rw [show baseW R.task + (n - baseW R.task) = n by omega] at this
  rw [this, List.getD_eq_getElem?_getD (l := tr), List.getElem?_eq_none h4]
  exact returned_nil ..
theorem onQ_snoc {tr : List Reply} (x : Reply) (h1 : 1 ≤ tr.length) : R.onQ (vw s) i (tr ++ [x]) = R.onQ (vw s) i tr := by
  funext n
  unfold Par.onQ
  rw [head_snoc x h1]
end
end Threshold.JPf.Pk
