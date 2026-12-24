import LedgerRules.PlainLayoutComplete
import LedgerRules.RelationSound
/-! COMPLETENESS: if full = true, values that meet the statement extend to an assignment of the file. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
variable {w u : Nat → K}
theorem ev_sub (f x) : ev w (sub f x) = ev (fun c => ev w (f c)) x := by
  induction x with
  | nil => rfl
  | cons e l ih => rw [sub, List.foldr_cons, ev_add, ev_scl, ← sub, ih, ev_cons, kmul_comm]
theorem ev_congr : ∀ x : Kv, (∀ e ∈ x, w e.1 = u e.1) → ev w x = ev u x
  | [], _ => rfl
  | e :: l, h => by rw [ev_cons, ev_cons, h e (.head _), ev_congr l fun a m => h a (.tail _ m)]
theorem holds_map {f} (q : Rq) (a : ∀ p ∈ q.1, ev w (f p.1) = ev u p.1 ∧ ev w (f p.2) = ev u p.2) (b : ev w (f q.2) = ev u q.2) : Holds w (q.map f) ↔ Holds u q := by
  obtain ⟨l, c⟩ := q; unfold Holds Rq.map; rw [b]; refine Eq.congr_left ?_; clear b
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, dot, dot, (a p (.head _)).1, (a p (.head _)).2, ih fun x m => a x (.tail _ m)]
def SgOk (w : Nat → K) (σ : Sg) : Prop := ∀ c f, σ[c]? = some f → ev w f = w c
theorem ev_red {σ} (h : SgOk w σ) : ∀ n x, ev w (red σ n x) = ev w x
  | 0, _ => rfl
  | n + 1, x => by
    unfold red; split; swap; rfl
    rw [ev_red h n, ev_sub]; exact ev_congr _ fun e _ => by cases k : σ[e.1]?; exacts [ev_vr _, h _ _ k]
theorem dot_erase {p} : ∀ {l}, p ∈ l → dot w (l.erase p) = kmul (ev w p.1) (ev w p.2) ^^^ dot w l
  | x :: l, m => by
    rw [List.erase_cons]; split
    · next e => rw [← beq_iff_eq.1 e, dot, ← BitVec.xor_assoc]; simp
    · next e => rw [dot, dot, dot_erase ((List.mem_cons.1 m).resolve_left fun z => e (beq_iff_eq.2 z.symm))]; kq; ring
theorem dot_cancel : ∀ l, dot w (cancel l) = dot w l
  | [] => rfl
  | p :: l => by
    rw [cancel, List.foldr_cons, ← cancel, dot, ← dot_cancel l]; split
    · next e => rcases e with e | e <;> simp [e]
    · split; rw [dot_erase ‹_›, kmul_comm]; rfl; rfl
theorem elim_ok {σ q} (h : SgOk w σ) (k : Holds w q) : SgOk w (elim σ q) := by
  unfold elim; split; swap; exact h
  have z : ev w (red σ σ.size (sub vr q.2)) = 0#64 := by
    have := (holds_map q (fun _ _ => ⟨ev_red h σ.size _, ev_red h _ _⟩) (ev_red h _ _)).2 k
    rw [Holds, ← dot_cancel, ‹cancel _ = []›] at this; rw [ev_red h, ev_sub]; simp only [ev_vr]; exact (ev_red h _ _).symm.trans this.symm
  dsimp only; split; swap; exact h
  split; exact h
  intro c f e; rw [Std.HashMap.getElem?_insert] at e; split at e; swap; exact h c f e
  next a _ n b => cases e; rw [ev_scl, ev_add, z, ev_cons, ev_nil, BitVec.xor_zero, BitVec.xor_zero, kmul_comm a.2, kmul_assoc, kinv_ok n, kmul_one, beq_iff_eq.1 b]
theorem elims_ok (E : Array Rq) {σ} (h : SgOk w σ) (k : ∀ q ∈ E, Holds w q) : SgOk w (E.foldl elim σ) :=
  Array.foldl_induction (fun _ s => SgOk w s) h fun i _ x => elim_ok x (k _ (Array.getElem_mem i.2))
variable (c : Cf) (off : Off) (a : Adv) (E : Nat → Env) (tm : Nat → Tm) (px : Nat → K)
def uOf (x : Nat) : K := ev (w0 c off a E tm px) (a.dl tm x)
/-- The assignment: input words by the linear map, outputs by the block -/
def wOf (x : Nat) : K := fin c off (blk (uOf c off a E tm px) (x / 256)) (x % 256)
/-- the same words but for the planes (below 166) -/
def Io (w u : Nat → K) : Prop := ∀ x, 166 ≤ x % 256 → w x = u x
variable {c off a E tm px} (h0 : a.oh 0 = none)
theorem plain_bits {ρ} {t : Tm} (h : t.plain = true) : ∀ i < 7, (tb ρ t 167).getLsbD (57 + i) = false := fun i l => by
  unfold Tm.plain at h; split at h; swap; cases h
  rw [show 57 + i = 56 + (1 + i) by omega, tb, call_bits _ _ _ _ _ (by omega)]; revert i; decide
include h0
theorem u_own {b r j} (e : a.oh b = some r) (x : 166 ≤ j) (y : j < 188) (n : ¬ ((tm r).plain = true ∧ 180 ≤ j ∧ j < 184)) : blk (uOf c off a E tm px) b j = fin c off (tb (E (r / a.S)) (tm r)) j := by
  have : b ≠ 0 := fun z => by rw [z, h0] at e; cases e
  simp only [blk, uOf, Adv.dl, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega, e]
  rw [if_neg (by omega), if_pos ⟨x, y⟩, if_neg n, ev_vr, w0_op _ (by omega)]
omit h0 in
theorem u_idle {b} (e : a.oh b = none) : blk (uOf c off a E tm px) b 167 = 0 := by
  simp only [blk, uOf, Adv.dl, show (256 * b + 167) / 256 = b by omega, show (256 * b + 167) % 256 = 167 by omega, e]
  rw [if_neg (by omega), if_pos (by omega)]; rfl
theorem fin_u {b j} (l : j < 256) (d : a.der (256 * b + j) = false) : fin c off (blk (uOf c off a E tm px) b) j = blk (uOf c off a E tm px) b j := by
  simp only [Adv.der, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega, decide_eq_false_iff_not, not_or, not_and] at d
  by_cases k : j < 180 ∨ j = 188 ∨ j = 189 ∨ 192 < j; exact fin_in k
  by_cases m : j < 188
  · cases e : a.oh b with
    | none => exact fin_cur (by rw [u_idle e]; rfl) (by by_contra n; exact d.1 (by omega) m e)
    | some r =>
      by_cases n : (tm r).plain = true ∧ 180 ≤ j ∧ j < 184
      · exact fin_cur (by rw [u_own h0 e (by omega) (by omega) (by omega)]; exact plain_bits n.1 6 (by omega)) n.2.2
      · exact fin_h (z' := tb (E (r / a.S)) (tm r)) (fun j x y => u_own h0 e x (by omega) (by omega)) m (u_own h0 e (by omega) m n)
  · obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 (d.2 (by omega) (by omega))
    refine fin_a (z' := tb (E (r / a.S)) (tm r)) (fun j x y => ?_) (by omega) (by omega)
    simp only [blk, uOf, Adv.dl, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega, e]
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨x, y⟩, ev_vr, w0_op _ (by omega)]
theorem w_u {x} (d : a.der x = false) : wOf c off a E tm px x = uOf c off a E tm px x := by
  rw [wOf, fin_u h0 (by omega) (by rwa [Nat.div_add_mod]), blk, Nat.div_add_mod]
theorem w_px {j} (x : 168 ≤ j) (y : j < 176) : wOf c off a E tm px j = px j := by
  rw [w_u h0 (by simp only [Adv.der, decide_eq_false_iff_not]; omega), uOf, Adv.dl, if_pos ⟨x, y⟩, ev_vr, w0_px x y]
theorem w_good (b) : Good c off (blk (wOf c off a E tm px) b) := by
  refine good_congr (z' := fin c off (blk (uOf c off a E tm px) b)) (fun j l _ => by rw [blk, wOf, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]) ?_
  cases e : a.oh b with
  | none => exact idle_good (u_idle e)
  | some r =>
    have g := tb_good (ρ := E (r / a.S)) (c := c) (off := off) (tm r); have f := u_own (c := c) (E := E) (off := off) (tm := tm) (px := px) h0 e (j := 167) (by omega) (by omega) (by omega)
    refine fin_good (by rw [f]; cases k : BitVec.getLsbD _ 56; exacts [.inl (g.2 k).1, .inr rfl]) ?_
    by_cases n : (tm r).plain = true
    · exact sel_clear fun i l => by rw [f]; exact plain_bits n i l
    · have v : ∀ j, 166 ≤ j → j < 188 → fin c off (blk (uOf c off a E tm px) b) j = fin c off (tb (E (r / a.S)) (tm r)) j := fun j x y =>
        have t := u_own h0 e x y fun z => n z.1; (fin_h (z' := tb (E (r / a.S)) (tm r)) (fun j x y => u_own h0 e x (by omega) (by omega)) y t).trans t
      intro i l; rw [v _ (by omega) (by omega), v _ (by omega) (by omega), v _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact g.1.2.1 i l
theorem row_ok {σ V find r} (s : SgOk (w0 c off a E tm px) σ) (v : ∀ x ∈ V, x.Holds (w0 c off a E tm px)) (h : a.row tm σ V find r = true)
    (hw : Io w (wOf c off a E tm px)) : r.Holds w := by
  have k : ∀ l, a.fit l = true → toL (back l) = l ∧ ev (w0 c off a E tm px) (red σ σ.size (sub (a.dl tm) (back l))) = ev w (back l) := fun l f => by
    simp only [Adv.fit, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at f
    refine ⟨by rw [toL, back, List.map_map]; exact (List.map_congr_left (g := id) fun e m => congrArg (Prod.mk e.1) (f e m).1.1.symm).trans (List.map_id _), ?_⟩
    rw [ev_red s, ev_sub]; exact ev_congr _ (List.forall_mem_map.2 fun e m => ((hw _ (f e m).2).trans (w_u h0 (f e m).1.2)).symm)
  simp only [Adv.row, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b, y⟩, d⟩ := h
  have e := (holds_toRow _).2 ((holds_map (u := w) _ (List.forall_mem_map.2 fun p m => ⟨(k _ (b p m).1).2, (k _ (b p m).2).2⟩) (k _ y).2).1 ((holds_toRow _).1 (d.elim (fun t => ?_) fun t => v _ (Array.mem_of_getElem? t))))
  · rwa [toRow, holds_norm, List.map_map, (k _ y).1, (List.map_congr_left (g := id) fun p m => Prod.ext (k _ (b p m).1).1 (k _ (b p m).2).1).trans (List.map_id _)] at e
  · generalize toRow _ = x at t; obtain ⟨p, q⟩ := x
    simp only [triv, Bool.and_eq_true, List.isEmpty_iff] at t; obtain ⟨rfl, rfl⟩ := t; rfl
omit h0
theorem links_map {α β γ δ} {f : α → List β} {g : γ → List δ} {u : α → γ} {v : β → δ} {l : List α} (h : ∀ x ∈ l, (f x).map v = g (u x)) : (links f l).map (Prod.map v v) = links g (l.map u) := by
  have k : ∀ m : List α, (∀ x ∈ m, x ∈ l) → (m.flatMap f).map v = (m.map u).flatMap g := fun m s => by rw [List.map_flatMap, List.flatMap_map]; exact List.flatMap_congr fun x y => h x (s x y)
  rw [links, links, ← List.zip_map, k _ fun _ => List.mem_of_mem_take, k _ fun _ => List.mem_of_mem_drop, List.map_take, List.map_drop]
/-- E k = values for the k-th statement; px = words 168..175 of block 0 (1, the public words, then anything); lk: the ports agree -/
theorem full_complete {T l} (h : full T l a = true) (hc : ∀ k, (E k).c = c) (one : px 168 = 1#64) (top : ∀ x ∈ l.zipIdx, x.1.1.Top (E x.2) px)
    (lk : ∀ y ∈ links (fun x : (Stm × Prog) × Nat => x.1.1.port.map (·.v (E x.2))) l.zipIdx, y.1 = y.2) :
    let w := wOf c off a E (a.tm (a.parts l).toArray) px
    (∀ j, 168 ≤ j → j < 176 → w j = px j) ∧ (∀ b, Good c off (blk w b)) ∧ ∀ u, Io u w → ∀ r ∈ T, r.Holds u := by
  simp only [full, fullP, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem (xs := T), List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h0⟩, h6⟩ := h
  generalize hw : w0 c off a E (a.tm (a.parts l).toArray) px = w
  have P : ∀ x ∈ a.parts l, (∀ q ∈ x.z.s, Holds w q) ∧ x.ports.map (ev w) = x.s.port.map (·.v (E x.k)) := fun x m => by
    have k := h1 x m; clear h6
    obtain ⟨⟨⟨s, p⟩, i⟩, m', rfl⟩ := List.mem_map.1 m
    simp only [Part.ok, Bool.and_eq_true, decide_eq_true_eq, same_eq] at k
    obtain ⟨⟨⟨⟨k1, k2⟩, k3, k6⟩, k4⟩, k5⟩ := k
    have g := List.mem_zipIdx_iff_getElem?.1 m'; have t := top _ m'; cases Stm.tm_inj k5; subst hw
    refine (fun this : OkInv (w0 c off a E (a.tm (a.parts l).toArray) px) (E i) (a.run i p) => ?_) (run_full (off := off) (k := i) ((w0_px (by omega) (by omega)).trans one) (w0_v ((List.getElem?_eq_some_iff.1 g).1.trans_le h2)) (by rw [hc]; exact w0_good) p k2 rfl k1 (fun r x => ⟨by rw [getElem!_pos _ r x]; exact Array.all_eq_true.1 k6 r x, fun j y => ?_⟩)
      ⟨t.1, fun i z u => (w0_px (by omega) (by have := (List.getElem?_eq_some_iff.1 u).1; simp only [Prog.stm, List.length_map] at this; omega)).trans (t.2 i z u)⟩)
    · exact ⟨this.2, by simp only [Part.ports, Prog.stm, List.map_map]; exact List.map_congr_left fun e _ => this.1.v _⟩
    · have n : (a.S * i + r) / a.S = i ∧ (a.S * i + r) % a.S = r := by
        have := x.trans_le k3; rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; exact ⟨rfl, rfl⟩
      rw [show a.nv + a.S * i + 1 + r = a.nv + 1 + (a.S * i + r) by omega, w0_op _ y, Adv.tm, n.1, n.2, hc]
      simp only [Adv.parts, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx, g, Option.map_some, Nat.zero_add]
  have R : ∀ q ∈ ((a.parts l).flatMap (·.z.s.toList) ++ (links Part.ports (a.parts l)).map fun x => eqR x.1 x.2).toArray, Holds w q := by
    simp only [List.mem_toArray, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, holds_eq, Array.mem_toList_iff]
    refine ⟨fun x m => (P x m).1, fun y m => lk (Prod.map (ev w) (ev w) y) ?_⟩
    have := links_map (u := fun x : Part => ((x.s, x.p), x.k)) (g := fun x => x.1.1.port.map (·.v (E x.2))) fun x m => (P x m).2
    rw [show (a.parts l).map _ = l.zipIdx by rw [Adv.parts, List.map_map]; exact List.map_id _] at this
    exact this ▸ List.mem_map_of_mem m
  have S := elims_ok _ (elims_ok (σ := {}) (Array.filter (fun q => q.1 = [] ∧ q.2.length < 2) _) (fun c f e => by simp at e) fun q m => R q (Array.mem_filter.1 m).1) R
  subst hw
  refine ⟨fun _ => w_px h0, w_good h0, fun _ i r m => row_ok h0 S (fun x m => ?_) (h6 r m) i⟩
  obtain ⟨q, m', rfl⟩ := Array.mem_map.1 m
  exact (holds_toRow _).2 ((holds_map q (fun _ _ => ⟨ev_red S _ _, ev_red S _ _⟩) (ev_red S _ _)).2 (R q (Array.mem_filter.1 m').1))
variable {ν W : Type} [DecidableEq W] {R : Rel ν} {o : LedgerRules.Ops W} {cv : Nat → Dg} {dec : Dg → W} {enc : W → Dg}
/-- the limbs of a witness -/
def limbsOf (enc : W → Dg) (v : Vars W UInt64 Bool) (i : Nat) : K := if i % 6 = 4 then (v.n (i / 6)).toBitVec else if i % 6 = 5 then bitK (v.b (i / 6)) else (enc (v.w (i / 6))).l.getD (i % 6) 0
theorem mets_idx : ∀ (gs : List (Stm × Prog)) (q σ n), Mets c (gs.map (·.1)) q σ → (∀ i, E (n + i) = ⟨σ.getD i 0, c, fun _ _ => []⟩) →
    (∀ x ∈ gs.zipIdx n, ∀ z ∈ x.1.1.zs, z.v (E x.2) = 0) ∧ ((gs.zipIdx n).flatMap fun x => x.1.1.port.map (·.v (E x.2))) = q
  | [], _, _, _, h, _ => ⟨nofun, h.symm⟩
  | g :: gs, q, s :: σ, n, h, e => by
    have := mets_idx gs _ σ (n + 1) h.2 fun i => by rw [Nat.add_right_comm]; exact e (i + 1)
    have z : E n = _ := e 0
    rw [List.zipIdx_cons, List.flatMap_cons, this.2, List.forall_mem_cons, z]
    exact ⟨⟨h.1.1, this.1⟩, (congrArg (· ++ _) h.1.2).trans (List.take_append_drop ..)⟩
omit [DecidableEq W] in
/-- copies of one verifier, one on each (key, message) -/
theorem mets_pairs {G : Stm} : ∀ (l : List (W × W)) (gs : List Prog), gs.length = l.length → (∀ x ∈ l, ∃ σ, G.Met c ((enc x.1).l ++ (enc x.2).l) σ) →
    ∃ σ, Mets c ((gs.map (G, ·)).map (·.1)) ((pairs l).flatMap fun x => (enc x).l) σ
  | [], [], _, _ => ⟨[], rfl⟩
  | x :: l, _ :: gs, e, h => by
    obtain ⟨s, a⟩ := h x (.head _); obtain ⟨σ, b⟩ := mets_pairs l gs (Nat.succ.inj e) fun y m => h y (.tail _ m)
    have n : G.port.length = 8 := by simpa [D.l] using congrArg List.length a.2
    exact ⟨s :: σ, by rw [n]; exact a, by rw [n]; exact b⟩
/-- RELATION => ROWS. The verifiers gs pass on the port words q; X gives the words 173..175 (id, key), off the output of idle blocks. -/
def Rel.asg (R : Rel ν) (o : LedgerRules.Ops W) (c : Cf) (cv : Nat → Dg) (dec : Dg → W) (enc : W → Dg) (p : Prog) (gs : List (Stm × Prog)) (a : Adv) (off : Off) (v : Vars W UInt64 Bool) (σ : List (Nat → K)) (y : W) (X : Nat → K) : Nat → K :=
  wOf c off a (fun | 0 => ⟨limbsOf enc v, c, extH o dec enc⟩ | i + 1 => ⟨σ.getD i 0, c, fun _ _ => []⟩) (a.tm (a.parts ((R.stm cv, p) :: gs)).toArray)
    fun j => if j = 168 then 1#64 else if j < 173 then (enc y).l.getD (j - 169) 0 else X j
theorem rel_asg (hN : R.Natural) (h : RealOn o c cv dec enc) {ex n p gs} (k : R.fullL cv ex n p gs a = true) {v y q} (t : R.Holds o v y q) {σ q'}
    (m : Mets c (gs.map (·.1)) q' σ) (z : ∀ x ∈ (q.flatMap fun x => (enc x).l).zip q', x.1 = x.2) (off : Off) (X : Nat → K) : let w := R.asg o c cv dec enc p gs a off v σ y X
    w 168 = 1#64 ∧ d4 w 169 = enc y ∧ (∀ j, 173 ≤ j → j < 176 → w j = X j) ∧ (∀ b, Good c off (blk w b)) ∧ ∀ u, Io u w → ∀ r ∈ table (parse ex) n, r.Holds u := by
  let ρ : Env := ⟨limbsOf enc v, c, extH o dec enc⟩; let px := fun j => if j = 168 then 1#64 else if j < 173 then (enc y).l.getD (j - 169) 0 else X j
  have e : after (evF ρ dec) vars = v := by
    have m : ∀ i, ∀ j < 6, limbsOf enc v (6 * i + j) = if j = 4 then (v.n i).toBitVec else if j = 5 then bitK (v.b i) else (enc (v.w i)).l.getD j 0 := fun i j l => by
      rw [limbsOf, show (6 * i + j) % 6 = j by omega, show (6 * i + j) / 6 = i by omega]
    obtain ⟨a, b, d⟩ := v; unfold after; congr 1 <;> funext i
    · exact (congrArg dec (D.ext (m i 0 (by omega)) (m i 1 (by omega)) (m i 2 (by omega)) (m i 3 (by omega)))).trans (h.de _)
    · exact congrArg UInt64.ofBitVec (m i 4 (by omega))
    · show decide (bitK (limbsOf enc _ (6 * i + 5) = 1) = 1) = d i
      rw [m i 5 (by omega)]; show decide (bitK (bitK (d i) = 1) = 1) = d i; cases d i <;> rfl
  have s := (stm_iff (R := ⟨R.cks, R.out, fun _ _ => []⟩) (ρ := ρ) (fun x v => ⟨(hN x v).1, (hN x v).2.1, rfl⟩) h rfl (w := px) (pc := []) rfl).2
    (by rw [e, show d4 px 169 = enc y from rfl, h.de]; exact ⟨t.1, t.2.1, rfl⟩)
  have pq : (R.stm cv).port.map (·.v ρ) = q.flatMap fun x => (enc x).l := by
    rw [← t.2.2, ← e, (hN (hom (ρ := ρ) h rfl) vars).2.2, Rel.stm, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun x _ => by show _ = (enc (dec _)).l; rw [h.ed]; rfl
  simp only [Rel.fullL, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at k
  let E : Nat → Env := fun | 0 => ρ | i + 1 => ⟨σ.getD i 0, c, fun _ _ => []⟩
  have u := mets_idx (E := E) gs _ σ 1 m fun i => by rw [Nat.add_comm]
  obtain ⟨a, b, d⟩ := full_complete (c := c) (off := off) (E := E) (px := px) k.2 (fun i => by cases i <;> rfl) rfl
    (List.forall_mem_cons.2 ⟨⟨s.1, s.2.1⟩, fun x l => ⟨u.1 x l, fun _ _ e => by rw [k.1 _ (List.fst_mem_of_mem_zipIdx l)] at e; cases e⟩⟩)
    (by rw [← pq, ← u.2, ← List.append_nil (List.map _ _)] at z; exact z)
  exact ⟨a 168 (by omega) (by omega), D.ext (a 169 (by omega) (by omega)) (a 170 (by omega) (by omega)) (a 171 (by omega) (by omega)) (a 172 (by omega) (by omega)),
    fun j x l => (a j (by omega) l).trans ((if_neg (by omega)).trans (if_neg (by omega))), b, d⟩
theorem zip_self {l : List K} : ∀ x ∈ l.zip l, x.1 = x.2 := by simp only [List.zip_eq_zipWith, List.zipWith_self, List.forall_mem_map, implies_true]
theorem rel_full (hN : R.Natural) (h : RealOn o c cv dec enc) {ex n p gs} (k : R.fullL cv ex n p gs a = true) {v y q} (t : R.Holds o v y q)
    (m : gs = [] ∨ ∃ σ, Mets c (gs.map (·.1)) (q.flatMap fun x => (enc x).l) σ) (off : Off) (X : Nat → K) :
    ∃ w, w 168 = 1#64 ∧ d4 w 169 = enc y ∧ (∀ j, 173 ≤ j → j < 176 → w j = X j) ∧ (∀ b, Good c off (blk w b)) ∧ ∀ u, Io u w → ∀ r ∈ table (parse ex) n, r.Holds u := by
  obtain rfl | ⟨σ, m⟩ := m; exacts [⟨_, rel_asg hN h k t (σ := []) (q' := []) rfl (by simp) off X⟩, ⟨_, rel_asg hN h k t m zip_self off X⟩]
#print axioms full_complete
#print axioms rel_full
end CompiledCircuits
