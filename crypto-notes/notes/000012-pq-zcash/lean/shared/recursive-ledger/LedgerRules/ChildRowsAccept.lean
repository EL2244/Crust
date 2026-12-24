import LedgerRules.HiddenChildVerifierLemmas
import LedgerRules.BlockFacts
import LedgerRules.ExpandedTableGlue
import TowerProofs.ChildLayout
/-! Rows of the leaf => the child's verifier accepts. The verifier is the tree of the text: its schedule, then one test, that the arithmetic rows have a solution on the transcript. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.HiddenVerifierText
open TowerField TowerProofs Classical
open Leaf hiding Out
open TowerProofs.HiddenChildSlice hiding tg
open Rows (In Out)
abbrev Bd := List (ℕ × K)
abbrev Tree := IOP (List K) Cell (List K) Bd
def On (σ : ℕ → K) (a : Bd) : Prop := ∀ e ∈ a, σ e.1 = e.2
def hb : List Bool → ℕ
  | [] => 0 | true :: s => hb s + 3 | false :: s => hb s + 1
def lo (k : ℕ) : ℕ := if k % 4 = 3 then k / 4 else k % 4
def up (k : ℕ) : ℕ := if k % 4 = 3 then 2 else k / 4
def route (x : ℕ) : List Bool → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, r => r
  | true :: s, G, r => route x s (G + 1) ((2 * G + 1, up (x / 2 ^ hb s % 8)) :: (2 * G, lo (x / 2 ^ hb s % 8)) :: r)
  | false :: s, G, r => route x s (G + 1) ((2 * G, x / 2 ^ hb s % 2) :: r)
def lf (s : ℕ) : K := v0 ^^^ if s = 0 then 0 else if s = 1 then c1 else c2
def bits (x : ℕ) : List Gp → Bd
  | [] => [] | .tri _ _ p q r :: s => let k := x / 2 ^ ht s % 8; (p, .ofNat 64 (k / 4)) :: (q, .ofNat 64 (k / 2 % 2)) :: (r, .ofNat 64 (k % 2)) :: bits x s
  | .one b :: s => (256 * b + 167, lf (x / 2 ^ ht s % 2)) :: bits x s
def reads (l d : ℕ) : List (Qr × ℕ) → Bd → (Bd → Tree) → Tree
  | [], a, k => k a
  | q :: r, a, k => .read l (q.2 + 2 ^ d * q.1.j) fun w => reads l d r (a ++ q.1.cols.zip w ++ bits q.2 q.1.gs) k
def sqw (s : Sp) (c : Cell) : List K := s.sq.zipIdx.flatMap fun q => let y := c (.ofNat _ (q.2 + 1)); y.lo.l ++ y.hi.l
variable (t : Text) (A : (ℕ → K) → Prop)
noncomputable def go : List Sp → Bd → Tree
  | [], a => if ∃ σ, On σ a ∧ A σ then .ret a else .rej
  | s :: l, a => .send 8 fun m => let d := t.dp s.l
    let k := fun c : Cell => if (c 0).hi.d &&& .ofNat 64 (2 ^ s.g - 1) = 0#64 then reads s.l d (s.ix.zipIdx.flatMap fun x => x.1.qs.zipIdx.map fun q => (q.1, ((sqw s c).getD x.2 0).toNat / 2 ^ (q.2 * d) % 2 ^ d))
      (a ++ (List.range' (256 * s.b + 168) 8).zip m ++ (if s.hi then (List.range' (256 * s.b + 180) 4).zip (c 0).hi.l else []) ++ (s.sq.flatMap outs).zip (sqw s c)) (go l) else .rej
    if s.cm = 0 then .coin 0 k else .commit 0 (.coin 0 k)
def dd (σ : ℕ → K) (o : ℕ) : Rows.D := ⟨σ o, σ (o + 1), σ (o + 2), σ (o + 3)⟩
@[reducible] def hf : HF := ⟨Unit, fun _ => dd (t.fd.getD · 0) 0, fun _ _ _ => rfl, fun _ n => (t.sp.map (·.cm)).getD n 0, fun _ => t.nc, fun _ => t.nw, fun _ => t.dp, fun _ l i => route i (shape (t.dp l)) 0 []⟩
def cv (d : Dg) : Rows.D := ⟨d.a, d.b, d.c, d.d⟩
/-- what is asked of a log of calls: those on the slice are in B -/
def Sub (Lg : Calls) (B : In × Out → Prop) : Prop := ∀ u k p q lo hi, Lg u 0x1b00000040 k p q lo hi → u.toNat / 4294967296 = 0x4000 → B (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩)
def zin (σ : ℕ → K) (b : ℕ) : In := ⟨dd σ (256 * b + 176), cT (σ (256 * b + 166)), dd σ (256 * b + 168), dd σ (256 * b + 172)⟩
theorem xa {i a b : ℕ} (h : b < 2 ^ i) : 2 ^ i * a ^^^ b = 2 ^ i * a + b := Nat.eq_of_testBit_eq fun j => by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]; split
  · simp [show ¬ j ≥ i by omega]
  · simp [show j ≥ i by omega, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (show i ≤ j by omega)))]
theorem top {h} {b y : K} (l : h < 64) (u : Bit b) (v : y.toNat < 2 ^ h) : (kmul (.twoPow 64 h) b ^^^ y).toNat = 2 ^ h * b.toNat + y.toNat := by
  rcases u with rfl | rfl; simp
  rw [kmul_one, BitVec.toNat_xor, BitVec.toNat_twoPow_of_lt l]; simpa using xa (a := 1) v
theorem shl (s) : ∀ d (a : K), a.toNat < 2 ^ d → s + d ≤ 64 → (kmul (.twoPow 64 s) a).toNat = 2 ^ s * a.toNat
  | 0, a, h, _ => by rw [show a = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h)]; simp
  | d + 1, a, h, l => by
    have p : ∀ s < 64, ∀ d < 64 - s, kmul (.twoPow 64 s) (.twoPow 64 d) = .twoPow 64 (s + d) := by decide +kernel
    have m := Nat.mod_lt a.toNat (Nat.two_pow_pos d); have e : (BitVec.ofNat 64 (a.toNat % 2 ^ d)).toNat = a.toNat % 2 ^ d := Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt a.isLt)
    have q : a.toNat / 2 ^ d < 2 := Nat.div_lt_of_lt_mul h; have b : Bit (.ofNat 64 (a.toNat / 2 ^ d)) := by generalize a.toNat / 2 ^ d = z at q; interval_cases z <;> simp [Bit]
    have f : (BitVec.ofNat 64 (a.toNat / 2 ^ d)).toNat = a.toNat / 2 ^ d := Nat.mod_eq_of_lt (by omega)
    have i := shl s d _ (e ▸ m) (by omega)
    conv_lhs => rw [show a = _ from BitVec.eq_of_toNat_eq (((top (by omega) b (e ▸ m)).trans (by rw [e, f, Nat.div_add_mod])).symm), kmul_xor, ← kmul_assoc, p s (by omega) d (by omega)]
    rw [top (by omega) b (by rw [i, e, pow_add]; exact Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos s)), i, e, f, pow_add, mul_assoc, ← mul_add, Nat.div_add_mod]
variable {σ : ℕ → K} {t A}
theorem pack (d) : ∀ (qs : List Qr) k, (k + qs.length) * d ≤ 64 → (∀ q ∈ qs, (σ q.idx).toNat < 2 ^ d) → ∃ N, (ev σ ((qs.zipIdx k).map fun q => (q.1.idx, .twoPow 64 (q.2 * d)))).toNat = 2 ^ (k * d) * N ∧
    ∀ i q, qs[i]? = some q → N / 2 ^ (i * d) % 2 ^ d = (σ q.idx).toNat
  | [], _, _, _ => ⟨0, rfl, nofun⟩
  | q :: l, k, h, b => by
    obtain ⟨N, e, u⟩ := pack d l (k + 1) (by rwa [add_right_comm]) fun _ m => b _ (.tail _ m)
    have c := b q (.head _)
    refine ⟨(σ q.idx).toNat + 2 ^ d * N, ?_, fun i y m => ?_⟩
    · rw [List.zipIdx_cons, List.map_cons, ev_cons, BitVec.toNat_xor, e, shl _ d _ c (show k * d + d ≤ 64 by simp only [List.length_cons, add_mul, one_mul] at h; omega), Nat.xor_comm, xa (by rw [add_mul, one_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos _))]; ring
    · cases i with
      | zero => cases m; simp [Nat.mod_eq_of_lt c]
      | succ i => rw [add_mul, one_mul, add_comm _ d, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt c, zero_add]; exact u i y m
theorem eqs_ok {a b n} : (∀ q ∈ eqs a b n, Holds σ q) ↔ ∀ i < n, σ (a + i) = σ (b + i) := by simp only [eqs, List.forall_mem_map, List.mem_range, holds_eq, ev_vr]
theorem dd_eq {a b} (h : ∀ i < 4, σ (a + i) = σ (b + i)) : dd σ a = dd σ b := by unfold dd; rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), show σ a = σ b from h 0 (by omega)]
theorem on_zip : ∀ (c : List ℕ) {w : List K}, w <+: c.map σ → On σ (c.zip w)
  | [], _, _ | _ :: _, [], _ => nofun
  | _ :: c, _ :: _, h => have h := List.cons_prefix_cons.1 h; List.forall_mem_cons.2 ⟨h.1.symm, on_zip c h.2⟩
theorem sel {p q r a b : K} (x : Bit p) (y : Bit q) (z : Bit r) (h1 : kmul q (kmul c1 r) = a ^^^ (b ^^^ (kmul c2 q ^^^ (kmul c1 p ^^^ kmul c1 r)))) (h2 : kmul (p ^^^ 5) (kmul q (kmul c1 r)) = b ^^^ (v0 ^^^ kmul c1 p)) :
    let k := 4 * p.toNat + 2 * q.toNat + r.toNat; (a = lf (lo k) ∧ b = lf (up k) ∧ lo k < 3 ∧ up k < 3) ∧ p = .ofNat 64 (k / 4) ∧ q = .ofNat 64 (k / 2 % 2) ∧ r = .ofNat 64 (k % 2) ∧ k < 8 := by
  have s : ∀ {u v w : K}, u = v ^^^ w → v = u ^^^ w := fun e => by rw [e, BitVec.xor_assoc]; simp
  rw [s h1, s h2]; rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> rcases z with rfl | rfl <;> decide +kernel
variable {Lg B} (hL : Sub Lg B) (one : σ 168 = 1#64)
include one
theorem cst_ok {a k} : Holds σ (cst a k) ↔ σ a = k := by rw [cst, holds_eq, ev_vr, ev_ck one]
theorem and_ok {b x n y} (bk : BK Lg (RowChecker.blk σ b)) (h : ∀ q ∈ andR b x n y, Holds σ q) : ev σ y = σ x &&& .ofNat 64 (2 ^ n - 1) := by
  simp only [andR, List.forall_mem_cons, holds_eq, cst_ok one, ev_vr] at h; rw [h.2.2.1, ← h.1, ← h.2.1]; exact bk.2.2.2.2.2
include hL
theorem gate {b k a j u} (bk : BK Lg (RowChecker.blk σ b)) (e : σ (256 * b + 166) = tg k a j) (f : σ (256 * b + 167) = u) (g : u.getLsbD 56 = true ∧ u &&& 0xff000000ff = 0x1b00000040) (bd : k < 16 ∧ a < 65536 ∧ j < 4096) :
    Is (zin σ b) k a j ∧ ∃ y, B (zin σ b, ⟨dd σ (256 * b + 184), y⟩) ∧ (u.getLsbD 63 = true → y = dd σ (256 * b + 180)) := by
  subst f; obtain ⟨y, m, n⟩ := bk.1 g.1
  have i : Is (zin σ b) k a j := by have := is_st (zin σ b) bd; unfold st at this; unfold zin; rw [e]; exact this
  rw [show RowChecker.blk σ b 167 &&& _ = _ from g.2] at m
  exact ⟨i, cv y, hL _ _ _ _ _ y m i.1.2, fun x => congrArg cv (n x).symm⟩
theorem call_ok {b k a j hi} (bk : BK Lg (RowChecker.blk σ b)) (h : ∀ q ∈ call b (tg k a j) hi, Holds σ q) (bd : k < 16 ∧ a < 65536 ∧ j < 4096) :
    Is (zin σ b) k a j ∧ ∃ y, B (zin σ b, ⟨dd σ (256 * b + 184), y⟩) ∧ (hi = true → y = dd σ (256 * b + 180)) := by
  simp only [call, List.forall_mem_cons, cst_ok one] at h
  exact (gate hL one bk h.1 h.2.1 (by cases hi <;> decide) bd).imp_right (·.imp fun _ x => ⟨x.1, fun e => x.2 (by subst e; decide)⟩)
theorem node_ok {l u b v s a w} {r : List (ℕ × ℕ)} (bk : BK Lg (RowChecker.blk σ b)) (h : ∀ q ∈ node l u b v, Holds σ q) (f : σ (256 * b + 167) = lf s) (n : s < 3) (bd : l < 65536 ∧ u < 4096) (o : ∀ p ∈ r.head?, p.1 < u)
    (p : Path B l a w r (dd σ (256 * v + 184))) : Path B l a w ((u, s) :: r) (dd σ (256 * b + 184)) := by
  rw [node, List.forall_mem_cons, cst_ok one, eqs_ok] at h
  obtain ⟨i, y, m, -⟩ := gate hL one bk h.1 f (by interval_cases s <;> decide) ⟨by omega, bd⟩
  have g : ∀ j < 4, σ (256 * b + 180 + j) = σ (256 * b + Block.inW (4 * s) + j) := fun j c => by
    have := bk.2.1 (4 * s + j) (by omega) (by rw [RowChecker.blk, f]; interval_cases s <;> interval_cases j <;> decide)
    interval_cases s <;> interval_cases j <;> exact this
  refine .node (y := ⟨_, y⟩) i o m ?_
  rw [← dd_eq h.2, dd_eq g] at p; interval_cases s <;> exact p
theorem col_ok {l} (bl : l < 65536) : ∀ cs a v w, Cn B l a w (dd σ (256 * v + 184)) → (∀ q ∈ colR l cs a v, Holds σ q) → (∀ b ∈ cs, BK Lg (RowChecker.blk σ b)) → a + cs.length < 4096 →
    Cn B l (a + cs.length) (w ++ (cs.flatMap fun b => List.range' (256 * b + 168) 8).map σ) (dd σ (256 * cs.getLastD v + 184))
  | [], _, _, _, c, _, _, _ => by simpa using c
  | b :: r, a, v, w, c, h, k, n => by
    simp only [colR, List.forall_mem_append, eqs_ok, List.length_cons] at h n
    obtain ⟨i, y, m, -⟩ := call_ok hL one (k b (.head _)) h.1.2 ⟨by omega, bl, by omega⟩
    have := col_ok bl r (a + 1) b _ (.next (y := ⟨_, y⟩) i m (dd_eq h.1.1 ▸ c)) h.2 (fun _ m => k _ (.tail _ m)) (by omega)
    rw [List.getLastD_cons, List.length_cons, ← add_assoc, add_right_comm, List.flatMap_cons, List.map_append, ← List.append_assoc]; exact this
theorem climb {l a w} (bl : l < 65536) : ∀ gs G v, (∀ q ∈ gpR l gs G v, Holds σ q) → (∀ b ∈ blks gs, BK Lg (RowChecker.blk σ b)) → G + ht gs ≤ 64 → hb (gs.map Gp.t) = ht gs ∧ (ev σ (idF gs)).toNat < 2 ^ ht gs ∧
    ∀ x, x % 2 ^ ht gs = (ev σ (idF gs)).toNat → On σ (bits x gs) ∧ ∀ r : List (ℕ × ℕ), (∀ p ∈ r.head?, p.1 < 2 * G) → Path B l a w r (dd σ (256 * v + 184)) → Path B l a w (route x (gs.map Gp.t) G r) (dd σ (256 * last gs v + 184))
  | [], _, _, _, _, _ => ⟨rfl, one_pos, fun _ _ => ⟨nofun, fun _ _ p => p⟩⟩
  | .tri u y p q r :: s, G, v, h, k, n => by
    simp only [gpR, List.forall_mem_append, List.forall_mem_cons, blks, ht, holds_prs, dot_fx, holds_mul, ev_cons, ev_nil, ev_vr, ev_add, one_kmul, BitVec.xor_zero, one, kmul_one, List.map_cons, List.map_nil, dotF, fadd, fmul,
      List.getD_nil, BitVec.ofNat_eq_ofNat, kmul_comm (σ r) (σ q), kmul_comm (σ r) (σ p), kmul_comm (σ q) (σ p), BitVec.xor_self, BitVec.zero_xor] at h k n
    obtain ⟨⟨⟨⟨b1, b2, b3, s1, s2, -⟩, n1⟩, n2⟩, h⟩ := h
    have bp := (kmul_idem _).1 b1.symm; have br := (kmul_idem _).1 b2.symm
    have bq : Bit (σ q) := (kmul_idem _).1 (by rw [← b2, BitVec.xor_comm (kmul (σ p) _), BitVec.xor_assoc (kmul (σ q) _), BitVec.xor_self, BitVec.xor_zero] at b3; exact (BitVec.xor_left_inj _).1 b3.symm)
    obtain ⟨e0, e1, e2⟩ := climb bl s (G + 1) y h k.2.2 (by omega)
    obtain ⟨f, g⟩ := sel bp bq br s1 (s1 ▸ s2)
    have lt : ∀ {z : K}, Bit z → z.toNat ≤ 1 := by rintro _ (rfl | rfl) <;> decide
    have t1 := top (by omega) br e1; have := Nat.mul_le_mul_left (2 ^ ht s) (lt br); have := Nat.mul_le_mul_left (2 ^ (ht s + 1)) (lt bq)
    have t2 := top (h := ht s + 1) (by omega) bq (t1.trans_lt (by omega)); have t3 := top (h := ht s + 2) (by omega) bp (t2.trans_lt (by rw [t1, pow_add _ _ 2]; omega))
    have ee : (ev σ (idF (.tri u y p q r :: s))).toNat = (ev σ (idF s)).toNat + 2 ^ ht s * (4 * (σ p).toNat + 2 * (σ q).toNat + (σ r).toNat) := t3.trans (by rw [t2, t1]; ring)
    rw [ee]; generalize 4 * (σ p).toNat + 2 * (σ q).toNat + (σ r).toNat = κ at f g
    refine ⟨congrArg (· + 3) e0, by have := Nat.mul_le_mul_left (2 ^ ht s) (Nat.le_of_lt_succ g.2.2.2); rw [ht, pow_add]; omega, fun x e => ?_⟩
    rw [ht, pow_add, Nat.mod_mul] at e
    obtain ⟨rfl, c⟩ := Coin.ix (Nat.mod_lt _ (Nat.two_pow_pos _)) e1 e
    refine ⟨by simpa only [On, bits, List.forall_mem_cons] using ⟨g.1, g.2.1, g.2.2.1, (e2 x c).1⟩, fun ρ o z => ?_⟩
    simp only [List.map_cons, Gp.t, route, e0]
    exact (e2 x c).2 _ (by simp; omega) (node_ok hL one k.2.1 n2 f.2.1 f.2.2.2 ⟨bl, by omega⟩ (by simp) (node_ok hL one k.1 n1 f.1 f.2.2.1 ⟨bl, by omega⟩ o z))
  | .one b :: s, G, v, h, k, n => by
    simp only [gpR, List.forall_mem_append, List.forall_mem_cons, blks, ht, holds_mul, ev_cons, ev_nil, one_kmul, BitVec.xor_zero, one, kmul_one, BitVec.ofNat_eq_ofNat, kmul_eq_zero, BitVec.xor_eq_zero_iff] at h k n
    obtain ⟨e0, e1, e2⟩ := climb bl s (G + 1) b h.2 k.2 (by omega)
    obtain ⟨κ, f, g, c⟩ : ∃ κ < 2, σ (256 * b + 167) = lf κ ∧ kmul (σ (256 * b + 167) ^^^ v0) i1 = .ofNat 64 κ := by rcases h.1.1 with e | e <;> rw [e] <;> decide +kernel
    have ee : (ev σ (idF (.one b :: s))).toNat = (ev σ (idF s)).toNat + 2 ^ ht s * κ := by
      simp only [idF, ev_app, ev_scl, ev_cons, ev_nil, one, BitVec.ofNat_eq_ofNat, one_kmul, kmul_one, BitVec.xor_zero, c]
      rw [kmul_comm, top (by omega) (by interval_cases κ <;> simp [Bit]) e1, add_comm]; interval_cases κ <;> rfl
    rw [ee]
    refine ⟨congrArg (· + 1) e0, by have := Nat.mul_le_mul_left (2 ^ ht s) (Nat.le_of_lt_succ f); rw [ht]; omega, fun x e => ?_⟩
    rw [ht, pow_add, Nat.mod_mul] at e
    clear c; obtain ⟨rfl, c⟩ := Coin.ix (Nat.mod_lt _ (Nat.two_pow_pos _)) e1 e
    refine ⟨List.forall_mem_cons.2 ⟨g, (e2 x c).1⟩, fun ρ o z => ?_⟩
    simp only [List.map_cons, Gp.t, route, e0]
    exact (e2 x c).2 _ (by simp) (node_ok hL one k.1 h.1.2 g (by omega) ⟨bl, by omega⟩ o z)
omit one hL in
theorem hb_shape (d) : hb (shape d) = d ∧ ∀ x, 0 < d → route x (shape d) 0 [] ≠ [] := by
  have a : ∀ n l, hb (.replicate n true ++ l) = hb l + 3 * n ∧ hb (.replicate n false) = n := fun n l => by induction n <;> simp_all [List.replicate_succ, hb]; omega
  have b : ∀ x s G r, hb s ≠ 0 ∨ r ≠ [] → route x s G r ≠ [] := fun x s => by induction s with | nil => simp [hb, route] | cons c s ih => cases c <;> exact fun _ _ _ => ih _ _ (.inr nofun)
  have c : hb (shape d) = d := by rw [shape, (a _ _).1, (a _ []).2]; omega
  exact ⟨c, fun x p => b _ _ _ _ (.inl (by omega))⟩
/-- one query -/
def Ok (B : In × Out → Prop) (σ : ℕ → K) (l : ℕ) (r : List ℕ) (q : Qr × ℕ) : Prop := On σ (bits q.2 q.1.gs) ∧ (hf t).Opn () B l (r.map (zin σ)) (q.2 + 2 ^ t.dp l * q.1.j) ((q.1.cols.map σ).take (t.nw l))
theorem qr_ok {l r} {q : Qr} (h : ∀ x ∈ q.R l r, Holds σ x) (k : ∀ b ∈ q.c0 :: q.cs ++ blks q.gs, BK Lg (RowChecker.blk σ b)) (n : l < 65536 ∧ 0 < t.dp l ∧ t.nc l < 4096 ∧ t.dp l ≤ 64)
    (c : (q.cs.length = t.nc l ∧ q.gs.map Gp.t = shape (t.dp l)) ∧ q.j / 2 < r.length) (s : ∀ b ∈ r, (tag (zin σ b)).1 = 1) : (σ q.idx).toNat < 2 ^ t.dp l ∧ Ok (t := t) B σ l r (q, (σ q.idx).toNat) := by
  simp only [Qr.R, List.forall_mem_append, List.forall_mem_cons, eqs_ok, holds_eq, ev_vr] at h k
  obtain ⟨i, y, m, -⟩ := call_ok hL one k.1.1 h.1.1.1 ⟨by omega, n.1, by omega⟩
  have u := col_ok hL one n.1 _ _ _ _ (.first (y := ⟨_, y⟩) i m) h.1.1.2 k.1.2 (by omega)
  have a : ∀ gs, hb (gs.map Gp.t) = ht gs := fun gs => by induction gs with | nil => rfl | cons g _ ih => cases g <;> simp [hb, ht, Gp.t, ih]
  have e : ht q.gs = t.dp l := by rw [← a, c.1.2, (hb_shape _).1]
  obtain ⟨-, e1, e2⟩ := climb hL one n.1 _ _ _ h.1.2 k.2 (by omega)
  rw [e, ← h.2.1] at e1 e2; rw [zero_add, c.1.1] at u
  refine ⟨e1, (e2 _ (Nat.mod_eq_of_lt e1)).1, zin σ r[q.j / 2], by simp [(dm e1 _).2, c.2], s _ (List.getElem_mem _), (hb_shape _).2 _ n.2.1, _, ?_, rfl⟩
  have := (e2 _ (dm e1 q.j).1).2 [] nofun (.col u)
  rw [dd_eq h.2.2, c.1.2, List.getD_eq_getElem _ _ c.2] at this
  dsimp only; rw [(dm e1 _).2]; rcases Nat.mod_two_eq_zero_or_one q.j with z | z <;> rw [z] at this ⊢ <;> exact this
omit one hL in
theorem reads_ex {l s H R r o} {k : Bd → Tree} (m : R[l]? = some (r.map (zin σ))) : ∀ qs a, (∀ q ∈ qs, Ok (t := t) B σ l r q) →
    Ex B (hf t) () (k (a ++ qs.flatMap fun q => q.1.cols.zip ((q.1.cols.map σ).take (t.nw l)) ++ bits q.2 q.1.gs)) s H R o → Ex B (hf t) () (reads l (t.dp l) qs a k) s H R o
  | [], _, _, e => by simpa [reads] using e
  | q :: qs, a, h, e => .read m (h q (.head _)).2 (reads_ex m qs _ (fun _ m => h _ (.tail _ m)) (by simpa using e))
theorem go_ex (rw : A σ) : ∀ l H R a, (∀ q ∈ (walk t l H R).1, Holds σ q) → (∀ b ∈ (walk t l H R).2.1, BK Lg (RowChecker.blk σ b)) → (walk t l H R).2.2 = true → On σ a →
    (∀ b ∈ H, (tag (zin σ b)).1 = 1) → (∀ r ∈ R, r ⊆ H) → ∃ o, On σ o ∧ Ex B (hf t) () (go t A l a) (H.head?.elim ((hf t).fd ()) fun v => dd σ (256 * v + 184)) (H.map (zin σ)) (R.map (·.map (zin σ))) o
  | [], _, _, a, _, _, _, o, _, _ => ⟨a, o, by rw [go, if_pos ⟨σ, o, rw⟩]; exact .ret⟩
  | s :: l, H, R, a, h, k, c, o, u, v => by
    simp only [walk, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, eqs_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h k c
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h; obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := k; obtain ⟨⟨⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩, c2⟩, c3⟩ := c
    obtain ⟨i, y, m, e⟩ := call_ok hL one k1 h2 ⟨by omega, n1, by omega⟩
    have u' : ∀ b ∈ s.b :: H, (tag (zin σ b)).1 = 1 := List.forall_mem_cons.2 ⟨by rw [i.2], u⟩
    have v' : ∀ r ∈ R ++ nr s H, r ⊆ s.b :: H := List.forall_mem_append.2 ⟨fun r m _ x => .tail _ (v r m x), fun r m _ x => by
      unfold nr at m; split at m; cases m; cases List.mem_singleton.1 m; exact List.mem_of_mem_take (List.mem_reverse.1 x)⟩
    generalize hr : (R ++ nr s H).getD s.l [] = r at h5 c2
    have sr : ∀ b ∈ r, (tag (zin σ b)).1 = 1 := fun b x => by rw [← hr, List.getD_eq_getElem?_getD] at x; cases g : (R ++ nr s H)[s.l]? <;> rw [g] at x; cases x; exact u' _ (v' _ (List.mem_of_getElem? g) x)
    let W := (s.sq.flatMap outs).map σ
    have ok : ∀ q ∈ s.ix.zipIdx.flatMap fun x => x.1.qs.zipIdx.map fun q => (q.1, (W.getD x.2 0).toNat / 2 ^ (q.2 * t.dp s.l) % 2 ^ t.dp s.l), Ok (t := t) B σ s.l r q ∧ 0 < r.length := by
      simp only [List.forall_mem_flatMap, List.forall_mem_map]; intro x mx q mq
      have mx' := List.fst_mem_of_mem_zipIdx mx; have g := h5 x mx; have c := c2 _ mx'; have lq := List.snd_lt_add_of_mem_zipIdx mq; have lx := List.snd_lt_add_of_mem_zipIdx mx
      rw [Ix.R, List.forall_mem_append, List.forall_mem_flatMap] at g
      have ld := Nat.mul_le_mul_right (t.dp s.l) (Nat.succ_le_of_lt lq); rw [Nat.succ_mul, zero_add] at ld
      have qq := fun q m => qr_ok hL one (g.2 q m) (by simpa only [List.forall_mem_append, List.forall_mem_cons] using (k4 _ mx').2 q m) ⟨n6, n7, n8, by omega⟩ (c.2 q m) sr
      obtain ⟨N, p1, p2⟩ := pack (σ := σ) _ x.1.qs 0 (by simpa using c.1) fun q m => (qq q m).1
      have mq' := List.fst_mem_of_mem_zipIdx mq
      refine ⟨?_, by have := (c.2 _ mq').2; omega⟩
      have lw : x.2 < (s.sq.flatMap outs).length := by simp [List.length_flatMap, outs]; omega
      rw [show W.getD x.2 0 = σ ((s.sq.flatMap outs).getD x.2 0) by simp [W, List.getElem?_eq_getElem lw]]
      convert (qq _ mq').2; rw [← p2 _ _ (List.mem_zipIdx_iff_getElem?.1 mq), show N = _ from (by simpa using p1.symm)]
      have g1 := g.1; have k := (k4 _ mx').1; revert g1 k; cases x.1.alu <;> intro g1 k
      · rw [(holds_eq _ _).1 (g1 _ (.head _)), ev_vr]
      · rw [and_ok one (k _ (.head _)) g1, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ - 1) (by have := Nat.pow_le_pow_right two_pos c.1; have := Nat.two_pow_pos 64; omega), Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; by_cases z : i < t.dp s.l <;> simp [z]; omega
    obtain ⟨z, z1, z2⟩ := go_ex rw l (s.b :: H) _ (a ++ (List.range' (256 * s.b + 168) 8).zip (w8 (zin σ s.b)) ++ (if s.hi then (List.range' (256 * s.b + 180) 4).zip y.l else []) ++ (s.sq.flatMap outs).zip W ++ List.flatMap (fun q : Qr × ℕ => q.1.cols.zip ((q.1.cols.map σ).take (t.nw s.l)) ++ bits q.2 q.1.gs) _) h6 k5 c3
      (by simp only [On, List.forall_mem_append]
          refine ⟨⟨⟨⟨o, on_zip _ List.prefix_rfl⟩, by split; exacts [e ‹_› ▸ on_zip _ List.prefix_rfl, nofun]⟩, on_zip _ List.prefix_rfl⟩, List.forall_mem_flatMap.2 fun q m => List.forall_mem_append.2 ⟨on_zip _ (List.take_prefix (t.nw s.l) _), (ok q m).1.1⟩⟩) u' v'
    refine ⟨z, z1, ?_⟩
    rw [show H.head?.elim _ _ = (zin σ s.b).cv by
      cases H; swap; exact (dd_eq (eqs_ok.1 h1)).symm
      simp only [List.forall_mem_map, cst_ok one, List.mem_range] at h1; simp only [zin, dd, h1 1, h1 2, h1 3, show σ (256 * s.b + 176) = _ from h1 0 (by omega), Nat.reduceLT]; rfl, go]
    refine .step (y := ⟨_, y⟩) (by simpa using i) m (by simp only [List.length_map, n9]; rfl) fun c g => ?_
    have sw : sqw s c = W := by
      rw [sqw, show W = (s.sq.zipIdx.flatMap fun q => (outs q.1).map σ) by simp only [W, List.map_flatMap]; rw [← List.flatMap_map Prod.fst fun b => (outs b).map σ, List.zipIdx_map_fst]]
      refine List.flatMap_congr fun q mq => ?_
      have lq := List.snd_lt_add_of_mem_zipIdx mq; have p := (h3 q mq).1
      obtain ⟨j, y', m', e'⟩ := call_ok hL one (k3 _ (List.fst_mem_of_mem_zipIdx mq)) (h3 q mq).2 ⟨by omega, n1, by omega⟩
      have := g.2 ⟨q.2, by omega⟩ _ (by
        rw [i.2]; convert m'; rw [← j.eq.1]; simp only [st, zin]
        rw [dd_eq (a := 256 * q.1 + 176) (b := 256 * s.b + 176) fun i c => by simpa only [← add_assoc] using p (8 + i) (by omega), dd_eq fun i c => p i (by omega), dd_eq (a := 256 * q.1 + 172) (b := 256 * s.b + 172) fun i c => by simpa only [← add_assoc] using p (4 + i) (by omega)])
      rw [show Fin.ofNat 257 (q.2 + 1) = Fin.succ ⟨q.2, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)), this, e' rfl]; rfl
    have rs : R.map (·.map (zin σ)) ++ (hf t).rs () (H.map (zin σ)) (zin σ s.b) = (R ++ nr s H).map (·.map (zin σ)) := by simp only [HF.rs, nr, List.length_map, n9]; split <;> simp
    simp only [g.1, sw, rs]
    rw [if_pos (by
      by_cases z : s.g = 0; simp [z]
      rw [if_neg z] at h4; rw [e (n4.resolve_left z)]; exact (and_ok one k2 h4).symm)]
    generalize List.flatMap _ s.ix.zipIdx = qs at ok z2
    cases qs; simpa [reads] using z2
    exact reads_ex (r := r) (by have := (ok _ (.head _)).2; rw [← hr, List.getD_eq_getElem?_getD] at this ⊢; rw [List.getElem?_map]; cases g : (R ++ nr s H)[s.l]? <;> simp_all) _ _ (fun q m => (ok q m).1) z2
omit one
/-- ROWS => ACCEPTS. w = the leaf's witness; its blocks are calls of Lg, the rows of the table hold. -/
theorem rows_ex {T cap find} {m : Map} (h : check t T cap find m = true) {w : ℕ → K} (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (RowChecker.blk w b)) (rows : ∀ r ∈ T, r.Holds w) (hA : (∀ r ∈ t.rows, r.Holds (w ∘ m.c)) → A (w ∘ m.c)) :
    ∃ o, On (w ∘ m.c) o ∧ Ex B (hf t) () (go t A t.sp []) ((hf t).fd ()) [] [] o := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map] at h
  have l : ∀ x, lcv w (m.l x) = lcv (w ∘ m.c) x := fun x => by induction x with | nil => rfl | cons _ _ ih => exact congrArg (fadd _) ih
  have r : ∀ r, (∀ x ∈ parts (m.r r), T[find x]? = some x) → r.Holds (w ∘ m.c) := fun r a => by
    have := (parts_iff w _).1 fun x u => rows x (Array.mem_of_getElem? (a x u))
    rwa [RowChecker.Row.Holds, Map.r, l, show ∀ p : List (Lc × Lc), dotv w (p.map fun p => (m.l p.1, m.l p.2)) = dotv (w ∘ m.c) p from fun p => by induction p <;> simp [dotv, *]] at this
  refine go_ex (σ := w ∘ m.c) hL one (hA fun x u => r x (h.2.2 x u)) _ [] [] _ (fun q u => (holds_toRow q).1 ((RowChecker.holds_norm _ _).2 (r _ (h.2.1 q u)))) (fun b u => ?_) h.1.1 nofun nofun nofun
  have e : ∀ j < 193, RowChecker.blk (w ∘ m.c) b j = RowChecker.blk w (m.b b) j := fun j c => by
    have := (h.1.2 b u).1; simp only [RowChecker.blk, Function.comp, Map.c]; rw [if_neg (by omega), if_pos (by omega)]; congr <;> omega
  obtain ⟨a1, a2, a3⟩ := bk _ (h.1.2 b u).2
  exact ⟨by simpa only [Gate, d4, e, Nat.reduceLT, Nat.reduceAdd] using a1, fun u c => by rw [e _ (by omega), e _ (by omega), e _ (by unfold Block.inW; split <;> omega)]; exact a2 u c,
    by unfold Block.AluRel Block.cin; rw [e 188 (by omega), e 189 (by omega), e 190 (by omega), e 191 (by omega), e 192 (by omega)]; exact a3⟩
#print axioms rows_ex
end CompiledCircuits.HiddenVerifierText
