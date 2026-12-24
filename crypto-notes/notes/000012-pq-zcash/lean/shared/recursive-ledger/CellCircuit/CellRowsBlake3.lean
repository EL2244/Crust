import CellCircuit.GateTableForms
import CellCircuit.VerifierCalls
import CellCircuit.CellIdealCipher
import TowerProofs.NlLeafSoundness
import TowerProofs.NodeRelationJoin
import TowerProofs.FieldBridge
/-! The relation of NL at the built tables gives the rows of the cell circuit over real BLAKE3 (Leaf.Sat RealLg). -/
open Finset
namespace TowerProofs.CellTableRel
open TowerField BlockPlanes
variable {F K Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2] [DecidableEq K]
/-- round order (first round on the lowest digit) against the code's order: positions, symbol rows -/
def s4 (x : ℕ) : ℕ := x % 4 * 1024 + x / 4 % 4 * 256 + x / 16 % 4 * 64 + x / 64 % 4 * 16 + x / 256 % 4 * 4 + x / 1024 % 4
def t5 (a : ℕ) : ℕ := a / 64 + 5 * (a / 16 % 4 + 4 * (a / 4 % 4 + 4 * (a % 4)))
theorem s4_inv : ∀ x < 4096, s4 x < 4096 ∧ s4 (s4 x) = x := fun x h => by
  have := (by decide +kernel : ∀ a < 64, ∀ b < 64, s4 (b + 64 * a) < 4096 ∧ s4 (s4 (b + 64 * a)) = b + 64 * a) (x / 64) (by omega) (x % 64) (by omega)
  rwa [Nat.mod_add_div] at this
/-- symbol row and bit of bit b of word j (block-circuit numbering) -/
def pl (j b : ℕ) : ℕ × ℕ := (t5 (8 * ((j - 122) / 2) + b / 8), 8 * ((j - 122) % 2) + b % 8)
abbrev Ix := (ℕ × ℕ) ⊕ ℕ
def zOf (v : Ix → Bool) (j : ℕ) : BitVec 64 := Rows.mk 64 fun b => v (.inl (pl j b))
def φ (l k x : ℕ) (v : Ix → Bool) : Bool := (tab (zOf v) (fun _ q => v (.inr (s4 q))) l (s4 x)).k k
def chkP (l p : ℕ) : Bool := 224 ≤ p / 16 ∧ p / 16 < 248 ∧ p / 16 ≠ 243 ∧ ¬ (p = PP 242 0 ∧ l = 0)
def ev (th η : K) (t : T) : K := io th t.c0 + η * io th t.c1 + η ^ 2 * io th t.c2
/-- the form of the word in column c; inst = instance of a block number -/
def wf (th : K) (inst : ℕ → ℕ) (c : ℕ) : T3 K := fun J y d => ∑ b ∈ range 64, if (J, y, d) = (inst (c / 256), pl (c % 256) b) then th ^ b else 0
def grp (j : ℕ) : List ℕ := if j < 4 then List.range' (8 * j) 8 else [28 + j]
/-- the tables of N are the built ones; G kind slot instance = the glue entries -/
structure Built (N : NL F K Cell) (th xw : K) (inst : ℕ → ℕ) (G : ℕ → ℕ → ℕ → Lc) (o : ℕ) : Prop where
  num : N.dp = 2 ∧ N.RD.prod = 320 ∧ N.NI + 7 ≤ N.nc * N.nt
  Mw : ∀ l < 4, ∀ k x y c, N.Mw l k x y c = toK (φ l k x (· = .inl (y, c)))
  Mt : ∀ l < 4, ∀ k x q, N.Mt l k x q = toK (φ l k x (· = .inr q))
  gl : ∀ k η I x J y c, N.gl k η I x J y c = if s4 x / 64 = 62 then ((G k (s4 x % 64) I).map fun e => ev th η e.2 * wf th inst e.1 J y c).sum else 0
  chk : ∀ l x, N.chk (l + 1) x = chkP l (s4 x)
  uw : ∀ h x, N.uw h x = if h < 62 then (if s4 x / 64 = h then xw ^ (s4 x % 64) else 0) else if 64 ≤ h ∧ h < 80 ∧ s4 x / 64 = 62 ∧ s4 x % 64 ∈ grp (h - 64) then 1 else 0
  pf : ∀ i < 6, N.pf i = wf th inst (o + i)
  th : th ^ 64 = th ^ 4 + th ^ 3 + th + 1
  xw : ∀ b : ℕ → Bool, ∑ i ∈ range 64, xw ^ i * toK (b i) = 0 → ∀ i < 64, b i = false
  card : 5 ≤ Fintype.card K
  col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 6) → inst (c / 256) < 2 ^ N.NI ∧ c % 256 < 200
theorem expand {ι : Type} [DecidableEq ι] {ψ : (ι → Bool) → Bool} {S : Finset ι} (h : ∀ a b c, (∀ x ∈ S, c x = (a x ^^ b x)) → ψ c = (ψ a ^^ ψ b)) (v) :
    (toK (ψ v) : K) = ∑ x ∈ S, toK (ψ (· = x)) * toK (v x) := by
  have z : ψ (fun _ => false) = false := (h (fun _ => false) (fun _ => false) _ fun _ _ => rfl).trans (Bool.xor_self _)
  have : ∀ T : Finset ι, (toK (ψ fun x => x ∈ T && v x) : K) = ∑ x ∈ T, toK (ψ (· = x)) * toK (v x) := fun T => by
    induction T using Finset.induction with
    | empty => simp [z, toK]
    | insert a T n ih =>
      rw [sum_insert n, ← ih, h (fun x => x = a && v a) (fun x => x ∈ T && v x) _ fun x _ => by by_cases e : x = a <;> simp [e, n]]
      refine (toK_add _ _).trans (congrArg (· + _) ?_)
      cases v a <;> simp [z, toK]
  rw [← this S, h (fun x => x ∈ S && v x) (fun _ => false) v fun x m => by simp [m], z, Bool.xor_false]
theorem bt_z (v j b) : bt (zOf v) j b = (decide (b < 64) && v (.inl (pl j b))) := by
  rw [bt, zOf, Rows.mk, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]; by_cases h : b < 64 <;> simp [List.getD, h]
theorem pl_mem {j b n} (e : n = 320) (h : j < 200) (k : b < 64) : pl j b ∈ range n ×ˢ range 16 := by simp only [pl, t5, mem_product, mem_range]; omega
theorem φ_add {l} (hl : l < 4) (k x) {a b c : Ix → Bool} (h : ∀ j < 194, ∀ i < 64, c (.inl (pl j i)) = (a (.inl (pl j i)) ^^ b (.inl (pl j i)))) (u : ∀ q < 3584, c (.inr (s4 q)) = (a (.inr (s4 q)) ^^ b (.inr (s4 q)))) :
    φ l k x c = (φ l k x a ^^ φ l k x b) := tab3 (fun j m i => by simp only [bt_z]; by_cases e : i < 64 <;> simp [e]; exact h j m i e) u hl _ _
theorem tab_congr {z U U' l} (hl : l < 4) (h : ∀ q < 3584, U l q = U' l q) (p k) : (tab z U l p).k k = (tab z U' l p).k k := by
  have a := fun V => tab3 (z := z) (z' := fun _ => 0) (z'' := z) (U := V) (U' := fun _ _ => false) (U'' := U) (l := l) (fun _ _ _ => by simp [bt])
  have := (a U (by simp) hl p k).symm.trans (a U' (by simpa using h) hl p k)
  simpa using this
theorem mult0 (q : 5 ≤ Fintype.card K) {p0 p1 p2 a b : K} (h : ∀ η, p0 + η * p1 + η ^ 2 * p2 = a * mY η + b * (mY η * η)) : p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (.monomial 0 (p0 - a) + .monomial 1 (p1 - a - b) + .monomial 2 (p2 - b) + .monomial 3 (-a) + .monomial 4 (-b)) Function.injective_id
    (fun η => by simp only [Polynomial.eval_add, Polynomial.eval_monomial, id]; have := h η; unfold mY at this; linear_combination this) (lt_of_le_of_lt (by compute_degree) q)
  have c := fun n => congrArg (·.coeff n) this
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
  simp [Polynomial.coeff_monomial] at c0 c1 c2 c3 c4; simp_all
section
variable {th : K} (rt : th ^ 64 = th ^ 4 + th ^ 3 + th + 1)
theorem ev_add (η a b) : ev th η (fadd a b) = ev th η a + ev th η b := by simp only [ev, fadd, io_xor th CharTwo.two_eq_zero]; ring
include rt
theorem ev_mul (a b) : ∃ p q, ∀ η, ev th η a * ev th η b = ev th η (fmul a b) + (p * mY η + q * (mY η * η)) := ⟨io th a.c1 * io th b.c2 + io th a.c2 * io th b.c1, io th a.c2 * io th b.c2, fun η => by
  simp only [ev, fmul, io_xor th CharTwo.two_eq_zero, io_mul th CharTwo.two_eq_zero rt, mY]
  linear_combination (-((io th a.c1 * io th b.c2 + io th a.c2 * io th b.c1) * (η + 1) + io th a.c2 * io th b.c2 * (η ^ 2 + η))) * CharTwo.two_eq_zero (R := K)⟩
theorem ev_lc (η w) : ∀ l : Lc, ev th η (lcv w l) = (l.map fun e => ev th η e.2 * io th (w e.1)).sum
  | [] => by simp [ev, lcv, T.zero, io_zero]
  | e :: l => by rw [lcv, ev_add, ev_lc η w l]; simp only [List.map_cons, List.sum_cons, ev, fmul, io_xor th CharTwo.two_eq_zero, io_mul th CharTwo.two_eq_zero rt, io_zero]; ring
theorem io_inj {t : T} (h : io th t.c0 = 0 ∧ io th t.c1 = 0 ∧ io th t.c2 = 0) : t = T.zero := by
  obtain ⟨B, -, b⟩ := brQ rt
  exact (iF_eq_zero t).mp (B.inj _ fun j l => by rw [b]; interval_cases j; exacts [h.1, h.2.1, h.2.2])
theorem rowEval (q : 5 ≤ Fintype.card K) (w) (A B C : ℕ → Lc) (l : List ℕ) {a b} (h : ∀ η, (l.map fun s => ev th η (lcv w (A s)) * ev th η (lcv w (B s)) + ev th η (lcv w (C s))).sum = a * mY η + b * (mY η * η)) :
    dotv w (l.map fun s => (A s, B s)) = lcv w (l.flatMap C) := by
  have : ∀ l : List ℕ, ∃ p q, ∀ η, (l.map fun s => ev th η (lcv w (A s)) * ev th η (lcv w (B s)) + ev th η (lcv w (C s))).sum =
      ev th η (dotv w (l.map fun s => (A s, B s))) + ev th η (lcv w (l.flatMap C)) + (p * mY η + q * (mY η * η)) := fun l => by
    induction l with
    | nil => exact ⟨0, 0, fun η => by simp [dotv, lcv, ev, T.zero, io_zero]⟩
    | cons s l ih =>
      obtain ⟨p, q, e⟩ := ih; obtain ⟨p', q', e'⟩ := ev_mul rt (lcv w (A s)) (lcv w (B s))
      exact ⟨p + p', q + q', fun η => by rw [List.map_cons, List.sum_cons, e, e', List.map_cons, dotv, ev_add, List.flatMap_cons, ev_lc rt η w (_ ++ _), List.map_append, List.sum_append, ← ev_lc rt, ← ev_lc rt]; ring⟩
  obtain ⟨p, r, e⟩ := this l
  have z := io_inj rt (t := fadd (dotv w (l.map fun s => (A s, B s))) (lcv w (l.flatMap C))) (mult0 q (a := a - p) (b := b - r) fun η => (ev_add η _ _).trans (by linear_combination h η - e η))
  simp only [fadd, T.zero, T.mk.injEq, BitVec.xor_eq_zero_iff] at z
  exact T.ext z.1 z.2.1 z.2.2
end
/-- the rows, as the checker reads them -/
def glue (n : ℕ) (G : ℕ → ℕ → ℕ → Lc) : Glue := ⟨(List.range n).flatMap fun I => (List.range' 32 4).map fun s => (G 0 s I, G 1 s I, G 2 s I), (List.range n).flatMap fun I => (List.range' 36 8).map (G 2 · I),
  (List.range n).flatMap fun I => (List.range 4).map fun j => ((grp j).map fun s => (G 0 s I, G 1 s I), (grp j).flatMap (G 2 · I))⟩
def vOf (W : T2 K) (U : ℕ → K) : Ix → Bool := Sum.elim (fun y => W y.1 y.2 = 1) fun x => U x = 1
/-- the words of the extracted table -/
def wd (inst : ℕ → ℕ) (W : T3 K) (c : ℕ) : TowerField.K := zOf (vOf (W (inst (c / 256))) 0) (c % 256)
variable {N : NL F K Cell} {th xw inst G o} (B : Built N th xw inst G o) {W : T3 K} (hW : ∀ I y c, Bit (W I y c))
include B hW
theorem form_eq {l} (hl : l < 4) (k) {U : T2 K} (hU : ∀ I x, Bit (U I x)) (I x) : N.form W l k U I x = toK (φ l k x (vOf (W I) (U I))) := by
  unfold NL.form NL.ws dot; generalize hn : 4096 = n
  rw [expand (S := (range N.RD.prod ×ˢ range 16).disjSum (range n)) fun a b c h => φ_add hl k x (fun j m i e => h _ (inl_mem_disjSum.mpr (pl_mem B.num.2.1 (by omega) e))) fun q m => h _ (inr_mem_disjSum.mpr (mem_range.mpr (hn ▸ (s4_inv q (by omega)).1))), sum_disjSum]
  simp only [B.Mw l hl, B.Mt l hl, vOf, Sum.elim_inl, Sum.elim_inr, toK_dec (hW ..), toK_dec (hU ..)]
theorem low_eq : ∀ l ≤ 4, (∀ I x, Bit (N.low W l I x)) ∧ (l < 4 → ∀ I, ∀ p < 4096, N.low W (l + 1) I (s4 p) = toK (tab (zOf (vOf (W I) 0)) (fun l q => N.low W l I (s4 q) = 1) l p).T) := fun l => by
  have : ∀ l < 4, (∀ I x, Bit (N.low W l I x)) → ∀ I x, N.low W (l + 1) I x = toK (tab (zOf (vOf (W I) 0)) (fun l q => N.low W l I (s4 q) = 1) l (s4 x)).T := fun l h b I x => by
    have e := fun k => (form_eq B hW h k b I x).trans (congrArg toK (tab_congr (z := zOf (vOf (W I) 0)) (U' := fun l q => N.low W l I (s4 q) = 1) h (fun _ _ => rfl) _ k))
    rw [NL.low]; beta_reduce; rw [e, e, e, ← toK_mul, ← toK_add]; rfl
  induction l with
  | zero => exact fun _ => ⟨fun _ _ => .inl rfl, fun h I p k => by rw [this 0 h (fun _ _ => .inl rfl), (s4_inv p k).2]⟩
  | succ l ih =>
    intro h
    have b : ∀ I x, Bit (N.low W (l + 1) I x) := fun I x => this l h (ih (by omega)).1 I x ▸ toK_bit _
    exact ⟨b, fun h I p k => by rw [this _ h b, (s4_inv p k).2]⟩
theorem gv_wf {c} (h : inst (c / 256) < 2 ^ N.NI ∧ c % 256 < 200) : N.gv W (wf th inst c) = io th (wd inst W c) := by
  simp only [NL.gv, NL.ws, wf, sum_mul]
  rw [← sum_product' (f := fun J (y : ℕ × ℕ) => ∑ b ∈ range 64, (if (J, y.1, y.2) = (inst (c / 256), pl (c % 256) b) then th ^ b else 0) * W J y.1 y.2), sum_comm]
  refine sum_congr rfl fun b m => ?_
  have m := mem_range.mp m
  rw [sum_eq_single (inst (c / 256), pl (c % 256) b) (fun _ _ n => by rw [if_neg n, zero_mul]) fun n => (n (mem_product.mpr ⟨mem_range.mpr h.1, pl_mem B.num.2.1 h.2 m⟩)).elim, if_pos rfl,
    show (wd inst W c).getLsbD b = _ from bt_z .., ← toK_dec (hW ..)]
  simp [m, vOf, toK]
theorem top_eq (η I) {p} (h : p < 4096) : N.top W η I (s4 p) = if p / 64 = 62 then ev th η (lcv (wd inst W) (G 0 (p % 64) I)) * ev th η (lcv (wd inst W) (G 1 (p % 64) I)) + ev th η (lcv (wd inst W) (G 2 (p % 64) I))
    else N.low W 4 I (s4 p) := by
  have g : ∀ k, N.gv W (N.gl k η I (s4 p)) = if p / 64 = 62 then ev th η (lcv (wd inst W) (G k (p % 64) I)) else 0 := fun k => by
    rw [show N.gl k η I (s4 p) = _ from funext₃ (B.gl k η I _), (s4_inv p h).2]; split_ifs
    · have c := fun c m => B.col c (.inl ⟨k, p % 64, I, m⟩)
      rw [ev_lc B.th]; generalize G k (p % 64) I = l at c
      induction l with
      | nil => simp [NL.gv, NL.ws]
      | cons e l ih => simp only [List.map_cons, List.sum_cons, ← ih fun x m => c x (.tail _ m), ← gv_wf B hW (c _ (.head _)), NL.gv, NL.ws, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    · simp [NL.gv, NL.ws]
  simp only [NL.top, NL.tform, g, B.num.1]; split_ifs with c
  · have z : ∀ k, N.form W 3 k (N.low W 3) I (s4 p) = 0 := fun k => by
      rw [form_eq B hW (by omega) k (low_eq B hW 3 (by omega)).1, φ, (s4_inv p h).2, tab, if_neg (by omega), if_neg (by omega)]; simp [ABC.k, toK]
    simp only [z, zero_add]
  · simp only [add_zero]; rfl
variable {px} (r : N.Rel W px)
include r
theorem group {I h} (i : I < 2 ^ N.NI) (k : h < 128) {c} (a : c < 64) {u : ℕ → K} (e : ∀ p < 4096, N.uw h (s4 p) = if p / 64 = c then u (p % 64) else 0) :
    ∃ a b, ∀ η, ∑ j ∈ range 64, u j * N.top W η I (s4 (j + 64 * c)) = a * mY η + b * (mY η * η) := by
  refine (r.1 I i h (k.trans_le (Nat.pow_le_pow_right (n := 2) (i := 7) two_pos (by have := B.num.2.2; omega)))).imp fun _ x => x.imp fun _ x η => Eq.trans ?_ (x η)
  rw [dot, ← sum_nbij' s4 s4 (s := range 4096) (t := range 4096) (f := fun p => N.uw h (s4 p) * N.top W η I (s4 p)) (fun p m => mem_range.mpr (s4_inv p (mem_range.mp m)).1) (fun p m => mem_range.mpr (s4_inv p (mem_range.mp m)).1)
    (fun p m => (s4_inv p (mem_range.mp m)).2) (fun p m => (s4_inv p (mem_range.mp m)).2) fun _ _ => rfl, show 4096 = 64 * 64 from rfl, sum_split,
    sum_eq_single c (fun d m n => sum_eq_zero fun j l => ?_) fun n => (n (mem_range.mpr a)).elim]
  · exact sum_congr rfl fun j l => by have := mem_range.mp l; rw [e _ (by omega), if_pos (by omega), show (j + 64 * c) % 64 = j by omega]
  · have := mem_range.mp l; have := mem_range.mp m; rw [e _ (by omega), if_neg (by omega), zero_mul]
theorem rows {I} (i : I < 2 ^ N.NI) : BlockPlanes.Rows (zOf (vOf (W I) 0)) fun l q => N.low W l I (s4 q) = 1 := by
  have lo := fun l (h : l < 4) => (low_eq B hW l h.le).2 h I
  have t3 : ∀ p < 3968, (tab (zOf (vOf (W I) 0)) (fun l q => N.low W l I (s4 q) = 1) 3 p).T = false := fun p h => by
    obtain ⟨a, b, e⟩ := group B hW r i (h := p / 64) (by omega) (c := p / 64) (by omega) (u := (xw ^ ·)) fun q l => by rw [B.uw, if_pos (by omega), (s4_inv q l).2]
    have := B.xw (fun j => (tab (zOf (vOf (W I) 0)) (fun l q => N.low W l I (s4 q) = 1) 3 (j + 64 * (p / 64))).T) (mult0 B.card (p1 := 0) (p2 := 0) fun η => Eq.trans (by
      rw [mul_zero, mul_zero, add_zero, add_zero]
      exact sum_congr rfl fun j m => by have := mem_range.mp m; rw [top_eq B hW η I (by omega), if_neg (by omega), lo 3 (by omega) _ (by omega)]) (e η)).1 (p % 64) (by omega)
    rwa [Nat.mod_add_div] at this
  have tk : ∀ b : Bool, decide ((toK b : K) = 1) = b := fun b => by cases b <;> simp [toK]
  refine ⟨fun n a j b k c => ?_, fun c a b k => ?_⟩
  · have p := pos_lt a b (j := k / 4) (by omega)
    rw [← tab_gate a b c]
    by_cases e : k % 4 = 3
    · rw [e, t3 _ (by omega)]; rfl
    · beta_reduce; rw [lo _ (by omega) _ (by omega), tk, bne_iff_ne.mpr e, Bool.true_and]
  · have p := PP_dec (224 + c) (n := b / 4) (by omega)
    by_cases e : b % 4 = 3
    · rw [← tab_chk a k, e, t3 _ (by omega)]
    by_cases s : chkP (b % 4) (PP (224 + c) (b / 4))
    · have := r.2.1 (b % 4 + 1) (by rw [B.num.1]; omega) I i _ (s4_inv (PP (224 + c) (b / 4)) (by omega)).1
      rw [NL.Rt, B.chk, (s4_inv _ (by omega)).2, if_pos s, lo _ (by omega) _ (by omega), tab_chk a k] at this
      rw [← tk (ABC.T _), this]; simp
    · have q := PP_dec 242 (n := 0) (by omega)
      simp only [chkP, decide_eq_true_eq, p.1] at s
      obtain rfl | ⟨rfl, rfl⟩ : c = 19 ∨ c = 18 ∧ b = 0 := by by_cases x : PP (224 + c) (b / 4) = PP 242 0; (rw [x] at p; omega); omega
      all_goals rfl
theorem pub {i} (h : i < 6) {x} (e : px i = io th x) : wd inst W (o + i) = x := by
  have := r.2.2 i (by omega)
  rw [B.pf i h, gv_wf B hW (B.col _ (.inr (by omega))), e, ← io_xor th CharTwo.two_eq_zero] at this
  exact BitVec.xor_eq_zero_iff.mp (congrArg T.c0 (io_inj B.th (t := ⟨_, 0#64, 0#64⟩) ⟨this, io_zero _, io_zero _⟩))
theorem pub' {i} (h : i < 16) (p : N.pf i = wf th inst (o + i)) (c : inst ((o + i) / 256) < 2 ^ N.NI ∧ (o + i) % 256 < 200) {x} (e : px i = io th x) : wd inst W (o + i) = x := by
  have := r.2.2 i h
  rw [p, gv_wf B hW c, e, ← io_xor th CharTwo.two_eq_zero] at this
  exact BitVec.xor_eq_zero_iff.mp (congrArg T.c0 (io_inj B.th (t := ⟨_, 0#64, 0#64⟩) ⟨this, io_zero _, io_zero _⟩))
/-- NL's relation gives the rows of the cell circuit, with true BLAKE3 calls -/
theorem sat {zb cap n} (hn : n ≤ 2 ^ N.NI) (hb : ∀ b < cap, inst b < 2 ^ N.NI) (lin : ∀ I s, 36 ≤ s → G 0 s I = []) (one : px 0 = 1) : Leaf.Sat Leaf.RealLg o zb cap (glue n G) (wd inst W) := by
  have g : ∀ I < n, ∀ j < 16, dotv (wd inst W) ((grp j).map fun s => (G 0 s I, G 1 s I)) = lcv (wd inst W) ((grp j).flatMap (G 2 · I)) := fun I i j k => by
    obtain ⟨a, b, e⟩ := group B hW r (i.trans_le hn) (h := 64 + j) (by omega) (c := 62) (by omega) (u := fun s => if s ∈ grp j then 1 else 0) fun q l => by
      rw [B.uw, if_neg (by omega), (s4_inv q l).2, Nat.add_sub_cancel_left]; by_cases x : q / 64 = 62 <;> simp [x]; simp [show 64 + j < 80 by omega]
    have d := (by decide : ∀ j < 16, (grp j).Nodup ∧ (range 64).filter (· ∈ grp j) = (grp j).toFinset ∧ ∀ s ∈ grp j, s < 64) j k
    refine rowEval B.th B.card _ _ _ _ _ fun η => Eq.trans ?_ (e η)
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, d.2.1, List.sum_toFinset _ d.1]
    exact congrArg _ (List.map_congr_left fun s m => by have := d.2.2 s m; rw [top_eq B hW η I (by omega), if_pos (by omega), show (s + 64 * 62) % 64 = s by omega])
  have g1 : ∀ I < n, ∀ s < 44, 32 ≤ s → fmul (lcv (wd inst W) (G 0 s I)) (lcv (wd inst W) (G 1 s I)) = lcv (wd inst W) (G 2 s I) := fun I i s a b => by
    have := g I i (s - 28) (by omega)
    rw [grp, if_neg (by omega), show 28 + (s - 28) = s by omega] at this; simpa [dotv, fadd, T.zero] using this
  refine ⟨pub B hW r (i := 0) (by omega) (one.trans (io_one _).symm), fun b _ l => SignatureCalls.bk_congr (fun j k => ?_) (leafBK (rows B hW r (hb b l))), ?_, ?_, ?_⟩
  · rw [RowChecker.blk, wd, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]
  all_goals simp only [glue, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1]; rintro _ ⟨I, i, s, k, rfl⟩
  · exact g1 I i s (by omega) k.1
  · rw [← g1 I i s (by omega) (by omega), lin I s k.1]; exact iF_inj (by rw [iF_mul, lcv, iF_zero, zero_mul])
  · exact g I i s (by omega)
#print axioms sat
end TowerProofs.CellTableRel
