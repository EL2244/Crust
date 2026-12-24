import SigningProofs.SealHonestRuns
/-! The lane alone, round by round, with its dummy pads. v is the running claim less the true share of the host
    and of pads (a padded message is any message). A false row claim leaves a false claim on the leaves' bits, and a true one can be kept true. -/
namespace EitherOrderSigning.LinkRounds
open DecisionTreeGames Round RoundByRound SignatureRows Polynomial Finset Function
inductive Vx | d (t : ℕ) | r (t : ℕ) | y (t : ℕ) deriving DecidableEq
variable {K : Type} [Field K] (φ : Wo → K) (D : ℕ)
def en (n : ℕ) (v c : K) (m : ℕ → K) (x : K) : K := v + ∑ j ∈ range n, (x ^ (j + 1) + c) * m j
def m2 (ys : List Vx) (T : ℕ → ℕ → K) (x : Vx → K) : K := ml (ys.map x) fun y => ml ((pts Vx.d D).map x) (T y)
def dum (y0 : ℕ) (pad : ℕ → K) (k y : ℕ) : K := if y = y0 ∧ k < 3 ∨ y = y0 + 1 ∧ k = 3 then pad k else 0
/-- f_k(y): child 4y + k, but (pad, pad, pad, 0), (0, 0, 0, pad) at the dummies -/
def fk (y0 : ℕ) (pad : ℕ → K) (ch : ℕ → ℕ → K) (k y d : ℕ) : K := if y = y0 ∨ y = y0 + 1 then dum y0 pad k y else ch (4 * y + k) d
def up (y0 : ℕ) (pad : ℕ → K) (ch : ℕ → ℕ → K) (y d : ℕ) : K := fk y0 pad ch 0 y d * fk y0 pad ch 1 y d * fk y0 pad ch 2 y d * fk y0 pad ch 3 y d
/-- f_0..3 are sent; n index bits become n + 2 -/
def vals (n y0 : ℕ) (pad : ℕ → K) (k : K → (Vx → K) → K → Prop) (s0 : K) (x : Vx → K) (v : K) : Prop := ∀ f : ℕ → K, Coin 3 fun c =>
  let s := φ c; let z := (pts Vx.y n).map x
  k s (update (update x (.y n) (s ^ 4)) (.y (n + 1)) (s ^ 2)) (v + s0 * (f 0 * f 1 * f 2 * f 3) + s * ml [s ^ 2, s ^ 4] f +
    s * (eqL z y0 + eqL z (y0 + 1)) + s * ml [s ^ 2, s ^ 4] fun k => ml z (dum y0 pad k))
/-- rows, leaves, pads, the constant ω, orders of the rounds -/
structure Cir (K : Type) [Field K] (D : ℕ) where
  nr : ℕ
  π : Fin 10 → ℕ → ℕ
  lf : ℕ → ℕ → K
  (p0 p1 p2 p3 : ℕ → K)
  ω : K
  (o0 o1 o1' o2 o3 : List Vx)
  ok : nr ≤ 30 ∧ (∀ a R, π a R < 2 ^ 7) ∧ (∀ i d, 8000 ≤ i → lf i d = 1) ∧ ω ≠ 0 ∧ 1 - ω ≠ 0
  perm : o0.Perm (pts Vx.r 5 ++ pts Vx.d D) ∧ o1.Perm (pts Vx.d D) ∧ o1'.Perm (pts Vx.y 7) ∧ o2.Perm (pts Vx.y 9 ++ pts Vx.d D) ∧ o3.Perm (pts Vx.y 11 ++ pts Vx.d D)
variable {D} (Z : Cir K D)
def Cir.N : ℕ → ℕ → K := up 126 Z.p1 (up 500 Z.p2 (up 2008 Z.p3 Z.lf))
def Cir.pd (a : Fin 10) (R : ℕ) : K := if R = (if a = 4 ∨ a = 9 then 31 else 30) then Z.p0 a else 0
def pp (m : Fin 10 → K) : K := m 0 * m 1 * m 2 * m 3 * m 4 + m 5 * m 6 * m 7 * m 8 * m 9
/-- the error of row R at d -/
def Cir.err (R d : ℕ) : K := if R < Z.nr then pp fun a => Z.N (Z.π a R) d else 0
def lane (mu : K) (k : K → (Vx → K) → K → Prop) : (Vx → K) → K → Prop :=
  rounds φ 3 (en 5) (fun x v => ∀ m : Fin 10 → K, Coin 4 fun c => let z := (pts Vx.r 5).map x
    let cn n := (∑ a : Fin 10, ∑ R ∈ range Z.nr, if Z.π a R = n then φ c ^ (a.val + 1) * eqL z R else 0) / eqL (.replicate 7 Z.ω) n
    rounds φ 2 (en 4) (rounds φ 3 (en 5) (fun x => vals φ 7 126 Z.p1 (fun s => rounds φ 2 (en 4) (vals φ 9 500 Z.p2 (fun s =>
      rounds φ 2 (en 4) (vals φ 11 2008 Z.p3 (fun s x v => k s x (v + s)) s) Z.o3) s) Z.o2) (ml ((pts Vx.y 7).map x) cn) x) Z.o1') Z.o1
      (fun | .y _ => Z.ω | i => x i) (v + mu * pp m + ∑ a, φ c ^ (a.val + 1) * (m a + ml z (Z.pd a)))) Z.o0

variable [CharP K 2] {φ} (hit : ∀ d, Hit φ d (d / 2 ^ 128))
theorem en_form (n) : Form cr n (en (K := K) n) := fun v c m =>
  let ⟨q, a, b, e⟩ := En n m v c; ⟨q, a, fun x => (b x).symm, by simpa only [cr, CharTwo.sub_eq_add, en, ← b] using e⟩
theorem nd {p : ℕ → Vx} (h : Injective p) (e : ∀ a c, p a ≠ .d c) (n) : (pts p n ++ pts Vx.d D).Nodup := List.nodup_append.2 ⟨pts_nodup h _,
  pts_nodup (fun _ _ => Vx.d.inj) _, fun _ m _ m' => let ⟨_, _, a⟩ := mem_pts.1 m; let ⟨_, _, b⟩ := mem_pts.1 m'; a ▸ b ▸ e _ _⟩
omit [CharP K 2] in
theorem at2 {ys} (n : (ys ++ pts Vx.d D).Nodup) (T : ℕ → ℕ → K) (i) : At i 1 (m2 D ys T) :=
  (At.ml ys fun u => At.ml _ fun a => .const (T u a)).mono (by simpa using List.nodup_iff_count.1 n i)
omit [CharP K 2] in
theorem op2 {ys o} (n : (ys ++ pts Vx.d D).Nodup) (p : List.Perm o (ys ++ pts Vx.d D)) (Φ : ((ℕ → ℕ → K) → K) → K) (x) :
    op cr (fun x => Φ (m2 D ys · x)) o x = m2 D ys (fun y d => Φ (· y d)) x := by
  rw [op_congr (f' := m2 D ys fun y d => Φ (· y d)) _ x fun y _ b => ?_, op_cr (at2 n _)]
  have c : ∀ l : List Vx, l ⊆ ys ++ pts Vx.d D → ∃ a, ∀ T, ml (l.map y) T = T a := fun l s => ml_bool _ fun t m =>
    let ⟨a, q, e⟩ := List.mem_map.1 m; e ▸ b a (p.symm.subset (s q))
  obtain ⟨_, e⟩ := c _ (List.subset_append_left ..); obtain ⟨_, e'⟩ := c _ (List.subset_append_right ..)
  simp only [m2, e, e']
omit [CharP K 2] in
theorem op_app (f : (Vx → K) → K) (a b) : ∀ x, op cr (op cr f b) a x = op cr f (a ++ b) x := by
  induction a with
  | nil => exact fun _ => rfl
  | cons i a ih => intro x; simp only [op, List.cons_append, ih]
omit [CharP K 2] in
theorem rounds_ok' {d g n f} {k : (Vx → K) → K → Prop} (h1 : Hit φ d (2 ^ g / 2 ^ 128)) (fm : Form cr d (en (K := K) n)) (hk : ∀ y v, v ≠ f y → k y v)
    (l) (n' : l.Nodup) (h : ∀ i ∈ l, At i d f) : ∀ x v, v ≠ op cr f l x → rounds φ g (en n) k l x v := by
  induction l with
  | nil => exact hk
  | cons i l ih =>
    intro x v ne m
    obtain ⟨ni, n'⟩ := List.nodup_cons.1 n'
    obtain ⟨q, a, b, c⟩ := fm v (x i) m
    obtain ⟨p, a', b'⟩ := (h i (.head _)).op (w := cr) l ni x
    exact .of (root_le h1 (fun e => ne (by rw [op, b', b', ← e, ← b, ← b, c])) a a') fun c e => ih n' (fun j m => h j (.tail _ m)) _ _ (by rwa [b, b'])
theorem en_onto (n) : Onto cr n (en (K := K) n) := fun c a => ⟨fun j => a (j + 1), fun x => by
  simp only [en, cr, sum_range_succ', add_mul, sum_add_distrib, ← mul_sum, mul_comm (a _), pow_zero, one_mul]
  linear_combination (c * ∑ j ∈ range n, a (j + 1)) * CharTwo.two_eq_zero (R := K)⟩
theorem rounds_live' {g n f} {k : (Vx → K) → K → Prop} (hk : ∀ y, ¬ k y (f y)) (l) (n' : l.Nodup) (h : ∀ i ∈ l, At i n f) (lg : g < 128 := by omega) :
    ∀ x v, v = op cr f l x → ¬ rounds φ g (en n) k l x v := by
  induction l with
  | nil => rintro x _ rfl; exact hk x
  | cons i l ih =>
    rintro x _ rfl r
    obtain ⟨ni, n'⟩ := List.nodup_cons.1 n'
    obtain ⟨p, a, b⟩ := (h i (.head _)).op (w := cr) l ni x
    obtain ⟨m, e⟩ := en_onto n (x i) p.coeff
    refine live (fun c => ih n' (fun j m => h j (.tail _ m)) _ _ ?_) lg (r m)
    rw [op, b, b, b, eval_eq_sum_range' (Nat.lt_succ_of_le a) (φ c), ← e, eval_eq_sum_range' (Nat.lt_succ_of_le a) 1, ← coeff_zero_eq_eval_zero]; simp
include hit
omit [CharP K 2] in
theorem hg (d g : ℕ) (h : d ≤ 2 ^ g) : Hit φ d (2 ^ g / 2 ^ 128) := Hit.mono (hit d) (by gcongr; exact_mod_cast h)
omit hit in
/-- the claim after the value round is true iff a polynomial in the defects vanishes at the coin -/
theorem vals_id {n y0 pad ch s0 v} {x : Vx → K} (l : y0 + 1 < 2 ^ n) (one : ∀ i d, 4 * y0 ≤ i → i < 4 * y0 + 8 → ch i d = 1) (f : ℕ → K) (s : K) {g : ℕ → K}
    (eg : (fun k => m2 D (pts Vx.y n) (fk y0 pad ch k) x) = g) : let z := (pts Vx.y n).map x
    v + s0 * (f 0 * f 1 * f 2 * f 3) + s * ml [s ^ 2, s ^ 4] f + s * (eqL z y0 + eqL z (y0 + 1)) + s * ml [s ^ 2, s ^ 4] (fun k => ml z (dum y0 pad k)) =
      s * m2 D (pts Vx.y (n + 2)) ch (update (update x (.y n) (s ^ 4)) (.y (n + 1)) (s ^ 2)) ↔
    (C (v + s0 * (f 0 * f 1 * f 2 * f 3)) + X * ((1 + X ^ 2) * (1 + X ^ 4) * C (f 0 - g 0) + X ^ 2 * (1 + X ^ 4) * C (f 1 - g 1) +
      (1 + X ^ 2) * X ^ 4 * C (f 2 - g 2) + X ^ 2 * X ^ 4 * C (f 3 - g 3)) : K[X]).eval s = 0 := by
  have two := CharTwo.two_eq_zero (R := K)
  have t : ∀ k < 4, m2 D (pts Vx.y n) (fk y0 pad ch k) x = m2 D (pts Vx.y n) (fun y => ch (4 * y + k)) x + ml ((pts Vx.y n).map x) (dum y0 pad k) +
      (eqL ((pts Vx.y n).map x) y0 + eqL ((pts Vx.y n).map x) (y0 + 1)) := fun k lk => by
    have dl : ∀ a < 2 ^ n, eqL ((pts Vx.y n).map x) a = ml ((pts Vx.y n).map x) fun y => if y = a then 1 else 0 := fun a q => by simp [ml, pts_len, q]
    rw [dl _ l, dl y0 (by omega), m2, m2, ← ml_add, ← ml_add, ← ml_add]
    refine congrArg _ (funext fun y => ?_)
    unfold fk; split
    · next q => rw [show ch (4 * y + k) = fun _ => 1 from funext fun d => one _ d (by omega) (by omega), ml_const, ml_const]; rcases q with rfl | rfl <;> simp <;> linear_combination -two
    · next q => rw [dum, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  simp only [congrFun eg] at t
  have m : ∀ l : List Vx, (∀ a ∈ l, a ≠ .y n ∧ a ≠ .y (n + 1)) → l.map (update (update x (.y n) (s ^ 4)) (.y (n + 1)) (s ^ 2)) = l.map x :=
    fun l s => List.map_congr_left fun a b => by rw [update_of_ne (s a b).2, update_of_ne (s a b).1]
  simp only [m2, pts, List.map_cons, update_self, update_of_ne (show Vx.y n ≠ .y (n + 1) by simp), ml_cons, ml.eq_1 [], eqL,
    m (pts Vx.d D) fun a b => by obtain ⟨_, _, rfl⟩ := mem_pts.1 b; simp, m (pts Vx.y n) fun a b => by obtain ⟨_, _, rfl⟩ := mem_pts.1 b; simp; omega,
    show ∀ i, 2 * (2 * i) = 4 * i by omega, show ∀ i, 2 * (2 * i + 1) = 4 * i + 2 by omega, CharTwo.sub_eq_add] at t ⊢
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, t 0 (by omega), t 1 (by omega), t 2 (by omega), t 3 (by omega)]
  simp only [List.length_nil, pow_zero, range_one, sum_singleton, one_mul, mul_zero, zero_add]
  have four : (4 : K) = 0 := by linear_combination 2 * two
  have eight : (8 : K) = 0 := by linear_combination 4 * two
  constructor <;> intro r <;> linear_combination (norm := (ring_nf; simp [two, four, eight])) r
theorem vals_ok {n y0 pad ch k s0 x v} (l : y0 + 1 < 2 ^ n) (one : ∀ i d, 4 * y0 ≤ i → i < 4 * y0 + 8 → ch i d = 1)
    (ne : v ≠ s0 * (m2 D (pts Vx.y n) (fk y0 pad ch 0) x * m2 D (pts Vx.y n) (fk y0 pad ch 1) x * m2 D (pts Vx.y n) (fk y0 pad ch 2) x *
      m2 D (pts Vx.y n) (fk y0 pad ch 3) x)) (hk : ∀ s x v, v ≠ s * m2 D (pts Vx.y (n + 2)) ch x → k s x v) : vals φ n y0 pad k s0 x v := fun f =>
  .of (root_le (hg hit 7 3 (by norm_num)) (q := 0) (fun e => ne (by
    obtain ⟨a, b, c, d, e⟩ := values4 (v + s0 * (f 0 * f 1 * f 2 * f 3)) (f 0 - m2 D (pts Vx.y n) (fk y0 pad ch 0) x) (f 1 - m2 D (pts Vx.y n) (fk y0 pad ch 1) x)
      (f 2 - m2 D (pts Vx.y n) (fk y0 pad ch 2) x) (f 3 - m2 D (pts Vx.y n) (fk y0 pad ch 3) x) e
    rw [sub_eq_zero] at b c d e; rw [← b, ← c, ← d, ← e]; exact CharTwo.add_eq_zero.1 a)) (by compute_degree) (by simp)) fun c q => hk _ _ _ fun r =>
    q (((vals_id l one f (φ c) rfl).1 r).trans eval_zero.symm)
omit hit in
theorem vals_live {n y0 pad ch s0 x} {k : K → (Vx → K) → K → Prop} (l : y0 + 1 < 2 ^ n) (one : ∀ i d, 4 * y0 ≤ i → i < 4 * y0 + 8 → ch i d = 1)
    (hk : ∀ s x, ¬ k s x (s * m2 D (pts Vx.y (n + 2)) ch x)) : ¬ vals φ n y0 pad k s0 x (s0 * (m2 D (pts Vx.y n) (fk y0 pad ch 0) x *
      m2 D (pts Vx.y n) (fk y0 pad ch 1) x * m2 D (pts Vx.y n) (fk y0 pad ch 2) x * m2 D (pts Vx.y n) (fk y0 pad ch 3) x)) := fun r =>
  live (fun c => by
    have := (vals_id (D := D) (pad := pad) (s0 := s0) (x := x) l one (fun k => m2 D (pts Vx.y n) (fk y0 pad ch k) x) (φ c) rfl (v := s0 * (m2 D (pts Vx.y n) (fk y0 pad ch 0) x *
      m2 D (pts Vx.y n) (fk y0 pad ch 1) x * m2 D (pts Vx.y n) (fk y0 pad ch 2) x * m2 D (pts Vx.y n) (fk y0 pad ch 3) x))).2 (by simp [CharTwo.add_self_eq_zero])
    intro h; simp only [this] at h; exact hk _ _ h) (by omega) (r fun k => m2 D (pts Vx.y n) (fk y0 pad ch k) x)
theorem level_ok {n y0 : ℕ} {pad : ℕ → K} {ch : ℕ → ℕ → K} {k : K → (Vx → K) → K → Prop} {o : List Vx} (l : y0 + 1 < 2 ^ n) (one : ∀ i d, 4 * y0 ≤ i → i < 4 * y0 + 8 → ch i d = 1) (p : List.Perm o (pts Vx.y n ++ pts Vx.d D))
    (hk : ∀ s x v, v ≠ s * m2 D (pts Vx.y (n + 2)) ch x → k s x v) (s x v) (ne : v ≠ s * m2 D (pts Vx.y n) (up y0 pad ch) x) :
    rounds φ 2 (en 4) (vals φ n y0 pad k s) o x v := by
  have q := nd (D := D) (p := .y) (fun _ _ => Vx.y.inj) nofun n
  refine rounds_ok' (hg hit 4 2 le_rfl) (en_form 4) (f := fun x => s * (m2 D (pts Vx.y n) (fk y0 pad ch 0) x * m2 D (pts Vx.y n) (fk y0 pad ch 1) x *
    m2 D (pts Vx.y n) (fk y0 pad ch 2) x * m2 D (pts Vx.y n) (fk y0 pad ch 3) x)) (fun y v e => vals_ok hit l one e hk) _ (p.nodup_iff.2 q)
    (fun i _ => (At.const s).mul ((((at2 q _ i).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i))) x v fun r => ne ?_
  rw [r, op2 q p fun m => s * (m (fk y0 pad ch 0) * m (fk y0 pad ch 1) * m (fk y0 pad ch 2) * m (fk y0 pad ch 3))]
  simp only [m2, ← up.eq_1, mul_comm s, ml_mul]
omit hit in
theorem level_live {n y0 : ℕ} {pad : ℕ → K} {ch : ℕ → ℕ → K} {k : K → (Vx → K) → K → Prop} {o : List Vx} (l : y0 + 1 < 2 ^ n) (one : ∀ i d, 4 * y0 ≤ i → i < 4 * y0 + 8 → ch i d = 1) (p : List.Perm o (pts Vx.y n ++ pts Vx.d D))
    (hk : ∀ s x, ¬ k s x (s * m2 D (pts Vx.y (n + 2)) ch x)) (s x) : ¬ rounds φ 2 (en 4) (vals φ n y0 pad k s) o x (s * m2 D (pts Vx.y n) (up y0 pad ch) x) := by
  have q := nd (D := D) (p := .y) (fun _ _ => Vx.y.inj) nofun n
  refine rounds_live' (f := fun x => s * (m2 D (pts Vx.y n) (fk y0 pad ch 0) x * m2 D (pts Vx.y n) (fk y0 pad ch 1) x *
    m2 D (pts Vx.y n) (fk y0 pad ch 2) x * m2 D (pts Vx.y n) (fk y0 pad ch 3) x)) (fun y => vals_live l one hk) _ (p.nodup_iff.2 q) (fun i _ => (At.const s).mul ((((at2 q _ i).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i)))
    (by omega) x _ ?_
  rw [op2 q p fun m => s * (m (fk y0 pad ch 0) * m (fk y0 pad ch 1) * m (fk y0 pad ch 2) * m (fk y0 pad ch 3))]
  simp only [m2, ← up.eq_1, mul_comm s, ml_mul]
/-- the lane's own rounds: after the last round the claim is on sum s eq (leaf + 1), which is linear in the bits -/
theorem lane_ok {mu k x v} (ne : v ≠ mu * m2 D (pts Vx.r 5) Z.err x) (hk : ∀ s x v, v ≠ s * m2 D (pts Vx.y 13) (fun i d => Z.lf i d + 1) x → k s x v) :
    lane φ Z mu k x v := by
  obtain ⟨nr, pi, lf, w0, w1⟩ := Z.ok; obtain ⟨p0, p1, p1', p2, p3⟩ := Z.perm
  have two := CharTwo.two_eq_zero (R := K)
  have q := nd (D := D) (p := .r) (fun _ _ => Vx.r.inj) nofun 5; have q' := nd (D := D) (p := .y) (fun _ _ => Vx.y.inj) nofun 7
  let M (a : Fin 10) (R d : ℕ) := if R < Z.nr then Z.N (Z.π a R) d else Z.pd a R
  have a5 : ∀ i a b c d e, At i 5 fun x => m2 D (pts Vx.r 5) (M a) x * m2 D (pts Vx.r 5) (M b) x * m2 D (pts Vx.r 5) (M c) x * m2 D (pts Vx.r 5) (M d) x *
    m2 D (pts Vx.r 5) (M e) x := fun i _ _ _ _ _ => ((((at2 q _ i).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i)
  refine rounds_ok' (hg hit 5 3 (by norm_num)) (en_form 5) (f := fun x => mu * pp fun a => m2 D (pts Vx.r 5) (M a) x) (fun x v n m => ?_) _ (p0.nodup_iff.2 q)
    (fun i _ => (At.const mu).mul ((a5 i _ _ _ _ _).add (a5 i _ _ _ _ _))) x v fun r => ne ?_
  swap
  · rw [r, op2 q p0 fun m => mu * pp fun a => m (M a)]
    simp only [m2, mul_comm mu, ml_mul]
    refine congrArg (ml _ · * mu) (funext fun R => congrArg _ (funext fun d => ?_))
    simp only [M, Cir.err]; split; rfl
    by_cases e : R = 30 <;> simp [pp, Cir.pd, e]
  refine .of (root_le (hg hit 10 4 (by norm_num)) (q := 0) (fun e => n (by
    obtain ⟨a, b⟩ := values 10 (v + mu * pp m) (fun a => m a - m2 D (pts Vx.r 5) (M a) x) e
    rw [← show m = _ from funext fun a => sub_eq_zero.1 (congrFun b a)]; exact CharTwo.add_eq_zero.1 a))
    ((natDegree_add_le ..).trans (max_le (by simp only [natDegree_C]; omega) (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_mul_C_le ..).trans
      (by simp only [natDegree_X_pow]; omega)))) (by simp)) fun c e => ?_
  intro z cn
  have l3 : ∀ y d, 2000 ≤ y → y ≠ 2008 → y ≠ 2009 → up 2008 Z.p3 Z.lf y d = 1 := fun y d _ _ _ => by
    simp only [up, fk, if_neg (show ¬ (y = 2008 ∨ y = 2008 + 1) by omega), fun k => lf (4 * y + k) d (by omega), mul_one]
  let F := fk 126 Z.p1 (up 500 Z.p2 (up 2008 Z.p3 Z.lf))
  let Φ (m : (ℕ → ℕ → K) → K) := m (fun n _ => cn n) * (m (F 0) * m (F 1) * m (F 2) * m (F 3))
  have a4 := fun i => (((at2 q' (F 0) i).mul (at2 q' (F 1) i)).mul (at2 q' (F 2) i)).mul (at2 q' (F 3) i)
  have ds := List.disjoint_of_nodup_append q'
  refine rounds_ok' (hg hit 4 2 le_rfl) (en_form 4) (rounds_ok' (hg hit 5 3 (by norm_num)) (en_form 5) (f := fun x => Φ (m2 D (pts Vx.y 7) · x))
    (fun x v n => vals_ok hit (by norm_num) (fun i d _ _ => by
        simp only [up.eq_1 500, fk, if_neg (show ¬ (i = 500 ∨ i = 500 + 1) by omega), fun k => l3 (4 * i + k) d (by omega) (by omega) (by omega), mul_one])
      (by simpa only [Φ, m2.eq_1 _ _ (fun n _ => cn n), ml_const] using n) (level_ok hit (by norm_num) (fun i d _ _ => l3 i d (by omega) (by omega) (by omega)) p2
        (level_ok hit (by norm_num) (fun i d _ _ => lf i d (by omega)) p3 fun s x v n => hk _ _ _ fun r => n (by
          simp only [m2, ml_add, ml_const] at r ⊢; linear_combination r)))) _ (p1'.nodup_iff.2 q'.of_append_left) fun i _ => (at2 q' _ i).mul (a4 i))
    _ (p1.nodup_iff.2 q'.of_append_right) (fun i m => At.op (At.mul (d := 0) (by
      simp only [m2, ml_const]; exact (At.ml _ fun j => .const _).mono (by rw [List.count_eq_zero_of_not_mem fun t => ds t (p1.subset m)])) (a4 i)) _
      fun t => ds (p1'.subset t) (p1.subset m)) _ _ fun r => e ?_
  have nz : ∀ k n, eqL (.replicate k Z.ω) n ≠ 0 := fun k => by
    induction k with
    | zero => simp [eqL]
    | succ k ih => exact fun n => mul_ne_zero (by split <;> assumption) (ih _)
  rw [op_app, op2 q' ((p1.append p1').trans List.perm_append_comm) Φ, m2, show List.map _ (pts Vx.y 7) = .replicate 7 Z.ω from rfl,
    List.map_congr_left (g := x) fun a b => by obtain ⟨_, _, rfl⟩ := mem_pts.1 b; rfl] at r
  have u : ∀ a, m2 D (pts Vx.r 5) (M a) x = ml z (Z.pd a) + ∑ R ∈ range Z.nr, eqL z R * ml ((pts Vx.d D).map x) (Z.N (Z.π a R)) := fun a => by
    rw [← sum_cut (show Z.nr ≤ 2 ^ z.length from nr.trans (by decide : 30 ≤ 2 ^ 5)), m2, ml, ml, ← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    simp only [M]; split
    · rw [Cir.pd, if_neg (by split <;> omega), mul_zero, zero_add]
    · rw [ml_const, add_zero]
  have w : ml (.replicate 7 Z.ω) (fun y => ml ((pts Vx.d D).map x) fun d => Φ (· y d)) =
      ∑ a : Fin 10, φ c ^ (a.val + 1) * ∑ R ∈ range Z.nr, eqL z R * ml ((pts Vx.d D).map x) (Z.N (Z.π a R)) := by
    simp only [Φ, mul_comm (cn _), ml_mul]
    rw [ml, sum_congr rfl fun n _ => by rw [mul_left_comm, mul_div_cancel₀ _ (nz 7 n), mul_sum, sum_congr rfl fun a _ => mul_sum ..], sum_comm]
    refine sum_congr rfl fun a _ => sum_comm.trans ((sum_congr rfl fun R _ => ?_).trans (mul_sum ..).symm)
    simp only [mul_ite, mul_zero, sum_ite_eq, List.length_replicate, mem_range, pi, if_true]; exact (mul_comm ..).trans (mul_assoc ..)
  simp only [eval_add, eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C, eval_zero, u, CharTwo.sub_eq_add, ← add_assoc (m _), mul_add _ (m _ + _), sum_add_distrib]
  rw [← add_assoc, r, w]; exact CharTwo.add_self_eq_zero _
omit hit in
/-- a true claim is not doomed: honest messages leave a true claim on the leaves, whatever the coins -/
theorem lane_live {mu x} {k : K → (Vx → K) → K → Prop} (hk : ∀ s x, ¬ k s x (s * m2 D (pts Vx.y 13) (fun i d => Z.lf i d + 1) x)) :
    ¬ lane φ Z mu k x (mu * m2 D (pts Vx.r 5) Z.err x) := by
  obtain ⟨nr, pi, lf, w0, w1⟩ := Z.ok; obtain ⟨p0, p1, p1', p2, p3⟩ := Z.perm
  have two := CharTwo.two_eq_zero (R := K)
  have q := nd (D := D) (p := .r) (fun _ _ => Vx.r.inj) nofun 5; have q' := nd (D := D) (p := .y) (fun _ _ => Vx.y.inj) nofun 7
  let M (a : Fin 10) (R d : ℕ) := if R < Z.nr then Z.N (Z.π a R) d else Z.pd a R
  have a5 : ∀ i a b c d e, At i 5 fun x => m2 D (pts Vx.r 5) (M a) x * m2 D (pts Vx.r 5) (M b) x * m2 D (pts Vx.r 5) (M c) x * m2 D (pts Vx.r 5) (M d) x *
    m2 D (pts Vx.r 5) (M e) x := fun i _ _ _ _ _ => ((((at2 q _ i).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i)).mul (at2 q _ i)
  refine rounds_live' (f := fun x => mu * pp fun a => m2 D (pts Vx.r 5) (M a) x) (fun x r => live (fun c => ?_) (by omega) (r fun a => m2 D (pts Vx.r 5) (M a) x))
    _ (p0.nodup_iff.2 q) (fun i _ => (At.const mu).mul ((a5 i _ _ _ _ _).add (a5 i _ _ _ _ _))) (by omega) x _ (Eq.symm ?_)
  swap
  · rw [op2 q p0 fun m => mu * pp fun a => m (M a)]
    simp only [m2, mul_comm mu, ml_mul]
    refine congrArg (ml _ · * mu) (funext fun R => congrArg _ (funext fun d => ?_))
    simp only [M, Cir.err]; split; rfl
    by_cases e : R = 30 <;> simp [pp, Cir.pd, e]
  let z := (pts Vx.r 5).map x
  let cn n := (∑ a : Fin 10, ∑ R ∈ range Z.nr, if Z.π a R = n then φ c ^ (a.val + 1) * eqL z R else 0) / eqL (.replicate 7 Z.ω) n
  have l3 : ∀ y d, 2000 ≤ y → y ≠ 2008 → y ≠ 2009 → up 2008 Z.p3 Z.lf y d = 1 := fun y d _ _ _ => by
    simp only [up, fk, if_neg (show ¬ (y = 2008 ∨ y = 2008 + 1) by omega), fun k => lf (4 * y + k) d (by omega), mul_one]
  let F := fk 126 Z.p1 (up 500 Z.p2 (up 2008 Z.p3 Z.lf))
  let Φ (m : (ℕ → ℕ → K) → K) := m (fun n _ => cn n) * (m (F 0) * m (F 1) * m (F 2) * m (F 3))
  have a4 := fun i => (((at2 q' (F 0) i).mul (at2 q' (F 1) i)).mul (at2 q' (F 2) i)).mul (at2 q' (F 3) i)
  have ds := List.disjoint_of_nodup_append q'
  refine rounds_live' (f := op cr (fun x => Φ (m2 D (pts Vx.y 7) · x)) Z.o1') (fun x => rounds_live' (f := fun x => Φ (m2 D (pts Vx.y 7) · x))
    (fun x => by
      simpa only [Φ, m2.eq_1 _ _ (fun n _ => cn n), ml_const] using vals_live (φ := φ) (s0 := ml ((pts Vx.y 7).map x) cn) (x := x) (by norm_num) (fun i d _ _ => by
        simp only [up.eq_1 500, fk, if_neg (show ¬ (i = 500 ∨ i = 500 + 1) by omega), fun k => l3 (4 * i + k) d (by omega) (by omega) (by omega), mul_one])
        (level_live (by norm_num) (fun i d _ _ => l3 i d (by omega) (by omega) (by omega)) p2
          (level_live (k := fun s x v => k s x (v + s)) (by norm_num) (fun i d _ _ => lf i d (by omega)) p3 fun s x h => hk s x (by
            simpa only [m2, ml_add, ml_const, mul_add, mul_one] using h))))
    _ (p1'.nodup_iff.2 q'.of_append_left) (fun i _ => (at2 q' _ i).mul (a4 i)) (by omega) x _ rfl)
    _ (p1.nodup_iff.2 q'.of_append_right) (fun i m => At.op (At.mul (d := 0) (by
      simp only [m2, ml_const]; exact (At.ml _ fun j => .const _).mono (by rw [List.count_eq_zero_of_not_mem fun t => ds t (p1.subset m)])) (a4 i)) _
      fun t => ds (p1'.subset t) (p1.subset m)) (by omega) _ _ ?_
  have nz : ∀ k n, eqL (.replicate k Z.ω) n ≠ 0 := fun k => by
    induction k with
    | zero => simp [eqL]
    | succ k ih => exact fun n => mul_ne_zero (by split <;> assumption) (ih _)
  rw [op_app, op2 q' ((p1.append p1').trans List.perm_append_comm) Φ, m2, show List.map _ (pts Vx.y 7) = .replicate 7 Z.ω from rfl,
    List.map_congr_left (l := pts Vx.d D) (g := x) fun a b => by obtain ⟨_, _, rfl⟩ := mem_pts.1 b; rfl]
  have u : ∀ a, m2 D (pts Vx.r 5) (M a) x = ml z (Z.pd a) + ∑ R ∈ range Z.nr, eqL z R * ml ((pts Vx.d D).map x) (Z.N (Z.π a R)) := fun a => by
    rw [← sum_cut (show Z.nr ≤ 2 ^ z.length from nr.trans (by decide : 30 ≤ 2 ^ 5)), m2, ml, ml, ← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    simp only [M]; split
    · rw [Cir.pd, if_neg (by split <;> omega), mul_zero, zero_add]
    · rw [ml_const, add_zero]
  have w : ml (.replicate 7 Z.ω) (fun y => ml ((pts Vx.d D).map x) fun d => Φ (· y d)) =
      ∑ a : Fin 10, φ c ^ (a.val + 1) * ∑ R ∈ range Z.nr, eqL z R * ml ((pts Vx.d D).map x) (Z.N (Z.π a R)) := by
    simp only [Φ, mul_comm (cn _), ml_mul]
    rw [ml, sum_congr rfl fun n _ => by rw [mul_left_comm, mul_div_cancel₀ _ (nz 7 n), mul_sum, sum_congr rfl fun a _ => mul_sum ..], sum_comm]
    refine sum_congr rfl fun a _ => sum_comm.trans ((sum_congr rfl fun R _ => ?_).trans (mul_sum ..).symm)
    simp only [mul_ite, mul_zero, sum_ite_eq, List.length_replicate, mem_range, pi, if_true]; exact (mul_comm ..).trans (mul_assoc ..)
  rw [w, CharTwo.add_self_eq_zero, zero_add]
  refine sum_congr rfl fun a _ => ?_
  rw [u, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
omit hit [CharP K 2] in
/-- a named node is the product of its 64 leaves -/
theorem node_eq {n} (h : n < 125) (d) : Z.N n d = ∏ i : Fin 64, Z.lf (64 * n + i) d := by
  have u : ∀ {y0 y} (pad) (ch : ℕ → ℕ → K), y < y0 → up y0 pad ch y d = ∏ k ∈ range 4, ch (4 * y + k) d := fun pad ch l => by
    simp only [up, fk, if_neg (not_or.2 ⟨l.ne, (l.trans (Nat.lt_succ_self _)).ne⟩), prod_range_succ, range_zero, prod_empty, one_mul]
  rw [Cir.N, u _ _ (by omega), prod_congr rfl fun a p => (u _ _ (by have := mem_range.1 p; omega)).trans (prod_congr rfl fun b q =>
    u _ _ (by have := mem_range.1 p; have := mem_range.1 q; omega)), Fin.prod_univ_eq_prod_range fun i => Z.lf (64 * n + i) d]
  simp only [prod_range_succ, range_zero, prod_empty, one_mul, ← mul_assoc, mul_add, add_assoc, Nat.reduceMul, Nat.reduceAdd]
omit hit in
/-- with x of order 2^128 - 1 and, in each of the four columns, the positive parts on the left plus the negative parts on the right, and the reverse, each summing below 2^32 - 1: a row has no error iff its four equations hold over Z (T: table entries, b: the bits that the leaves read at d) -/
theorem row_eqs (x : Kˣ) (ord : orderOf x = 2 ^ 128 - 1) {R d} (l : R < Z.nr) (h : ∀ a, Z.π a R < 125) (T : ℕ → Fin 4 → ℤ) (b : ℕ → Bool)
    (e : ∀ i, Z.lf i d = RingIntegerLemmas.leaf x (∑ o, 2 ^ (32 * o.val) * T i o) (b i)) :
    let at' (p : Fin 10 × Fin 64) := 64 * Z.π p.1 R + p.2; let L := ({0, 1, 2, 3, 4} : Finset (Fin 10)) ×ˢ univ; let R' := ({5, 6, 7, 8, 9} : Finset (Fin 10)) ×ˢ univ
    (∀ o, ∑ i ∈ L, max (T (at' i) o) 0 + ∑ i ∈ R', max (-T (at' i) o) 0 < 2 ^ 32 - 1) →
    (∀ o, ∑ i ∈ L, max (-T (at' i) o) 0 + ∑ i ∈ R', max (T (at' i) o) 0 < 2 ^ 32 - 1) →
    (Z.err R d = 0 ↔ ∀ o, ∑ i ∈ L, T (at' i) o * (b (at' i)).toInt = ∑ i ∈ R', T (at' i) o * (b (at' i)).toInt) := fun p n => by
  rw [← RingIntegerLemmas.load_test_bound x ord _ _ _ _ p n, Cir.err, if_pos l, pp, CharTwo.add_eq_zero]
  simp only [← e, prod_product, ← node_eq Z (h _)]; simp [mul_assoc]
end EitherOrderSigning.LinkRounds
#print axioms EitherOrderSigning.LinkRounds.row_eqs
#print axioms EitherOrderSigning.LinkRounds.lane_ok
#print axioms EitherOrderSigning.LinkRounds.lane_live
