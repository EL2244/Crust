import Potluck.Tight.EarlyDraw
import Potluck.Quantum.SimRaw
/-! Two sessions with ideal trees rarely clash. -/
namespace Faest.Tight.Early
open Prog hiding pure bind
open Quantum Quantum.Sim
open Ctx
open Single (openingOf)
variable {C : Ctx} {m d : Nat} {α β : Type}

theorem draws_mono (H : Fn m) (P : Prog (RO m) α) (n) {f g} (h : ∀ l, f l ≤ g l) : draws H P n f ≤ draws H P n g := by
  simp only [← ev_vec_draws]; exact ev_mono _ _ fun _ => h _
theorem draws_add (H : Fn m) (P : Prog (RO m) α) (n) (f g : List α → Rat) :
    draws H P n (fun l => f l + g l) = draws H P n f + draws H P n g := by simp only [← ev_vec_draws, ev_add]
theorem draws_const (H : Fn m) (P : Prog (RO m) α) (n c) : draws H P n (fun _ => c) = c := by simp only [← ev_vec_draws, ev_const]
theorem draws_lsum (H : Fn m) (P : Prog (RO m) α) (n : Nat) (f) : draws H P n (fun l => lsum l f) = n * P.ev H f := by
  induction n with
  | zero => simp [draws]
  | succ n ih => simp only [draws, lsum_cons, draws_add, draws_const, ih, ev_add, ev_const, Rat.natCast_add]; grind

theorem draws_pairs (H : Fn m) (P : Prog (RO m) α) (R : α → α → Prop) (n : Nat) :
    draws H P n (fun l => ind (¬ l.Pairwise fun a b => ¬ R a b)) ≤ n * n * P.ev H fun a => P.ev H fun b => ind (R a b) := by
  induction n with
  | zero => simp [draws, ind]
  | succ n ih =>
    refine Rat.le_trans (ev_mono _ _ fun a => draws_mono H P n
      (g := fun l => lsum l (fun b => ind (R a b)) + ind (¬ l.Pairwise fun a b => ¬ R a b)) fun l =>
      Rat.le_trans (ind_mono fun h => ?_) (Rat.le_trans (ind_or_le _ _) (Rat.add_le_add_right.2 (ind_exists_le l (R a))))) ?_
    · rw [List.pairwise_cons] at h; clear ih; grind
    have h0 : 0 ≤ P.ev H fun a => P.ev H fun b => ind (R a b) := ev_nonneg _ _ fun _ => ev_nonneg _ _ fun _ => ind_nonneg _
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h0
    simp only [draws_add, draws_lsum, ev_add, ev_const, ev_mul_left, Rat.natCast_add]; grind

/-- A point of the hash `t` that is chosen without reading that hash. -/
def Blind (L : List Query) (t : Tag) (Z : Fn m → Query) : Prop := ∀ H, Z H ∈ L ∧ (Z H).tag = t ∧ ∀ G, Z (mix t G H) = Z H

theorem inv_pow_pos (n : Nat) : (0 : Rat) < 1 / 2 ^ n := one_div_pos (Rat.pow_pos (by decide))

theorem inv_pow_add (a b : Nat) : (2 : Rat) ^ b * (1 / 2 ^ (a + b)) = 1 / 2 ^ a := by
  have ha : (2 : Rat) ^ a ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hb : (2 : Rat) ^ b ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  rw [Lean.Grind.Semiring.pow_add]
  generalize (2 : Rat) ^ a = x at *; generalize (2 : Rat) ^ b = y at *; grind

theorem inv_pow_le {a b : Nat} (h : a ≤ b) : (1 : Rat) / 2 ^ b ≤ 1 / 2 ^ a := by
  induction h with
  | refl => exact Rat.le_refl
  | @step b _ ih =>
    have h1 := inv_pow_add b 1; have h2 := inv_pow_pos (b + 1)
    have : ∀ {x y z : Rat}, y ≤ z → 2 ^ 1 * x = y → 0 < x → x ≤ z := by clear h1 h2 ih; grind
    exact this ih h1 h2

theorem collide {L t} {Z Z' : Fn m → Query} (h : Blind L t Z) (h' : Blind L t Z') {n} (hn : n ≤ m) (H0) :
    Es L (fun H => ind ((H (Z H)).setWidth n = (H (Z' H)).setWidth n)) H0 ≤ Es L (fun H => ind (Z H = Z' H)) H0 + 1 / 2 ^ n := by
  rw [← Es_const L (1 / 2 ^ n) H0, ← Es_add, Es_filter L (·.tag = t), Es_filter L (·.tag = t)]
  refine Es_mono fun H => ?_
  have fix : ∀ F : Query → Query → Fn m → Rat, Es (L.filter (·.tag = t)) (fun G => F (Z G) (Z' G) G) H =
      Es (L.filter (·.tag = t)) (F (Z H) (Z' H)) H := fun F => Es_congr_on fun G hG => by
    rw [← (h H).2.2 G, ← (h' H).2.2 G, ← same_mix hG]
  rw [fix fun z z' G => ind ((G z).setWidth n = (G z').setWidth n), fix fun z z' _ => ind (z = z') + 1 / 2 ^ n, Es_const]
  by_cases e : Z H = Z' H
  · rw [ind_true e]
    exact Es_le fun _ => Rat.le_trans (ind_le_one _) (by simpa [Rat.add_zero] using Rat.add_le_add_left (c := 1).2 (Rat.le_of_lt (inv_pow_pos n)))
  · rw [Es_read (x := Z H) (List.mem_filter.2 ⟨(h H).1, by simpa using (h H).2.1⟩) fun y G => ind (y.setWidth n = (G (Z' H)).setWidth n),
      ← Es_avg, ind_false e, Rat.zero_add]
    simp only [upd_ne _ _ (Ne.symm e), avg_ind_setWidth_eq hn, Es_const]; exact Rat.le_refl

def z2Of (H : Fn C.P.M) (pk : PK C.P) (p : C.Pub) : Query := ⟨.H22, C.z2 ((H (z1Of H pk p)).setWidth _) p.ut p.vt p.d⟩

/-- The public part of a session with fixed coins, as a function of the oracle. -/
structure Chain (C : Ctx) (pk : PK C.P) where
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  pub : Fn C.P.M → C.Pub
  hc : ∀ H, (pub H).c = c
  ch2 : ∀ H, (pub H).ch2 = (H (z2Of H pk (pub H))).setWidth _
  one : ∀ H G, z1Of (mix .H21 G H) pk (pub (mix .H21 G H)) = z1Of H pk (pub H)
  two : ∀ H G, z2Of (mix .H22 G H) pk (pub (mix .H22 G H)) = z2Of H pk (pub H)

def Meet (p p' : C.Pub) : Prop := p.c = p'.c ∨ p.ch2 = p'.ch2

theorem chain_meet {L} (hL : Covers L (C.z1Len + C.z2Len)) {pk} (x y : Chain C pk) (H0) :
    Es L (fun H => ind (Meet (x.pub H) (y.pub H))) H0 ≤ ind (y.c = x.c) + 2 * (1 / 2 ^ (3 * C.P.lam + 64)) := by
  have p := inv_pow_pos (3 * C.P.lam + 64)
  by_cases e : y.c = x.c
  · rw [ind_true e]
    generalize (1 : Rat) / _ = u at p
    exact Es_le fun _ => Rat.le_trans (ind_le_one _) (by grind)
  have b1 : ∀ x : Chain C pk, Blind L .H21 fun H => z1Of H pk (x.pub H) := fun x H => ⟨z1Of_mem (hL.mono (by omega)) .., rfl, x.one H⟩
  have b2 : ∀ x : Chain C pk, Blind L .H22 fun H => z2Of H pk (x.pub H) := fun x H =>
    ⟨hL _ (by simp only [z2Of, z2_length]; omega), rfl, x.two H⟩
  have ne : ∀ H, (x.pub H).c ≠ (y.pub H).c := fun H => by rw [x.hc, y.hc]; exact Ne.symm e
  have h1 := collide (b1 x) (b1 y) (n := 8 * C.P.lam + 64) (Nat.le_refl _) H0
  have h2 := collide (b2 x) (b2 y) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) H0
  have ar : ∀ {a b c e f u v : Rat}, b ≤ c + u → e ≤ f + v → a ≤ b → c ≤ e → f ≤ 0 → v ≤ u → a ≤ 0 + 2 * u := by
    clear h1 h2 p b1 b2 ne; grind
  rw [ind_false e]
  exact ar h2 h1 (Es_mono fun H => ind_mono fun h => by rw [← x.ch2, ← y.ch2]; exact h.resolve_left (ne H))
    (Es_mono fun H => ind_mono fun h => (z2_inj (Query.mk.inj h).2).1)
    (Es_le fun H => by rw [ind_false fun h => ne H (z1Of_c h)]; exact Rat.le_refl) (inv_pow_le (by omega))

def chainOf (k : C.Key) (pk : PK C.P) (ans : List C.Ans) (ivpre : BitVec 128) (nodes : List C.Key) (coms : Vector C.Com C.P.tau)
    (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (u : BitVec C.P.ell) (ub : Vector C.K 10) : Chain C pk where
  c := c
  pub H := ((rawOf H k pk ans ivpre nodes coms c u ub).real H).1.pub
  hc H := by simp only [rawOf, rawAt, Raw.real, finD]
  ch2 H := by simp only [rawOf, rawAt, Raw.real, finD, z2Of, z1Of, ch2V, ch1V]
  one H G := by
    simp only [rawOf, rawAt, Raw.real, finD, z1Of, lblV, ivV, lvV, uhV, comV, h5V, readAt, Sim.pt, mix_mk, reduceCtorEq, ite_false]
  two H G := by
    simp only [rawOf, rawAt, Raw.real, finD, z1Of, z2Of, ch1V, lblV, ivV, lvV, uhV, comV, h5V, readAt, Sim.pt, mix_mk, reduceCtorEq, ite_false]

def chains (n : Nat) (k : C.Key) (pk : PK C.P) : Prog Sig.empty (Chain C pk) :=
  (C.sampleUntil n).bind fun ans => (bits 128).bind fun ivpre =>
  (vec (bits C.P.lam) (C.revealed (openingOf C ans)).length).bind fun nodes => (vec (bits _) _).bind fun coms =>
  (vec (bits _) _).bind fun c => (bits _).bind fun u =>
  (vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 10).bind fun ub => .pure (chainOf k pk ans ivpre nodes.toList coms c u ub)

theorem exists_chains (hC : C.OK) (k pk) : ∃ P : Prog Sig.empty (Chain C pk),
    (∀ H (f : C.Pub → Rat), ((treeToken C k pk).lift C.treeIdeal).ev H (fun t => f t.1.pub) = P.expect fun x => f (x.pub H)) ∧
    ∀ c, P.expect (fun x => ind (x.c = c)) = 1 / 2 ^ (C.P.ell * (C.P.tau - 1)) := by
  simp only [token_ideal hC]
  generalize (2 ^ 32 : Nat) = n
  refine ⟨chains n k pk, fun H f => ?_, fun c => ?_⟩
  · simp only [raw, chains, expect_bind, expect_pure, chainOf]
  · simp only [chains, expect_bind, expect_pure, chainOf, expect_const]
    rw [(isUnif_bits _).vec _ _, avg_ind_eq, card_vector, card_bitVec, ← Nat.pow_mul, Rat.natCast_pow]; rfl

theorem Es_expect' (L) (H0 : Fn m) (P : Prog Sig.empty α) (f : Fn m → α → Rat) :
    Es L (fun H => P.expect (f H)) H0 = P.expect fun a => Es L (f · a) H0 := by
  induction L generalizing H0 with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, expect_avg_comm]

theorem clash_pairs {ps : List C.Pub} (h : clash C ps = true) : ¬ ps.Pairwise fun a b => ¬ Meet a b := fun k => by
  have a : (ps.map (·.c)).Nodup := List.pairwise_map.2 (k.imp fun n e => n (.inl e))
  have b : (ps.map (·.ch2)).Nodup := List.pairwise_map.2 (k.imp fun n e => n (.inr e))
  simp [clash, a, b] at h

theorem clash_le (G : Good C) {L} (hL : Covers L (C.z1Len + C.z2Len)) (k pk) {n : Nat} (hn : n ≤ 2 ^ 64) (H0) :
    Es L (fun H => draws H ((treeToken C k pk).lift C.treeIdeal) n fun ts => b2r (clash C (ts.map (·.1.pub)))) H0 ≤ 1 / 2 ^ C.P.lam := by
  obtain ⟨P, hP, hc⟩ := exists_chains G.ok k pk
  generalize (treeToken C k pk).lift C.treeIdeal = T at hP
  have lam := G.ok.params.lam_ge
  have len : C.P.lam * 10 ≤ C.P.ell * (C.P.tau - 1) := Nat.mul_le_mul G.ok.params.ell_ge (by have := G.tau; omega)
  have pair : Es L (fun H => T.ev H fun a => T.ev H fun b => ind (Meet a.1.pub b.1.pub)) H0 ≤ 4 * (1 / 2 ^ (C.P.lam + 130)) := by
    rw [Es_congr fun H => (hP H fun p => T.ev H fun b => ind (Meet p b.1.pub)).trans
      (expect_congr' fun x => hP H fun p => ind (Meet (x.pub H) p))]
    simp only [Es_expect']
    refine expect_le _ fun x => Rat.le_trans (expect_mono _ fun y => chain_meet hL x y H0) ?_
    rw [expect_add, hc, expect_const]
    have ar : ∀ {a b u : Rat}, a ≤ u → b ≤ u → 0 < u → a + 2 * b ≤ 4 * u := by clear hP hc; grind
    exact ar (inv_pow_le (by omega)) (inv_pow_le (by omega)) (inv_pow_pos _)
  refine Rat.le_trans (Es_mono fun H => Rat.le_trans (draws_mono _ _ _ fun ts => ?_) (draws_pairs H T (fun a b => Meet a.1.pub b.1.pub) n)) ?_
  · rw [b2r_eq]; exact ind_mono fun h k => clash_pairs h (List.pairwise_map.2 k)
  rw [Es_mul_left, ← Rat.natCast_mul, ← inv_pow_add C.P.lam 130,
    show (2 : Rat) ^ 130 = (2 ^ 64 * 2 ^ 64 : Nat) * 4 by decide +kernel, Rat.mul_assoc _ 4]
  exact mul_le_mul' (Rat.natCast_le_natCast.2 (Nat.mul_le_mul hn hn)) pair
    (Es_nonneg fun _ => ev_nonneg _ _ fun _ => ev_nonneg _ _ fun _ => ind_nonneg _) Rat.natCast_nonneg

end Faest.Tight.Early
