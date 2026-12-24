import IncrementalProofs.RootBatch
/-! Message lengths (≤ w field elements); the honest messages as a one-pass loop. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
/-- M has at most q^w elements -/
def Le (q w : ℕ) (M : Type) : Prop := Finite M ∧ Nat.card M ≤ q ^ w
theorem Le.mono {q w w' M} (hq : 0 < q) (h : Le q w M) (e : w ≤ w') : Le q w' M :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_right hq e)⟩
theorem Le.fn {q w M} (ι : Type) [Fintype ι] (h : Le q w M) : Le q (Fintype.card ι * w) (ι → M) := by
  have := h.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h.2 _
theorem Le.prod {q w w' M M'} (h : Le q w M) (h' : Le q w' M') : Le q (w + w') (M × M') := by
  have := h.1; have := h'.1
  exact ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.2 h'.2⟩
/-- every message space on every path satisfies p -/
def Frag.Sz {α} (p : Type → Prop) : Frag α → Prop
  | .ret _ => True
  | .rej => True
  | .msg M k => p M ∧ ∀ m, Sz p (k m)
  | @Frag.coin _ _ _ _ k => ∀ c, Sz p (k c)
variable {p : Type → Prop}
theorem Frag.Sz.bind {α β} {g : α → Frag β} : ∀ {f : Frag α}, Sz p f → (∀ x, Sz p (g x)) → Sz p (f.bind g)
  | .ret x, _, hg => hg x
  | .rej, _, _ => trivial
  | .msg _ _, h, hg => ⟨h.1, fun m => (h.2 m).bind hg⟩
  | @Frag.coin _ _ _ _ _, h, hg => fun m => (h m).bind hg
theorem Frag.Sz.check {α} {c : Prop} {f : Frag α} (h : Sz p f) : Sz p (check c f) := by
  unfold Frag.check; split
  · exact h
  · trivial
theorem Frag.Fam.sz {I α} [Nonempty I] {Cls} {P : (I → α) → Prop} {f : I → Frag α} (h : Fam Cls P f) :
    (∀ i, Sz p (f i)) → Fam (fun M m => Cls M m ∧ p M) P f := by
  induction h with
  | ret a h => exact fun _ => .ret a h
  | msg M k m h _ ih => exact fun g => .msg M k m ⟨h, (g (Classical.arbitrary I)).1⟩ (ih fun i => (g i).2 _)
  | coin C k _ ih => exact fun g => .coin C k fun c => ih c fun i => g i c
theorem num_ltp : ∀ {m} (d : Fin m → Bool), num d < 2 ^ m
  | 0, _ => Nat.one_pos
  | m+1, d => by have := num_ltp (Fin.tail d); rw [num, pow_succ]; split <;> omega
theorem num_bit : ∀ {m} (d : Fin m → Bool) (i : Fin m), (num d).testBit i = d i
  | m+1, d, i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [num]; cases d 0 <;> simp [Nat.testBit_zero]
      · rw [Fin.val_succ, Nat.testBit_succ, show num d / 2 = num (Fin.tail d) by
          rw [num]; split <;> omega, num_bit]; rfl

variable {K : Type} [Field K] [Fintype K] [CharP K 2]
section
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
theorem sz_lin {D} (h : p V ∧ p (Fin (D+2) → V)) : ∀ a (W : (Fin a → K) → K) (z : V), Sz p (lin D a W z)
  | 0, _, _ => ⟨h.1, fun _ => .check trivial⟩
  | a+1, _, _ => ⟨h.2, fun _ => .check fun _ => (sz_lin h a _ _).bind fun _ => trivial⟩
theorem sz_linR {D lam n} (h : p V ∧ p (Fin (D+2) → V)) (W : Pt K lam n → K) (z : V) :
    Sz p (linR D n W z) := (sz_lin h _ _ _).bind fun _ => trivial
theorem sz_sc0 (q : V → V') (h : p V) (h' : p (Fin 3 → V')) : ∀ a (th : Ten K a) y, Sz p (sc0 q a th y)
  | 0, _, _ => ⟨h, fun _ => .check trivial⟩
  | a+1, _, _ => ⟨h', fun _ => .check fun _ => (sz_sc0 q h h' a _ _).bind fun _ => trivial⟩

/-- one-pass loop: state = (time, configuration, inner and outer accumulator) -/
def loopS {Cb} (F : Cb → Cb) (u : ℕ → Cb → V) (q : V → V') (b : ℕ) (wl wh : ℕ → K)
    (x : ℕ × Cb × V × V') : ℕ × Cb × V × V' :=
  let inn := x.2.2.1 + wl (x.1 % 2 ^ b) • u x.1 x.2.1
  if (x.1 + 1) % 2 ^ b = 0 then (x.1 + 1, F x.2.1, 0, x.2.2.2 + wh (x.1 / 2 ^ b) • q inn)
  else (x.1 + 1, F x.2.1, inn, x.2.2.2)
theorem loopS_iter {Cb} (F : Cb → Cb) (u : ℕ → Cb → V) (q : V → V') (b wl wh) (c : Cb) : ∀ t,
    (loopS (K := K) F u q b wl wh)^[t] (0, c, 0, 0) = (t, F^[t] c,
      ∑ s ∈ Finset.range (t % 2 ^ b), wl s • u (s + t / 2 ^ b * 2 ^ b) (F^[s + t / 2 ^ b * 2 ^ b] c),
      ∑ h ∈ Finset.range (t / 2 ^ b), wh h •
        q (∑ s ∈ Finset.range (2 ^ b), wl s • u (s + h * 2 ^ b) (F^[s + h * 2 ^ b] c)))
  | 0 => by simp
  | t+1 => by
      have h1 := Nat.mod_add_div' t (2 ^ b)
      have h2 := Nat.mod_add_div' (t+1) (2 ^ b)
      rw [Function.iterate_succ_apply', loopS_iter F u q b wl wh c t, Function.iterate_succ_apply']
      rw [Nat.succ_div] at h2 ⊢
      simp only [loopS]
      by_cases h : 2 ^ b ∣ t+1
      · have h0 := Nat.mod_eq_zero_of_dvd h
        rw [if_pos h, h0, add_mul] at h2
        have e : Finset.range (2 ^ b) = Finset.range (t % 2 ^ b + 1) := by congr 1; omega
        rw [if_pos h0, if_pos h, h0, Finset.sum_range_succ _ (t / 2 ^ b)]
        congr 6
        rw [e, Finset.sum_range_succ, h1]
      · rw [if_neg h, add_zero] at h2
        rw [if_neg (mt Nat.dvd_of_mod_eq_zero h), if_neg h, add_zero,
          show (t+1) % 2 ^ b = t % 2 ^ b + 1 by omega, Finset.sum_range_succ, h1]
theorem one_pass_loop {Cb} (F : Cb → Cb) (u : ℕ → Cb → V) (q : V → V') {b n m : ℕ} (h : b + n = m)
    (th : Ten K m) (c : Cb) :
    (loopS F u q b (fun s => tw (low h th) fun i => s.testBit i)
      (fun s => tw (high h th) fun i => s.testBit i))^[2 ^ m] (0, c, 0, 0) =
    (2 ^ m, F^[2 ^ m] c, 0, S q m b (fun t => u (num t) (F^[num t] c)) th) := by
  have e : 2 ^ m = 2 ^ b * 2 ^ n := by rw [← h, pow_add]
  rw [loopS_iter, S_closed q h, show 2 ^ m % 2 ^ b = 0 by rw [e]; simp,
    show 2 ^ m / 2 ^ b = 2 ^ n by rw [e]; simp]
  simp only [← sum_num, num_bit, num_merge, Finset.sum_range_zero]
end

variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq}
structure SzH (S : Sys K Cf Cq) (p : Type → Prop) : Prop where
  a : p (K × Cf × Cf) ∧ p (Fin (S.D+2) → K × Cf × Cf)
  b : p (Cf × Cf) ∧ p (Fin (S.D+2) → Cf × Cf)
  c : p S.Mv ∧ p (Fin (S.D+2) → S.Mv)
  d : p (Fin 3 → Cq)
  e : ∀ n ≤ S.A + 1, p (S.R n → S.Mv)
  f : p (Fin S.Del → S.Mv) ∧ p (Blk S.lam → Fin S.Del → S.Mv)
def BS (p : Type → Prop) {j n : ℕ} (b : S.BatchT j n) : Prop := ∀ t c Φ Γ, Sz p (b t c Φ Γ)
variable (H : S.SzH p)
include H
theorem sz_baseCh {t} : ∀ {n} (c : Ch K S.dx S.lam t n), Sz p (S.baseCh c)
  | _, .nil => fun _ => (sz_sc0 _ H.a.1 H.d _ _ _).bind fun _ => trivial
  | _, .snoc c _ _ _ => (sz_baseCh c).bind fun _ => sz_linR H.a _ _
theorem bs_small {j n} (hn : n ≤ S.A + 1) {prev : S.BatchT j (n+1)} (hp : BS p prev) :
    BS p (S.small prev) := fun _ _ _ _ =>
  ⟨H.e n hn, fun _ => .check ((hp _ _ _ _).bind fun _ => .check fun _ => trivial)⟩
theorem sz_inner {j n t} {sub : S.BatchT (j+1) n} (hs : BS p sub) : ∀ (s : ℕ) (Pre : Type) σ τ Λ Λ' wt
    (c : Ch K S.dx S.lam t (n+1)) χ' c0 c1, Sz p (S.inner sub s Pre σ τ Λ Λ' wt c χ' c0 c1)
  | 0, _, _, _, _, _, _, c, χ', c0, c1 => by
      rw [inner]
      have h4 : Sz p (S.lastStep χ' c0 c1) :=
        ⟨H.e _ le_rfl, fun _ => .check fun _ => .check fun _ _ => trivial⟩
      exact h4.bind fun _ => (hs _ _ _ _).bind fun _ => trivial
  | s+1, _, _, _, _, _, _, c, χ', c0, c1 => by
      rw [inner]
      have h3 : Sz p (S.stage (S.A+s+1) χ' c0 c1) :=
        fun _ => ⟨H.f.2, fun _ _ => (sz_linR H.c _ _).bind fun _ => trivial⟩
      exact h3.bind fun _ => (sz_inner hs s _ _ _ _ _ _ _ _ _ _).bind fun _ =>
        (sz_linR H.b _ _).bind fun _ => trivial
theorem bs_upper {j} {prev : ∀ n, S.BatchT j n} (hp : ∀ n, BS p (prev n)) : ∀ r, BS p (S.upper prev r)
  | 0 => bs_small H le_rfl (hp _)
  | r+1 => fun _ _ _ _ => ⟨H.f.1, fun _ => Sz.bind ((hp _ _ _ _ _).bind fun _ =>
      ⟨H.c.1, fun _ => .check trivial⟩) fun _ =>
      (sz_inner H (bs_upper hp r) _ _ _ _ _ _ _ _ _ _ _).bind fun _ _ => sz_linR H.b _ _⟩
theorem bs_batch : ∀ j n, BS p (S.batch j n)
  | 0, n => fun _ c _ Γ => (sz_baseCh H c).bind fun _ => Sz.bind (by
      cases Γ with
      | none => trivial
      | some g => exact fun _ => sz_linR H.a _ _) fun _ => .check trivial
  | j+1, n => by
      have cast : ∀ {n n'} (h : n = n') {b : S.BatchT (j+1) n}, BS p b → BS p (h ▸ b : S.BatchT (j+1) n') := by
        rintro _ _ rfl _ h; exact h
      rw [batch]; split
      · exact bs_small H (by omega) (bs_batch j _)
      · exact cast _ (bs_upper H (bs_batch j) _)
end Sys

#print axioms one_pass_loop
#print axioms Sys.bs_batch
end IncrementalProofs
