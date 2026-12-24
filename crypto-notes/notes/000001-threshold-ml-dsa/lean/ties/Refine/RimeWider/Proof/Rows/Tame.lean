import Refine.RimeWider.Proof.Base
/-! # Constants, and the numbers of the nine rows -/
noncomputable section
namespace Refine.RimeWider.Rows
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

theorem _root_.Refine.RimeWider.L_val : params.L = 5#usize := by unfold params.L; rfl
theorem _root_.Refine.RimeWider.K_val : params.K = 6#usize := by unfold params.K; rfl
theorem _root_.Refine.RimeWider.KEM_val : params.KEM = 1568#usize := by unfold params.KEM; rfl
theorem _root_.Refine.RimeWider.IDENTITY_val : keygen.IDENTITY = 2592#usize := by unfold keygen.IDENTITY; rfl
@[step] theorem _root_.Refine.RimeWider.SIZE_spec : share.SIZE ⦃ n => n.val = 2816 ⦄ := by
  unfold share.SIZE; rw [L_val, K_val]; step*
@[step] theorem _root_.Refine.RimeWider.RESPONSE_spec : params.RESPONSE ⦃ n => n.val = 3680 ⦄ := by
  unfold params.RESPONSE; rw [L_val]; step*

/-- What the proofs read of a row beside its table. -/
structure _root_.Refine.RimeWider.Tame (ρ : Row) : Prop where
  sizes : 3 ≤ ρ.T ∧ ρ.T < ρ.N ∧ ρ.N ≤ 64 ∧ 2 ≤ ρ.s ∧ ρ.s ≤ ρ.g ∧ min ρ.g ρ.T ≤ 9
  grid : ρ.grid = 10 ∧ ρ.form = 1 ∨ ρ.grid = 0 ∧ ρ.form = 2 ∧ ρ.family = 0
  L : 1 ≤ ρ.L ∧ ρ.L ≤ 2520 ∧ ∀ k, 1 ≤ k → k ≤ min ρ.g ρ.T → k ∣ ρ.L
  session : 2798978 < ρ.V ∧ ρ.V < 2 ^ 28 ∧ 10 ≤ ρ.bits ∧ ρ.bits ≤ 11 ∧ ρ.hid < 25000 ∧ 1 ≤ ρ.K ∧ ρ.K ≤ 210
  counts : ρ.most ≤ 735471 ∧ ρ.many ≤ 29516 ∧ ρ.family ≤ 30000
  fits : Refine.Gauss.Fits ρ.piece.1 ρ.piece.2 5 6 ∧ Refine.Gauss.Fits ρ.noise.1 ρ.noise.2 5 6 ∧
    Refine.Gauss.Fits ρ.nonce.1 ρ.nonce.2 5 6
  reach : reach ρ.piece < 2 ^ 16 ∧ reach ρ.noise < 2 ^ 19 ∧ reach ρ.nonce < 2 ^ 20 ∧ ρ.most * reach ρ.piece < 2 ^ 31
  title : ρ.title.length = 5 ∧ (ρ ∈ nine → Row.named ρ.title = some ρ)

/-- In a list whose members have distinct keys, a member is the first with its key. -/
theorem find_key {α β : Type} (f : α → β) (p : α → Bool) {a : α} (hp : ∀ x, p x = true ↔ f x = f a) :
    ∀ {l : List α}, (l.map f).Nodup → a ∈ l → l.find? p = some a
  | x :: l, hn, ha => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.find?_cons_of_pos ((hp _).2 rfl)
    · rw [List.find?_cons_of_neg fun c => hn.1 ((hp x).1 c ▸ List.mem_map_of_mem ha)]
      exact find_key f p hp hn.2 ha
theorem titles_nodup : (nine.map Row.title).Nodup := by decide +kernel
/-- The counts, with the binomial coefficient as a quotient. -/
def mostFast (ρ : Row) : ℕ := if ρ.family = 0 then (ρ.N - 1).fast_choose (ρ.g - 1) else ρ.family
def manyFast (ρ : Row) : ℕ := match ρ.estimates with | .family (c + 1) => c + 1 | _ => (ρ.N - 1).fast_choose (ρ.s - 1)
theorem most_eq (ρ : Row) : ρ.most = mostFast ρ := by rw [Row.most, mostFast, Nat.choose_eq_fast_choose]
theorem many_eq (ρ : Row) : ρ.many = manyFast ρ := by rw [Row.many, Nat.choose_eq_fast_choose]; rfl
theorem _root_.Refine.RimeWider.tame {ρ : Row} (h : ρ ∈ rows) : Tame ρ := by
  have sizes : ∀ ρ ∈ rows, 3 ≤ ρ.T ∧ ρ.T < ρ.N ∧ ρ.N ≤ 64 ∧ 2 ≤ ρ.s ∧ ρ.s ≤ ρ.g ∧ min ρ.g ρ.T ≤ 9 := by decide +kernel
  have grid : ∀ ρ ∈ rows, ρ.grid = 10 ∧ ρ.form = 1 ∨ ρ.grid = 0 ∧ ρ.form = 2 ∧ ρ.family = 0 := by decide +kernel
  have L : ∀ ρ ∈ rows, 1 ≤ ρ.L ∧ ρ.L ≤ 2520 ∧ ∀ k ∈ List.range 10, k = 0 ∨ min ρ.g ρ.T < k ∨ ρ.L % k = 0 := by decide +kernel
  have session : ∀ ρ ∈ rows, 2798978 < ρ.V ∧ ρ.V < 2 ^ 28 ∧ 10 ≤ ρ.bits ∧ ρ.bits ≤ 11 ∧ ρ.hid < 25000 ∧ 1 ≤ ρ.K ∧ ρ.K ≤ 210 := by
    decide +kernel
  have counts : ∀ ρ ∈ rows, mostFast ρ ≤ 735471 ∧ manyFast ρ ≤ 29516 ∧ ρ.family ≤ 30000 := by decide +kernel
  have fits : ∀ ρ ∈ rows, Refine.Gauss.Fits ρ.piece.1 ρ.piece.2 5 6 ∧ Refine.Gauss.Fits ρ.noise.1 ρ.noise.2 5 6 ∧
    Refine.Gauss.Fits ρ.nonce.1 ρ.nonce.2 5 6 := by decide +kernel
  have far : ∀ ρ ∈ rows, reach ρ.piece < 2 ^ 16 ∧ reach ρ.noise < 2 ^ 19 ∧ reach ρ.nonce < 2 ^ 20 ∧
    mostFast ρ * reach ρ.piece < 2 ^ 31 := by decide +kernel
  have title : ∀ ρ ∈ rows, ρ.title.length = 5 := by decide +kernel
  obtain ⟨l1, l2, l3⟩ := L ρ h
  have s := sizes ρ h
  refine ⟨s, grid ρ h, ⟨l1, l2, fun k h1 h2 => ?_⟩, session ρ h, most_eq ρ ▸ many_eq ρ ▸ counts ρ h, fits ρ h,
    most_eq ρ ▸ far ρ h, title ρ h, find_key Row.title _ (fun _ => decide_eq_true_iff) titles_nodup⟩
  rcases l3 k (List.mem_range.2 (by omega)) with c | c | c
  exacts [by omega, by omega, Nat.dvd_of_mod_eq_zero c]
theorem _root_.Refine.RimeWider.named_some {b : Bytes} {ρ : Row} (h : Row.named b = some ρ) : ρ ∈ rows ∧ ρ.title = b :=
  ⟨nine_rows (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩
theorem _root_.Refine.RimeWider.named_nine {b : Bytes} {ρ : Row} (h : Row.named b = some ρ) : ρ ∈ nine := List.mem_of_find?_eq_some h
theorem _root_.Refine.RimeWider.reach_pad : reach ((2 ^ 31, 1), (1, 1)) < 2 ^ 20 := by decide +kernel
end Refine.RimeWider.Rows
