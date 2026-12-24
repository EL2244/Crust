import Cost.Proof.Control.Data
import Cost.Proof.Control.Size
import Cost.Proof.Table
import Rime.Counted.Proof.Library.Programs.MetKit
import Rime.Counted.Proof.Library.Witness.Fail
import Rime.Counted.Proof.Library.Witness.KeysStock
import Rime.Counted.Witness.Statement
import Rime.Proof.Shake.StockBase
import Rime.Witness.Live.KeyZero
open Cost Rime.Counted.Library.Lending Rime.Model Shared.Games
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted.Witness
open Classical Finset Function Common Rime Cost.Val Cost.Circuit
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Coded Output Signs Replies Ans Sent Move)
open Cost.Data (code)
open Rime.Shake.Stock
open Shared.Games.Roster.Core.Stock (expandA expandS fromSeed attempt loop stream)
open Cost.Met.Keys (take_le leaves_after leaves_then leaves_up leaves_pure)
theorem opened : Opened := fun _ h x D H => h x D H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2
theorem chosen (x : Caps) (h : 1 ≤ x.W₀.qOff) (h' : 1 ≤ x.tries) : Chosen x := fun _ H =>
  ⟨⟨false, true⟩, ⟨x.q, x.W.qRun, x.W.qG, (x.W.qOff - 1) / 2, x.W.qC, x.W.qS⟩,
    H _ _ _ _ ⟨by norm_num, by norm_num, by norm_num, h'⟩ (.inl rfl)
      ⟨le_rfl, le_rfl, by change 2 * ((x.W₀.qOff - 1) / 2) + 1 ≤ x.W₀.qOff; omega, le_rfl, le_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

def sampler (ρ : Row) (v : Val) : PMF ℤ := let p : Bool × Fin 5 × ℤ := decode v
  Met.cut √((p.2.1 + 1 : ℕ) * if p.1 then (ρ.V : ℝ) else 32 * ρ.V) (p.2.2 / (4 * ρ.L))
theorem samples (x : Caps) (h : x.ρ ∈ Rime.rows) (e : x.ε = 1 / 2 ^ 1000) : Samples x (sampler x.ρ) := fun two j u _ => by
  simp only [sampler, decode_faithful, e]
  refine Met.cut_near (Real.le_sqrt_of_sq_le ?_) _
  have v : (4 : ℝ) ≤ x.ρ.V := by exact_mod_cast (by decide : ∀ ρ ∈ Rime.rows, 4 ≤ ρ.V) _ h
  have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  split_ifs <;> nlinarith
theorem fit {ρ : Row} (h : ρ ∈ Rime.rows) (W₀ : World ρ.n) (k : Kit) (few : #W₀.C < ρ.t) (hh : W₀.h ∉ W₀.C) (s : W₀.qRun ≤ 2 ^ 256) :
    ∃ C' ld, Bound.Fit (G := setting ρ (world W₀ k)) C' ld := by
  have z := (by decide : ∀ ρ ∈ Rime.rows, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ h
  obtain ⟨D, sub, -, d⟩ := exists_subsuperset_card_eq (subset_univ W₀.C) (Nat.le_sub_one_of_lt few) (by simp; omega)
  obtain ⟨ld, q⟩ := Live.lead_some (G := setting ρ (world W₀ k)) z.1 z.2 ⟨D, d⟩
  exact ⟨⟨D, d⟩, ld, hh, sub, q, s, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩

variable {L : ℕ}
abbrev big : Hash → Bool := fun z => 2 ^ 15 < (Cost.Data.code z).size
theorem small {y : Bytes} (h : y.length ≤ 2592) : (big (.inl y)).toNat ≤ 0 ∧ (big (.inr y)).toNat ≤ 0 := by
  have := bytes_size y
  have a : (Cost.Data.code (.inl y : Hash)).size = 1 + (Cost.Data.code y).size + 1 := rfl
  have b : (Cost.Data.code (.inr y : Hash)).size = 2 + (Cost.Data.code y).size + 1 := rfl
  constructor <;> simp only [big, Nat.le_zero, Bool.toNat_eq_zero, decide_eq_false_iff_not] <;> omega
theorem big_hash {y : Bytes} (h : y.length ≤ 2592) : On L big 0 (Roster.Core.Stock.hash y) := on_hash _ (small h).2
theorem big_expandA (rho : Key) : On L big 0 (Roster.Core.Stock.expandA rho) := by
  refine On.bind (n := 6 * (5 * 0)) (m := 8 * (7 * 0)) ?_ fun A => .each fun i => .each fun j => ?_
  · rw [On, via_call]
    exact Good.each fun _ => Good.each fun _ => (Good.ask (.inl _) id (small (by simp [Shake.spot, B.bytes])).1).map _
  · split_ifs
    · exact .pure _
    · exact Good.ask (.inl _) _ (small (by simp [B.bytes])).1
theorem short_seed {seed : Bytes} (h : seed.length ≤ 64) (i : ℕ) : (seed ++ Groups.le 2 i).length ≤ 2592 := by
  rw [List.length_append, Groups.le, List.length_ofFn]; omega
theorem big_expandS (o : Out) (n r : ℕ) : On L big 0 (expandS ((take 96 o).drop 32) n r) :=
  Good.mono (on_expandS (n := 0) _ n r fun _ => (small (short_seed (by have := take_le 96 o; rw [List.length_drop]; omega) _)).2) (by simp)
theorem big_front (xi : Key) : On L big 0 (front xi) :=
  (big_hash (by simp)).bind (m := 0) fun o => (big_expandA _).bind (m := 0) fun _ => (big_expandS o 7 0).bind (m := 0) fun _ =>
    (big_expandS o 8 7).bind (m := 0) fun _ => .pure _
theorem big_attempt (sk A kappa) {mu seed : Bytes} (h : mu.length ≤ 64) (h' : seed.length ≤ 64) : On L big 0 (attempt sk A mu seed kappa) :=
  On.bind (n := 7 * (0 + (0 + 0)) + 0) (m := 0) (On.bind (.each fun _ => on_stream _ (small (short_seed h' _)).2) fun _ => .pure _) fun _ =>
    (big_hash ((Cost.Met.Keys.packed_le h _).trans (by norm_num))).bind (m := 0) fun _ =>
      (big_hash ((take_le 64 _).trans (by norm_num))).bind (m := 0) fun _ => .pure _
theorem big_signWith {sk : Roster.Core.Stock.Secret} {c m : Bytes} (rnd) (h : c.length + m.length ≤ 128) (t : sk.tr.length ≤ 64)
    (K : sk.K.length ≤ 128) : On L big 0 (signWith sk c m rnd) := by
  unfold signWith
  split_ifs
  · exact (big_expandA _).bind (m := 0) fun _ =>
      (big_hash (by rw [List.length_append, Cost.Met.Keys.format_length]; omega)).bind (m := 0) fun o =>
      (big_hash (by have := take_le 64 o; simp only [List.length_append, List.length_ofFn]; omega)).bind (m := 0 * 1000) fun _ =>
      on_loop (fun _ => big_attempt _ _ _ (take_le ..) (take_le ..)) 1000 0
  · exact .pure _
theorem big_sign (xi) {c m : Bytes} (rnd) (h : c.length + m.length ≤ 128) :
    On L big 0 (fromSeed xi >>= fun k => signWith k.2 c m rnd) := by
  simp only [fromSeed, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact (big_hash (by simp)).bind (m := 0) fun o => (big_expandA _).bind (m := 0) fun _ => (big_expandS o 7 0).bind (m := 0) fun _ =>
    (big_expandS o 8 7).bind (m := 0) fun _ => (big_hash (Roster.Core.Stock.encode_length _).le).bind (m := 0) fun _ =>
      big_signWith rnd h (take_le ..) (by have := take_le 128 o; rw [List.length_drop]; omega)
theorem big_verify (pk : Bytes) {c m : Bytes} (y) (h : c.length + m.length ≤ 128) : On L big 0 (Roster.Core.Stock.verify pk c m y) := by
  unfold Roster.Core.Stock.verify
  split_ifs
  · refine (big_expandA _).bind (m := 0) fun _ => ?_
    unfold Groups.Stock.verify
    cases e : Standard.sigDecode Standards.Fips204.ML_DSA_87 y with
    | none => exact .pure _
    | some η =>
      simp only [Option.elim, Roster.Core.Stock.lift, via_bind, via_call, via_pure]
      exact (big_hash (Roster.Core.Stock.encode_length _).le).bind (m := 0) fun tr =>
        (big_hash (by have := take_le 64 tr; rw [List.length_append, Cost.Met.Keys.format_length]; omega)).bind (m := 0) fun _ =>
        (big_hash (by rw [Groups.Stock.sigDecode_head e]; exact (List.length_take_le 64 y).trans (by norm_num))).bind (m := 0) fun _ =>
        (big_hash ((Cost.Met.Keys.packed_le (take_le ..) _).trans (by norm_num))).bind (m := 0) fun _ => .pure _
  · exact .pure _
attribute [local irreducible] Leaves
theorem fair_sign (xi) (c m : Bytes) (rnd) : Leaves (fun r => Cost.Met.Keys.Fair r.1) (fromSeed xi >>= fun k => signWith k.2 c m rnd) :=
  leaves_after fun k => by
    unfold signWith
    split_ifs
    · refine leaves_after fun A => ?_
      refine leaves_after fun o => ?_
      refine leaves_after fun o' => ?_
      exact leaves_up (Cost.Met.Keys.leaves_loop (step := fun n => attempt k.2 A (take 64 o) (take 64 o') (7 * n))
        (fun _ => Cost.Met.Keys.leaves_attempt _ _ _ _ _) 1000 0) fun _ h => h.1
    · exact leaves_pure nofun
theorem short_of (x : Caps) (l : x.lam = 2 ^ 15) (h₁ : ∀ xi, Law.Calls big (x.S.key xi) 0)
    (h₂ : ∀ xi c m r, Leaves (fun s => (Cost.Data.code s).size ≤ 2 ^ 16) (x.S.sign xi c m r))
    (h₃ : ∀ c m : Bytes, c.length + m.length ≤ 128 → ∀ vk s, Law.Calls big (x.S.verify vk c m s) 0)
    (h₄ : ∀ c m : Bytes, c.length + m.length ≤ 128 → ∀ xi r, Law.Calls big (x.S.sign xi c m r) 0) : Short x := by
  unfold Short; rw [l]
  exact ⟨h₁, fun c m => ⟨fun xi r => h₂ xi c m r, fun h => ⟨h₃ c m h, h₄ c m h⟩⟩⟩
theorem sign_size (xi c m r) : Leaves (fun s => (Cost.Data.code s).size ≤ 2 ^ 16) ((scheme L).sign xi c m r) := by
  rw [sign_eq, map_eq_pure_bind]
  refine leaves_then (Library.Leaves.Met.leaves_via _ (fair_sign xi c m r)) fun o h => leaves_pure ?_
  rcases o with ⟨_ | y, _⟩
  · exact (show 1 ≤ 2 ^ 16 by norm_num)
  · have := h y rfl; have := bytes_size y
    change _ + (Cost.Data.code y).size + 1 ≤ _
    simp only [Val.size, Nat.size_one]; omega
theorem stock_short (x : Caps) (e : x.S = scheme _) (l : x.lam = 2 ^ 15) : Short x := by
  have a (xi) : Good big 0 ((scheme x.L).key xi) := by rw [key_eq]; exact (big_front xi).map _
  have b (c m : Bytes) (h : c.length + m.length ≤ 128) (vk s) : Good big 0 ((scheme x.L).verify vk c m s) := by
    rw [verify_eq]; exact (big_verify (B.bytes vk) s h).map _
  have d (c m : Bytes) (h : c.length + m.length ≤ 128) (xi r) : Good big 0 ((scheme x.L).sign xi c m r) := by
    rw [sign_eq]; exact (big_sign xi r h).map _
  have f := sign_size (L := x.L)
  rw [← e] at a b d f
  exact short_of x l (fun _ => (a _).2) f (fun _ _ h _ _ => (b _ _ h ..).2) fun _ _ h _ _ => (d _ _ h ..).2
theorem stocked : Stocked := fun ρ h W₀ k suite weak few hh No caps N B tries q caps' t => by
  obtain ⟨C', ld, f⟩ := fit h W₀ k few hh (by omega)
  exact ⟨C', ld, sampler ρ, ⟨h, Shake.Stock.fits _, stock_short _ rfl rfl, f, le_rfl, samples _ h rfl,
    by dsimp only; omega⟩, chosen _ No t⟩
end Rime.Counted.Witness
