import Refine.RimeWider.Witness.Outside
import AllLive.Witness.Played
/-! # Functions that give zeros, and strings of zeros -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine

/-! ## Strings of zeros -/
abbrev zeros (n : ℕ) : Bytes := List.replicate n 0
theorem part_zeros {m a n : ℕ} (h : a + n ≤ m) : part (zeros m) a n = zeros n := by
  rw [part, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
theorem unpackAt_zeros (m a w i : ℕ) : unpackAt (zeros m) a w i = 0 := by simp [unpackAt, AllLive.Tie.Stream.unpack]
theorem number_zeros (n : ℕ) : number (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros, List.replicate_succ, number_cons, ih]; rfl
theorem num_zeros (m a n : ℕ) : num (zeros m) a n = 0 := by
  rw [num, part, List.drop_replicate, List.take_replicate]; exact number_zeros _
theorem bitPack_zero (w n : ℕ) : bitPack w (fun _ : Fin n => 0) = zeros (n * w / 8) := by
  simp only [bitPack, zero_mul, Finset.sum_const_zero, Nat.zero_div]
  exact List.ofFn_const ..
theorem packed_zero (w n : ℕ) {f : ℕ → ℕ} (h : ∀ p, f p = 0) : packed w n f = zeros (32 * w * n) := by
  rw [packed, show (fun p : Fin (n * 256) => f p.val) = fun _ => 0 from funext fun p => h _, bitPack_zero,
    show n * 256 * w = 8 * (32 * w * n) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
theorem xor_zeros (n : ℕ) : xorBytes (zeros n) (zeros n) = zeros n := by simp [xorBytes]
theorem flatMap_zeros {α : Type} (l : List α) (f : α → ℕ) : l.flatMap (fun x => zeros (f x)) = zeros (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, zeros, zeros, zeros, List.replicate_add]
theorem flatMap_const {α : Type} (l : List α) (n : ℕ) : l.flatMap (fun _ => zeros n) = zeros (n * l.length) := by
  rw [flatMap_zeros, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
theorem unpackQ_zeros (n m a w : ℕ) : unpackQ n (zeros m) a w = 0 := by funext p; simp [unpackQ, unpackAt_zeros]
theorem tens_zeros (n m a : ℕ) : tens n (zeros m) a = 0 := by funext p; simp [tens, num_zeros]
theorem entry_zero (n p : ℕ) : entry (0 : Vec n Fq) p = 0 := by unfold entry; split <;> simp
theorem coef_zero (p : ℕ) : coef 0 p = 0 := by unfold coef; split_ifs <;> rfl
theorem onEach_zero {f : ℤ → ℤ} (h : f 0 = 0) : onEach f 0 = 0 := Prod.ext (funext fun _ => h) (funext fun _ => h)
theorem image_any (x : Pair) : image 0 x = modq x.2 := by
  funext p; simp [Common.image, Mat.app, ringMul]

/-! ## Steps that pass -/
theorem need_ok {p : Prop} {w : Why} (h : p) : need p w = .ok () := if_pos h
theorem blame_ok {l : List ℕ} {p : ℕ → Prop} (h : ∀ j ∈ l, p j) : blame l p = .ok () := by
  rw [blame, List.find?_eq_none.2 fun j hj k => (of_decide_eq_true k : ¬ p j) (h j hj)]
theorem forM_ok {l : List ℕ} {f : ℕ → Except Why PUnit} (h : ∀ j ∈ l, f j = .ok ()) : l.forM f = .ok () := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (f a >>= fun _ => l.forM f) = _
    rw [h a List.mem_cons_self]; exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)
theorem every_zero {l : List ℕ} {f : ℕ → Option Pair} (h : ∀ m, f m = some 0) : every l f = some 0 := by
  rw [every, if_pos fun m _ => by rw [h]; rfl]
  exact congrArg some (funext fun m => by rw [h]; split <;> rfl)
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl

theorem ok_then {α β : Type} {x : Except Why α} {a : α} {f : α → Except Why β} {y} (e : x = .ok a) (k : f a = y) :
    (x >>= f) = y := by rw [e]; exact k
theorem need_then {β : Type} {p : Prop} {w : Why} {f : Unit → Except Why β} {y} (h : p) (k : f () = y) : (need p w >>= f) = y :=
  ok_then (need_ok h) k
theorem must_then {α β : Type} {x : Option α} {a : α} {w : Why} {f : α → Except Why β} {y} (e : x = some a) (k : f a = y) :
    (must w x >>= f) = y := ok_then (by rw [e]; rfl) k

/-! ## The functions -/
def streamOf (X : Strings) : Stream := fun p => if h : p / 136 < 320 then X ⟨p / 136, h⟩ ⟨p % 136, Nat.mod_lt _ (by decide)⟩ else 0
theorem sample_of {v : (ℕ × ℕ) × (ℕ × ℕ)} {X : Strings} (h : gaussianSample v.1 v.2 X = some 0) : sample v (streamOf X) = some 0 := by
  rw [← h, sample]
  refine congrArg _ (funext fun m => funext fun i => ?_)
  have := m.isLt; have := i.isLt
  have a : (136 * m.val + i.val) / 136 = m.val := by omega
  have b : (136 * m.val + i.val) % 136 = i.val := by omega
  simp only [AllLive.Tie.Stream.cut, streamOf, a, b, dif_pos m.isLt]
/-- Bytes on which the sampler gives zero, if there are any. -/
def quiet (v : (ℕ × ℕ) × (ℕ × ℕ)) : Stream := if h : ∃ X, gaussianSample v.1 v.2 X = some 0 then streamOf h.choose else 0
theorem sample_quiet {v : (ℕ × ℕ) × (ℕ × ℕ)} (h : ∃ X, gaussianSample v.1 v.2 X = some 0) : sample v (quiet v) = some 0 := by
  rw [quiet, dif_pos h]; exact sample_of h.choose_spec
def hashes (ρ : Row) (label : String) (x : Bytes) : Stream :=
  if label = "piece" then quiet ρ.piece else if label = "noise" then quiet ρ.noise
  else if label = "nonce" then quiet ρ.nonce else if label = "score-pad" then quiet ((2 ^ 31, 1), (1, 1))
  else if label = "sub-seed" ∨ label = "sub-seed-64" then fun p => x.getD p 0 else 0
/-- All hashes give zeros, but for the seeds of a party's keys, which repeat their input, the bytes of the sampler, which give
zero at the variances of ρ, H, which gives a challenge that passes the filter, and SHAKE256, which counts. A key repeats the
first byte of its seed, the KEM hides nothing, and each signature verifies. -/
def toy (ρ : Row) : Fns where
  h := hashes ρ
  fips _ := fine
  mat _ := 0
  whole _ := true
  shake _ p := .ofNat 256 p
  identity k := List.replicate 2592 (k.getD 0 0)
  sign _ _ _ _ := some (zeros 4627)
  verify _ _ _ _ := true
  ek k := List.replicate 1568 (k.getD 0 0)
  valid _ := true
  enc _ _ := (zeros 1568, zeros 32)
  dec _ _ := zeros 32
  weights := 0
theorem sized (ρ : Row) : Sized (toy ρ) :=
  ⟨fun _ => List.length_replicate.le, fun _ _ _ _ _ h => by cases h; exact List.length_replicate, fun _ => List.length_replicate,
    fun _ _ => ⟨List.length_replicate, List.length_replicate⟩, fun _ _ => List.length_replicate, rfl⟩
theorem flow_toy (ρ : Row) (l x) : (toy ρ).flow l x = hashes ρ l x.flatten := rfl
/-- The labels under which the hash gives zeros. -/
def Mute (l : String) : Prop := l ∉ ["piece", "noise", "nonce", "score-pad", "sub-seed", "sub-seed-64"]
instance (l : String) : Decidable (Mute l) := by unfold Mute; infer_instance
theorem flow_mute {ρ : Row} {l : String} (h : Mute l) (x : List Bytes) : (toy ρ).flow l x = 0 := by
  simp only [Mute, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [flow_toy, hashes, if_neg a, if_neg b, if_neg c, if_neg d, if_neg (not_or.2 ⟨e, f⟩)]
theorem H_mute {ρ : Row} (l : String) (x : List Bytes) (n : ℕ) (h : Mute l := by decide) : (toy ρ).H l x n = zeros n := by
  rw [Fns.H, flow_mute h]; exact List.ofFn_const ..

theorem flow_piece (ρ : Row) (x) : (toy ρ).flow "piece" x = quiet ρ.piece := by rw [flow_toy, hashes, if_pos rfl]
theorem flow_noise (ρ : Row) (x) : (toy ρ).flow "noise" x = quiet ρ.noise := by
  rw [flow_toy, hashes, if_neg (by decide), if_pos rfl]
theorem flow_nonce (ρ : Row) (x) : (toy ρ).flow "nonce" x = quiet ρ.nonce := by
  rw [flow_toy, hashes, if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem flow_pad (ρ : Row) (x) : (toy ρ).flow "score-pad" x = quiet ((2 ^ 31, 1), (1, 1)) := by
  rw [flow_toy, hashes, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem flow_seed (ρ : Row) {l : String} (h : l = "sub-seed" ∨ l = "sub-seed-64") (x) :
    (toy ρ).flow l x = fun p => x.flatten.getD p 0 := by
  rw [flow_toy, hashes, if_pos h]
  rcases h with rfl | rfl <;> rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-! ## A stream that counts fills every set -/
theorem named_full {x : Stream} {N g a : ℕ} (h : ∃ b, g ≤ (named x N a b).card) :
    (named x N a (sInf {b | g ≤ (named x N a b).card})).card = g := by
  have m : g ≤ (named x N a (sInf {b | g ≤ (named x N a b).card})).card := Nat.sInf_mem h
  refine le_antisymm ?_ m
  rcases e : sInf {b | g ≤ (named x N a b).card} with _ | b
  · simp [named]
  · have n : ¬ g ≤ (named x N a b).card := Nat.notMem_of_lt_sInf (s := {b | g ≤ (named x N a b).card}) (by rw [e]; omega)
    have s : named x N a (b + 1) ⊆ insert ((x b).val % N + 1) (named x N a b) := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have := Finset.mem_Ico.1 h1
      by_cases c : p = b
      · rw [c]; exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), h2⟩, rfl⟩)
    have := (Finset.card_le_card s).trans (Finset.card_insert_le ..)
    omega
theorem counting {N g : ℕ} (hN : N ≤ 64) (hg : g ≤ N) (m : ℕ) : ∀ S ∈ drawSets (fun p => .ofNat 256 p) N g m, S.card = g := by
  intro S hS
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
  generalize hx : (fun p => Fin.ofNat 256 p : Stream) = x
  refine named_full ⟨begins x N g j + 512, hg.trans ?_⟩
  generalize begins x N g j = a
  have s : Finset.Icc 1 N ⊆ named x N a (a + 512) := fun i hi => by
    have := Finset.mem_Icc.1 hi
    have e : (x (256 * (a / 256 + 1) + (i - 1))).val = i - 1 := by rw [← hx]; show _ % 256 = _; omega
    have := Nat.mod_lt 256 (show 0 < N by omega)
    exact Finset.mem_image.2 ⟨256 * (a / 256 + 1) + (i - 1), Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), by omega⟩,
      by rw [e, Nat.mod_eq_of_lt (by omega)]; omega⟩
  simpa using Finset.card_le_card s
theorem fills (ρ₀ : Row) {ρ : Row} (hρ : ρ ∈ rows) : Fills (toy ρ₀) ρ := by
  have t := (tame hρ).sizes
  have g : ρ.g ≤ ρ.N := by unfold Row.g; omega
  refine ⟨fun U hU => ?_, fun G hG => ?_⟩
  · unfold Row.holders at hU
    split at hU
    exacts [(mem_allSets.1 hU).1, counting t.2.2.1 g _ U hU]
  · unfold Row.groups at hG
    split at hG
    exacts [counting t.2.2.1 (by omega) _ G hG, (mem_allSets.1 hG).1]
theorem served (ρ₀ : Row) (b : Bytes) : Served (toy ρ₀) b := fun _ h => fills ρ₀ (named_some h).1
end Refine.RimeWider.Witness
