import Refine.RimeWider.Witness.Toy
import Rime.Witness.Live.Text
/-! # The record of the zero key, and the parties that load it -/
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

/-- What the runs ask of a row. -/
structure Calm (ρ : Row) : Prop where
  listed : ρ ∈ rows
  draws : (∃ X, gaussianSample ρ.piece.1 ρ.piece.2 X = some 0) ∧ (∃ X, gaussianSample ρ.noise.1 ρ.noise.2 X = some 0) ∧
    ∃ X, gaussianSample ρ.nonce.1 ρ.nonce.2 X = some 0
  check : KeyCheck ρ 0
  accept : ∀ c n, Accepts ρ 0 c 0 0 (zeros n)
  sizes : ρ.N = 10 ∧ ρ.T ≤ 7 ∧ ρ.bits = 10 ∧ 2 ≤ ρ.K

/-- The low part of the zero key, as the record packs it. -/
def lows : Bytes := bitPack 13 fun _ : Fin (6 * 256) => 4096
theorem lows_length : lows.length = 2496 := by rw [lows, bitPack, List.length_ofFn]
theorem lows_get {p : ℕ} (hp : p < 6 * 256) (rest : Bytes) : unpackAt (lows ++ rest) 0 13 p = 4096 :=
  AllLive.Tie.unpackAt_packed 13 6 (fun _ => 4096) (fun _ _ => by norm_num) rest p hp
/-- The record of the zero key, with n bytes of digests. -/
def rec₀ (ρ : Row) (n : ℕ) : Bytes := ρ.title ++ zeros 2016 ++ (lows ++ zeros (352 * ρ.grid + 128 + n))
def group₀ (ρ : Row) : Group := ⟨ρ, rec₀ ρ (64 * ρ.N)⟩
def signer₀ (ρ : Row) (i : ℕ) : Signer := ⟨group₀ ρ, i, 0, 0, fun _ => zeros 32⟩
variable {ρ : Row}
theorem record_zero (n : ℕ) {phi : ℕ → ℕ} (h : ∀ p, phi p = 0) :
    record (toy ρ) ρ (zeros 32) 0 phi (zeros 64) (zeros 64) (zeros n) = rec₀ ρ n := by
  rw [record, Row.digest, H_mute "row", AllLive.Witness.high_zero, AllLive.Witness.low_zero, packed_zero _ _ h]
  have a : bitPack 10 (fun p => ((0 : Vec 6 (Fin 1024)) p).val) = zeros 1920 := bitPack_zero 10 _
  have b : bitPack 13 (fun p => (4096 - (0 : Vec 6 ℤ) p).toNat) = lows := rfl
  rw [a, b, rec₀, show 352 * ρ.grid + 128 + n = 32 * ρ.grid * 11 + (64 + (64 + n)) by omega, show 2016 = 64 + (32 + 1920) from rfl]
  simp only [zeros, List.replicate_add, List.append_assoc]
section
variable (h : ρ ∈ rows)
include h
theorem front_length : (ρ.title ++ zeros 2016).length = 2021 := by rw [List.length_append, (tame h).title.1, List.length_replicate]
theorem rec_length (n : ℕ) : (rec₀ ρ n).length = 4517 + 352 * ρ.grid + 128 + n := by
  rw [rec₀, List.length_append, front_length h, List.length_append, lows_length, List.length_replicate]; omega
theorem rec_take (n : ℕ) : (rec₀ ρ n).take 5 = ρ.title := by
  rw [rec₀, List.append_assoc, List.take_left' (tame h).title.1]
theorem rec_front (n : ℕ) {a m : ℕ} (k : a + m ≤ 2016) : part (rec₀ ρ n) (5 + a) m = zeros m := by
  rw [rec₀, List.append_assoc, part, ← List.drop_drop, List.drop_left' (tame h).title.1, List.drop_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega)]
  exact part_zeros k
theorem rec_back (n a : ℕ) : (rec₀ ρ n).drop (4517 + a) = zeros (352 * ρ.grid + 128 + n - a) := by
  rw [rec₀, show 4517 + a = 2021 + (2496 + a) by omega, ← List.drop_drop, List.drop_left' (front_length h), ← List.drop_drop,
    List.drop_left' lows_length, List.drop_replicate]
theorem pk₀ : (group₀ ρ).pk = zeros 1952 := rec_front h _ (a := 64) (by norm_num)
theorem t0₀ : (group₀ ρ).t0 = 0 := by
  funext p
  show (4096 : ℤ) - unpackAt (rec₀ ρ _) 2021 13 p.val = 0
  rw [← Nat.add_zero 2021, ← AllLive.Tie.unpackAt_drop, rec₀, List.drop_left' (front_length h), lows_get p.isLt]; rfl
theorem fraction₀ : (group₀ ρ).fraction = 0 := by
  have : unpackQ 5 (rec₀ ρ (64 * ρ.N)) 4517 ρ.grid = 0 := funext fun p => by
    rw [unpackQ, ← Nat.add_zero 4517, ← AllLive.Tie.unpackAt_drop, ← Nat.add_zero 4517, rec_back h, unpackAt_zeros]; rfl
  show _ • unpackQ 5 (rec₀ ρ (64 * ρ.N)) 4517 ρ.grid = 0
  rw [this, smul_zero]
theorem back_part {a m : ℕ} (k : a + m ≤ 128 + 64 * ρ.N) : part (group₀ ρ).bytes ((group₀ ρ).tail + a) m = zeros m := by
  show part (rec₀ ρ _) (4517 + 352 * ρ.grid + a) m = _
  rw [part, Nat.add_assoc, rec_back h, List.take_replicate, Nat.min_eq_left (by omega)]
theorem origin₀ : (group₀ ρ).origin = zeros 64 := back_part h (by omega)
theorem digest₀ {i : ℕ} (hi : i ∈ ρ.parties) : (group₀ ρ).digest i = zeros 64 := by
  have := mem_parties.1 hi
  rw [Group.digest, Nat.add_assoc]; exact back_part h (by omega)
theorem on₀ : Group.on (toy ρ) ρ (rec₀ ρ (64 * ρ.N)) = .ok (group₀ ρ) := by
  show (need _ _ >>= _) = _
  rw [need_ok ⟨rec_take h _, (rec_front h _ (a := 0) (by norm_num)).trans (H_mute ..).symm, rec_length h _, rfl⟩]; rfl
theorem read₀ (hn : ρ ∈ nine) : Group.read (toy ρ) (rec₀ ρ (64 * ρ.N)) = .ok (group₀ ρ) := by
  rw [Group.read, rec_take h, (tame h).title.2 hn]
  show (need _ _ >>= _) = _
  rw [need_ok ⟨(rec_front h _ (a := 0) (by norm_num)).trans (H_mute ..).symm, rec_length h _, rfl⟩]; rfl
end
theorem gid₀ (g : Group) : g.gid (toy ρ) = zeros 64 := H_mute ..
theorem sum_zero {α : Type} {l : List α} {f : α → Pair} (h : ∀ x, f x = 0) : (l.map f).sum = 0 :=
  List.sum_eq_zero fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact h x
theorem sum_none (l : List ℕ) : (l.map (0 : ℕ → Pair)).sum = 0 := sum_zero fun _ => rfl
theorem share₀ (φ : Fns) (i S) : share φ ρ 0 i S = 0 := sum_zero fun _ => smul_zero _
theorem rest₀ (φ : Fns) (i S) : rest φ ρ 0 i S 0 = 0 := by
  have e : estimate φ ρ 0 0 = 0 := funext fun n => by rw [estimate, sum_none]; simp only [Pi.zero_apply, add_zero, ite_self]
  have m (j) : mean φ ρ i 0 j = 0 := by
    simp only [mean, Pi.zero_apply, smul_zero, List.map_const', List.sum_replicate]; exact onEach_zero rfl
  rw [rest, share₀, e, cut]
  split <;> simp only [m, Pi.zero_apply, smul_zero, List.map_const', List.sum_replicate] <;> rw [onEach_zero (by norm_num), sub_zero]

variable (h : Calm ρ)
include h
theorem piece₀ (seed salt m) : piece (toy ρ) ρ seed salt m = some 0 := by rw [piece, flow_piece, sample_quiet h.draws.1]
theorem noise₀ (seed salt n) : noise (toy ρ) ρ seed salt n = some 0 := by rw [noise, flow_noise, sample_quiet h.draws.2.1]
theorem assemble₀ (i : ℕ) (seeds : Bytes) : assemble (toy ρ) (group₀ ρ) i seeds = .ok (signer₀ ρ i) := by
  have k : (fun j => if j = i then (toy ρ).H "own-key" [le 2 i, seeds] 32 else
      keyOf (toy ρ) ρ (fun m => part seeds (32 * (ρ.held (toy ρ) i).idxOf m) 32) {i, j}) = fun _ => zeros 32 :=
    funext fun j => by rw [keyOf, H_mute "own-key", H_mute "group-key", ite_self]
  unfold assemble expanded
  dsimp only [group₀]
  rw [every_zero fun m => piece₀ h _ _ m, every_zero (noise₀ h _ _), k]
  show (need _ _ >>= _) = _
  rw [need_ok (p := Signer.Checked _ _) fun S _ _ => show KeyCheck ρ (rest (toy ρ) ρ 0 i S 0) by rw [rest₀]; exact h.check]; rfl

/-! ## The dealer -/
/-- The seed of party i, and the enrolments of all parties. -/
def seedOf (i : ℕ) : Bytes := List.replicate 64 (.ofNat 256 i)
def enrolled (i : ℕ) : Bytes := List.replicate 4160 (.ofNat 256 i)
def enrolments : List Bytes := (List.range' 1 10).map enrolled
def parcel₀ (ρ : Row) (i : ℕ) : Bytes := zeros (1568 + 32 * (ρ.held (toy ρ) i).length + 64 + 32)
omit h in
theorem apart {i j : ℕ} (hi : i < 256) (hj : j < 256) (n : i ≠ j) : ¬ Alike (enrolled i) (enrolled j) := by
  have (m : ℕ) (e : List.replicate (m + 1) (Fin.ofNat 256 i) = List.replicate (m + 1) (Fin.ofNat 256 j)) : False := by
    have := congrArg Fin.val (List.cons.inj e).1
    simp only [Fin.val_ofNat] at this; omega
  simp only [Alike, enrolled, List.take_replicate, List.drop_replicate]
  exact fun e => e.elim (this 2591) (this 1567)
omit h in
theorem enrolments_get {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 10) : enrolments[j - 1]! = enrolled j := by
  rw [enrolments, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range']; congr 1; omega
theorem deal₀ (s : Bytes) : deal (toy ρ) ρ enrolments s = .ok (rec₀ ρ (64 * ρ.N), ρ.parties.map (parcel₀ ρ)) := by
  have n := h.sizes.1
  have far : enrolments.Pairwise (¬ Alike · ·) := List.pairwise_map.2 ((List.pairwise_lt_range' (s := 1) (n := 10)).imp_of_mem
    fun a b c => apart (by have := List.mem_range'_1.1 a; omega) (by have := List.mem_range'_1.1 b; omega) c.ne)
  unfold deal
  rw [need_ok (by rw [n]; rfl), ok_bind, blame_ok fun j hj => by
    have := mem_parties.1 hj
    exact ⟨by rw [enrolments_get this.1 (by omega)]; exact List.length_replicate, rfl⟩, ok_bind, need_ok far, ok_bind]
  dsimp only
  rw [every_zero fun m => piece₀ h _ _ m]
  show Except.ok _ = _
  simp only [H_mute "deal", H_mute "parcel", H_mute "seeds", H_mute "parcel-pad", H_mute "record-tag", origin, H_mute "enrolments", sum_none, flatMap_const]
  rw [onEach_zero (f := (· / 2 ^ ρ.grid)) (Int.zero_ediv _), show (toy ρ).mat (zeros 32) = 0 from rfl, Common.image_zero,
    record_zero _ fun p => by rw [coef_zero]; rfl, show ρ.parties.length = ρ.N from List.length_range']
  refine congrArg _ (Prod.ext rfl (List.map_congr_left fun i _ => ?_))
  show zeros 1568 ++ _ ++ _ = _
  rw [List.length_replicate, zeros, zeros, zeros, ← List.replicate_add, xor_zeros, parcel₀, ← List.replicate_add, ← List.replicate_add,
    ← Nat.add_assoc]
omit h in
theorem comesFrom₀ (h : ρ ∈ rows) {o : Bytes} (e : o = zeros 64) : Group.comesFrom (toy ρ) ρ (rec₀ ρ (64 * ρ.N)) o = .ok () :=
  need_then ⟨rec_length h _, rec_take h _, (rec_front h _ (a := 0) (by norm_num)).trans (H_mute ..).symm⟩
    (need_ok ((origin₀ h).trans e.symm))
theorem load₀ (seed : Bytes) {i : ℕ} (hi : i ∈ ρ.parties) :
    load (toy ρ) ρ seed i (rec₀ ρ (64 * ρ.N)) enrolments (parcel₀ ρ i) = .ok (signer₀ ρ i) := by
  have u : unwrap (toy ρ) (group₀ ρ) seed i (parcel₀ ρ i) = .ok (zeros (32 * (ρ.held (toy ρ) i).length)) := by
    unfold unwrap
    dsimp only
    rw [show (group₀ ρ).ρ = ρ from rfl, need_ok (p := (parcel₀ ρ i).length = _) List.length_replicate, ok_bind,
      need_ok ((digest₀ h.listed hi).trans (H_mute ..).symm), ok_bind, H_mute "seeds", H_mute "parcel-pad", H_mute "record-tag",
      parcel₀, part_zeros (by omega), xor_zeros, List.drop_replicate, List.drop_replicate, List.take_replicate,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, need_ok rfl, ok_bind, need_ok rfl, Nat.min_eq_left (by omega)]
    rfl
  refine ok_then (a := group₀ ρ) (need_then ⟨by rw [h.sizes.1]; rfl, fun b hb => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact List.length_replicate⟩ (ok_then (comesFrom₀ h.listed (H_mute ..)) (on₀ h.listed))) ?_
  rw [need_ok hi, ok_bind, u, ok_bind, assemble₀ h]
end Refine.RimeWider.Witness
