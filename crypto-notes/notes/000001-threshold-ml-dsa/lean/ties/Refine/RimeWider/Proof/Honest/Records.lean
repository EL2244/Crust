import Refine.RimeWider.Proof.Sets
import Refine.RimeWider.Statement.Sums
import Refine.AllLive.Proof.Pack
/-! # Steps that pass, and records read back -/
noncomputable section
namespace Refine.RimeWider.Honest
open Classical Rust
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (first unpackAt)
open Rime (xorBytes)

theorem need_bind {α : Type} {p : Prop} {w : Why} {f : Unit → Except Why α} {x : α} :
    (need p w >>= f) = .ok x ↔ p ∧ f () = .ok x := by
  unfold need; split_ifs with h
  · exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · exact ⟨fun e => (by cases e), fun e => absurd e.1 h⟩
theorem need_yes {α : Type} {p : Prop} {w : Why} {f : Unit → Except Why α} (h : p) : (need p w >>= f) = f () := by
  unfold need; rw [if_pos h]; rfl
theorem must_bind {α β : Type} {w : Why} {o : Option α} {f : α → Except Why β} {x : β} :
    (must w o >>= f) = .ok x ↔ ∃ y, o = some y ∧ f y = .ok x := by
  cases o
  · exact ⟨fun e => (by cases e), fun ⟨_, e, _⟩ => (by cases e)⟩
  · exact ⟨fun e => ⟨_, rfl, e⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
theorem bind_ok {α β : Type} {m : Except Why α} {f : α → Except Why β} {x : β} (h : (m >>= f) = .ok x) : ∃ y, f y = .ok x := by
  cases m
  · cases h
  · exact ⟨_, h⟩
theorem every_some {l : List ℕ} {f : ℕ → Option Pair} {x : ℕ → Pair} (h : every l f = some x) : ∀ m ∈ l, f m = some (x m) := by
  unfold every at h
  split_ifs at h with c
  cases h
  intro m hm
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c m hm)
  simp only [if_pos hm, hy, Option.getD_some]
theorem H_len (φ : Fns) (label : String) (parts : List Bytes) (n : ℕ) : (φ.H label parts n).length = n := by
  simp [Fns.H, first]
theorem pack_len {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by simp [bitPack]
/-- A vector of values as packed values. -/
theorem pack_eq (w n : ℕ) (v : Fin (n * 256) → ℕ) : bitPack w v = AllLive.Tie.packed w n fun p => if h : p < n * 256 then v ⟨p, h⟩ else 0 :=
  congrArg (bitPack w) (funext fun i => by simp only [dif_pos i.isLt])
theorem unpack_after (head rest : Bytes) {a w n : ℕ} (ha : head.length = a) (f : ℕ → ℕ) (h : ∀ i < n * 256, f i < 2 ^ w) {i : ℕ}
    (hi : i < n * 256) : unpackAt (head ++ (AllLive.Tie.packed w n f ++ rest)) a w i = f i := by
  rw [← add_zero a, ← AllLive.Tie.unpackAt_drop, List.drop_left' ha, AllLive.Tie.unpackAt_packed w n f h rest i hi]
theorem part_after (head x rest : Bytes) {a n : ℕ} (ha : head.length = a) (hx : x.length = n) : part (head ++ (x ++ rest)) a n = x := by
  rw [part, List.drop_left' ha, List.take_left' hx]
theorem packed_len (w n : ℕ) (f : ℕ → ℕ) : (packed w n f).length = 32 * w * n := AllLive.Tie.packed_length w n f
theorem low_range (t : Vec 6 Fq) (p : Fin (6 * 256)) : -4096 < low t p ∧ low t p ≤ 4096 := by
  (rewrite [low_fun]; beta_reduce; unfold modpm); split_ifs <;> omega

theorem readsBack : ReadsBack := by
  intro φ ρ hρ rho t phi salt origin digests h1 h2 h3 hphi g
  have ⟨l5, hn⟩ := (tame hρ).title
  have l64 : (ρ.digest φ).length = 64 := H_len ..
  set P1 := bitPack 10 (fun x => (high t x).val) with e1
  set P2 := bitPack 13 (fun p => (4096 - low t p).toNat) with e2
  set P3 := packed ρ.grid 11 phi with e3
  have p1 : P1.length = 1920 := pack_len ..
  have p2 : P2.length = 2496 := pack_len ..
  have p3 : P3.length = 352 * ρ.grid := by rw [e3, packed_len]; ring
  have whole (d : Bytes) : record φ ρ rho t phi salt origin d =
      ρ.title ++ ρ.digest φ ++ rho ++ P1 ++ P2 ++ P3 ++ salt ++ origin ++ d := rfl
  have gb : g.bytes = ρ.title ++ ρ.digest φ ++ rho ++ P1 ++ P2 ++ P3 ++ salt ++ origin ++ digests := rfl
  have gt : g.tail = 4517 + 352 * ρ.grid := rfl
  have pk : g.pk = rho ++ P1 := by
    rw [Group.pk, gb]
    have := part_after (ρ.title ++ ρ.digest φ) (rho ++ P1) (P2 ++ P3 ++ salt ++ origin ++ digests) (a := 69) (n := 1952)
      (by simp [l5, l64]) (by simp [h1, p1])
    simpa only [List.append_assoc] using this
  have hr : List.ofFn (fun i : Fin 32 => rho.getD i 0) = rho :=
    List.ext_getElem (by rw [List.length_ofFn, h1]) fun i _ l => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ l
  refine ⟨by rw [pk, PK.encode_form, e1]; exact congrArg (· ++ _) hr.symm, funext fun p => ?_, ?_, ?_, ?_, fun i => ?_, ?_, fun hd hw => ?_⟩
  · have r := low_range t p
    have := unpack_after (ρ.title ++ ρ.digest φ ++ rho ++ P1) (P3 ++ salt ++ origin ++ digests) (a := 2021) (w := 13) (n := 6)
      (by simp [l5, l64, h1, p1]) (fun p => if h : p < 6 * 256 then (4096 - low t ⟨p, h⟩).toNat else 0)
      (fun i hi => by have := low_range t ⟨i, hi⟩; rw [dif_pos hi]; omega) p.isLt
    rw [← pack_eq 13 6 fun p => (4096 - low t p).toNat, ← e2, dif_pos p.isLt] at this
    simp only [List.append_assoc] at this
    rw [Group.t0, gb]
    simp only [List.append_assoc, this, Fin.eta]
    omega
  · refine congrArg _ (funext fun p => ?_)
    have := unpack_after (ρ.title ++ ρ.digest φ ++ rho ++ P1 ++ P2) (salt ++ origin ++ digests) (a := 4517) (w := ρ.grid) (n := 11)
      (by simp [l5, l64, h1, p1, p2]) phi (fun i _ => hphi i) (i := p.val) (by have := p.isLt; omega)
    simp only [List.append_assoc] at this
    rw [unpackQ, gb]
    simp only [List.append_assoc]
    exact congrArg _ this
  · have := part_after (ρ.title ++ ρ.digest φ ++ rho ++ P1 ++ P2 ++ P3) salt (origin ++ digests) (a := g.tail)
      (by simp [l5, l64, h1, p1, p2, p3, gt]; omega) h2
    rw [Group.salt, gb]; simpa only [List.append_assoc] using this
  · have := part_after (ρ.title ++ ρ.digest φ ++ rho ++ P1 ++ P2 ++ P3 ++ salt) origin digests (a := g.tail + 64)
      (by simp [l5, l64, h1, h2, p1, p2, p3, gt]; omega) h3
    rw [Group.origin, gb]; simpa only [List.append_assoc] using this
  · rw [Group.digest, gb, part, part, ← List.drop_drop, List.drop_left' (by simp [l5, l64, h1, h2, h3, p1, p2, p3, gt]; omega)]
  · rw [Group.head, gb, whole, List.append_nil, List.take_left' (by simp [l5, l64, h1, h2, h3, p1, p2, p3, gt]; omega)]
  · have t5 : g.bytes.take 5 = ρ.title := by rw [gb]; simp only [List.append_assoc]; exact List.take_left' l5
    suffices k : Group.on φ ρ g.bytes = .ok g from ⟨k, fun c => by
      unfold Group.read
      rw [t5, hn c]
      exact must_bind.2 ⟨ρ, rfl, need_bind.2 ⟨(need_bind.1 k).1.2, rfl⟩⟩⟩
    refine need_bind.2 ⟨⟨t5, ?_, ?_, ?_⟩, rfl⟩
    · have := part_after ρ.title (ρ.digest φ) (rho ++ P1 ++ P2 ++ P3 ++ salt ++ origin ++ digests) l5 l64
      rw [gb]; simpa only [List.append_assoc] using this
    · show g.bytes.length = g.tail + 128 + 64 * ρ.N
      rw [gb]; simp [l5, l64, h1, h2, h3, p1, p2, p3, gt, hd]; omega
    · show φ.whole (g.pk.take 32) = true
      rwa [pk, List.take_left' h1]
end Refine.RimeWider.Honest
