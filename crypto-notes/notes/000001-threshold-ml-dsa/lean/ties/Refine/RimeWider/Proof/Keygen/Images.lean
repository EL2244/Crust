import Refine.RimeWider.Proof.Keygen.Images.Sums
import Refine.RimeWider.Proof.Keygen.Tools
/-! # The openings of honest runs add up to the key -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Imaging

namespace Imaging
variable {φ : Fns}
theorem record_phi (ρ : Row) (rho : Bytes) (t : Vec 6 Fq) {f g : ℕ → ℕ} (h : ∀ x < 2816, f x = g x) (salt origin digests : Bytes) :
    record φ ρ rho t f salt origin digests = record φ ρ rho t g salt origin digests := by
  unfold record; rw [packed_eq, AllLive.Tie.packed_congr (w := ρ.grid) (n := 11) h]
/-- The fraction and the image that an opening holds. -/
theorem opened (grid : ℕ) (frac : ℕ → ℕ) (h : ∀ x, frac x < 2 ^ grid) (img : Vec 6 Fq) (fresh : Bytes) :
    let b := packed grid 11 frac ++ packed 23 6 (entry img) ++ fresh
    (∀ x < 2816, unpackAt b 0 grid x = frac x) ∧ unpackQ 6 b (352 * grid) 23 = img := by
  intro b
  have small : ∀ i < 6 * 256, entry img i < 2 ^ 23 := fun i hi => by
    rw [entry, dif_pos hi]; exact (ZMod.val_lt _).trans (by norm_num [q])
  refine ⟨fun x hx => ?_, funext fun x => ?_⟩
  · simp only [b, packed_eq, List.append_assoc]; exact AllLive.Tie.unpackAt_packed _ _ _ (fun i _ => h i) _ x hx
  · have e : b.drop (352 * grid) = AllLive.Tie.packed 23 6 (entry img) ++ fresh := by
      simp only [b, packed_eq, List.append_assoc]
      exact List.drop_left' (by rw [AllLive.Tie.packed_length]; ring)
    rw [unpackQ, ← add_zero (352 * grid), ← AllLive.Tie.unpackAt_drop, e, AllLive.Tie.unpackAt_packed _ _ _ small _ _ x.isLt, entry,
      dif_pos x.isLt]
    simp
theorem xor_twice : ∀ x y : Bytes, x.length = y.length → Rime.xorBytes (Rime.xorBytes x y) y = x
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    have ih := xor_twice x y (by simpa using h)
    have ha := a.isLt
    have hb := b.isLt
    have l : a.val ^^^ b.val < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
    simp only [Rime.xorBytes, List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    refine ⟨Fin.ext ?_, ih⟩
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt l]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt ha]
/-- The values that steps 16 and 17 send under the pad, from the pieces p that the party deals. -/
theorem fifth_opening {u u' : Run} {body : Bytes} (h : u.fifth φ = .ok (u', body)) (p : ℕ → Pair)
    (hp : ∀ m ∈ u.held φ, u.d.ρ.Deals φ u.i m → piece φ u.d.ρ (u.seeds m) (u.salt φ) m = some (p m)) :
    let σ := (((u.held φ).filter (u.d.ρ.Deals φ u.i)).map p).sum
    let mk (j : ℕ) := φ.H "keygen-mask" [u.pair j, u.salt φ] (2 * 2816 + 10 * 1536)
    Rime.xorBytes (body.drop 64) (u.pad φ u.i (u.sd φ)) = packed u.d.ρ.grid 11
      (fun x => ((coef σ x + (u.others.map fun j => sign u.i j • (num (mk j) (2 * x) 2 : ℤ)).sum) % 2 ^ u.d.ρ.grid).toNat) ++
      packed 23 6 (entry ((2 ^ u.d.ρ.grid : Fq)⁻¹ • image (φ.mat (u.rho φ)) σ +
        (u.others.map fun j => sign u.i j • tens 6 (mk j) 5632).sum)) := by
  unfold Run.fifth at h
  dsimp only at h
  cases e₁ : blame u.d.ρ.parties _ <;> rw [e₁] at h
  · cases h
  rw [ok_bind] at h
  have all : ∀ m ∈ (u.held φ).filter (u.d.ρ.Deals φ u.i), piece φ u.d.ρ (u.seeds m) (u.salt φ) m = some (p m) := fun m hm =>
    hp m (List.mem_filter.1 hm).1 (by simpa using (List.mem_filter.1 hm).2)
  rw [every, if_pos fun m hm => by rw [all m hm]; rfl, must, ok_bind,
    List.map_congr_left (g := p) fun m hm => by rw [if_pos hm, all m hm]; rfl] at h
  cases h
  dsimp only
  rw [List.drop_left' (H_length _ _ _), xor_twice]
  · rfl
  · rw [Run.pad, H_length, List.length_append, packed_eq, AllLive.Tie.packed_length, AllLive.Tie.packed_length]; ring
end Imaging

theorem images' : Images := by
  intro φ w u p ρ hρ hF h σ
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Pair, S = fun i => (((ρ.held φ i).filter (ρ.Deals φ i)).map p).sum := ⟨_, rfl⟩
  obtain ⟨mk, hmk⟩ : ∃ mk : ℕ → ℕ → Bytes, mk = fun i j => φ.H "keygen-mask" [(u i).pair j, w.salt φ] (2 * 2816 + 10 * 1536) := ⟨_, rfl⟩
  have sym : ∀ i ∈ ρ.parties, ∀ j ∈ ρ.parties, j ≠ i → mk i j = mk j i := fun i hi j hj c => by
    simp only [hmk, (h i hi).2.2.2.2.1 j hj c]
  have total : (ρ.parties.map S).sum = σ := hS ▸ dealt_total hρ hF p
  have p0 : (0 : ℤ) < 2 ^ ρ.grid := by positivity
  have read : ∀ i ∈ ρ.parties, (∀ x < 2816, unpackAt (w.opening φ i) 0 ρ.grid x =
      ((coef (S i) x + ((ρ.parties.erase i).map fun j => sign i j • (num (mk i j) (2 * x) 2 : ℤ)).sum) % 2 ^ ρ.grid).toNat) ∧
      unpackQ 6 (w.opening φ i) (352 * ρ.grid) 23 = (2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (w.rho φ)) (S i) +
        ((ρ.parties.erase i).map fun j => sign i j • tens 6 (mk i j) 5632).sum := fun i hi => by
    obtain ⟨d, e, t, v, -, k, ⟨_, f⟩, o⟩ := h i hi
    have s : (u i).salt φ = w.salt φ := by rw [Run.salt, t]; rfl
    have r : (u i).rho φ = w.rho φ := by rw [Run.rho, t]; rfl
    have := fifth_opening f p (by rw [Run.held, d, e, s]; exact k)
    have a : (u i).pad φ = w.pad φ := by funext j sd; simp only [Run.pad, d, v]
    simp only [Run.held, Run.others, d, e, s, r, a] at this
    rw [Run.opening, o, this, hS, hmk]
    refine opened _ _ (fun x => ?_) _ _
    rw [Int.toNat_lt (Int.emod_nonneg _ p0.ne')]; push_cast; exact Int.emod_lt_of_pos _ p0
  have phi : ∀ x < 2816, ((((ρ.parties.map (w.opening φ)).map (unpackAt · 0 ρ.grid x)).sum % 2 ^ ρ.grid : ℕ) : ℤ) =
      coef σ x % 2 ^ ρ.grid := fun x hx => by
    rw [List.map_map, Function.comp_def, List.map_congr_left fun i hi => (read i hi).1 x hx, sum_mod, List.sum_map_add,
      masks_cancel (parties_nodup ρ) _ fun i hi j hj c => by rw [sym i hi j hj c], add_zero, ← coef_sum, total]
  have img : ((ρ.parties.map (w.opening φ)).map (unpackQ 6 · (352 * ρ.grid) 23)).sum =
      (2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (w.rho φ)) σ := by
    rw [List.map_map, Function.comp_def, List.map_congr_left fun i hi => (read i hi).2, List.sum_map_add,
      masks_cancel (parties_nodup ρ) _ fun i hi j hj c => by rw [sym i hi j hj c], add_zero, ← total, image_list, List.smul_sum,
      List.map_map, Function.comp_def]
  unfold Run.record
  dsimp only
  rw [img, image_quotient _ σ _ _ phi, List.flatMap_map]
  exact record_phi _ _ _ (fun x hx => by rw [← phi x hx, Int.toNat_natCast]) ..
theorem passes : Passes := by
  intro φ w u u' i hd hi hv hf h7
  have key : ∃ (frac : ℕ → ℕ) (img : Vec 6 Fq), w.body φ 5 i = φ.H "contribution" [u.d.did φ, u.view φ 4, le 2 u.i, u.sd φ] ++
      Rime.xorBytes (packed u.d.ρ.grid 11 frac ++ packed 23 6 (entry img)) (u.pad φ u.i (u.sd φ)) := by
    generalize w.body φ 5 i = body at hf
    unfold Run.fifth at hf
    dsimp only at hf
    cases e₁ : blame u.d.ρ.parties _ <;> rw [e₁] at hf
    · cases hf
    change (must _ _ >>= _) = _ at hf
    cases e₂ : every _ _ <;> rw [e₂] at hf
    · cases hf
    cases hf
    exact ⟨_, _, rfl⟩
  obtain ⟨frac, img, e⟩ := key
  have a : u.pad φ = w.pad φ := by funext j sd; simp only [Run.pad, hd, hv]
  rw [hd, hv, hi, a] at e
  refine ⟨by rw [e, h7, List.take_left' (H_length ..)], fun p hp => ?_⟩
  have small : ∀ i < 6 * 256, entry img i < q := fun i hi => by
    rw [entry, dif_pos hi]; exact ZMod.val_lt _
  have o : w.opening φ i = packed w.d.ρ.grid 11 frac ++ packed 23 6 (entry img) ++ u.sd φ := by
    rw [Run.opening, e, h7, List.drop_left' (H_length ..), xor_twice]
    rw [Run.pad, H_length, List.length_append, packed_eq, AllLive.Tie.packed_length, AllLive.Tie.packed_length]; ring
  have e2 : (w.opening φ i).drop (352 * w.d.ρ.grid) = AllLive.Tie.packed 23 6 (entry img) ++ u.sd φ := by
    rw [o]; simp only [packed_eq, List.append_assoc]
    exact List.drop_left' (by rw [AllLive.Tie.packed_length]; ring)
  rw [← add_zero (352 * w.d.ρ.grid), ← AllLive.Tie.unpackAt_drop, e2,
    AllLive.Tie.unpackAt_packed _ _ _ (fun i hi => (small i hi).trans (by norm_num [q])) _ _ (by omega)]
  exact small p (by omega)
end Refine.RimeWider
