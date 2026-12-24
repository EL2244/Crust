import Refine.Frazil.Proof.Honest.Coins
import Refine.SeedEngine.Proof.Large.Lists
/-! # Sums modulo P: masked numbers and the keys of keepers -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk Polynomial
open Refine.SeedEngine hiding Fp Six inSix pointP sixFrom sixCoeffs pBytes sixBytes unpackP
open Refine.SeedEngine.Batch.Proof.Codes (unpack_pack)
open Refine.SeedEngine.Large (P Fp Six inSix pointP sixBytes sixFrom sixCoeffs pBytes unpackP)
open Common (Bytes)

theorem mapM_eq {α β : Type} {f : α → Option β} (g : α → β) : ∀ {l : List α} {r : List β}, (∀ x ∈ l, ∀ y, f x = some y → y = g x) →
    l.mapM f = some r → r = l.map g
  | [], _, _, e => by cases e; rfl
  | a :: l, r, h, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [h a (by simp) y ey, mapM_eq g (fun x hx => h x (by simp [hx])) ez, List.map_cons]
theorem mapM_map {α β : Type} (f : α → Option β) (g : α → β) : ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_map f g fun x hx => h x (by simp [hx])]; rfl
theorem mapM_of_map {α β γ : Type} (f : β → Option γ) (e : α → β) (g : α → γ) {l : List α} (h : ∀ x ∈ l, f (e x) = some (g x)) :
    (l.map e).mapM f = some (l.map g) := by rw [List.mapM_map]; exact mapM_map _ g h
theorem val_sum {m : ℕ} [NeZero m] {α : Type} (l : List α) (x : α → ZMod m) : (l.map fun j => (x j).val).sum % m = ((l.map x).sum).val := by
  rw [← ZMod.val_natCast, Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, ZMod.natCast_zmod_val]
theorem unpackP_pack {l : List ℕ} (h : ∀ x ∈ l, x < P) : unpackP l.length (pack 49 l) = some l := by
  rw [unpackP, unpack_pack fun x hx => (h x hx).trans (by rw [P_eq]; norm_num)]
  simpa using h
theorem map_weight {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {π : ℕ → R} {b : R} {n S j : ℕ} (h : Apart π b n) (hS : S < 2 ^ n)
    (hj : j ∈ members S) (z : R) : φ (weight π z S j) = weight (φ <| π ·) (φ z) S j := by
  rw [weight, weight, map_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  obtain ⟨u, e⟩ := (h j (member_lt hS hj)).2 l (member_lt hS (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  rw [map_mul, map_sub, ← map_sub φ (π j), ← e, Ring.inverse_unit]
  exact congrArg _ (by simpa using (Ring.inverse_unit (Units.map (φ : R →* R') u)).symm)

theorem masked_shares {m : ℕ} (π : ℕ → ZMod m) (d S c) (u γ : ℕ → List ℕ) (r : ℕ → ℕ) (U : Fin 256 → ZMod m) (Γ : Fin 128 → ZMod m) (ρ : ZMod m)
    (hm : 0 < m) (hu : ∀ i, SharesN π 0 d S (fun j => (u j)[i.val]!) (U i)) (hγ : ∀ i, SharesN π 0 d S (fun j => (γ j)[i.val]!) (Γ i))
    (hr : SharesN π 0 d S r ρ) : SharesN π 0 d S (fun j => maskedPoint m c (u j) (γ j) (r j)) (MoulinTables.Two.weigh c U Γ + ρ) := by
  have : NeZero m := ⟨hm.ne'⟩
  refine (((Shares.sum _ fun i _ => (hu i).mul_left (c i)).add (Shares.sum _ fun i _ =>
    (hγ i).mul_left (MoulinTables.Two.weight c i))).add hr).congr (fun j _ => ?_) rfl
  simp only [maskedPoint, ZMod.natCast_zmod_val]; rfl

variable {g all S s d o} (h : Team g all S s d o)
include h
theorem Team.weightP_eq {j : ℕ} (hj : j ∈ members S) : (o j).weightP (s j) = weight pointP 0 S j := by
  obtain ⟨-, b, c, -⟩ := h.own j hj
  rw [Opened.weightP, b, c]
theorem masks_add {v : ℕ → Fp} {i c : ℕ} {answers : List Bytes} {at' : ℕ}
    (hv : ∀ n < c, SharesN pointP 0 g.profile.f.val S (fun j => (o j).numbers[i + n]!) (v n))
    (e : (rising S).mapM (fun j => (o j).masks (s j) i c) = some (answers.map (·.drop at'))) :
    maskedSums answers at' c = some (pack 49 ((List.range c).map fun n => (v n).val)) := by
  let π n j l : Fp := (((Large.belowP (h.pad 4 n j l) 0).map (·.1)).getD 0 : ℕ)
  let x j n : Fp := weight pointP 0 S j * ((o j).numbers[n]! : ℕ) + (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π n j l)).sum
  have e1 := mapM_eq (fun j => pack 49 ((List.range c).map fun n => (x j (i + n)).val)) (fun j hj b eb => by
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 eb
    rw [mapM_eq (x j) (fun n _ z ez => ?_) ey, pBytes, List.range'_eq_map_range, List.map_map, List.map_map]; rfl
    obtain ⟨w, ew, rfl⟩ := Option.map_eq_some_iff.1 ez
    obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 ew
    rw [h.pads_eq (mem_iff.1 hj), List.mapM_map] at eu
    rw [mapM_eq (fun l => signed (decide (j < l)) (π n j l)) (fun l _ z ez => ?_) eu, h.weightP_eq (mem_iff.1 hj)]
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 ez
    simp only [π, show Large.belowP (h.pad 4 n j l) 0 = some a from ea, Option.map_some, Option.getD_some]) e
  rw [maskedSums, e1, mapM_of_map _ _ (fun j => (List.range c).map fun n => (x j (i + n)).val) fun j _ => by
    have := unpackP_pack (l := (List.range c).map fun n => (x j (i + n)).val) (by
      intro a ha; obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha; exact ZMod.val_lt _)
    simpa using this, Option.map_some]
  refine congrArg (some <| pack 49 ·) (List.map_congr_left fun n hn => ?_)
  have hn := List.mem_range.1 hn
  rw [List.map_map, show ((fun l : List ℕ => l[n]!) ∘ fun j => (List.range c).map fun n => (x j (i + n)).val) = fun j => (x j (i + n)).val from
    funext fun j => by simp [hn], val_sum, sum_rising, Finset.sum_add_distrib,
    cancel S (π (i + n)) fun j hj l hl => by simp only [π, h.pad_symm 4 _ hj hl], add_zero, h.value (apartP h.row.1) (by omega) (hv n hn)]

theorem keepers_add (aes : Cipher) {v : ℕ → Fp} {i c : ℕ} {answers : List Bytes} {at' : ℕ}
    (hv : ∀ n < c, SharesN pointP 0 g.profile.f.val S (fun j => (o j).numbers[i + n]!) (v n))
    (kits : List (Bytes × ℕ × ℕ)) (w : ℕ → Waiting) (l : ℕ → List Waiting) (y : ℕ → Opened × Bytes) (first) (hc : kits.length = c)
    (hf : first ∈ kits.head?) (hl : ∀ j ∈ members S, (o j).accept.length = i ∧ w j ∈ (l j).head? ∧
        (l j).map (fun x => (x.σ, x.index, x.told)) = kits.map (fun x => (ofBatch aes (s j).keys x.1, x.2)) ∧
        (o j).keepers (s j) (w j) (l j) = some (.ok (y j))) :
      let G := (rising S).take (g.profile.f.val + 1)
      let ξ l := (ofBatch aes all first.1).ownSix (keeperKeyAt first.2.1 l) (2 ^ l)
      cutAt answers at' (37 * G.length) = (rising S).map (y · |>.2) →
      keeperKeys answers at' G.length = some (G.map fun l => sixBytes (ξ l + (kits.zipIdx.map fun x =>
        (ofBatch aes all x.1.1).ownSix (keeperBlindAt x.1.2.1 l) 0 * inSix (v x.2 - x.1.2.2)).sum)) ∧
      ∀ l ∈ G, (y l).1.chain = chainKept (o l).chain (sixBytes (ξ l)) := by
  intro G ξ e
  let φ : Fp →+* Six := AdjoinRoot.of (X ^ 6 - C 31 : Fp[X])
  let π a j l : Six := sixFrom ((((Large.manyBelowP (h.pad 2 i j l) (6 * G.length) 0).map (·.1)).getD []).drop (6 * a))
  let term j k : Six := (ofBatch aes (s j).keys first.1).pointSix (keeperKeyAt first.2.1 k) (2 ^ k) + (kits.zipIdx.map fun x =>
    (ofBatch aes (s j).keys x.1.1).pointSix (keeperBlindAt x.1.2.1 k) 0 * inSix (((o j).numbers[i + x.2]! : ℕ) - (x.1.2.2 : Fp))).sum
  let x j a : Six := term j G[a]! * inSix (weight pointP 0 S j) + (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π a j l)).sum
  have ey : ∀ j ∈ members S, (y j).2 = (List.range G.length).flatMap (fun a => sixBytes (x j a)) ∧
      (j ∈ G → (y j).1.chain = chainKept (o j).chain (sixBytes (ξ j))) := fun j hj => by
    obtain ⟨hi, hw, hk, ek⟩ := hl j hj
    obtain ⟨a1, a2, a3, -⟩ := h.own j hj
    have w1 : ((w j).σ, (w j).index, (w j).told) = (ofBatch aes (s j).keys first.1, first.2) := by
      have := congrArg List.head? hk
      rw [List.head?_map, List.head?_map, Option.mem_def.1 hw, Option.mem_def.1 hf] at this
      exact Option.some.inj this
    have w2 : (w j).σ = ofBatch aes (s j).keys first.1 := congrArg (·.1) w1
    have w3 : (w j).index = first.2.1 := congrArg (·.2.1) w1
    unfold Opened.keepers at ek
    simp only [a1, a2, a3, hi, w2, w3, h.row.1.late] at ek
    rcases ep : padSix ((o j).pads (s j) 2 i) G.length with _ | pad
    · rw [show padSix _ _ = none from ep] at ek; cases ek
    rw [show padSix _ _ = some pad from ep] at ek
    have ek := Except.ok.inj (Option.some.inj ek)
    obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 ep
    rw [h.pads_eq hj, List.mapM_map] at eu
    have eu := mapM_eq (fun l => (((Large.manyBelowP (h.pad 2 i j l) (6 * G.length) 0).map (·.1)).getD [], decide (j < l))) (fun l _ z ez => by
      obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 ez
      simp only [show Large.manyBelowP (h.pad 2 i j l) (6 * G.length) 0 = some a from ea, Option.map_some, Option.getD_some]) eu
    rw [← ek]
    refine ⟨?_, fun m => by rw [if_pos m, h.ownSix aes _ _ hj]⟩
    have z : G.zipIdx = (List.range G.length).map fun a => (G[a]!, a) := List.ext_getElem (by simp) fun a h1 h2 => by
      simp only [List.length_zipIdx] at h1; simp [h1]
    show G.zipIdx.flatMap _ = _
    rw [z, List.flatMap_map]
    refine List.flatMap_congr fun a _ => congrArg sixBytes ?_
    simp only [x, term, eu, List.map_map, Function.comp_def, π, h.weightP_eq hj]
    congr 3
    refine congrArg List.sum ?_
    have := congrArg (fun t => t.zipIdx.map fun x : (Source × ℕ × ℕ) × ℕ =>
      x.1.1.pointSix (keeperBlindAt x.1.2.1 G[a]!) 0 * inSix (((o j).numbers[i + x.2]! : ℕ) - (x.1.2.2 : Fp))) hk
    simpa only [List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id] using this
  refine ⟨?_, fun k hk => (ey k (mem_iff.1 (List.mem_of_mem_take hk))).2 hk⟩
  have z : ∀ f : ℕ → Bytes, G.map f = (List.range G.length).map fun a => f G[a]! := fun f => List.ext_getElem (by simp) fun a h1 h2 => by
    simp only [List.length_map] at h1; simp [h1]
  rw [keeperKeys, z]
  refine mapM_map _ _ fun a ha => ?_
  have ha := List.mem_range.1 ha
  have c1 : cutAt answers (at' + 37 * a) 37 = (rising S).map fun j => sixBytes (x j a) := by
    have : cutAt answers (at' + 37 * a) 37 = (cutAt answers at' (37 * G.length)).map fun b => (b.drop (37 * a)).take 37 := by
      rw [cutAt, cutAt, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      rw [Function.comp, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
    rw [this, e, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := cut_flatMap (fun a => sixBytes (x j a)) (fun _ => Large.sixBytes_length _) [] (List.range G.length) a (by simpa using ha)
    rw [Function.comp, (ey j (mem_iff.1 hj)).1]
    simpa [ha] using this
  rw [c1, mapM_of_map _ _ (fun j => sixCoeffs (x j a)) fun j _ => by
    have := unpackP_pack (Large.sixCoeffs_spec (x j a)).2.1
    rwa [(Large.sixCoeffs_spec _).1] at this, Option.map_some, List.map_map]
  refine congrArg (some <| sixBytes ·) ?_
  simp only [Function.comp_def, (Large.sixCoeffs_spec _).2.2]
  rw [sum_rising, Finset.sum_add_distrib, cancel S (π a) fun j hj l hl => by simp only [π, h.pad_symm 2 _ hj hl], add_zero]
  have sh := ((h.sharesSix aes first.1 (keeperKeyAt first.2.1 G[a]!) (2 ^ G[a]!)).mono (Nat.le_add_left _ _)).add
    (Shares.list_sum kits.zipIdx (f := fun x j => (ofBatch aes (s j).keys x.1.1).pointSix (keeperBlindAt x.1.2.1 G[a]!) 0 *
      inSix (((o j).numbers[i + x.2]! : ℕ) - (x.1.2.2 : Fp))) fun x hx => by
        have := ((hv x.2 (hc ▸ (List.mem_zipIdx' hx).1)).sub (.const _ _ _ _ (x.1.2.2 : Fp))).map φ
        rw [map_zero] at this
        exact (h.sharesSix aes x.1.1 (keeperBlindAt x.1.2.1 G[a]!) 0).mul this)
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (h.value (apartSix h.row.1) (by omega) sh)
  have := map_weight φ (apartP h.row.1) h.signers.2 hj 0
  rw [map_zero] at this
  rw [mul_comm]; exact congrArg (· * _) this

omit h in
theorem numbers_holds : Numbers := ⟨fun _ π d S c u γ r U Γ ρ => masked_shares π d S c u γ r U Γ ρ,
  fun aes _ _ _ _ _ _ h _ _ _ _ _ hv => ⟨masks_add h hv, keepers_add h aes hv⟩⟩

end Refine.Frazil.Honest
