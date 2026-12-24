import MoulinProg.CPartB
/-! Coins of the checks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem count_spec {x : Vec} (hx : x.size = 10240) : j_count.Does O [] [x] fun _ out => (out 0).size = 10240 ∧ ∀ j, j < 10240 → rd (out 0) j = j := by
  vc_start
  vc_for Fill x x₀ (fun k => k) k
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact ⟨by omega, fun j hj => inv.on hj⟩
theorem c_coord_emb (c : FP) (k : Nat) (hk : k < 12) : XP.coord (XP.emb c) k = if k = 0 then c else 0 := by
  have e : XP.emb c = XP.ofCoords fun k => if k = 0 then c else 0 := by
    unfold Ext.ofCoords
    rw [lsum_single (a := 0) List.nodup_range (List.mem_range.2 (by decide)) fun b _ hb => by
      simp only [if_neg hb]; rw [XP.hom.zero, Lean.Grind.Semiring.zero_mul]]
    simp only [if_true]
    rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]
  rw [e]; exact XP.coord_ofCoords _ k hk
theorem off_bit_iff {p p' : Prop} {i : Decidable p} {i' : Decidable p'} (h : p ↔ p') : @bit p i = @bit p' i' := by
  unfold bit; split <;> split <;> simp_all
theorem off_spec {y : Vec} {γ : EP} {m : Nat} (hy : IsE XP y γ) (hm : m < 10240) :
    j_off.Does O [m] [y] fun r _ => r = bit (∀ j, 1 ≤ j → j ≤ m → γ ≠ natE j) := by
  have sy : y.size = 12 := hy.1
  have by' := hy.bnd
  have key : ∀ j, j < 10240 → (γ = natE j ↔ rd y 0 = j ∧ ∀ k, 1 ≤ k → k < 12 → rd y k = 0) := fun j hj => by
    have vj : (nat j : FP).val = j := val_nat (by show j < 16291530649; omega)
    constructor
    · intro e
      refine ⟨by rw [hy.get8 (by decide : 0 < 12), e, natE, c_coord_emb _ _ (by decide), if_pos rfl, vj], fun k h1 h2 => ?_⟩
      rw [hy.get8 h2, e, natE, c_coord_emb _ _ h2, if_neg (by omega)]; rfl
    · intro ⟨a, b⟩
      rw [← XP.ofCoords_coord γ, ← XP.ofCoords_coord (natE j)]
      refine XP.ofCoords_congr fun k hk => val_inj ?_
      rw [← hy.get8 hk, natE, c_coord_emb _ _ hk]
      split
      · subst k; rw [a, vj]
      · rw [b k (by omega) hk]; rfl
  vc_start
  vc
  have z : r = 0 ↔ ∀ k, 1 ≤ k → k < 12 → rd y k = 0 := by
    rw [hr]; simp only [Nat.or_eq_zero_iff]
    refine ⟨fun h k h1 h2 => ?_, fun h => by simp [h]⟩
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]
  refine off_bit_iff ⟨fun h j h1 h2 e => ?_, fun h => ?_⟩
  · have k := (key j (by omega)).1 e
    have := z.2 k.2
    have := k.1
    omega
  · by_cases c : r = 0 ∧ rd y 0 ≠ 0 ∧ rd y 0 ≤ m
    · exact absurd ((key _ (by omega)).2 ⟨rfl, z.1 c.1⟩) (h _ (by omega) c.2.2)
    · omega
theorem coin_gen {p : Nat} [FermatPrime p] (hp : Md p) {R : Par} {i : Place} {hd r inp ix : Vec} (H : Params R i hd) (ok : R.Ok)
    (hk : R.kind ≠ .reshare) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) {e : Place → List (Zp p)} {len skip : Nat}
    (he : ∀ j ∈ R.D, len ≤ (e j).length ∧ Has inp (rd ix (8 + j.val) + skip) (encZ (e j))) (hr : r.size ≤ len ∧ len ≤ 64) :
    j_coin.Does O [skip, p] [r, inp, ix, hd] fun b out => b = bit (FitAll (ptZ p) R.f R.D e 0 r.size) ∧
      (out 0).size = r.size ∧ Bnd (out 0) p ∧ (b = 1 → IsV (out 0) r.size (valAt (ptZ p) R.D e)) := by
  obtain ⟨_, _, d3, _, d5, d6, d7⟩ := dealer_iff H ok hk
  have p3 := H.par.2.2.1
  have sl := ok.S_len
  have pl : R.S.length ≤ R.places.length := by rw [Par.places, List.length_append]; omega
  have d : (R.places.drop 0).take (2 * R.f + 1) = R.D := by rw [List.drop_zero]; exact d3
  have mm : ∀ x ∈ (R.places.drop 0).take (2 * R.f + 1), x ∈ R.D := fun x hx => d ▸ hx
  have F := fits_spec O hp (r := r) (v := zeros 1) (base := 8) (o := 0) (m := 2 * R.f + 1) (lo := 0) (c := 0) (s1 := skip) (s2 := skip) (own := 0)
    (len := len) (e := e) H (by omega) (by omega) (by decide) hi bi si
    (fun k h => ⟨(he _ (mm _ (List.getElem_mem h))).1, by
      rw [if_neg (by simp), if_neg (Nat.not_lt_zero _)]; exact (he _ (mm _ (List.getElem_mem h))).2⟩) (g := R.f) (y := 0)
    (distinct_pt hp ((d6.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _))
      (.inl fun j hj => d7 j (List.mem_of_mem_drop (List.mem_of_mem_take hj)))) rfl (by omega) (by omega) (by omega) (by omega)
  rw [Zp.val_zero, d, Nat.zero_add] at F
  have sh := H.size
  have bh := H.bnd
  have f63 := ok.f_le
  vc_start
  first | vc_call F | (rw [← p3] at F; vc_call F; rw [p3] at h_j_fits)
  vc
  exact ⟨h_j_fits.1, h_j_fits.2.1, h_j_fits.2.2.1, fun b => (h_j_fits.2.2.2 b).congr fun t _ => by rw [Nat.zero_add]; rfl⟩
/-- The values modulo P of the list of the dealers, with n of them in each entry, and those modulo q. -/
theorem coinP_spec {R : Par} {i : Place} {hd r inp ix : Vec} {pl : Plan} {y : Got} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare)
    (L : Located pl y inp ix) {n n' : Nat} (hp : ∀ j ∈ R.D, pl.ent j = (n, n')) (hr : r.size ≤ n ∧ n ≤ 64) :
    j_coin.Does O [0, Fields.P] [r, inp, ix, hd] fun b out => b = bit (FitAll ptP R.f R.D (fun j => (y.1.x.com.ents j).p) 0 r.size) ∧
      (out 0).size = r.size ∧ Bnd (out 0) Fields.P ∧ (b = 1 → IsV (out 0) r.size (valAt ptP R.D fun j => (y.1.x.com.ents j).p)) :=
  coin_gen O Md.P H ok hk L.size L.bnd L.small (fun j hj => by
    have := (L.fits.2.2.2.2.1 j).1
    rw [hp j hj] at this
    exact ⟨Nat.le_of_eq this.1.symm, by rw [encZ_P]; exact (L.parts j).1.1⟩) hr
theorem coinQ_spec {R : Par} {i : Place} {hd r inp ix : Vec} {pl : Plan} {y : Got} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare)
    (L : Located pl y inp ix) {n : Nat} (hp : ∀ j ∈ R.D, pl.ent j = (n, 32)) (hr : r.size = 32) (hn : n ≤ 64) :
    j_coin.Does O [lenP n, Fields.q] [r, inp, ix, hd] fun b out => b = bit (FitAll ptQ R.f R.D (fun j => (y.1.x.com.ents j).q) 0 32) ∧
      (out 0).size = 32 ∧ Bnd (out 0) Fields.q ∧ (b = 1 → IsV (out 0) 32 (valAt ptQ R.D fun j => (y.1.x.com.ents j).q)) := by
  have := coin_gen O Md.q (r := r) (len := 32) (skip := lenP n) (e := fun j => (y.1.x.com.ents j).q) H ok hk L.size L.bnd L.small (fun j hj => by
    have := (L.fits.2.2.2.2.1 j).1
    rw [hp j hj] at this
    exact ⟨Nat.le_of_eq this.2.symm, by rw [encZ_Q, ← show (y.1.x.com.ents j).p.length = n from this.1]; exact (L.parts j).1.2⟩) (by omega)
  rwa [hr] at this
end Threshold.JPf
