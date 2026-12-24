import Honest.KBase
/-! The algebra of an honest resharing, in one modulus. -/
namespace E2E.Hon
open Lean.Grind MM Fields Classical
open MM.Reshare (cmb cmb_fit cmb_sub cmb_congr)
noncomputable section

theorem not_S_of_N {R : Par} (hR : R.Ok) (hk : R.kind = .reshare) {j : Id} (hj : j ∈ R.N) : j ∉ R.S := fun c => by
  have a := hR.S_old j c; have b := (hR.N_ok hk).2.2.1 j hj; omega
theorem D_S {R : Par} (hk : R.kind = .reshare) : R.D = R.S := by simp [Par.D, hk]

theorem ents_fit {F E : Type} [Field F] [Field E] (X : Ext F E) {pt : Id → F} {f d : Nat} {G : List Id} (hG : Distinct pt G)
    (hl : f + 1 ≤ G.length) (hd : X.dim = d) {e : Id → List F} {r : Id → E} {v : E} (he : ∀ j ∈ G, e j = coords X (r j))
    (h : Fit (fun i => X.emb (pt i)) f G r v) : FitAll pt f G e 0 d ∧ eltAt X (valAt pt G e) 0 = v := by
  have k : ∀ m, m < X.dim → Fit pt f G (fun j => (e j).getD m 0) (X.coord v m) := fun m hm =>
    ((X.fit_iff pt f G r v).1 h m hm).congr fun j hj => by rw [he j hj, coords, PR.tab_getD, if_pos hm]
  refine ⟨fun m _ hm => (k m (hd ▸ hm)).cons, ?_⟩
  rw [← X.ofCoords_coord v]
  exact X.ofCoords_congr fun m hm => by rw [Nat.zero_add]; exact ((k m hm).eq_interp hG hl).symm

variable {p : Nat} [FermatPrime p] {E : Type} [Field E] {R : Par} (hR : R.Ok) (hk : R.kind = .reshare) (hp : 256 < p)
  (st : Lab → Id → Id → Nat → Zp p) (sv : Id → Lab → Id → Id → Nat → Zp p) (hv : ∀ i, Reads i st (sv i))
  (del : Id → Bool → Id → List (Zp p)) {n d : Nat}
  (ho : ∀ i ∈ R.S, ∀ m, m < d + d → PR.sh R placePt (sv i) (del i) i (.inl m) = dealt R st false m (placePt i))
  (hn : ∀ j ∈ R.N, ∀ m, m < n + d → PR.sh R placePt (sv j) (del j) j (.inr m) = dealt R st true m (placePt j))
  {k : Id → Nat → Zp p} {κ : Nat → Zp p} (hκ : ∀ t, Fit placePt R.f R.S (fun i => k i t) (κ t))

include hR hk ho in
theorem fit_old {m : Nat} (hm : m < d + d) :
    Fit placePt R.f R.S (fun i => PR.sh R placePt (sv i) (del i) i (.inl m)) (dealt R st false m 0) := by
  have a := dealt_poly st hR false m
  rw [show R.deg false = R.f by simp [Par.deg]] at a
  exact ⟨_, a, fun i hi => ho i hi m hm, rfl⟩
include hR hk hn in
theorem fit_new {m : Nat} (hm : m < n + d) :
    Fit placePt R.f' R.N (fun j => PR.sh R placePt (sv j) (del j) j (.inr m)) (dealt R st true m 0) := by
  have a := dealt_poly st hR true m
  rw [show R.deg true = R.f' by simp [Par.deg, hk]] at a
  exact ⟨_, a, fun j hj => hn j hj m hm, rfl⟩

include hR hk hp hv ho hκ in
theorem sum_gen {m : Nat} (hm : m < n + d) : lsum R.S (fun i => PR.term R placePt (sv i) (del i) (k i) n d i m) =
    (if m < n then κ m else dealt R st false (d + (m - n)) 0) - dealt R st true m 0 := by
  have f : Fit placePt R.f R.S (fun i => if m < n then k i m else PR.sh R placePt (sv i) (del i) i (.inl (d + (m - n))))
      (if m < n then κ m else dealt R st false (d + (m - n)) 0) := by
    by_cases c : m < n
    · simp only [c, if_true]; exact hκ m
    · simp only [c, if_false]; exact fit_old hR hk st sv del ho (by omega)
  have s := sum_true (PR.pts_gen hp hR hk).S (by have := hR.S_len; omega) f Fin.val (fun a b => st .late a b m)
  have t := parts_true st hR sv hv m
  rw [D_S hk] at t
  rw [← s, ← t, ← lsum_sub]
  refine lsum_congr fun i hi => ?_
  unfold PR.term
  rw [(hv i).padAt, show R.wt placePt i = lag placePt R.S i 0 by unfold Par.wt; rw [D_S hk, if_pos hi]]
  grind

include hR hk hp ho hn hκ in
theorem rows_gen (X : Ext (Zp p) E) (hd : X.dim = d) (γ : E) {e : Id → List (Zp p)}
    (he : ∀ j ∈ R.places, e j = coords X (PR.row R placePt X (sv j) (del j) (k j) n d γ j)) {z : List (Zp p)}
    (hz : ∀ m, m < n + d → z.getD m 0 = (if m < n then κ m else dealt R st false (d + (m - n)) 0) - dealt R st true m 0) :
    FitAll placePt R.f R.S e 0 d ∧ FitAll placePt R.f' R.N e 0 d ∧
      eltAt X (valAt placePt R.S e) 0 - eltAt X (valAt placePt R.N e) 0 = cmb X n γ (eltAt X (z.getD · 0) n) (z.getD · 0) := by
  have P := PR.pts_gen hp hR hk
  have fo : Fit (fun i => X.emb (placePt i)) R.f R.S (fun j => PR.row R placePt X (sv j) (del j) (k j) n d γ j)
      (cmb X n γ (eltAt X (fun m => dealt R st false m 0) d) κ) :=
    (cmb_fit X γ (X.fit_ofCoords fun m hm => fit_old hR hk st sv del ho (m := d + m) (by omega)) fun t _ => hκ t).congr
      fun i hi => by unfold PR.row; rw [if_pos hi]; rfl
  have fn : Fit (fun i => X.emb (placePt i)) R.f' R.N (fun j => PR.row R placePt X (sv j) (del j) (k j) n d γ j)
      (cmb X n γ (eltAt X (fun m => dealt R st true m 0) n) fun m => dealt R st true m 0) :=
    (cmb_fit X γ (X.fit_ofCoords fun m hm => fit_new hR hk st sv del hn (m := n + m) (by omega))
      fun t ht => fit_new hR hk st sv del hn (m := t) (by omega)).congr
      fun j hj => by unfold PR.row; rw [if_neg (not_S_of_N hR hk hj)]; rfl
  have a := ents_fit X P.S (by have := hR.S_len; omega) hd (fun j hj => he j (List.mem_append_left _ hj)) fo
  have b := ents_fit X P.N (by have := (hR.N_ok hk).2.2.2.1; omega) hd (fun j hj => he j (List.mem_append_right _ hj)) fn
  refine ⟨a.1, b.1, ?_⟩
  rw [a.2, b.2, cmb_sub, cmb_congr X n γ _ (w := (z.getD · 0)) fun t ht => by rw [hz t (by omega), if_pos ht]]
  congr 1
  unfold eltAt
  rw [← X.ofCoords_sub]
  exact X.ofCoords_congr fun m hm => by
    dsimp only
    rw [hz (n + m) (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
end
end E2E.Hon
