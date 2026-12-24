import DealtWrap.Protocol.Proof.Views
/-! # The release key of an attempt is uniform, unless the attempt is true and passes -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096

/-- A value that moves by a nonzero multiple of `δ` under a shift of a uniform value meets a given value rarely. -/
theorem mean_moved {H F V : Type} [Fintype H] [AddCommGroup H] [Field F] [Fintype V] [AddCommGroup V] [Module F V] (f : H → V)
    (e : V → H) {c : F} (hc : c ≠ 0) (hf : ∀ h δ, f (h + e δ) = f h + c • δ) (κ : V) :
    mean (unif H) (fun h => ind (f h = κ)) ≤ (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have a (δ : V) : mean (unif H) (fun h => ind (f h = κ)) = mean (unif H) fun h => ind (f h + c • δ = κ) := by
    rw [← mean_unif_equiv (Equiv.addRight (e δ)) fun h => ind (f h = κ)]
    simp only [Equiv.coe_addRight, hf]
  rw [← mean_const (unif V) (mean (unif H) fun h => ind (f h = κ)), mean_congr (unif V) fun δ _ => a δ, mean_comm]
  refine mean_le _ fun h _ => (mean_unif_set {δ | f h + c • δ = κ} 1 ?_).trans (by rw [Nat.cast_one, one_div])
  rw [Nat.cast_one, Set.encard_le_one_iff]
  exact fun x y hx hy => smul_right_injective V hc (add_left_cancel (hx.trans hy.symm))
/-- A sum over members, of which one moves. -/
theorem sum_moved {ι X V : Type} [AddCommGroup V] {E : Finset ι} {i : ι} (hi : i ∈ E) (P : ι → X → V) {f f' : ι → X}
    (h : ∀ k, k ≠ i → f' k = f k) {z : V} (hz : P i (f' i) = P i (f i) + z) : ∑ k ∈ E, P k (f' k) = ∑ k ∈ E, P k (f k) + z := by
  rw [← add_sum_erase _ (fun k => P k (f' k)) hi, ← add_sum_erase _ (fun k => P k (f k)) hi, hz, add_right_comm,
    sum_congr rfl fun k hk => by rw [h k (ne_of_mem_erase hk)]]

theorem regroup {G : Type} [AddCommGroup G] (s a b c d : G) : s - (a + b) + (c + d) = s - a + c + (d - b) := by abel

/-! ## The lock, apart from `R` -/
section Lock
variable (D : Option (Vec 5 Fq)) (rq dg : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M))
/-- The part of the lock that a share of the set gives. -/
def side (σ : SetShare) : K := ∑ e, c e • macShare D σ e - onVec σ.1.1 psi - onDig σ.1.2.1 dg + onDig σ.2.1 rq
theorem lock_side (σ : SetShare) (a : TryShare) : lock D rq dg c psi σ a = a.2 + side D rq dg c psi σ := by
  rw [lock, side, add_sub_assoc, add_sub_assoc, add_assoc]
theorem side_add (σ σ' : SetShare) : side D rq dg c psi (σ + σ') = side D rq dg c psi σ + side D rq dg c psi σ' := by
  have := lock_add D rq dg c psi σ σ' 0 0
  rwa [lock_side, lock_side, lock_side, add_zero (0 : TryShare), Prod.snd_zero, zero_add, zero_add, zero_add] at this
theorem side_congr {σ σ' : SetShare} (h1 : σ.1.1 = σ'.1.1) (h2 : σ.1.2.1 = σ'.1.2.1) (h3 : σ.2.1 = σ'.2.1)
    (h4 : σ.2.2.2.1 = σ'.2.2.2.1) : side D rq dg c psi σ = side D rq dg c psi σ' := by
  have : macShare D σ = macShare D σ' := by
    cases D with
    | none => rw [macShare_none, macShare_none, h4]
    | some D => rw [macShare_some, macShare_some, h1, h4]
  rw [side, side, this, h1, h2, h3]
theorem side_zero : side D rq dg c psi 0 = 0 := by
  have := side_add D rq dg c psi 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem side_request (l) (δ : K) : side D rq dg c psi (0, Pi.single l δ, 0) = words rq l • δ := by
  have m : macShare D ((0, Pi.single l δ, 0) : SetShare) = macShare D 0 := by
    cases D with
    | none => rfl
    | some D => rw [macShare_some, macShare_some]; rfl
  have z := side_zero D rq dg c psi
  rw [side] at z ⊢
  rw [m]
  change _ - onVec 0 psi - onDig 0 dg + onDig 0 rq = 0 at z
  change _ - onVec 0 psi - onDig 0 dg + onDig (Pi.single l δ) rq = _
  rw [onDig_zero rq, add_zero] at z
  rw [z, zero_add, onDig_single]
theorem side_mac (e) (δ : K) : side D rq dg c psi (0, 0, 0, Pi.single e δ, 0) = ((if D.isSome then -c e else c e : ℤ) : ZMod M) • δ := by
  have one : ∑ l, c l • (Pi.single e δ : Fin 256 → K) l = c e • δ := by
    rw [sum_eq_single e (fun l _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp), Pi.single_eq_same]
  rw [side, Int.cast_smul_eq_zsmul]
  change _ - onVec 0 psi - onDig 0 dg + onDig 0 rq = _
  rw [onVec_zero, onDig_zero, onDig_zero, sub_zero, sub_zero, add_zero]
  cases D with
  | none => rw [macShare_none]; exact one
  | some D =>
    have a : ((0, 0, 0, Pi.single e δ, 0) : SetShare).1.1 = 0 := rfl
    have b : ((0, 0, 0, Pi.single e δ, 0) : SetShare).2.2.2.1 = Pi.single e δ := rfl
    rw [macShare_some, a, b, star_zero, zero_sub]
    simp only [Pi.neg_apply, smul_neg, sum_neg_distrib, one, Option.isSome_some, if_true, neg_smul]
theorem side_psi (psi' : Vec 5 (ZMod M)) (σ : SetShare) :
    side D rq dg c psi σ - side D rq dg c psi' σ = onVec σ.1.1 psi' - onVec σ.1.1 psi := by
  rw [side, side]
  generalize ∑ e, c e • macShare D σ e = a; generalize onVec σ.1.1 psi = b; generalize onVec σ.1.1 psi' = b'
  generalize onDig σ.1.2.1 dg = d; generalize onDig σ.2.1 rq = o
  abel
end Lock

attribute [local irreducible] side lock onVec onDig star check
variable {S : Setting} (g : Ctx S)
namespace Spot
variable (p : Spot S)
/-- The same attempt with other hidden values. -/
abbrev at' (u : SetHid S × TryHid S) : Spot S := { p with ring := { p.ring with hs := u.1 }, ht := u.2 }
/-- What one member adds to the value under the star's lock, from its hidden share and mask. -/
def piece (D : Option (Vec 5 Fq)) (rq dg : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M)) (i : Party S) (y : SetShare × K) : K :=
  (match p.recs i with
    | some ⟨r', rq', .locked c' psi'⟩ => p.x.sent i - side (p.ring.vector i) rq' r'.dg c' psi' y.1
    | _ => y.2) + side D rq dg c psi y.1
theorem side_raw (D rq dg c psi) (i : Party S) : side D rq dg c psi (p.ring.raw g i) = side D rq dg c psi (p.ring.hs.2 i) :=
  side_congr _ _ _ _ _ rfl rfl rfl rfl
theorem lock_raw (D rq dg c psi) (i : Party S) : lock D rq dg c psi (p.ring.raw g i) (p.raw g i) =
    p.piece D rq dg c psi i (p.ring.hs.2 i, (p.ht.2 i).2) := by
  rw [lock_side, side_raw, piece]
  refine congrArg (· + _) ?_
  change p.mask g i = _
  unfold mask
  rcases p.recs i with _ | ⟨r', rq', _ | _ | ⟨c', psi'⟩⟩
  iterate 3 rfl
  dsimp only
  rw [lock_side, side_raw]
  exact congrArg (p.x.sent i - ·) (zero_add _)
variable {g p}
/-- The release key under the star's lock. -/
theorem key_eq (good : g.Good) {r rq c psi} (e : p.recs p.ring.G.star = some ⟨r, rq, .locked c psi⟩)
    (fits : Fits p.ring.G.holds g.s (p.ring.total g).1 (p.ring.vector p.ring.G.star))
    (true' : p.x.psi = fun i => p.w.2.1 i + ((scale c g.s.1 i : ℤ) : ZMod M)) :
    p.key g = p.x.sent p.ring.G.star + (lock (p.ring.vector p.ring.G.star) rq r.dg c psi p.ring.G.outside p.x.outside +
      ∑ i ∈ (honest p.ring.G.members).erase p.ring.G.star,
        p.piece (p.ring.vector p.ring.G.star) rq r.dg c psi i (p.ring.hs.2 i, (p.ht.2 i).2)) -
      (onVec p.ring.hs.1.1 (p.x.psi - psi) + (onDig p.ring.hs.1.2.1 p.x.dg - onDig p.ring.hs.1.2.1 r.dg)) := by
  have t := lock_true g.A good.short.1 fits rq r.dg c psi (p.totalAt 0)
  have x : p.x.psi - psi = p.w.2.1 + ((fun i => ((scale c g.s.1 i : ℤ) : ZMod M)) - psi) := by
    rw [true', ← add_sub_assoc]; rfl
  rw [key, e]
  dsimp only
  rw [Ring.others, others, lock_add, lock_sum, sum_congr rfl fun i _ => lock_raw g p _ _ _ _ _ i, x, onVec_add']
  refine congrArg (_ - ·) (t.trans ?_)
  change 0 + onVec p.ring.hs.1.1 p.w.2.1 + onDig p.ring.hs.1.2.1 p.x.dg + onVec p.ring.hs.1.1 _ - onDig p.ring.hs.1.2.1 r.dg = _
  abel

/-- What the proof knows of a stored attempt, whatever the hidden values are. -/
structure Known (g : Ctx S) (p : Spot S) : Prop where
  star : p.ring.G.star ∈ honest p.ring.G.members
  vector : ∀ i, p.recs i ≠ none → p.ring.vector i = p.ring.G.vector
  fits : p.recs p.ring.G.star ≠ none → ∀ hs, Fits p.ring.G.holds g.s (Ring.total g { p.ring with hs := hs }).1 p.ring.G.vector
  true' : ∀ r rq c psi, p.recs p.ring.G.star = some ⟨r, rq, .locked c psi⟩ →
    p.x.psi = fun i => p.w.2.1 i + ((scale c g.s.1 i : ℤ) : ZMod M)
  balls : ∀ i, ∀ x ∈ p.recs i, ∀ c psi, x.step = .locked c psi → ∃ o, c = sampleInBall o
  apart : ∀ i i', ∀ x ∈ p.recs i, ∀ x' ∈ p.recs i', x.rq = x'.rq → x.req = x'.req

theorem key_at (good : g.Good) (k : Known g p) {r rq c psi} (e : p.recs p.ring.G.star = some ⟨r, rq, .locked c psi⟩) (u) :
    (p.at' u).key g = p.x.sent p.ring.G.star + (lock p.ring.G.vector rq r.dg c psi p.ring.G.outside p.x.outside +
      ∑ i ∈ (honest p.ring.G.members).erase p.ring.G.star, p.piece p.ring.G.vector rq r.dg c psi i (u.1.2 i, (u.2.2 i).2)) -
      (onVec u.1.1.1 (p.x.psi - psi) + (onDig u.1.1.2.1 p.x.dg - onDig u.1.1.2.1 r.dg)) := by
  have v := k.vector _ (by rw [e]; nofun)
  have := key_eq (p := p.at' u) good e (v ▸ k.fits (by rw [e]; nofun) u.1) (k.true' _ _ _ _ e)
  rw [← v]; exact this
theorem key_done (good : g.Good) (k : Known g p) {r rq c} (d : Done p.ring.G p.x p.recs r rq c) (hd : r.dg = p.x.dg) :
    p.key g = ∑ i ∈ honest p.ring.G.members, p.x.sent i + lock p.ring.G.vector rq r.dg c p.x.psi p.ring.G.outside p.x.outside := by
  have s : ∑ i ∈ (honest p.ring.G.members).erase p.ring.G.star,
      p.piece p.ring.G.vector rq r.dg c p.x.psi i (p.ring.hs.2 i, (p.ht.2 i).2) =
      ∑ i ∈ (honest p.ring.G.members).erase p.ring.G.star, p.x.sent i := sum_congr rfl fun i hi => by
    have e := d i (mem_of_mem_erase hi)
    rw [piece, e, k.vector i (by rw [e]; nofun)]
    exact sub_add_cancel ..
  have z (Δ : Vec 5 K) : onVec Δ 0 = 0 := by
    have := onVec_sub' Δ 0 0
    rwa [sub_self, sub_self] at this
  refine (key_at good k (d _ k.star) (p.ring.hs, p.ht)).trans ?_
  rw [s, ← hd, sub_self, sub_self, z, add_zero, sub_zero, ← add_sum_erase _ _ k.star]
  abel
/-- A shift of one member's share and mask. -/
def lift (i : Party S) (a : SetShare) (b : K) : SetHid S × TryHid S := ((0, Pi.single i a), (0, 0, 0), Pi.single i (0, b))
theorem key_lift (good : g.Good) (k : Known g p) {r rq c psi} (e : p.recs p.ring.G.star = some ⟨r, rq, .locked c psi⟩) {i}
    (hi : i ∈ (honest p.ring.G.members).erase p.ring.G.star) (a b) {z : K}
    (h : ∀ y : SetShare × K, p.piece p.ring.G.vector rq r.dg c psi i (y.1 + a, y.2 + b) = p.piece p.ring.G.vector rq r.dg c psi i y + z)
    (u) : (p.at' (u + lift i a b)).key g = (p.at' u).key g + z := by
  have t : (u + lift i a b).1.1 = u.1.1 := add_zero _
  rw [key_at good k e, key_at good k e, t, sum_moved hi (p.piece p.ring.G.vector rq r.dg c psi)
    (f := fun l => (u.1.2 l, (u.2.2 l).2)) (z := z) (fun l hl => ?_) ?_]
  · abel
  · simp only [lift, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
    exact h (u.1.2 i, (u.2.2 i).2)
  · simp only [lift, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
theorem key_keys (good : g.Good) (k : Known g p) {r rq c psi} (e : p.recs p.ring.G.star = some ⟨r, rq, .locked c psi⟩)
    (Δ : Vec 5 K) (Δ' : Fin 27 → K) (u : SetHid S × TryHid S) : (p.at' (u + (((Δ, Δ', 0), 0), 0))).key g =
      (p.at' u).key g - (onVec Δ (p.x.psi - psi) + (onDig Δ' p.x.dg - onDig Δ' r.dg)) := by
  rw [key_at good k e, key_at good k e]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, onVec_add, onDig_add]
  abel

theorem rare_of (e : K → SetHid S × TryHid S) {c : ZMod M} (hc : c ≠ 0)
    (hf : ∀ u δ, (p.at' (u + e δ)).key g = (p.at' u).key g + c • δ) (κ : K) :
    mean (unif (SetHid S × TryHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ :=
  mean_moved (fun u => (p.at' u).key g) e hc hf κ
theorem key_rare (good : g.Good) (k : Known g p) (shut : ∀ r rq c, Done p.ring.G p.x p.recs r rq c → r.dg ≠ p.x.dg) (κ : K) :
    mean (unif (SetHid S × TryHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have plain (h : ∀ u, (p.at' u).key g = u.2.1.1) :
      mean (unif (SetHid S × TryHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
    simp only [h]
    exact mean_meets (fun u : SetHid S × TryHid S => u.2.1.1) (fun u b => (u.1, (b, u.2.1.2), u.2.2)) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun u => u.2.1.1) (fun _ _ _ h => h) κ
  rcases e : p.recs p.ring.G.star with _ | ⟨r, rq, _ | _ | ⟨c, psi⟩⟩
  · exact plain fun u => by simp only [key, e]
  · exact plain fun u => by simp only [key, e]
  · exact plain fun u => by simp only [key, e]
  by_cases hv : psi = p.x.psi
  swap
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hv
    refine rare_of (fun δ => (((Pi.single l δ, 0, 0), 0), 0)) (sub_ne_zero.2 hl) (fun u δ => ?_) κ
    rw [key_keys good k e, onVec_single, onDig_zero, onDig_zero, sub_self, add_zero, Pi.sub_apply, sub_eq_add_neg, ← neg_smul, neg_sub]
  by_cases hd : r.dg = p.x.dg
  swap
  · obtain ⟨l, hl⟩ := words_differ hd
    refine rare_of (fun δ => (((0, Pi.single l δ, 0), 0), 0)) hl (fun u δ => ?_) κ
    rw [key_keys good k e, onVec_zero, onDig_single, onDig_single, zero_add, sub_eq_add_neg, neg_sub, sub_smul]
  obtain ⟨i, hi, ne⟩ : ∃ i ∈ honest p.ring.G.members, p.recs i ≠ some ⟨r, rq, .locked c psi⟩ := by
    by_contra n
    push Not at n
    exact shut r rq c (fun i hi => (n i hi).trans (by rw [hv])) hd
  have hi' : i ∈ (honest p.ring.G.members).erase p.ring.G.star := mem_erase.2 ⟨fun x => ne (x ▸ e), hi⟩
  have free (h : ∀ y : SetShare × K, p.piece p.ring.G.vector rq r.dg c psi i y = y.2 + side p.ring.G.vector rq r.dg c psi y.1) :
      mean (unif (SetHid S × TryHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ :=
    rare_of (fun δ => lift i 0 δ) one_ne_zero (fun u δ => key_lift good k e hi' _ _
      (fun y => by rw [h, h, one_smul, add_zero, add_right_comm]) u) κ
  rcases e' : p.recs i with _ | ⟨r', rq', _ | _ | ⟨c', psi'⟩⟩
  iterate 3 exact free fun y => by rw [piece, e']
  have moved (a : SetShare) (y : SetShare × K) : p.piece p.ring.G.vector rq r.dg c psi i (y.1 + a, y.2 + 0) =
      p.piece p.ring.G.vector rq r.dg c psi i y +
        (side p.ring.G.vector rq r.dg c psi a - side p.ring.G.vector rq' r'.dg c' psi' a) := by
    rw [piece, piece, e', k.vector i (by rw [e']; nofun)]
    dsimp only
    rw [side_add, side_add]
    exact regroup ..
  by_cases h1 : rq = rq'
  swap
  · obtain ⟨l, hl⟩ := words_differ h1
    refine rare_of (fun δ => lift i (0, Pi.single l δ, 0) 0) hl (fun u δ => key_lift good k e hi' _ _ (fun y => ?_) u) κ
    rw [moved, side_request, side_request, sub_smul]
  by_cases h2 : c = c'
  swap
  · obtain ⟨l, hl⟩ := challenges_differ (k.balls _ _ e _ _ rfl) (k.balls _ _ e' _ _ rfl) h2
    refine rare_of (fun δ => lift i (0, 0, 0, Pi.single l δ, 0) 0) (c := (if p.ring.G.vector.isSome then -1 else 1) *
      ((c l - c' l : ℤ) : ZMod M)) (mul_ne_zero (by split_ifs <;> simp) hl) (fun u δ => key_lift good k e hi' _ _ (fun y => ?_) u) κ
    rw [moved, side_mac, side_mac, ← sub_smul]
    congr 2
    split_ifs <;> push_cast <;> ring
  have h3 : r' = r := k.apart _ _ _ e' _ e h1.symm
  subst h1 h2 h3
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (show psi' ≠ psi from fun x => ne (x ▸ e'))
  refine rare_of (fun δ => lift i ((Pi.single l δ, 0), 0) 0) (sub_ne_zero.2 hl)
    (fun u δ => key_lift good k e hi' _ _ (fun y => ?_) u) κ
  rw [moved, side_psi]
  change _ + (onVec (Pi.single l δ) psi' - onVec (Pi.single l δ) psi) = _
  rw [onVec_single, onVec_single, sub_smul]
end Spot
end DealtWrap.Protocol
