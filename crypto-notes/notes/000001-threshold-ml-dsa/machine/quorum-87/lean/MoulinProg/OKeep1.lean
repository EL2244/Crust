import MoulinProg.SFrame
/-! Entries of phases, and what stays when other places are written. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {U : Setup} {P : SP} {V I : List Nat} {t : Nat} {φ : RPhase} {pub pub' sx sx' : Vec}

/-- The entry at e holds the items I with their nonces and kits. -/
structure Ent (U : Setup) (P : SP) (V I : List Nat) (pub : Vec) (e : Nat) : Prop where
  at' : 18688 ≤ e ∧ e + 256 ≤ 26880 ∧ 108800 ≤ pub.size ∧ Bnd pub 256
  set : rd pub (e + 2) = (nonces I).length ∧ rd pub (e + 3) = phNo I ∧ Has pub (e + 8) (I.flatMap (Moulin.le 2)) ∧
    Has pub (e + 24) (nonces I) ∧ Has pub (e + 28) (kitsOf V I)
  shape : Shape I ∧ 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 3 ∧ (kitsOf V I).length = (nonces I).length ∧ (kitsOf V I).Nodup
  small : (∀ a ∈ nonces I, a < P.hd.K) ∧ (∀ u ∈ kitsOf V I, u < (U.par P.hd).T) ∧ phNo I < 24
/-- The places of nonce a, kit u and the uniform values of phase number n. -/
def inAtt (K a z : Nat) : Prop := (69632 + 35904 * a ≤ z ∧ z < 71680 + 35904 * a) ∨ (38912 + 35904 * K + 15360 * a ≤ z ∧ z < 46080 + 35904 * K + 15360 * a)
def inKit (R : Par) (u z : Nat) : Prop := kitAt R + 1968 * u ≤ z ∧ z < kitAt R + 1968 * (u + 1)
def inExt (R : Par) (n z : Nat) : Prop := extAt R + 8 * xs R * n ≤ z ∧ z < extAt R + 8 * xs R * (n + 1)
/-- Only the nonces as, the kits ts, the values of the phase numbers ns and the places from lo to hi have changed. -/
def Rests (R : Par) (as ts ns : List Nat) (lo hi : Nat) (sx sx' : Vec) : Prop := sx'.size = sx.size ∧ Bnd sx' 256 ∧
  ∀ z, (∀ a ∈ as, ¬ inAtt R.K a z) → (∀ u ∈ ts, ¬ inKit R u z) → (∀ n ∈ ns, ¬ inExt R n z) → z < lo ∨ hi ≤ z → rd sx' z = rd sx z
theorem holders_le {R : Par} (ok : R.Ok) : R.S.length ≤ 128 := by
  have := List.Nodup.length_le_of_subset (show R.S.Nodup from ok.S_sorted.imp fun x => Fin.ne_of_lt x)
    (l₂ := (List.finRange 256).filter (·.val < 128)) fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, by simpa using ok.S_old x hx⟩
  rwa [show ((List.finRange 256).filter (·.val < 128)).length = 128 by decide +kernel] at this
theorem batch_places {R : Par} (ok : R.Ok) (hb : R.kind = .batch) : R.K ≤ 32 ∧ R.T = 80 ∧ kitAt R = 38912 + 51264 * R.K ∧
    extAt R = 196352 + 51264 * R.K ∧ outEnd R = extAt R + 8 * xs R * 24 + 110592 ∧ xs R ≤ 7690 ∧ outEnd R < 2 ^ 22 := by
  have k := K_le ok hb
  have e0 : R.T = 80 := rfl
  have e1 : kitAt R = 38912 + 51264 * R.K := by unfold kitAt outP outQ; rw [hb]; dsimp only; omega
  have e2 : extAt R = 196352 + 51264 * R.K := by unfold extAt; rw [e1, e0]; omega
  have e3 : outEnd R = extAt R + 8 * xs R * 24 + 110592 := by
    unfold outEnd nExt nPh xs; rw [if_pos hb]; first | done | omega
  have e4 : xs R ≤ 7690 := by unfold xs; omega
  exact ⟨k, e0, e1, e2, e3, e4, by omega⟩
theorem Rests.stay {as ts ns : List Nat} {lo hi : Nat} (h : Rests (U.par P.hd) as ts ns lo hi sx sx') (ok : (U.par P.hd).Ok) (hb : P.hd.kind = .batch)
    (ha : ∀ a ∈ as, a < P.hd.K) (ht : ∀ u ∈ ts, u < (U.par P.hd).T) (hn : ∀ n ∈ ns, n < 24) (hl : outEnd (U.par P.hd) - 110592 ≤ lo) :
    (∀ a, a < P.hd.K → a ∉ as → Att P a sx 0 → Att P a sx' 0) ∧ (∀ u, u < (U.par P.hd).T → u ∉ ts → NonceKit U P u sx 0 → NonceKit U P u sx' 0) ∧
    (∀ n, n < 24 → n ∉ ns → Ext U P n sx 0 → Ext U P n sx' 0) ∧
    ∀ z, outEnd (U.par P.hd) - 110592 ≤ z → z < lo ∨ hi ≤ z → rd sx' z = rd sx z := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := batch_places ok hb
  obtain ⟨s, -, e⟩ := h
  have eK : (U.par P.hd).K = P.hd.K := rfl
  have eX : extAt (U.par P.hd) = kitAt (U.par P.hd) + 1968 * (U.par P.hd).T := rfl
  simp only [inAtt, inKit, inExt] at e
  unfold Att NonceKit Ext
  rw [eK] at b1 b3 b4 e
  generalize (U.par P.hd).T = T at *
  generalize kitAt (U.par P.hd) = a0 at *
  generalize extAt (U.par P.hd) = x0 at *
  generalize outEnd (U.par P.hd) = o0 at *
  have m1 : ∀ n m, n < m → 8 * xs (U.par P.hd) * (n + 1) ≤ 8 * xs (U.par P.hd) * m := fun n m g => Nat.mul_le_mul_left _ g
  have m2 : ∀ n, 8 * xs (U.par P.hd) * (n + 1) = 8 * xs (U.par P.hd) * n + 8 * xs (U.par P.hd) := fun n => Nat.mul_succ ..
  refine ⟨fun a h1 h2 g => ⟨g.1.keep s fun z z1 z2 => ?_, g.2.keep s fun z z1 z2 => ?_⟩, fun u h1 h2 g => g.keep s fun z z1 z2 => ?_,
    fun n h1 h2 g => g.keep s fun z z1 z2 => ?_, fun z z1 z2 => ?_⟩
  · refine e z (fun b hb' => ?_) (fun u _ => by omega) (fun n _ => by omega) (by omega)
    have := ha b hb'; have : b ≠ a := fun c => h2 (c ▸ hb'); omega
  · refine e z (fun b hb' => ?_) (fun u _ => by omega) (fun n _ => by omega) (by omega)
    have := ha b hb'; have : b ≠ a := fun c => h2 (c ▸ hb'); omega
  · refine e z (fun b hb' => by have := ha b hb'; omega) (fun v hv => ?_) (fun n _ => by omega) (by omega)
    have : v ≠ u := fun c => h2 (c ▸ hv); omega
  · have := m1 n _ h1
    have := m2 n
    refine e z (fun b hb' => by have := ha b hb'; omega) (fun v hv => by have := ht v hv; omega) (fun m hm => ?_) (by omega)
    have ne : m ≠ n := fun c => h2 (c ▸ hm)
    rcases Nat.lt_or_gt_of_ne ne with c | c
    · have := m1 m n c; omega
    · have := m1 n m c; omega
  · exact e z (fun b hb' => by have := ha b hb'; omega) (fun v hv => by have := ht v hv; omega)
      (fun m hm => by have := m1 m _ (hn m hm); omega) z2
theorem length_chals (L : List (Sig.NP Int)) : (L.flatMap encChal).length = 256 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [encChal, tab]; omega
theorem length_codes (l : List Nat) : (l.flatMap (Moulin.le 2)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, length_le]; omega
theorem length_nonces (l : List Nat) : (nonces l).length = l.length - 1 := by simp [nonces]
theorem length_kits (V l : List Nat) : (kitsOf V l).length ≤ (nonces l).length := by rw [kitsOf, List.length_take]; omega
theorem PhaseAt.keep (h : PhaseAt V t φ pub) (hI : Shape φ.I) (hs : pub'.size = pub.size)
    (e : ∀ z, (entry t ≤ z ∧ z < entry t + 256) ∨ (data t ≤ z ∧ z < data t + 2048) → rd pub' z = rd pub z) : PhaseAt V t φ pub' := by
  have y : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have n1 := length_nonces φ.I
  have n2 := length_kits V φ.I
  have n3 := length_codes φ.I
  have n4 := hI.2.2.1
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.set
  refine ⟨(e _ (.inl (by omega))).trans h.over, ⟨(e _ (.inl (by omega))).trans s1, (e _ (.inl (by omega))).trans s2,
    s3.keep hs fun z _ _ => e z (.inl (by omega)), s4.keep hs fun z _ _ => e z (.inl (by omega)), s5.keep hs fun z _ _ => e z (.inl (by omega))⟩,
    fun c => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.live c
  refine ⟨(e _ (.inl (by omega))).trans a1, a2.keep hs fun z _ h2 => e z (.inl (by rw [y] at h2; omega)),
    a3.keep hs fun z _ h2 => e z (.inl (by rw [y] at h2; omega)), fun r => ⟨(a4 r).1, (a4 r).2.1.keep hs fun z _ h2 => e z (.inr ?_), (a4 r).2.2⟩,
    fun r => ⟨(a5 r).1, (a5 r).2.keep hs fun z _ h2 => e z (.inr ?_)⟩, fun r => ⟨(a6 r).1, (a6 r).2.1.keep hs fun z _ h2 => e z (.inl (by rw [(a6 r).1] at h2; omega)),
      (a6 r).2.2.keep hs fun z _ h2 => e z (.inr (by rw [y] at h2; omega))⟩⟩
  · have := (a4 r).1
    rw [length_chals] at h2; omega
  · have := (a4 (by omega)).1
    rw [length_body, (a5 r).1.1, (a5 r).1.2, lenP] at h2
    dsimp only at h2; omega
theorem Apart.count {K v : Nat} {un : List Nat} {ph : List RPhase} (h : Apart K v un ph) : ph.length ≤ min 24 (v / 3) := by
  have nd : (ph.map fun φ => phNo φ.I).Nodup := List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j hi hj g =>
    (h.two i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) (Nat.ne_of_lt g)).1)
  have := nd.length_le_of_subset (l₂ := List.range (min 24 (v / 3))) fun x hx => by
    obtain ⟨φ, m, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h.shape φ m).2.1
  rwa [List.length_map, List.length_range] at this
theorem Shown.count (h : Shown U P V pub) (hK : P.hd.K ≤ 32) : V.length ≤ (U.par P.hd).T ∧ rd pub 8747 ≤ 24 ∧ V.length ≤ 80 := by
  have a := List.Nodup.length_le_of_subset (show V.Nodup from h.valid.2.1.imp fun x => Nat.ne_of_lt x) (l₂ := List.range (U.par P.hd).T)
    fun x hx => List.mem_range.2 (h.valid.2.2 x hx)
  rw [List.length_range] at a
  have b : (U.par P.hd).T ≤ 80 := nKit_le
  have c := h.apart.count
  rw [h.phases.1] at c
  exact ⟨a, by omega, by omega⟩
/-- The places of phase t. -/
theorem Shown.place (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hs : 108800 ≤ pub.size ∧ Bnd pub 256) (hφ : P.phases[t]? = some φ) :
    t < rd pub 8747 ∧ t < 24 ∧ 1 ≤ φ.r ∧ φ.r ≤ 3 ∧ Ent U P V φ.I pub (entry t) := by
  obtain ⟨c1, c2, c3⟩ := h.count hK
  have l : t < P.phases.length := (List.getElem?_eq_some_iff.1 hφ).1
  rw [h.phases.1] at l
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := h.apart.shape φ (List.mem_of_getElem? hφ)
  have n1 := length_nonces φ.I
  have n2 := s1.2.1
  have n3 := s1.2.2.1
  have sub : (kitsOf V φ.I).Sublist V := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  refine ⟨l, by omega, s4, s5, ⟨by unfold entry; omega, by unfold entry; omega, hs⟩, (h.phases.2 t φ hφ).set,
    ⟨s1, by omega, by omega, by rw [kitsOf, List.length_take, List.length_drop]; omega,
      (h.valid.2.1.sublist sub).imp fun x => Nat.ne_of_lt x⟩, s3, fun u hu => h.valid.2.2 u (sub.subset hu), by omega⟩
theorem Ent.keep {e : Nat} (h : Ent U P V I pub e) (hs : pub'.size = pub.size ∧ Bnd pub' 256) (g : ∀ z, e + 2 ≤ z → z < e + 32 → rd pub' z = rd pub z) :
    Ent U P V I pub' e := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.set
  have n1 := length_nonces I
  have n2 := length_codes I
  have n3 := h.shape.1.2.2.1
  have n4 := h.shape.2.2.2.1
  exact ⟨⟨h.at'.1, h.at'.2.1, hs.1 ▸ h.at'.2.2.1, hs.2⟩, ⟨(g _ (by omega) (by omega)).trans s1, (g _ (by omega) (by omega)).trans s2,
    s3.keep hs.1 fun z _ _ => g z (by omega) (by omega), s4.keep hs.1 fun z _ _ => g z (by omega) (by omega),
    s5.keep hs.1 fun z _ _ => g z (by omega) (by omega)⟩, h.shape, h.small⟩
theorem Shown.idx (h : Shown U P V pub) (e : ∀ z, 18560 ≤ z → z < 18584 → rd pub' z = rd pub z) :
    (∀ t φ, P.phases[t]? = some φ → rd pub' (18560 + phNo φ.I) = t + 1) ∧ ∀ n, n < 24 → rd pub' (18560 + n) = 0 ∨ ∃ φ ∈ P.phases, phNo φ.I = n := by
  refine ⟨fun t φ g => ?_, fun n hn => ?_⟩
  · have := (h.apart.shape φ (List.mem_of_getElem? g)).2.1
    rw [e _ (by omega) (by omega)]; exact h.index.1 t φ g
  · rw [e _ (by omega) (by omega)]; exact h.index.2 n hn
theorem Shown.keep (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hs : pub'.size = pub.size) (e : ∀ z, z < 108800 → rd pub' z = rd pub z) : Shown U P V pub' := by
  obtain ⟨c1, c2, c3⟩ := h.count hK
  refine ⟨⟨h.valid.1.keep hs fun z _ _ => e z (by omega), h.valid.2⟩, fun c hc => (e _ (by omega)).trans (h.codes c hc),
    ⟨h.phases.1.trans (e _ (by omega)).symm, fun t φ hφ => ?_⟩, h.apart, h.idx fun z _ _ => e z (by omega)⟩
  have l : t < P.phases.length := (List.getElem?_eq_some_iff.1 hφ).1
  rw [h.phases.1] at l
  exact (h.phases.2 t φ hφ).keep (h.apart.shape φ (List.mem_of_getElem? hφ)).1 hs fun z hz => e z (by unfold entry data at hz; omega)
theorem Shown.other {Q : SP} (h : Shown U P V pub) (e : Q.hd = P.hd ∧ Q.unused = P.unused ∧ Q.phases = P.phases) : Shown U Q V pub := by
  cases P; cases Q
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨h.1, h.2, h.3, h.4, h.5⟩
end Threshold.JPf
