import GyreHelped.Engine.Proof.Bare.KernelJoint
/-! # The joint run keeps its invariant

Each step changes the records of one nonce alike on both sides, or opens a nonce on both sides, and writes pads and values of
`G` only at numbers that exist. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

theorem putAt_ne_none {D β : Type} {t : D → Option β} {k d : D} {v : β} (h : putAt t k v d ≠ none) : d = k ∨ t d ≠ none := by
  by_cases e : d = k
  · exact .inl e
  · rw [putAt_ne _ e] at h; exact .inr h

theorem set_of_getElem? {α : Type} {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) : l.set n x = l := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hl

section Keep
variable {L : LockField} {N T : ℕ} {u u' : Joint ν L N}

/-- A name with a number has a record on both sides. -/
theorem Inv.recs (hu : Inv T u) {name : ν} {n : ℕ} (hi : u.1.idx name = some n) :
    ∃ hd r, u.1.handed[n]? = some hd ∧ hd.name = name ∧ u.2.nonces[n]? = some r := by
  obtain ⟨hd, hh, hn⟩ := Late.idx_spec hi
  exact ⟨hd, _, hh, hn, List.getElem?_eq_getElem (hu.len ▸ Late.idx_lt hi)⟩

/-- A step that changes the records of one nonce alike and writes pads and values of `G` at its number alone. -/
theorem Inv.set (hu : Inv T u) {n : ℕ} {hd' : Handed ν N} {r r' : NonceRec L N} (hr : u.2.nonces[n]? = some r)
    (e1 : u'.1.handed = u.1.handed.set n hd') (e2 : u'.2.nonces = u.2.nonces.set n r')
    (hs : hd'.d = r'.d ∧ hd'.S = r'.S ∧ hd'.msg1 = r'.msg1 ∧ hd'.e2 = r'.e2 ∧ r'.S.card = T)
    (p1 : ∀ d, u'.2.pads1 d ≠ none → d.1 = n ∨ u.2.pads1 d ≠ none)
    (p2 : ∀ d, u'.2.pads2 d ≠ none → d.1 = n ∨ u.2.pads2 d ≠ none)
    (p3 : ∀ d, u'.2.pads3 d ≠ none → d.1 = n ∨ u.2.pads3 d ≠ none)
    (pt : ∀ k, u'.2.table k ≠ none → k.1.1 = n ∨ u.2.table k ≠ none) : Inv T u' := by
  have hl : n < u.2.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  have hl' : u'.2.nonces.length = u.2.nonces.length := by rw [e2, List.length_set]
  refine ⟨by rw [e1, e2, List.length_set, List.length_set, hu.len], fun m h x hh hx => ?_, fun d hd => ?_, fun d hd => ?_,
    fun d hd => ?_, fun d hd => ?_⟩
  · rw [e1] at hh; rw [e2] at hx
    by_cases hm : n = m
    · subst hm
      rw [List.getElem?_set_self (hu.len ▸ hl)] at hh
      rw [List.getElem?_set_self hl] at hx
      cases hh; cases hx; exact hs
    · rw [List.getElem?_set_ne hm] at hh hx
      exact hu.same m h x hh hx
  · rw [hl']; exact (p1 d hd).elim (fun e => e ▸ hl) (hu.pads1 d)
  · rw [hl']; exact (p2 d hd).elim (fun e => e ▸ hl) (hu.pads2 d)
  · rw [hl']; exact (p3 d hd).elim (fun e => e ▸ hl) (hu.pads3 d)
  · rw [hl']; exact (pt d hd).elim (fun e => e ▸ hl) (hu.table d)

/-- A step that opens a nonce on both sides. -/
theorem Inv.append (hu : Inv T u) {hd : Handed ν N} {r : NonceRec L N} (e1 : u'.1.handed = u.1.handed ++ [hd])
    (e2 : u'.2.nonces = u.2.nonces ++ [r])
    (hs : hd.d = r.d ∧ hd.S = r.S ∧ hd.msg1 = r.msg1 ∧ hd.e2 = r.e2 ∧ r.S.card = T) (p1 : u'.2.pads1 = u.2.pads1)
    (p2 : u'.2.pads2 = u.2.pads2) (p3 : u'.2.pads3 = u.2.pads3) (pt : u'.2.table = u.2.table) : Inv T u' := by
  have hl : u.2.nonces.length < u'.2.nonces.length := by rw [e2]; simp
  refine ⟨by rw [e1, e2, List.length_append, List.length_append, hu.len]; rfl, fun m h x hh hx => ?_,
    fun d hd => (hu.pads1 d (p1 ▸ hd)).trans hl, fun d hd => (hu.pads2 d (p2 ▸ hd)).trans hl,
    fun d hd => (hu.pads3 d (p3 ▸ hd)).trans hl, fun d hd => (hu.table d (pt ▸ hd)).trans hl⟩
  rw [e1] at hh; rw [e2] at hx
  by_cases hm : m < u.2.nonces.length
  · rw [List.getElem?_append_left (hu.len ▸ hm)] at hh
    rw [List.getElem?_append_left hm] at hx
    exact hu.same m h x hh hx
  · rw [List.getElem?_append_right (by rw [hu.len]; omega)] at hh
    rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hh
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simpa using hs
end Keep

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq))

/-- **Each step of the joint run keeps the invariant**, whatever table round 3 reads first. -/
theorem inv_joint (x : (W H expandA).Q ⊕ Ask ν L N) {u : Joint ν L N} (hu : Inv T u) :
    ∀ y ∈ (jointHost H expandA L T a s C K key own x u).support, Inv T y.2 := by
  intro y hy
  rcases x with x | x
  · exact x.elim
  cases x with
  | keys named => rw [joint_keys, PMF.support_pure] at hy; cases hy; exact hu
  | handoff name d S named coord =>
    by_cases hS : S.card = T
    · cases hi : u.1.idx name with
      | some n => rw [joint_handoff_used (hi := hi), PMF.support_pure] at hy; cases hy; exact hu
      | none =>
        rw [joint_handoff (hi := hi) (hS := hS)] at hy
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
        obtain ⟨xi, -, w, -, e, -, share, -, rfl⟩ := hy
        exact hu.append rfl rfl ⟨rfl, rfl, rfl, rfl, hS⟩ rfl rfl rfl rfl
    · rw [joint_handoff_refused H expandA L T a s C K key own d S named coord hS, PMF.support_pure] at hy
      cases hy; exact hu
  | round1 name j msg =>
    cases hi : u.1.idx name with
    | none => rw [joint_round1_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hu
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
      by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
      · rw [joint_round1 (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.mem_support_map_iff] at hy
        obtain ⟨p, -, rfl⟩ := hy
        exact hu.set hr rfl rfl ⟨h1, h2, by rw [h3], h4, h5⟩ (fun d h => (putAt_ne_none h).imp_left fun e => by rw [e])
          (fun _ => .inr) (fun _ => .inr) (fun _ => .inr)
      · rw [joint_round1_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hu
  | round2 name j e =>
    cases hi : u.1.idx name with
    | none => rw [joint_round2_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hu
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j ≠ none
      · rw [joint_round2_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hu
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        rw [joint_round2 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (hm := hm) (g := not_not.1 (not_or.1 g).2),
          PMF.mem_support_map_iff] at hy
        obtain ⟨p, -, rfl⟩ := hy
        exact hu.set hr rfl rfl ⟨h1, h2, h3, by rw [h4], h5⟩ (fun _ => .inr)
          (fun d h => (putAt_ne_none h).imp_left fun e => by rw [e]) (fun _ => .inr) (fun _ => .inr)
  | round3 name j psi psi' =>
    cases hi : u.1.idx name with
    | none => rw [joint_round3_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hu
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none
      · rw [joint_round3_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hu
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (not_or.1 (not_or.1 g).2).1
        have hv := not_not.1 (not_or.1 (not_or.1 g).2).2
        by_cases hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')
        · rw [joint_round3 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (he' := h4 ▸ he) (hm := hm) (he := he)
            (hv := hv) (hp := hp)] at hy
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
          obtain ⟨g, -, v, -, p, -, rfl⟩ := hy
          exact hu.set hr (set_of_getElem? hh).symm rfl ⟨h1, h2, h3, h4, h5⟩ (fun _ => .inr) (fun _ => .inr)
            (fun d h => (putAt_ne_none h).imp_left fun e => by rw [e])
            (fun d h => (putAt_ne_none h).imp_left fun e => by rw [e])
        · rw [joint_round3_fail (hi := hi) (hh := hh) (hr := hr) (hm := hm) (he := he) (hv := hv) (hp := hp),
            PMF.support_pure] at hy
          cases hy
          exact hu.set hr (set_of_getElem? hh).symm rfl ⟨h1, h2, h3, h4, h5⟩ (fun _ => .inr) (fun _ => .inr)
            (fun _ => .inr) (fun _ => .inr)
  | oracle d j g =>
    obtain ⟨name, b⟩ := d
    cases h : u.1.table ((name, b), j, g) with
    | some v => rw [joint_oracle_own (h := h), PMF.support_pure] at hy; cases hy; exact hu
    | none =>
      cases hi : u.1.idx name with
      | none =>
        rw [joint_oracle_new (h := h) (hi := hi), PMF.mem_support_map_iff] at hy
        obtain ⟨v, -, rfl⟩ := hy
        exact ⟨hu.len, hu.same, hu.pads1, hu.pads2, hu.pads3, hu.table⟩
      | some n =>
        obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
        rw [joint_oracle_num (h := h) (hi := hi), PMF.mem_support_map_iff] at hy
        obtain ⟨v, -, rfl⟩ := hy
        exact hu.set hr (set_of_getElem? hh).symm (set_of_getElem? hr).symm (hu.same n hd r hh hr) (fun _ => .inr)
          (fun _ => .inr) (fun _ => .inr) (fun d h => (putAt_ne_none h).imp_left fun e => by rw [e])

/-- The joint run starts in the invariant. -/
theorem inv_start (tab : Table ν L N) : Inv T ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) :=
  ⟨rfl, fun _ _ _ h => by simp at h, fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
    fun _ h => absurd rfl h⟩
end Step
end GyreHelped.Engine.Bare
