import GyreHelped.Engine.Proof.Bare.KernelRounds
import GyreHelped.Proof.Layer.Kernel
/-! # The bare layer's run is the middle run

The shared step at every ask, on the states that the joint run reaches, gives the same for whole runs. A message is signed in
the bare layer exactly when it is signed in the signing layer. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

/-- What the joint run keeps beside `Inv`: only honest signers of a nonce have sent its round 1, and no name has two
nonces. -/
structure Kept {L : LockField} {N : ℕ} (C : Finset (Fin N)) (u : Joint ν L N) : Prop where
  (sent : ∀ r ∈ u.2.nonces, ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C)
  (names : (u.1.handed.map Handed.name).Nodup)

theorem names_set {N : ℕ} {l : List (Handed ν N)} {n : ℕ} {hd hd' : Handed ν N} (hh : l[n]? = some hd)
    (hn : hd'.name = hd.name) : (l.set n hd').map Handed.name = l.map Handed.name := by
  rw [List.map_set, hn]
  exact set_of_getElem? (by rw [List.getElem?_map, hh]; rfl)

theorem Kept.set {L : LockField} {N : ℕ} {C : Finset (Fin N)} {u u' : Joint ν L N} (h : Kept C u) {n : ℕ}
    {r' : NonceRec L N} (e1 : u'.1.handed.map Handed.name = u.1.handed.map Handed.name)
    (e : u'.2.nonces = u.2.nonces.set n r') (hr : ∀ j, r'.msg1 j ≠ none → j ∈ r'.S \ C) : Kept C u' := by
  refine ⟨fun x hx => ?_, e1 ▸ h.names⟩
  rw [e] at hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  exacts [h.sent x hx, hr]

section Run
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  {C P : Finset (Fin N)} (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- Each step of the joint run keeps round 1 to honest signers and names distinct. -/
theorem kept_joint (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (x : (W H expandA).Q ⊕ Ask ν L N) {u : Joint ν L N} (hu : Inv T u) (hs : Kept C u) :
    ∀ y ∈ (jointHost H expandA L T a s C K key own x u).support, Kept C y.2 := by
  intro y hy
  rcases x with x | x
  · exact x.elim
  cases x with
  | keys named => rw [joint_keys, PMF.support_pure] at hy; cases hy; exact hs
  | handoff name d S named coord =>
    by_cases hS : S.card = T
    · cases hi : u.1.idx name with
      | some n => rw [joint_handoff_used (hi := hi), PMF.support_pure] at hy; cases hy; exact hs
      | none =>
        rw [joint_handoff (hi := hi) (hS := hS)] at hy
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
        obtain ⟨xi, -, w, -, e, -, share, -, rfl⟩ := hy
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact hs.sent x hx
          · rw [List.mem_singleton.1 hx]; exact fun _ h => absurd rfl h
        · have hn : name ∉ u.1.handed.map Handed.name := fun h => by
            obtain ⟨hd, hm, e⟩ := List.mem_map.1 h
            simpa [e] using List.findIdx?_eq_none_iff.1 hi hd hm
          simpa [List.nodup_append, hs.names] using fun hd hm e => hn (List.mem_map.2 ⟨hd, hm, e⟩)
    · rw [joint_handoff_refused H expandA L T a s C K key own d S named coord hS, PMF.support_pure] at hy
      cases hy; exact hs
  | round1 name j msg =>
    cases hi : u.1.idx name with
    | none => rw [joint_round1_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hs
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
      · rw [joint_round1 (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.mem_support_map_iff] at hy
        obtain ⟨p, -, rfl⟩ := hy
        refine hs.set (names_set hh rfl) rfl fun i hi' => ?_
        by_cases e : i = j
        · subst e; exact mem_sdiff.2 ⟨g.1, g.2.1⟩
        · exact hs.sent r (List.mem_of_getElem? hr) i (by simpa [update_of_ne e] using hi')
      · rw [joint_round1_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hs
  | round2 name j e =>
    cases hi : u.1.idx name with
    | none => rw [joint_round2_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hs
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j ≠ none
      · rw [joint_round2_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hs
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        rw [joint_round2 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (hm := hm) (g := not_not.1 (not_or.1 g).2),
          PMF.mem_support_map_iff] at hy
        obtain ⟨p, -, rfl⟩ := hy
        exact hs.set (names_set hh rfl) rfl (hs.sent r (List.mem_of_getElem? hr))
  | round3 name j psi psi' =>
    cases hi : u.1.idx name with
    | none => rw [joint_round3_none (hi := hi), PMF.support_pure] at hy; cases hy; exact hs
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none
      · rw [joint_round3_refused (hi := hi) (hh := hh) (hr := hr) (g := g), PMF.support_pure] at hy; cases hy; exact hs
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (not_or.1 (not_or.1 g).2).1
        have hv := not_not.1 (not_or.1 (not_or.1 g).2).2
        by_cases hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')
        · rw [joint_round3 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (he' := h4 ▸ he) (hm := hm) (he := he)
            (hv := hv) (hp := hp)] at hy
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
          obtain ⟨g, -, v, -, p, -, rfl⟩ := hy
          exact hs.set rfl rfl (hs.sent r (List.mem_of_getElem? hr))
        · rw [joint_round3_fail (hi := hi) (hh := hh) (hr := hr) (hm := hm) (he := he) (hv := hv) (hp := hp),
            PMF.support_pure] at hy
          cases hy
          exact hs.set rfl rfl (hs.sent r (List.mem_of_getElem? hr))
  | oracle d j g =>
    obtain ⟨name, b⟩ := d
    cases h : u.1.table ((name, b), j, g) with
    | some v => rw [joint_oracle_own (h := h), PMF.support_pure] at hy; cases hy; exact hs
    | none =>
      cases hi : u.1.idx name with
      | none =>
        rw [joint_oracle_new (h := h) (hi := hi), PMF.mem_support_map_iff] at hy
        obtain ⟨v, -, rfl⟩ := hy
        exact ⟨hs.sent, hs.names⟩
      | some n =>
        rw [joint_oracle_num (h := h) (hi := hi), PMF.mem_support_map_iff] at hy
        obtain ⟨v, -, rfl⟩ := hy
        exact ⟨hs.sent, hs.names⟩

theorem kept_start (C : Finset (Fin N)) (tab : Table ν L N) : Kept C ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) :=
  ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

/-- Every run of the joint host keeps both invariants. -/
theorem inv_run (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) {α : Type}
    (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α) {u : Joint ν L N} (hu : Inv T u)
    (hs : Kept C u) : ∀ y ∈ (lawWith (jointHost H expandA L T a s C K key own) p u).support, Inv T y.2 ∧ Kept C y.2 :=
  lawWith_inv (Inv := fun t => Inv T t ∧ Kept C t) (fun x _ h r hr => ⟨inv_joint H expandA L T a s C K key own x h.1 r hr,
    kept_joint H expandA L T a s K key own x h.1 h.2 r hr⟩) p ⟨hu, hs⟩

section Kernel
variable (hN : N < q) (hCP : C ⊆ P) (hPT : P.card < T) (hfit : Layer.KeysFit L T a s K key)
include hN hCP hPT hfit

/-- **The shared step**, at every ask. -/
theorem kernel_step (x : (W H expandA).Q ⊕ Ask ν L N) {u : Joint ν L N} (hu : Inv T u) (hs : Kept C u) :
    bareHost H expandA L T a s C P x (toBare H L a s C P K key u) =
      (midHost H expandA L T a s C K key x u).map fun r => (r.1, toBare H L a s C P K key r.2) := by
  rcases x with x | x
  · exact x.elim
  cases x with
  | keys named => exact step_keys H expandA L T a s K key named
  | handoff name d S named coord => exact step_handoff H expandA L T a s K key hCP hPT hu name d S named coord
  | round1 name j msg => exact step_round1 H expandA L T a s K key hCP hPT hu name j msg
  | round2 name j e =>
    exact step_round2 H expandA L T a s K key hN hCP hPT hfit hu name j e
      fun _ r h => hs.sent r (List.mem_of_getElem? (Joint.at_some.1 h).2) j
  | round3 name j psi psi' =>
    exact step_round3 H expandA L T a s K key hN hCP hPT hfit hu name j psi psi'
      fun _ r h => hs.sent r (List.mem_of_getElem? (Joint.at_some.1 h).2) j
  | oracle d j g => exact step_oracle H expandA L T a s K key d j g

/-- **The bare layer's run is the middle run read through `toBare`.** -/
theorem kernel_run {α : Type} (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α)
    {u : Joint ν L N} (hu : Inv T u) (hs : Kept C u) :
    lawWith (bareHost H expandA L T a s C P) p (toBare H L a s C P K key u) =
      (lawWith (midHost H expandA L T a s C K key) p u).map fun r => (r.1, toBare H L a s C P K key r.2) := by
  have e := Layer.lawWith_kernel (h := bareHost H expandA L T a s C P) (h' := midHost H expandA L T a s C K key)
    (fun t => PMF.pure (toBare H L a s C P K key t)) (fun t => Inv T t ∧ Kept C t)
    (fun x t ht r hr => ⟨inv_joint H expandA L T a s C K key _ x ht.1 r hr,
      kept_joint H expandA L T a s K key _ x ht.1 ht.2 r hr⟩)
    (fun x t ht => by
      rw [PMF.pure_bind, kernel_step H expandA L T a s K key hN hCP hPT hfit x ht.1 ht.2]
      simp only [PMF.pure_map]
      rfl) p ⟨hu, hs⟩
  rw [PMF.pure_bind] at e
  rw [e]
  simp only [PMF.pure_map]
  rfl
end Kernel

/-- A message is signed in the state that `toBare` reads exactly when it is signed in the signing layer. -/
theorem signed_toBare {u : Joint ν L N} (hu : Inv T u) (hs : Kept C u) (m : Bytes) :
    (toBare H L a s C P K key u).Signed C m ↔ u.2.Signed C m := by
  constructor
  · rintro ⟨name, r, hr, hall⟩
    rw [toBare_eq] at hr
    obtain ⟨⟨n, r'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨r', List.mem_of_getElem? (Joint.at_some.1 hf).2, hall⟩
  · rintro ⟨r, hr, hall⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hr
    have hn' : n < u.1.handed.length := hu.len ▸ hn
    have hi : u.1.idx u.1.handed[n].name = some n := by
      refine List.findIdx?_eq_some_iff_getElem.2 ⟨hn', by simp, fun m hm => ?_⟩
      have := (List.nodup_iff_injective_getElem.1 hs.names).ne
        (show (⟨m, by simp; omega⟩ : Fin _) ≠ ⟨n, by simpa using hn'⟩ from fun e => by simp at e; omega)
      simpa using this
    exact ⟨_, _, toBare_nonces H L a s C P K key (Joint.at_some.2 ⟨hi, List.getElem?_eq_getElem hn⟩), hall⟩

/-- The joint run starts at the bare layer's state after the keys. -/
theorem toBare_start (tab : Table ν L N) : toBare H L a s C P K key ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) =
    { (State.empty : State ν L N) with K := some K, table := tab } := by
  rw [toBare_eq]
  have e : joinTab (Late.idx (⟨[], tab⟩ : Late ν L N)) tab (Layer.State.empty : Layer.State L N).table = tab := by
    funext k; unfold joinTab; cases tab k <;> rfl
  rw [e]
  rfl
end Run
end GyreHelped.Engine.Bare
