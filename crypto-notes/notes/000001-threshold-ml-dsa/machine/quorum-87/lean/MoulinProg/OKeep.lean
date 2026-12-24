import MoulinProg.OKeep1
/-! Phases that move on, end, begin or return their nonces. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {U : Setup} {P : SP} {V I : List Nat} {t : Nat} {φ : RPhase} {pub pub' sx sx' : Vec}

theorem set_cases {ph : List RPhase} {φ' ψ : RPhase} {s : Nat} (h : (ph.set t φ')[s]? = some ψ) : (s = t ∧ ψ = φ') ∨ (s ≠ t ∧ ph[s]? = some ψ) := by
  by_cases c : t = s
  · subst c
    have l : t < ph.length := by have := (List.getElem?_eq_some_iff.1 h).1; rwa [List.length_set] at this
    rw [List.getElem?_set_self l] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne c] at h; exact .inr ⟨fun e => c e.symm, h⟩
theorem used_set {ph : List RPhase} {φ' : RPhase} (hφ : ph[t]? = some φ) (hI : φ'.I = φ.I) (c : Nat) :
    c ∈ (ph.set t φ').flatMap (·.I) ↔ c ∈ ph.flatMap (·.I) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨ψ, h1, h2⟩
    obtain ⟨s, hs⟩ := List.getElem?_of_mem h1
    rcases set_cases hs with ⟨_, rfl⟩ | ⟨_, g⟩
    · exact ⟨φ, List.mem_of_getElem? hφ, hI ▸ h2⟩
    · exact ⟨ψ, List.mem_of_getElem? g, h2⟩
  · rintro ⟨ψ, h1, h2⟩
    obtain ⟨s, hs⟩ := List.getElem?_of_mem h1
    by_cases e : t = s
    · subst e
      cases hφ.symm.trans hs
      exact ⟨φ', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ).1), hI ▸ h2⟩
    · exact ⟨ψ, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hs), h2⟩
theorem Apart.set {K v : Nat} {un : List Nat} {ph : List RPhase} {φ' : RPhase} (h : Apart K v un ph) (hφ : ph[t]? = some φ) (ov : φ.over = false)
    (hI : φ'.I = φ.I) (hr : 1 ≤ φ'.r ∧ φ'.r ≤ 3) : Apart K v un (ph.set t φ') := by
  refine ⟨h.range, h.one, fun ψ hψ => ?_, fun s s' ψ ψ' g g' ne => ?_⟩
  · obtain ⟨s, hs⟩ := List.getElem?_of_mem hψ
    rcases set_cases hs with ⟨_, rfl⟩ | ⟨_, g⟩
    · obtain ⟨a1, a2, a3, _, _, a6, a7⟩ := h.shape φ (List.mem_of_getElem? hφ)
      rw [hI]
      exact ⟨a1, a2, a3, hr.1, hr.2, a6, fun _ => a7 ov⟩
    · exact h.shape ψ (List.mem_of_getElem? g)
  · rcases set_cases g with ⟨e, rfl⟩ | ⟨n, a⟩ <;> rcases set_cases g' with ⟨e', rfl⟩ | ⟨n', a'⟩
    · omega
    · have := h.two t s' φ ψ' hφ a' (Ne.symm n')
      rw [hI]; exact ⟨this.1, fun _ => this.2 ov⟩
    · have := h.two s t ψ φ a hφ n
      rw [hI]; exact ⟨this.1, fun b _ => this.2 b ov⟩
    · exact h.two s s' ψ ψ' a a' ne
theorem PhaseAt.same (h : PhaseAt V t φ pub) (hI : Shape φ.I) (hs : pub'.size = pub.size)
    (e : ∀ z, entry t + 2 ≤ z → z < entry t + 32 → rd pub' z = rd pub z) :
    rd pub' (entry t + 2) = (nonces φ.I).length ∧ rd pub' (entry t + 3) = phNo φ.I ∧ Has pub' (entry t + 8) (φ.I.flatMap (Moulin.le 2)) ∧
      Has pub' (entry t + 24) (nonces φ.I) ∧ Has pub' (entry t + 28) (kitsOf V φ.I) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.set
  have l := hI.2.2.1
  have n : (nonces φ.I).length ≤ 3 := by rw [nonces, List.length_map, List.length_dropLast]; omega
  have u : (kitsOf V φ.I).length ≤ 3 := by rw [kitsOf, List.length_take]; omega
  exact ⟨(e _ (by omega) (by omega)).trans a1, (e _ (by omega) (by omega)).trans a2,
    a3.keep hs fun z _ h2 => e z (by omega) (by rw [length_codes] at h2; omega), a4.keep hs fun z _ _ => e z (by omega) (by omega),
    a5.keep hs fun z _ _ => e z (by omega) (by omega)⟩
/-- Phase t moves on or ends. -/
theorem Shown.set {φ' : RPhase} (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hφ : P.phases[t]? = some φ) (ov : φ.over = false) (hI : φ'.I = φ.I)
    (hr : 1 ≤ φ'.r ∧ φ'.r ≤ 3) (hs : pub'.size = pub.size)
    (e : ∀ z, z < 108800 → (z < entry t ∨ entry t + 256 ≤ z) → (z < data t ∨ data t + 2048 ≤ z) → rd pub' z = rd pub z) (hp : PhaseAt V t φ' pub') :
    Shown U { P with phases := P.phases.set t φ' } V pub' := by
  have cn := h.count hK
  have ln := h.phases.1
  have lt : t < P.phases.length := (List.getElem?_eq_some_iff.1 hφ).1
  have et : entry t = 18688 + 256 * t := rfl
  have dt : data t = 26880 + 2048 * t := rfl
  have ix := h.idx (pub' := pub') fun z _ _ => e z (by omega) (by omega) (by omega)
  refine ⟨⟨h.valid.1.keep hs fun z _ _ => e z (by omega) (by omega) (by omega), h.valid.2⟩, fun c hc => ?_,
    ⟨by rw [e _ (by omega) (by omega) (by omega), ← ln]; exact List.length_set, fun s ψ g => ?_⟩, h.apart.set hφ ov hI hr, fun s ψ g => ?_,
    fun n hn => (ix.2 n hn).imp id fun ⟨ψ, m, eq⟩ => ?_⟩
  · rw [e _ (by omega) (by omega) (by omega), h.codes c hc]
    exact ite_congr rfl (fun _ => rfl) fun _ => ite_congr (propext (used_set hφ hI c).symm) (fun _ => rfl) fun _ => rfl
  · rcases set_cases g with ⟨rfl, rfl⟩ | ⟨n, a⟩
    · exact hp
    · have ls : s < P.phases.length := (List.getElem?_eq_some_iff.1 a).1
      have es : entry s = 18688 + 256 * s := rfl
      have ds : data s = 26880 + 2048 * s := rfl
      exact (h.phases.2 s ψ a).keep (h.apart.shape ψ (List.mem_of_getElem? a)).1 hs fun z hz => e z (by omega) (by omega) (by omega)
  · rcases set_cases g with ⟨a, b⟩ | ⟨_, a⟩
    · rw [a, b, hI]; exact ix.1 t φ hφ
    · exact ix.1 s ψ a
  · obtain ⟨s, g⟩ := List.getElem?_of_mem m
    by_cases c : t = s
    · subst c
      cases hφ.symm.trans g
      exact ⟨φ', List.mem_of_getElem? (List.getElem?_set_self lt), hI ▸ eq⟩
    · exact ⟨ψ, List.mem_of_getElem? ((List.getElem?_set_ne c).trans g), eq⟩
theorem Shown.over {pub₁ : Vec} (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hφ : P.phases[t]? = some φ) (ov : φ.over = false) (hs : 108800 ≤ pub.size)
    (hp : pub₁.size = pub.size ∧ ∀ z, z < data t ∨ data t + 2048 ≤ z → rd pub₁ z = rd pub z) :
    Shown U { P with phases := P.phases.set t { φ with over := true } } V (wr pub₁ (entry t + 1) 1) := by
  have cn := h.count hK
  have ln := h.phases.1
  have lt : t < P.phases.length := (List.getElem?_eq_some_iff.1 hφ).1
  have et : entry t = 18688 + 256 * t := rfl
  have dt : data t = 26880 + 2048 * t := rfl
  have sh := h.apart.shape φ (List.mem_of_getElem? hφ)
  have z1 : (wr pub₁ (entry t + 1) 1).size = pub.size := size_wr.trans hp.1
  exact h.set hK hφ ov rfl ⟨sh.2.2.2.1, sh.2.2.2.2.1⟩ z1 (fun z _ _ c => (rd_wr_ne (by omega)).trans (hp.2 z c))
    ⟨rd_wr_same (by have := hp.1; omega), (h.phases.2 t φ hφ).same sh.1 z1 fun z _ _ => (rd_wr_ne (by omega)).trans (hp.2 z (by omega)), nofun⟩
theorem last_mem (h : Shape I) : I.getLastD 0 ∈ I := by
  cases I with
  | nil => exact absurd h.2.1 (by simp)
  | cons a l => rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]; exact List.getLast_mem _
theorem nonce_code {a : Nat} (h : Shape I) (ha : a ∈ nonces I) : ∃ c ∈ I, c < 1024 ∧ c % 32 = a := by
  obtain ⟨c, hc, e⟩ := List.mem_map.1 ha
  exact ⟨c, List.dropLast_subset _ hc, h.2.2.2.2.2.1 c hc, e⟩
theorem Apart.push {K v : Nat} {un : List Nat} {ph : List RPhase} (h : Apart K v un ph) (hI : Shape φ.I ∧ ∀ c ∈ φ.I, c ∈ un) (hr : φ.r = 1) :
    Apart K v (un.filter (· ∉ φ.I)) (ph ++ [φ]) := by
  have sub : ∀ c, c ∈ un.filter (· ∉ φ.I) → c ∈ un ∧ c ∉ φ.I := fun c hc => by simpa using List.mem_filter.1 hc
  have l1 := hI.2 _ (last_mem hI.1)
  have l2 := hI.1.2.2.2.1
  have old : ∀ {s : Nat} {ψ}, (ph ++ [φ])[s]? = some ψ → ph[s]? = some ψ ∨ (s = ph.length ∧ ψ = φ) := fun {s ψ} g => by
    by_cases c : s < ph.length
    · rw [List.getElem?_append_left c] at g; exact .inl g
    · rw [List.getElem?_append_right (by omega)] at g
      have := (List.getElem?_eq_some_iff.1 g).1
      rw [List.length_singleton] at this
      rw [show s - ph.length = 0 by omega] at g
      exact .inr ⟨by omega, (Option.some.inj g).symm⟩
  have new : ∀ ψ ∈ ph, phNo ψ.I ≠ phNo φ.I ∧ (ψ.over = false → ∀ a ∈ nonces φ.I, a ∉ nonces ψ.I) := fun ψ hψ => by
    obtain ⟨a1, _, _, _, _, a6, a7⟩ := h.shape ψ hψ
    refine ⟨fun e => a6 _ (last_mem a1) ?_, fun o a ha => ?_⟩
    · have := a1.2.2.2.1
      rw [show ψ.I.getLastD 0 = φ.I.getLastD 0 by unfold phNo at e; omega]; exact l1
    · obtain ⟨c, c1, c2, rfl⟩ := nonce_code hI.1 ha
      exact a7 o c (hI.2 c c1) c2
  refine ⟨fun c hc => h.range c (sub c hc).1, fun c hc c' hc' => h.one c (sub c hc).1 c' (sub c' hc').1, fun ψ hψ => ?_, fun s s' ψ ψ' g g' ne => ?_⟩
  · rcases List.mem_append.1 hψ with hψ | hψ
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.shape ψ hψ
      exact ⟨a1, a2, a3, a4, a5, fun c hc g => a6 c hc (sub c g).1, fun o c hc => a7 o c (sub c hc).1⟩
    · cases List.mem_singleton.1 hψ
      refine ⟨hI.1, by have := h.range _ l1; unfold phNo; omega, fun a ha => ?_, by omega, by omega, fun c hc g => (sub c g).2 hc,
        fun _ c hc lt ha => ?_⟩
      · obtain ⟨c, c1, c2, rfl⟩ := nonce_code hI.1 ha
        have := h.range c (hI.2 c c1); omega
      · obtain ⟨c', c1, c2, e⟩ := nonce_code hI.1 ha
        exact (sub c hc).2 (h.one c (sub c hc).1 c' (hI.2 c' c1) lt c2 e.symm ▸ c1)
  · rcases old g with a | ⟨e, rfl⟩ <;> rcases old g' with a' | ⟨e', rfl⟩
    · exact h.two s s' ψ ψ' a a' ne
    · have := new ψ (List.mem_of_getElem? a)
      exact ⟨this.1, fun o _ x hx hy => this.2 o x hy hx⟩
    · have := new ψ' (List.mem_of_getElem? a')
      exact ⟨this.1.symm, fun _ o => this.2 o⟩
    · omega
theorem mod_inj : ∀ {l : List Nat}, (l.map (· % 32)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a % 32 = b % 32 → a = b
  | [], _, _, h, _, _, _ => nomatch h
  | x :: l, hn, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]
    · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← ea]; exact e.symm⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, ha', by rw [← eb]; exact e⟩) hn.1
    · exact mod_inj hn.2 a ha' b hb' e
theorem mem_returns {us un : List Nat} {j c : Nat} (h : c ∈ returns us un I j) :
    c ∈ un ∨ (c ∉ us ∧ c < 1024 ∧ c % 32 ∈ nonces I ∧ ∃ b ∈ I.dropLast, c = b + 32) := by
  refine (List.mem_append.1 h).imp id fun g => ?_
  obtain ⟨g1, g2⟩ := List.mem_filter.1 g
  obtain ⟨g3, g4⟩ := List.mem_filter.1 g1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 g3
  have hb' := List.mem_of_mem_drop hb
  exact ⟨(of_decide_eq_true g2).1, of_decide_eq_true g4, List.mem_map.2 ⟨b, hb', by omega⟩, b, hb', rfl⟩
theorem Apart.back {K v j : Nat} {un : List Nat} {ph : List RPhase} (h : Apart K v un ph) (hφ : ph[t]? = some φ) (ov : φ.over = false) :
    Apart K v (returns (ph.flatMap (·.I)) un φ.I j) (ph.set t { φ with over := true }) := by
  obtain ⟨a1, _, a3, a4, a5, _, a7⟩ := h.shape φ (List.mem_of_getElem? hφ)
  have S := h.set (φ' := { φ with over := true }) hφ ov rfl ⟨a4, a5⟩
  refine ⟨fun c hc => ?_, fun c hc c' hc' l l' e => ?_, fun ψ hψ => ?_, S.two⟩
  · rcases mem_returns hc with g | ⟨_, g1, g2, _⟩
    · exact h.range c g
    · exact .inl ⟨g1, a3 _ g2⟩
  · rcases mem_returns hc with g | ⟨_, _, g2, b, hb, rfl⟩ <;> rcases mem_returns hc' with g' | ⟨_, _, g2', b', hb', rfl⟩
    · exact h.one c g c' g' l l' e
    · exact absurd (e ▸ g2') (a7 ov c g l)
    · exact absurd (e ▸ g2) (a7 ov c' g' l')
    · rw [mod_inj a1.2.2.2.2.2.2 b hb b' hb' (by omega)]
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := S.shape ψ hψ
    refine ⟨b1, b2, b3, b4, b5, fun c hc g => ?_, fun o c hc l => ?_⟩
    · rcases mem_returns g with g | ⟨g, _⟩
      · exact b6 c hc g
      · exact g ((used_set (φ' := { φ with over := true }) hφ rfl c).1 (List.mem_flatMap.2 ⟨ψ, hψ, hc⟩))
    · rcases mem_returns hc with g | ⟨_, _, g, _⟩
      · exact b7 o c g l
      · obtain ⟨s, hs⟩ := List.getElem?_of_mem hψ
        rcases set_cases hs with ⟨_, rfl⟩ | ⟨n, a⟩
        · cases o
        · exact (h.two t s φ ψ hφ a (Ne.symm n)).2 ov o _ g
/-- The nonces whose next items return, and those that are erased. -/
noncomputable def burnt (P : SP) (I : List Nat) (j : Nat) : List Nat :=
  (nonces I).filter fun a => ∀ c ∈ returns (used P) P.unused I j, c < 1024 → c % 32 ≠ a
theorem Shown.back {j : Nat} {pub₁ : Vec} (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hφ : P.phases[t]? = some φ) (ov : φ.over = false) (hs : 108800 ≤ pub.size)
    (hp : pub₁.size = pub.size ∧ (∀ z, z < 17408 ∨ 18464 ≤ z → rd pub₁ z = rd pub z) ∧
      ∀ c, c < 1056 → rd pub₁ (17408 + c) = if c ∈ returns (used P) P.unused φ.I j then 1 else rd pub (17408 + c)) :
    Shown U { P with phases := P.phases.set t { φ with over := true }, unused := returns (used P) P.unused φ.I j } V (wr pub₁ (entry t + 1) 1) := by
  have cn := h.count hK
  have ln := h.phases.1
  have lt : t < P.phases.length := (List.getElem?_eq_some_iff.1 hφ).1
  have et : entry t = 18688 + 256 * t := rfl
  have S := h.over (pub₁ := pub) hK hφ ov hs ⟨rfl, fun _ _ => rfl⟩
  have z1 : (wr pub₁ (entry t + 1) 1).size = (wr pub (entry t + 1) 1).size := by rw [size_wr, size_wr, hp.1]
  have e : ∀ z, z < 17408 ∨ 18464 ≤ z → rd (wr pub₁ (entry t + 1) 1) z = rd (wr pub (entry t + 1) 1) z := fun z hz => by
    rw [rd_wr, rd_wr, hp.1, hp.2.1 z hz]
  refine ⟨⟨S.valid.1.keep z1 fun z _ _ => e z (by omega), S.valid.2⟩, fun c hc => ?_, ⟨S.phases.1.trans (e _ (by omega)).symm, fun s ψ g => ?_⟩,
    h.apart.back hφ ov, S.idx fun z _ _ => e z (by omega)⟩
  · rw [rd_wr_ne (by omega), hp.2.2 c hc, h.codes c hc]
    refine ite_congr rfl (fun _ => rfl) fun n => ?_
    rw [if_neg fun g => n (List.mem_append_left _ g)]
    exact ite_congr (propext (used_set (φ' := { φ with over := true }) hφ rfl c).symm) (fun _ => rfl) fun _ => rfl
  · have es : entry s = 18688 + 256 * s := rfl
    have ds : data s = 26880 + 2048 * s := rfl
    exact (S.phases.2 s ψ g).keep (S.apart.shape ψ (List.mem_of_getElem? g)).1 z1 fun z hz => e z (by omega)
end Threshold.JPf
