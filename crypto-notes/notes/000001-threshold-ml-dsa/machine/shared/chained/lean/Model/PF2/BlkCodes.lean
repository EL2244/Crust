import Model.PF2.BlkDef
namespace E2E.PF2.Bk
open MM Fields Classical Skel

theorem shape_split {I : List Nat} (h : Shape I) : I = I.dropLast ++ [I.getLastD 0] := by
  have := h.2.1
  cases I with
  | nil => simp at this
  | cons a l => rw [List.getLastD_cons]; simpa [List.getLast_eq_getLastD] using (List.dropLast_concat_getLast (l := a :: l) (by simp)).symm
theorem shape_last {I : List Nat} (h : Shape I) : I.getLastD 0 ∈ I := by
  have e := shape_split h; generalize I.getLastD 0 = z at *; rw [e]; simp
theorem shape_low {I : List Nat} (h : Shape I) {c : Nat} (hc : c ∈ I) (l : c < 1024) : c ∈ I.dropLast := by
  have e := shape_split h; have := h.2.2.2.1
  rw [e] at hc; rcases List.mem_append.1 hc with a | a
  · exact a
  · rw [List.mem_singleton] at a; omega
theorem mem_back {I : List Nat} {j c : Nat} (h : c ∈ back I j) : c < 1024 ∧ ∃ m c', j / 2 < m ∧ I.dropLast[m]? = some c' ∧ c = c' + 32 := by
  simp only [back, List.mem_filter, List.mem_map, decide_eq_true_eq] at h
  obtain ⟨⟨c', h1, rfl⟩, h2⟩ := h
  obtain ⟨m, hm⟩ := List.getElem?_of_mem h1
  rw [List.getElem?_drop] at hm
  exact ⟨h2, _, c', by omega, hm, rfl⟩
theorem behind_used {phs : List P3} {b c : Nat} (h : Behind phs b c) : 32 ≤ c ∧ Used phs b (c - 32) := by
  obtain ⟨φ, h1, h2, r, j, _, _, h3⟩ := h
  obtain ⟨_, m, c', _, h4, rfl⟩ := mem_back h3
  exact ⟨by omega, φ, h1, h2, by simpa using List.dropLast_subset _ (List.mem_of_getElem? h4)⟩
theorem used_down {phs : List P3} {ret} (h : Codes phs ret) {b : Nat} (t : Nat) :
    ∀ c, c + 32 * t < 1024 → Used phs b (c + 32 * t) → Used phs b c := by
  induction t with
  | zero => exact fun c _ u => u
  | succ t ih =>
    rintro c l ⟨φ, h1, rfl, h3⟩
    have := (behind_used (h.went _ _ (h.came φ h1 _ (shape_low (h.shape φ h1) h3 l) (by omega)))).2
    exact ih c (by omega) (by rwa [show c + 32 * (t + 1) - 32 = c + 32 * t by omega] at this)
theorem used_le {phs : List P3} {ret} (h : Codes phs ret) {b c c' : Nat} (u : Used phs b c) (l : c < 1024) (le : c' ≤ c)
    (e : c' % 32 = c % 32) : Used phs b c' :=
  used_down h ((c - c') / 32) c' (by omega) (by rwa [show c' + 32 * ((c - c') / 32) = c by omega])
theorem psi_unused {phs : List P3} {ret} {K b : Nat} {I ts : List Nat}
    (ok : PsiOk K b I ts (phs.map fun φ => (φ.b, φ.I, φ.ts)) ret) {c : Nat} (hc : c ∈ I) : ¬ Used phs b c :=
  fun ⟨φ, h1, h2, h3⟩ => (ok.2.2.2.2.2.2.1 _ (List.mem_map_of_mem h1) h2).1 c hc h3
theorem last_eq {I I' : List Nat} (h : Shape I) (h' : Shape I') (e : phNo I = phNo I') : I.getLastD 0 = I'.getLastD 0 := by
  have := h.2.2.2.1; have := h'.2.2.2.1; unfold phNo at e; omega

theorem codes_new {phs : List P3} {ret} {K b : Nat} {I ts : List Nat} (h : Codes phs ret)
    (ok : PsiOk K b I ts (phs.map fun φ => (φ.b, φ.I, φ.ts)) ret) : ¬ ∃ φ ∈ phs, φ.b = b ∧ phNo φ.I = phNo I :=
  fun ⟨φ, h1, h2, h3⟩ => psi_unused ok (shape_last ok.1) ⟨φ, h1, h2, last_eq (h.shape φ h1) ok.1 h3 ▸ shape_last (h.shape φ h1)⟩
theorem get_snoc {α : Type} {l : List α} {x y : α} {u : Nat} (h : (l ++ [x])[u]? = some y) : l[u]? = some y ∨ (u = l.length ∧ y = x) := by
  by_cases c : u < l.length
  · rw [List.getElem?_append_left c] at h; exact .inl h
  · rw [List.getElem?_append_right (by omega)] at h
    have : u - l.length = 0 := by
      cases e : u - l.length with
      | zero => rfl
      | succ m => rw [e] at h; simp at h
    rw [this] at h; simp at h; exact .inr ⟨by omega, h.symm⟩
theorem nonce_at {I : List Nat} {m c : Nat} (h : I.dropLast[m]? = some c) : (nonces I)[m]? = some (c % 32) := by
  simp only [nonces, List.getElem?_map, h, Option.map_some]
theorem codes_psi {phs : List P3} {ret} {K b : Nat} {I ts : List Nat} (h : Codes phs ret)
    (ok : PsiOk K b I ts (phs.map fun φ => (φ.b, φ.I, φ.ts)) ret) (φ : P3) (hb : φ.b = b) (hI : φ.I = I) :
    Codes (phs ++ [φ]) ret ∧ (∀ a ∈ nonces I, ∃ c, c % 32 = a ∧ Holds phs b c) ∧ ∀ b' c, Holds (phs ++ [φ]) b' c →
      (Holds phs b' c ∧ (b' = b → c % 32 ∉ nonces I)) ∨
      (b' = b ∧ ∃ r j m, φ.rows = some r ∧ firstChalIx (bits r) = some j ∧ j / 2 < m ∧ (nonces I)[m]? = some (c % 32)) := by
  subst hb hI
  have held : ∀ c ∈ φ.I.dropLast, Holds phs φ.b c := fun c hc =>
    ⟨ok.1.2.2.2.2.2.1 c hc, psi_unused ok (List.dropLast_subset _ hc),
      if l : c < 32 then .inl l else .inr (h.went _ _ (ok.2.2.2.2.2.2.2 c hc (by omega)))⟩
  refine ⟨⟨fun ψ hψ => ?_, fun u u' ψ ψ' a a' e c h1 h2 => ?_, fun b c hc => ?_, fun ψ hψ c hc l => ?_⟩, fun a ha => ?_, fun b' c hc => ?_⟩
  · rcases List.mem_append.1 hψ with a | a
    · exact h.shape ψ a
    · rw [List.mem_singleton.1 a]; exact ok.1
  · rcases get_snoc a with x | ⟨x, x2⟩ <;> rcases get_snoc a' with y | ⟨y, y2⟩
    · exact h.apart u u' ψ ψ' x y e c h1 h2
    · exact absurd ⟨ψ, List.mem_of_getElem? x, y2 ▸ e, h1⟩ (psi_unused ok (y2 ▸ h2))
    · exact absurd ⟨ψ', List.mem_of_getElem? y, x2 ▸ e.symm, h2⟩ (psi_unused ok (x2 ▸ h1))
    · omega
  · obtain ⟨ψ, h1, h2⟩ := h.went b c hc; exact ⟨ψ, List.mem_append_left _ h1, h2⟩
  · rcases List.mem_append.1 hψ with a | a
    · exact h.came ψ a c hc l
    · rw [List.mem_singleton.1 a] at hc ⊢; exact ok.2.2.2.2.2.2.2 c hc l
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact ⟨c, rfl, held c hc⟩
  · obtain ⟨l, nu, w⟩ := hc
    have nu' : ¬ Used phs b' c := fun ⟨ψ, h1, h2⟩ => nu ⟨ψ, List.mem_append_left _ h1, h2⟩
    have old : (c < 32 ∨ Behind phs b' c) → Holds phs b' c ∧ (b' = φ.b → c % 32 ∉ nonces φ.I) := fun w => by
      refine ⟨⟨l, nu', w⟩, fun e hm => ?_⟩
      subst e
      obtain ⟨c0, h0, e0⟩ := List.mem_map.1 hm
      obtain ⟨l0, n0, w0⟩ := held c0 h0
      have ne : c ≠ c0 := fun e => nu ⟨φ, by simp, rfl, e ▸ List.dropLast_subset _ h0⟩
      by_cases lt : c < c0
      · rcases w0 with w0 | w0
        · omega
        · exact nu' (used_le h (behind_used w0).2 (by omega) (by omega) (by have := (behind_used w0).1; omega))
      · rcases w with w | w
        · omega
        · exact n0 (used_le h (behind_used w).2 (by omega) (by omega) (by have := (behind_used w).1; omega))
    rcases w with w | ⟨ψ, h1, h2, r, j, h3, h4, h5⟩
    · exact .inl (old (.inl w))
    · rcases List.mem_append.1 h1 with a | a
      · exact .inl (old (.inr ⟨ψ, a, h2, r, j, h3, h4, h5⟩))
      · rw [List.mem_singleton.1 a] at h2 h3 h5
        obtain ⟨_, m, c', h6, h7, rfl⟩ := mem_back h5
        exact .inr ⟨h2.symm, r, j, m, h3, h4, h6, by rw [nonce_at h7, Nat.add_mod_right]⟩
theorem mem_set_g {phs : List P3} {u : Nat} {φ : P3} (hu : phs[u]? = some φ) (x : Option Gt) (p : P3 → Prop)
    (hp : p { φ with g := x } ↔ p φ) : (∃ ψ ∈ phs.set u { φ with g := x }, p ψ) ↔ ∃ ψ ∈ phs, p ψ := by
  have lt : u < phs.length := (List.getElem?_eq_some_iff.1 hu).1
  constructor
  · rintro ⟨ψ, h1, h2⟩
    rcases List.mem_or_eq_of_mem_set h1 with a | rfl
    · exact ⟨ψ, a, h2⟩
    · exact ⟨φ, List.mem_of_getElem? hu, hp.1 h2⟩
  · rintro ⟨ψ, h1, h2⟩
    obtain ⟨v, hv⟩ := List.getElem?_of_mem h1
    by_cases e : u = v
    · subst e; rw [hu] at hv; cases hv; exact ⟨_, List.mem_set lt _, hp.2 h2⟩
    · exact ⟨ψ, List.mem_of_getElem? (i := v) (by rw [List.getElem?_set_ne e]; exact hv), h2⟩
theorem codes_set {phs : List P3} {ret} (h : Codes phs ret) {u : Nat} {φ : P3} (hu : phs[u]? = some φ) (x : Option Gt) :
    Codes (phs.set u { φ with g := x }) ret ∧ ∀ b c, Holds (phs.set u { φ with g := x }) b c ↔ Holds phs b c := by
  have be : ∀ b c, Behind (phs.set u { φ with g := x }) b c ↔ Behind phs b c := fun b c => mem_set_g hu x _ Iff.rfl
  have us : ∀ b c, Used (phs.set u { φ with g := x }) b c ↔ Used phs b c := fun b c => mem_set_g hu x _ Iff.rfl
  have old : ∀ (v : Nat) ψ, (phs.set u { φ with g := x })[v]? = some ψ → ∃ ψ', phs[v]? = some ψ' ∧ ψ'.b = ψ.b ∧ ψ'.I = ψ.I := fun v ψ hv => by
    rw [List.getElem?_set] at hv
    split at hv
    · next e => subst e; split at hv
                · cases hv; exact ⟨φ, hu, rfl, rfl⟩
                · cases hv
    · exact ⟨ψ, hv, rfl, rfl⟩
  refine ⟨⟨fun ψ hψ => ?_, fun v v' ψ ψ' a a' e c h1 h2 => ?_, fun b c hc => (be b c).2 (h.went b c hc), fun ψ hψ => ?_⟩,
    fun b c => by unfold Holds; rw [be, us]⟩
  · obtain ⟨v, hv⟩ := List.getElem?_of_mem hψ
    obtain ⟨ψ', a, _, e⟩ := old v ψ hv; exact e ▸ h.shape ψ' (List.mem_of_getElem? a)
  · obtain ⟨χ, b1, b2, b3⟩ := old v ψ a; obtain ⟨χ', c1, c2, c3⟩ := old v' ψ' a'
    exact h.apart v v' χ χ' b1 c1 (by rw [b2, c2, e]) c (b3 ▸ h1) (c3 ▸ h2)
  · obtain ⟨v, hv⟩ := List.getElem?_of_mem hψ
    obtain ⟨ψ', a, e', e⟩ := old v ψ hv; rw [← e, ← e']; exact h.came ψ' (List.mem_of_getElem? a)
theorem codes_key {phs : List P3} {ret} (h : Codes phs ret) {φ : P3} (hφ : φ ∈ phs) {r j} (hr : φ.rows = some r)
    (hj : firstChalIx (bits r) = some j) : Codes phs ((back φ.I j).map (φ.b, ·) ++ ret) := by
  refine ⟨h.shape, h.apart, fun b c hc => ?_, fun ψ hψ c hc l => List.mem_append_right _ (h.came ψ hψ c hc l)⟩
  rcases List.mem_append.1 hc with a | a
  · obtain ⟨c', h1, e⟩ := List.mem_map.1 a; cases e; exact ⟨φ, hφ, rfl, r, j, hr, hj, h1⟩
  · exact h.went b c a
/-- A batch and a phase number name one phase. -/
theorem codes_one {phs : List P3} {ret} (h : Codes phs ret) {u u' : Nat} {φ φ' : P3} (h1 : phs[u]? = some φ) (h2 : phs[u']? = some φ')
    (hb : φ.b = φ'.b) (hp : phNo φ.I = phNo φ'.I) : u = u' :=
  have a := h.shape φ (List.mem_of_getElem? h1); have a' := h.shape φ' (List.mem_of_getElem? h2)
  h.apart u u' φ φ' h1 h2 hb _ (shape_last a) (last_eq a a' hp ▸ shape_last a')

end E2E.PF2.Bk
