import Model.TR.Face
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

section
variable {b b' : SB K} {U : Setup} {rid rid' : Y} {hd hd' : Head}
theorem Hs.grow (g : Grow b b') {c : PCall} {y : Y} (h : Hs b c y) : Hs b' c y :=
  let ⟨z, h1, h2⟩ := h; ⟨z, g.ro _ _ h1, h2⟩
theorem Hs.fn {c : PCall} {y y' : Y} (h : Hs b c y) (h' : Hs b c y') : y = y' := by
  obtain ⟨z, h1, rfl⟩ := h; obtain ⟨z', h2, rfl⟩ := h'
  rw [Option.some.inj (h1.symm.trans h2)]
theorem Hs.inj (so : Sound b) {c c' : PCall} {y : Y} (h : Hs b c y) (h' : Hs b c' y) : c = c' := by
  obtain ⟨z, h1, e⟩ := h; obtain ⟨z', h2, e'⟩ := h'
  exact Call.pub.inj (so.inj _ _ _ _ rfl rfl h1 h2 (e.trans e'.symm))
theorem WordAt.grow (g : Grow b b') {n : Nat} {c : Common} (h : WordAt b U rid hd n c) : WordAt b' U rid hd n c := by
  unfold WordAt at h ⊢
  split
  · rename_i k; rw [if_pos k] at h
    obtain ⟨s, a, r, z, h1, h2, h3⟩ := h
    exact ⟨s, a, r, z, h1, g.ro _ _ h2, h3⟩
  · rename_i k; rw [if_neg k] at h
    split
    · rename_i k'; rw [if_pos k'] at h
      obtain ⟨bs, h1, h2, h3⟩ := h
      exact ⟨bs, h1, fun l z e => g.ro _ _ (h2 l z e), h3⟩
    · rename_i k'; rwa [if_neg k'] at h
theorem WordAt.eq {n : Nat} {c c' : Common} (h : WordAt b U rid hd n c) (h' : WordAt b U rid hd n c') (e : outer c = outer c') :
    c = c' := by
  obtain ⟨s, en, w, ax⟩ := c; obtain ⟨s', en', w', ax'⟩ := c'
  simp only [outer, Common.mk.injEq] at e
  obtain ⟨rfl, rfl, e, rfl⟩ := e
  suffices w = w' by rw [this]
  unfold WordAt at h h'
  split at h
  · rename_i k; rw [if_pos k] at h'
    obtain ⟨x, a, r, z, h1, h2, h3⟩ := h; obtain ⟨x', a', r', z', g1, g2, g3⟩ := h'
    dsimp only at h1 g1 h3 g3
    have ex : x = x' := by rw [h1, g1] at e; exact Word.salt.inj e
    subst ex
    rw [← h3, ← g3, Option.some.inj (h2.symm.trans g2)]
  · rename_i k; rw [if_neg k] at h'
    split at h
    · rename_i k'; rw [if_pos k'] at h'
      obtain ⟨bs, h1, h2, h3⟩ := h; obtain ⟨bs', g1, g2, g3⟩ := h'
      dsimp only at h2 g2 h3 g3
      have : bs = bs' := List.ext_getElem (h1.trans g1.symm) fun l a a' =>
        Option.some.inj ((h2 l _ (List.getElem?_eq_getElem a)).symm.trans (g2 l _ (List.getElem?_eq_getElem a')))
      rw [h3, g3, this]
    · rename_i k'; rw [if_neg k'] at h'
      dsimp only at h h'
      cases w <;> cases w' <;> first | exact e | exact absurd h (by decide) | exact absurd h' (by decide) | (simp [Word.outer] at h h')
theorem Chain.grow (g : Grow b b') {cs : List Common} {y : Y} (h : Chain b U rid hd cs y) : Chain b' U rid hd cs y := by
  induction h with
  | first h1 h2 h3 h4 h5 => exact .first (h1.grow g) (h2.grow g) h3 (h4.grow g) (h5.grow g)
  | view _ h2 h3 ih => exact .view ih (h2.grow g) (h3.grow g)
theorem PChain.grow (g : Grow b b') {t : Y} {I : List Nat} {m : Bytes} {cs : List Common} {y : Y} (h : PChain b t I m cs y) :
    PChain b' t I m cs y := by
  induction h with
  | sign h => exact .sign (h.grow g)
  | view _ a h ih => exact .view ih a (h.grow g)
theorem Chain.inv {cs : List Common} {y : Y} (h : Chain b U rid hd cs y) :
    (∃ name nl l th c, cs = [c] ∧ Hs b (.rid hd name nl) rid ∧ Hs b (.first rid nl l) th ∧ c.aux.head? = some l ∧
      WordAt b U rid hd 0 c ∧ Hs b (.view th (outerAt 0 c)) y) ∨
    ∃ cs₀ th c, cs = cs₀ ++ [c] ∧ Chain b U rid hd cs₀ th ∧ WordAt b U rid hd cs₀.length c ∧ Hs b (.view th (outer c)) y := by
  cases h with
  | first h1 h2 h3 h4 h5 => exact .inl ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩
  | view h1 h2 h3 => exact .inr ⟨_, _, _, rfl, h1, h2, h3⟩
theorem Chain.isView {cs : List Common} {y : Y} (h : Chain b U rid hd cs y) : ∃ t a, Hs b (.view t a) y := by
  cases h with
  | first _ _ _ _ h => exact ⟨_, _, h⟩
  | view _ _ h => exact ⟨_, _, h⟩
theorem outer_zero {a a' : Common} {l : List Y} (h : a.aux.head? = some l) (h' : a'.aux.head? = some l)
    (e : outerAt 0 a = outerAt 0 a') : outer a = outer a' := by
  obtain ⟨s, en, w, ax⟩ := a; obtain ⟨s', en', w', ax'⟩ := a'
  simp only [outerAt, outer, if_true, Common.mk.injEq] at e ⊢
  refine ⟨e.1, e.2.1, e.2.2.1, ?_⟩
  cases ax <;> cases ax' <;> simp_all
theorem PChain.inv {t : Y} {I : List Nat} {m : Bytes} {cs : List Common} {y : Y} (h : PChain b t I m cs y) :
    (cs = [] ∧ Hs b (.sign t I m) y) ∨ ∃ cs₀ th c, cs = cs₀ ++ [c] ∧ PChain b t I m cs₀ th ∧ Hs b (.view th c) y := by
  cases h with
  | sign h => exact .inl ⟨rfl, h⟩
  | view h1 _ h2 => exact .inr ⟨_, _, _, rfl, h1, h2⟩
theorem Chain.inj (so : Sound b) {cs cs' : List Common} {y : Y} (h : Chain b U rid hd cs y) (h' : Chain b U rid' hd' cs' y) :
    rid = rid' ∧ hd = hd' ∧ cs = cs' := by
  induction h generalizing cs' with
  | first h1 h2 h3 h4 h5 =>
    rcases h'.inv with ⟨_, _, _, _, _, rfl, g1, g2, g3, g4, g5⟩ | ⟨_, _, _, _, g1, _, g3⟩
    · obtain ⟨rfl, e2⟩ := PCall.view.inj (h5.inj so g5)
      cases h2.inj so g2; cases h1.inj so g1
      rw [h4.eq g4 (outer_zero h3 g3 e2)]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, _⟩ := PCall.view.inj (h5.inj so g3)
      obtain ⟨_, _, g⟩ := g1.isView
      cases h2.inj so g
  | view h1 h2 h3 ih =>
    rcases h'.inv with ⟨_, _, _, _, _, _, _, g2, _, _, g5⟩ | ⟨_, _, _, rfl, g1, g2, g3⟩
    · obtain ⟨rfl, _⟩ := PCall.view.inj (h3.inj so g5)
      obtain ⟨_, _, g⟩ := h1.isView
      cases g2.inj so g
    · have e := h3.inj so g3
      obtain ⟨rfl, e2⟩ := PCall.view.inj e
      obtain ⟨rfl, rfl, rfl⟩ := ih g1
      rw [h2.eq g2 e2]; exact ⟨rfl, rfl, rfl⟩
theorem PChain.inj (so : Sound b) {t t' : Y} {I I' : List Nat} {m m' : Bytes} {cs cs' : List Common} {y : Y}
    (h : PChain b t I m cs y) (h' : PChain b t' I' m' cs' y) : t = t' ∧ I = I' ∧ m = m' ∧ cs = cs' := by
  induction h generalizing cs' with
  | sign h1 =>
    rcases h'.inv with ⟨rfl, g⟩ | ⟨_, _, _, _, _, g⟩
    · cases h1.inj so g; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h1.inj so g
  | view _ _ h2 ih =>
    rcases h'.inv with ⟨_, g⟩ | ⟨_, _, _, rfl, g1, g2⟩
    · cases h2.inj so g
    · cases h2.inj so g2
      obtain ⟨e1, e2, e3, rfl⟩ := ih g1
      exact ⟨e1, e2, e3, rfl⟩
theorem Chain.not_p (so : Sound b) {cs cs' : List Common} {y t : Y} {I : List Nat} {m : Bytes} (h : Chain b U rid hd cs y)
    (h' : PChain b t I m cs' y) : False := by
  induction h generalizing cs' with
  | first _ h2 _ _ h5 =>
    rcases h'.inv with ⟨_, g⟩ | ⟨_, _, _, _, g1, g⟩
    · cases h5.inj so g
    · obtain ⟨rfl, _⟩ := PCall.view.inj (h5.inj so g)
      rcases g1.inv with ⟨_, g⟩ | ⟨_, _, _, _, _, g⟩ <;> cases h2.inj so g
  | view _ _ h3 ih =>
    rcases h'.inv with ⟨_, g⟩ | ⟨_, _, _, _, g1, g⟩
    · cases h3.inj so g
    · obtain ⟨rfl, _⟩ := PCall.view.inj (h3.inj so g); exact ih g1
theorem PChain.fn {t : Y} {I : List Nat} {m : Bytes} {cs : List Common} {y y' : Y} (h : PChain b t I m cs y) (h' : PChain b t I m cs y') :
    y = y' := by
  induction h generalizing y' with
  | sign h1 =>
    rcases h'.inv with ⟨_, g⟩ | ⟨_, _, _, e, _⟩
    · exact h1.fn g
    · simp at e
  | view _ _ h2 ih =>
    rcases h'.inv with ⟨e, _⟩ | ⟨_, _, _, e, g1, g2⟩
    · simp at e
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      cases e'; cases ih g1; exact h2.fn g2
theorem ChainB.inj (so : Sound b) {cs cs' : List Common} {y : Y} (h : ChainB b U rid hd cs y) (h' : ChainB b U rid' hd' cs' y) :
    rid = rid' ∧ hd = hd' ∧ cs = cs' := by
  obtain ⟨c₀, a, rc, rfl, k⟩ := h; obtain ⟨c₁, a', rc', rfl, k'⟩ := h'
  obtain ⟨e1, e2, e3⟩ := k.inj so k'
  obtain ⟨rfl, e4⟩ := List.append_inj' e3 rfl
  have := congrArg bare (List.cons.inj e4).1
  exact ⟨e1, e2, congrArg (fun t => c₀ ++ [t]) this⟩
theorem ChainB.mix (so : Sound b) {cs cs' : List Common} {y : Y} (h : ChainB b U rid hd cs y) (h' : Chain b U rid' hd' cs' y) :
    rid = rid' ∧ hd = hd' ∧ cs.length = cs'.length := by
  obtain ⟨c₀, a, rc, rfl, k⟩ := h
  obtain ⟨e1, e2, e3⟩ := k.inj so h'
  exact ⟨e1, e2, by rw [← e3]; simp⟩
theorem ChainB.isView {cs : List Common} {y : Y} (h : ChainB b U rid hd cs y) : ∃ t a, Hs b (.view t a) y :=
  let ⟨_, _, _, _, k⟩ := h; k.isView
theorem ChainB.not_p (so : Sound b) {cs cs' : List Common} {y t : Y} {I : List Nat} {m : Bytes} (h : ChainB b U rid hd cs y)
    (h' : PChain b t I m cs' y) : False := let ⟨_, _, _, _, k⟩ := h; k.not_p so h'
end

end E2E.TR
