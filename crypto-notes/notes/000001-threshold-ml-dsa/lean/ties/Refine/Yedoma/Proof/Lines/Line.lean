import Refine.Yedoma.Proof.Lines.Words
/-! # The chain of a code, and lines -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem known_cases {k : Code} (h : k.Known) : k ∈ [Code.leaders 1, .leaders 2, .leaders 3,
    .circulant ⟨9, 8, none, [(6, false), (2, false)]⟩, .circulant ⟨11, 1, none, [(1, false), (1, false), (3, false)]⟩,
    .circulant ⟨13, 2, none, [(1, false), (1, false), (3, false)]⟩, .circulant ⟨15, 2, some 3, [(1, false), (2, true)]⟩,
    .circulant ⟨17, 15, some 16, [(4, true), (6, true)]⟩, .circulant ⟨25, 23, none, [(5, false), (18, true), (6, true)]⟩,
    .circulant ⟨25, 15, some 10, [(23, false), (16, false), (22, false)]⟩,
    .circulant ⟨11, 5, none, [(1, false), (1, false), (7, false)]⟩, .circulant ⟨13, 2, none, [(4, false), (9, false), (6, false)]⟩,
    .circulant ⟨21, 8, none, [(1, true), (5, true), (9, false)]⟩, .circulant ⟨23, 13, none, [(21, true), (17, true), (13, false)]⟩] := by
  obtain ⟨f, m, h⟩ | h := h
  swap
  · exact List.mem_append_right [_, _, _, _, _, _, _, _, _, _] h
  unfold Code.of at h
  split at h
  · next c => obtain ⟨c1, c3⟩ := c; cases h; interval_cases f <;> simp
  · split at h <;> first | (cases h; done) | (cases h; simp; done) | (cases h; split <;> simp)
/-- One step of the bounds, and of the rows. -/
def chainBound (x : ℕ × ℕ) (e : ℕ × Bool) : ℕ × ℕ := let full := 2 ^ x.1.size - 1; if e.2 then (x.1 + full, full) else (2 * x.1, 2 * x.2)
def chainGrow (size n : ℕ) (u : ℕ → ℤ) (e : ℕ × Bool) : ℕ → ℤ := if e.2 then u - Code.turn size n e.1 u else u + Code.turn size n e.1 u
theorem circle_facts {c : Circle} (h : (Code.circulant c).Known) {width : ℕ} (hw : width = 10 ∨ width = 23) :
    0 < c.size ∧ c.factors ≠ [] ∧ c.factors.length ≤ 3 ∧
      ∀ i < c.factors.length, ((c.factors.take i).foldl chainBound ((2 ^ width - 1) * 2 ^ c.third.isSome.toNat, 0)).1 < 2 ^ (width + 3) := by
  have := known_cases h
  simp only [List.mem_cons, reduceCtorEq, false_or, Code.circulant.injEq, List.not_mem_nil, or_false] at this
  rcases hw with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem top_facts {k : Code} (h : k.Known) : k.words ≤ 4 ∧ 0 < k.words ∧ (k.top 10 + 1024) / 2 ^ 10 ≤ 19 ∧ 2 ^ 10 ≤ k.top 10 ∧
    k.top 23 / 2 ^ 23 ≤ 17 ∧ 2 ^ 23 ≤ k.top 23 := by
  have := known_cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The numbers that were entered. -/
def Reading.entered (V : Reading σ W S) (width : ℕ) (words : List (List W)) (w l : ℕ) : ℕ := num width (V.row (words.getD w []) l)
theorem Reading.Words.first {k width words} (h : V.Words u k n width words) : words.headI.length = width := by
  have := (top_facts h.1).2.1
  cases words with
  | nil => have := h.2.2.1; simp at this; omega
  | cons x _ => exact (h.2.2.2 x (by simp)).1
theorem Reading.Words.word {k width words} (h : V.Words u k n width words) {i : ℕ} (hi : i < words.length) :
    V.IsWord u n ⟨words[i].map .Is, 2 ^ width - 1⟩ (V.entered width words i) := by
  have := (h.2.2.2 _ (List.getElem_mem hi)).word
  rwa [← List.getD_eq_getElem _ [] hi] at this ⊢

namespace Units
variable (C : Units G V n) (hn : n < lanes)
include C hn
/-- A word and its turn add up. -/
theorem doubled {x f size} {e : ℕ × Bool} {U : ℕ → ℤ} {off b : ℕ} (hb : b ≤ 30) (hs : 0 < size) (h : V.IsWord u n x f) (small : x.top < 2 ^ b)
    (small' : (chainBound (x.top, off) e).1 < 2 ^ b) (hf : V.Each u n fun l => (f l : ℤ) = U l + off) :
    V.Gives (108 * b) u (do G.total [x, ← G.turned x size e.1 e.2]) fun y u' => ∃ g, V.IsWord u' n y g ∧
      y.top = (chainBound (x.top, off) e).1 ∧ V.Each u' n fun l => (g l : ℤ) = chainGrow size n U e l + (chainBound (x.top, off) e).2 := by
  have hl : x.digits.length ≤ b := h.2.1 ▸ Nat.size_le.2 small
  refine C.bind (C.turned' hn hs h) (by omega) fun y u' l hy => ?_
  have e1 : ([x, y].map fun x : Word W => x.top).sum = (chainBound (x.top, off) e).1 := by
    simp only [chainBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hy.2]; split <;> simp [two_mul]
  refine (C.total' (c := 2) (.cons (l.word h) (.cons hy.1 .nil)) le_rfl (by omega) hb (e1 ▸ small')).mono (by omega) fun z u'' l' hz =>
    ⟨⟨_, hz.1, hz.2.trans e1, fun a k hk => ?_⟩, rfl⟩
  have a' := l.agrees (l'.agrees a)
  have h1 := hf a' k hk
  have h2 := hf a' _ (source_lt (size := size) (e := e.1) hk)
  have h3 := h.2.2 a' _ (source_lt (size := size) (e := e.1) hk)
  have h4 := Nat.lt_size_self x.top
  have h5 : Code.turn size n e.1 U k = U (turnSource size n e.1 k) := rfl
  simp only [chainBound, chainGrow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  generalize 2 ^ x.top.size = P at *
  cases e.2 <;> simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Pi.sub_apply, h5] <;> omega

theorem operands' {k width words} (hw : width = 10 ∨ width = 23) (h : V.Words u k n width words) :
    V.Gives (330 * (width + 3)) u (G.operands k words) fun all u' => ∃ fs, List.Forall₂ (V.IsWord u' n) all fs ∧ all.length ≤ 4 ∧
      (all.map fun x : Word W => x.top).sum = k.top width ∧
      V.Each u' n fun l => (((fs.map (· l)).sum : ℕ) : ℤ) = k.row n (fun w i => (V.entered width words w i : ℤ)) l + k.offset width := by
  unfold Gates.operands
  refine C.needs h.2.2.1 ?_
  rw [h.first]
  cases k with
  | leaders f =>
    have hl : words.length = f + 1 := h.2.2.1
    refine C.pure ⟨(List.range (f + 1)).map (V.entered width words), ?_, by simpa using h.2.2.1 ▸ (top_facts h.1).1, ?_, fun _ l _ => ?_⟩
    · refine List.forall₂_iff_get.2 ⟨by simp [hl], fun i h1 h2 => ?_⟩
      simpa using h.word (by simpa using h1)
    · simp [Code.top, Function.comp_def, hl]
    · simp only [Code.row, Code.offset, List.map_map, Function.comp_def, Finset.sum_apply, Nat.cast_zero, add_zero]
      rw [← Nat.cast_sum]; rfl
  | circulant c =>
    obtain ⟨hs, hne, h3, hb⟩ := circle_facts h.1 hw
    have hl : words.length = 2 + c.third.isSome.toNat := h.2.2.1
    have hd : c.size ∣ n := h.2.1
    have hw' : width ≤ 23 := by omega
    let x (w i : ℕ) : ℤ := V.entered width words w i
    let U₀ : ℕ → ℤ := x 1 + c.third.elim 0 (Code.turn c.size n · (x 2))
    let b₀ : ℕ × ℕ := ((2 ^ width - 1) * 2 ^ c.third.isSome.toNat, 0)
    dsimp only
    refine C.entries (by simp; omega) ?_
    refine C.bind (k₁ := 108 * (width + 3)) (p := fun y u' => ∃ g, V.IsWord u' n y g ∧ y.top = b₀.1 ∧ V.Each u' n fun l => (g l : ℤ) = U₀ l + b₀.2)
      ?_ (by omega) fun y u₁ l₁ hy => ?_
    · have w1 := h.word (i := 1) (by omega)
      cases e : c.third with
      | none => exact C.pure ⟨_, by simpa using w1, by simp [b₀, e], fun _ l _ => by simp [U₀, b₀, e, x]⟩
      | some r =>
        simp only [e, Option.isSome_some, Bool.toNat_true] at hl
        have w2 := h.word (i := 2) (by omega)
        refine C.entries (by simp; omega) ?_
        simp only [List.getElem_map]
        have hp := Nat.two_pow_pos width
        refine C.bind (C.turned' hn hs w2) (by simp [(h.2.2.2 _ (List.getElem_mem _)).1]; omega) fun z u' l hz => ?_
        refine (C.total' (b := width + 3) (c := 2) (.cons (l.word w1) (.cons hz.1 .nil)) le_rfl (by omega) (by omega)
          (by simp [hz.2, pow_add]; omega)).mono
          (by simp [(h.2.2.2 _ (List.getElem_mem _)).1]; omega) fun z u'' l' hz' =>
            ⟨⟨_, hz'.1, by simp [hz'.2, hz.2, b₀, e]; omega, fun _ l _ => by simp [U₀, b₀, e, x, Code.turn, turnSource]⟩, rfl⟩
    obtain ⟨init, last, hf⟩ := (List.eq_nil_or_concat' c.factors).resolve_left hne
    have h2 : init.length ≤ 2 := by simp [hf] at h3; omega
    have hb' : ∀ i ≤ init.length, ((init.take i).foldl chainBound b₀).1 < 2 ^ (width + 3) := fun i hi => by
      have := hb i (by simp [hf]; omega); rwa [hf, List.take_append_of_le_length hi] at this
    have e1 : Code.chain width c = chainBound (init.foldl chainBound b₀) last := by rw [Code.chain, hf, List.foldl_append]; rfl
    have e2 (l) : (Code.circulant c).row n x l = x 0 l + chainGrow c.size n (init.foldl (chainGrow c.size n) U₀) last (turnSource c.size n c.shift l) := by
      rw [Code.row, hf, List.foldl_append]; rfl
    rw [hf, List.dropLast_concat]
    refine C.bind ((C.foldlM (k := 108 * (width + 3)) (fun i y u' => ∃ g, V.IsWord u' n y g ∧ y.top = ((init.take i).foldl chainBound b₀).1 ∧
      V.Each u' n fun l => (g l : ℤ) = (init.take i).foldl (chainGrow c.size n) U₀ l + ((init.take i).foldl chainBound b₀).2) hy
      fun i hi y u' _ hy => ?_).more (k' := 2 * (108 * (width + 3))) (Nat.mul_le_mul_right _ h2)) (by omega) fun y u₂ l₂ hy => ?_
    · obtain ⟨g, w, e, v⟩ := hy
      have s := hb' (i + 1) hi
      rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_append] at *
      have := C.doubled hn (e := init[i]) (by omega) hs w (e ▸ hb' i hi.le) (by rw [e]; exact s) v
      rwa [e] at this
    obtain ⟨g, w, e, v⟩ := hy
    rw [List.take_length] at e v
    have small := hb' _ le_rfl
    rw [List.take_length, ← e] at small
    have hl' : y.digits.length ≤ width + 3 := w.2.1 ▸ Nat.size_le.2 small
    refine C.entries (by simp) ?_
    rw [show (init ++ [last])[(init ++ [last]).length - 1]'(by simp) = last by simp]
    refine C.bind (C.turned' hn hs w) (by omega) fun a u₃ l₃ ha => ?_
    refine C.entries (by simp; omega) ?_
    refine C.bind (C.turned' hn hs (l₃.word w)) (by omega) fun b u₄ l₄ hb' => C.pure ⟨_, .cons
      (by simpa using l₄.word (l₃.word (l₂.word (l₁.word (h.word (i := 0) (by omega)))))) (.cons (l₄.word ha.1) (.cons hb'.1 .nil)),
        by simp, ?_, fun a' l hl => ?_⟩
    · simp only [Code.top, e1, chainBound, ← e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha.2, hb'.2, List.getElem_map]
      cases last.2 <;> simp [two_mul]
    · have a₂ := l₃.agrees (l₄.agrees a')
      have h1 := v a₂ _ (source_lt (size := c.size) (e := c.shift) hl)
      have h2 := v a₂ _ (source_lt (size := c.size) (e := c.shift + last.1) hl)
      have h3 := w.2.2 a₂ _ (source_lt (size := c.size) (e := c.shift + last.1) hl)
      have h4 := Nat.lt_size_self y.top
      show _ = Code.row n x _ l + _
      rw [e2, Code.offset, e1]
      generalize List.foldl (chainGrow c.size n) U₀ _ = U at *
      have h6 : Code.turn c.size n last.1 U (turnSource c.size n c.shift l) = U (turnSource c.size n (c.shift + last.1) l) :=
        congrArg U (source_source hs hd hl)
      simp only [chainBound, chainGrow, ← e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x] at *
      generalize 2 ^ y.top.size = P at *
      cases last.2 <;> simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Pi.sub_apply, h6] <;> omega

/-- The line, with at most two further words. -/
theorem line' {k width words} {further : List (List W × ℕ)} {gs : List (ℕ → ℕ)} (c : ℕ) (hw : width = 10 ∨ width = 23)
    (h : V.Words u k n width words) (hf : List.Forall₂ (V.IsWord u n) (further.map fun x => ⟨x.1.map .Is, x.2⟩) gs)
    (few : further.length ≤ c ∧ c ≤ 2) (small : (further.map (·.2)).sum ≤ 1024) :
    V.Gives (330 * (width + 3) + (width + 5) * (38 * (4 + c) + 29)) u (G.line k words further) fun y u' =>
      V.IsWord u' n y (fun l => V.line k n width words l + (gs.map (· l)).sum) ∧ y.top = k.top width + (further.map (·.2)).sum := by
  unfold Gates.line
  refine C.bind (C.operands' hn hw h) (by omega) ?_
  rintro all u' l ⟨fs, w, len, top, v⟩
  have e : ((all ++ further.map fun x => (⟨x.1.map .Is, x.2⟩ : Word W)).map fun x : Word W => x.top).sum = k.top width + (further.map (·.2)).sum := by
    simp [top, Function.comp_def]
  have := top_facts h.1
  refine (C.total' (b := width + 5) (c := 4 + c) (List.rel_append w (hf.imp fun _ _ => l.word)) (by simp; omega) (by omega) (by omega)
    (by rw [e]; rcases hw with rfl | rfl <;> omega)).mono (by omega) fun y u'' l' hy => ⟨⟨?_, hy.2.trans e⟩, rfl⟩
  have key : V.Each u'' n fun l => ((fs ++ gs).map (· l)).sum = V.line k n width words l + (gs.map (· l)).sum :=
    (l'.each v).mono fun l _ e => by
      rw [List.map_append, List.sum_append, Reading.line]
      exact congrArg (· + _) ((Int.toNat_natCast _).symm.trans (congrArg Int.toNat e))
  exact ⟨⟨hy.1.1.1, (hy.1.1.2.and key).mono fun _ _ e => e.1.trans (congrArg bit e.2)⟩, hy.1.2.1, (hy.1.2.2.and key).mono fun _ _ e => e.2.ge.trans e.1⟩
end Units
end Refine.Yedoma
