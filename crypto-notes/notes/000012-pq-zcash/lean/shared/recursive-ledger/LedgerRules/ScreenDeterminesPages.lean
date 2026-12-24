import LedgerRules.ScreenBytes
/-! The bytes on the screen fix the pages: the user's test on pages is a test on what is drawn. -/
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat
variable {W : Type} {P : Par} {un : W → Nat}
/-- k: text words of the version -/
def ScreenPages.Fit (k : Nat) : Pg W → Prop
  | .pg (.acct _ _ t n) => t < 256 ^ 8 ∧ n < 256 ^ 8 | .pg (.text t) => t.length = k | .inf _ _ ns => ∀ n ∈ ns, n.natAbs < 256 ^ 16 | _ => True
theorem le_lt {k n} : ∀ x ∈ le k n, x < 256 := fun _ m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; omega
theorem le_len {k n} : (le k n).length = k := by simp [le]
theorem esc_inj (on : ∀ c, P.off c = false) : ∀ l l' : List Nat, (∀ x ∈ l ++ l', x < 256) → l.flatMap (esc P) = l'.flatMap (esc P) → l = l'
  | [], [], _, _ => rfl
  | [], c :: _, _, e | c :: _, [], _, e => by simp only [flatMap_cons, esc] at e; split at e <;> cases e
  | a :: l, c :: l', b, e => by
    have i := esc_inj on l l' fun z m => b z (by simp at m ⊢; tauto)
    simp only [flatMap_cons, esc, on, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at e
    split at e <;> split at e <;> obtain ⟨x, y⟩ := cons.inj e
    · rw [x, i y]
    · next h _ => exact (h.2 x).elim
    · next h => exact (h.2 x.symm).elim
    · obtain ⟨x, y⟩ := append_inj y rfl
      rw [i y, (cons.inj (hex_inj [a] [c] (fun z m => b z (by simp at m ⊢; tauto)) (by simpa using x))).1]
theorem cut_inj : ∀ l l' : List Nat, l.length = l'.length → l.dropWhile (· == 0) = l'.dropWhile (· == 0) → l = l'
  | [], [], _, _ => rfl
  | a :: l, c :: l', n, e => by
    have k (u : List Nat) : (u.dropWhile (· == 0)).length ≤ u.length := (dropWhile_sublist _).length_le
    have := k l; have := k l'
    simp only [dropWhile_cons, beq_iff_eq, length_cons] at e n
    split at e <;> split at e
    · rw [cut_inj l l' (by omega) e]; simp [*]
    · have := congrArg length e; simp only [length_cons] at this; omega
    · have := congrArg length e; simp only [length_cons] at this; omega
    · exact e
variable (ui : ∀ a b, un a % 256 ^ 32 = un b % 256 ^ 32 → a = b)
variable [DecidableEq W]
include ui
omit [DecidableEq W] in
theorem words_inj : ∀ t t' : List W, t.length = t'.length → t.flatMap (le 32 <| un ·) = t'.flatMap (le 32 <| un ·) → t = t'
  | [], [], _, _ => rfl
  | a :: t, c :: t', n, e => by
    obtain ⟨x, y⟩ := append_inj e (le_len.trans le_len.symm)
    rw [ui _ _ (le_inj _ _ _ x), words_inj t t' (Nat.succ.inj n) y]
theorem body_inj (on : ∀ c, P.off c = false) {k} {p q : Pg W} (a : ScreenPages.Fit k p) (b : ScreenPages.Fit k q) (e : Pg.body P un p = Pg.body P un q) : p = q := by
  obtain p | ⟨t, w, ns⟩ := p <;> obtain q | ⟨t', w', ns'⟩ := q
  · have u8 {v v' : U} (h : le 8 v.toNat = le 8 v'.toNat) : v = v' := UInt64.toNat_inj.1 (by have := le_inj _ _ _ h; have := v.toNat_lt; have := v'.toNat_lt; omega)
    obtain ⟨x, y, t, n⟩ | ⟨v, _ | _⟩ | ⟨f, v⟩ | t := p <;> obtain ⟨x', y', t', n'⟩ | ⟨v', _ | _⟩ | ⟨f', v'⟩ | t' := q <;> obtain ⟨h, g⟩ := cons.inj e <;> try cases h
    · have g := hex_inj _ _ (fun z m => by simp only [mem_append] at m; rcases m with (((m | m) | m) | m) | ((m | m) | m) | m <;> exact le_lt _ m) g
      obtain ⟨g, g4⟩ := append_inj' g (le_len.trans le_len.symm); obtain ⟨g, g3⟩ := append_inj' g (le_len.trans le_len.symm)
      obtain ⟨g1, g2⟩ := append_inj' g (le_len.trans le_len.symm)
      have := le_inj _ _ _ g3; have := le_inj _ _ _ g4; have := a.1; have := a.2; have := b.1; have := b.2
      rw [ui _ _ (le_inj _ _ _ g1), ui _ _ (le_inj _ _ _ g2), show t = t' by omega, show n = n' by omega]
    · rw [u8 (hex_inj _ _ (fun z m => (mem_append.1 m).elim (le_lt _) (le_lt _)) g)]
    · rw [u8 (hex_inj _ _ (fun z m => (mem_append.1 m).elim (le_lt _) (le_lt _)) g)]
    · obtain ⟨x, rfl⟩ := to_inj (P := P) e; rw [ui _ _ x]
    · have s (t : List W) : ∀ z ∈ ((t.flatMap (le 32 <| un ·)).reverse.dropWhile (· == 0)).reverse, z < 256 := fun z m => by
        obtain ⟨_, _, m⟩ := mem_flatMap.1 (mem_reverse.1 ((dropWhile_sublist _).subset (mem_reverse.1 m))); exact le_lt _ m
      have n : t.length = t'.length := a.trans b.symm
      rw [words_inj ui t t' n (reverse_inj.1 (cut_inj _ _ (by simp [length_flatMap, le_len, map_const', n])
        (reverse_inj.1 (esc_inj on _ _ (fun z m => (mem_append.1 m).elim (s _ _) (s _ _)) g))))]
  · exact (apart _ _ _ _ (congrArg head? e)).elim
  · exact (apart _ _ _ _ (congrArg head? e.symm)).elim
  · obtain ⟨rfl, x, rfl⟩ := inf_inj (fun n m => (mem_append.1 m).elim (a n) (b n)) e; rw [ui _ _ x]
theorem drawK_inj (on : ∀ c, P.off c = false) {k} {ps qs : List (Pg W)} (a : ∀ p ∈ ps ++ qs, ScreenPages.Fit k p) (e : drawK P un ps = drawK P un qs) : ps = qs := by
  have := congrArg (cutAt []) e
  rw [cut_drawK on, cut_drawK on] at this
  exact ext_getElem (by simpa using congrArg length this) fun i h h' =>
    body_inj ui on (a _ (mem_append_left _ (getElem_mem h))) (a _ (mem_append_right _ (getElem_mem h'))) (by have := getElem_of_eq this (i := i) (by simpa using h); rwa [getElem_map, getElem_map] at this)
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.drawK_inj
