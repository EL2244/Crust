import NistP.Cores.P521Avx2.Tower
import NistP.Cores.P521Avx2.NarrowSound
import NistP.Arith.Sound
/-! # What the checks of `Tower.lean` prove -/
namespace NistP.Halves
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith

variable {F : Calls} {t : Table} {l : List Split}

theorem Inlines.set {w : Sym.Trie Fn} (h : Inlines F w) {i g} (e : ∀ x, F.fn i x = g.eval F x) : Inlines F (w.set i g) := by
  intro j u q
  rw [Sym.Trie.get_set] at q
  split at q
  · cases q; subst j; exact e
  · exact h j u q

theorem split_fn (I : Implements F t) (h : splitsOk t l = true) {s} (hs : s ∈ l) (x) : F.fn s.g x = s.fn.eval F x := by
  have := List.all_eq_true.1 h s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact (I _ _ this.1 x).1

theorem wrappers_inlines (I : Implements F t) : ∀ {l : List Split}, splitsOk t l = true → Inlines F (wrappers l)
  | [], _ => Inlines.nil F
  | s :: r, h => by
    have g := split_fn I h (List.mem_cons_self ..)
    simp only [splitsOk, List.all_cons, Bool.and_eq_true] at h
    refine Inlines.set (wrappers_inlines I h.2) ?_
    have := h.1.2
    split at this
    · rename_i k hk
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact roundTrip_fn g (fun x => (I _ _ hk x).1) this.1.1 this.1.2 this.2
    · cases this

theorem split_body (I : Implements F t) (h : splitsOk t l = true) {s} (hs : s ∈ l) {w k b} (hw : Inlines F w)
    (hk : ∀ x, F.fn s.f x = k.eval F x) (e : s.body w k = some b) (x) : F.fn s.g x = b.eval F x := by
  rw [split_fn I h hs, clean_sound (Inlines.set hw hk) e]

/-- STATUS: specifications that pass `itemsOk` hold of the functions on halves.
It is stated given the specifications in `done`, splits that pass `splitsOk`, and functions whose assumptions always hold. -/
theorem items_sound (I : Implements F t) (h : splitsOk t l = true) (hp : ∀ i x, F.pre i x) {ks}
    (hk : ∀ i k, ks i = some k → ∀ x, F.fn i x = k.eval F x) : ∀ (r : List Item) (done : List (Nat × Spec)),
    (∀ e ∈ done, e.2.Holds (F.fn e.1) (F.pre e.1)) → itemsOk ks l done r = true →
    ∀ x ∈ r, x.spec.Holds (F.fn x.g) (F.pre x.g) ∧ x.spec.inp.elems.length = x.spec.prog.nIn
  | [], _, _, _, _, m => nomatch m
  | y :: r, done, hd, e, x, m => by
    simp only [itemsOk, Bool.and_eq_true] at e
    have hy : y.spec.Holds (F.fn y.g) (F.pre y.g) ∧ y.spec.inp.elems.length = y.spec.prog.nIn := by
      have a := e.1
      unfold Item.ok at a
      split at a
      · rename_i s hs
        split at a
        · rename_i b hb
          obtain ⟨k, k1, k2⟩ := Option.bind_eq_some_iff.1 hb
          simp only [Bool.and_eq_true, beq_iff_eq] at a
          have c := check_sound F _ _ _ _ _ (fun e he => by
            obtain ⟨u, -, hu⟩ := List.mem_filterMap.1 he
            exact hd e (List.mem_of_getElem? hu)) a.1
          have g : s.g = y.g := by simpa using List.find?_some hs
          refine ⟨fun z hz => ⟨hp _ _, ?_⟩, a.2⟩
          rw [← g, split_body I h (List.mem_of_find?_eq_some hs) (wrappers_inlines I h) (hk _ _ k1) k2]
          exact (c z hz).2
        · cases a
      · cases a
    rcases List.mem_cons.1 m with rfl | m
    · exact hy
    · refine items_sound I h hp hk r _ (fun u hu => ?_) e.2 x m
      rcases List.mem_append.1 hu with hu | hu
      · exact hd u hu
      · obtain rfl := List.mem_singleton.1 hu; exact hy.1

end NistP.Halves
