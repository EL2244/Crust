import NistP.Small.Across.Replace
import NistP.Small.Across.Acts
import NistP.Small.Across.Strict
/-! # The text never calls the functions behind the stand-in -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge NistP.Edge.Sym
variable {P : Program} {Y Y' : Outside} {symbol : String} {F : Func} {bad : String → Bool}


/-- As AnswersWith, from memories that hold no address of a function of these names. -/
def AnswersFrom (Y : Outside) (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι d k h x y r s valid, Strings C D.consts ι (min n D.form.size) d k h x y r s valid a →
    ∀ m args w, Clean own m → P.Loaded m → Sym.Ins m (Text.entry D a n).objs (Text.entry D a n).params args w → ((Text.entry D a n).params.zip args).Pairwise (PairOk (Text.entry D a n)) →
      (∀ g ∈ Text.givenOver D a (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) ι w) →
      ∃ o out, Edge.Call P Y (Text.entry D a n).name args m ((Text.entry D a n).Gives m args o) ∧
        Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s valid a out

/-- As Forgets, from such memories. -/
def ForgetsFrom (P : Program) (Y : Outside) (u : Sum) (k first : ℕ) (but : ℕ → Bool) : Prop := ∃ φ : List W → List W,
  (∀ m args x, Clean own m → P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args (φ x))) ∧
  ∀ x x', (∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) → (φ x).getLast? = (φ x').getLast? → Text.Equally first but (φ x) (φ x')

theorem plain_ins {m objs} : ∀ {ps args x}, Sym.Ins m objs ps args x → ∀ v ∈ args, Plain bad v
  | [], [], _, _ => nofun
  | .word :: _, _ :: _, _, ⟨_, _, _, e, h⟩ => List.forall_mem_cons.2 ⟨e ▸ plain_int _, plain_ins h⟩
  | .num _ :: _, _ :: _, _, ⟨e, h⟩ => List.forall_mem_cons.2 ⟨e ▸ plain_int _, plain_ins h⟩
  | .arr .. :: _, _ :: _, _, ⟨_, _, _, _, _, e, _, _, _, _, _, _, h⟩ => List.forall_mem_cons.2 ⟨e ▸ plain_ptr _, plain_ins h⟩

theorem Becomes.clean {m m' w o n mem out} (h : Becomes m m' w o n mem out) (c : Clean bad m) : Clean bad m' := fun b i => by
  obtain ⟨s, f, h1, h2⟩ := h
  have inside {v k l} (a : Has m' v k l) (z : Inside v k b i) : PlainCell bad (m'.cell b i) := by
    obtain ⟨q, rfl, rfl, lo, hi⟩ := z
    rcases a with a | ⟨_, ⟨⟩, -, a⟩
    · omega
    · rw [show i = q.off + (i - q.off) by omega, a _ (by omega)]; exact nofun
  by_cases lt : b < m.size
  · by_cases z : Inside w (8 * memoryWords) b i ∨ Inside o n b i
    · exact z.elim (inside h1) (inside h2)
    · exact (f b lt).2 i z ▸ c b i
  · rw [Mem.cell, show m'[b]? = none by simp; omega]; exact nofun

theorem Does.clean {runs free f J control pr w t a b o m v m'} (h : Does runs free f J control pr w t a b o m v m') (c : Clean bad m) : Plain bad v ∧ Clean bad m' := by
  obtain ⟨_, -, ⟨-, rfl, k⟩ | ⟨_, -, -, rfl, k⟩⟩ := h <;> exact ⟨plain_int _, k.clean c⟩

section
variable (new : P.funcs.lookup symbol = none) (code : P.funcs.all (avoids own ·.2.body))
  (same : ∀ a m v m', Clean own m → Edge.Ran (P.with symbol F) Y symbol a m v m' → Y' symbol a m = some (v, m') ∧ Plain own v ∧ Clean own m')
  (named : ∀ f a m r, Y f a m = some r → own f)
include new code same named

theorem replace_named {g a m v m'} (hg : own g = false) (ha : ∀ x ∈ a, Plain own x) (hm : Clean own m) (h : Edge.Ran (P.with symbol F) Y g a m v m') : Edge.Ran P Y' g a m v m' :=
  replace_clean new code same (fun f _ z a m _ _ _ e => by rw [named f a m _ e] at z; cases z) hg ha hm h

theorem answers_from {C D X a n} (nm : own (Text.entry D a n).name = false) (h : Text.AnswersWith Y C D X (P.with symbol F) a n) : AnswersFrom Y' C D X P a n :=
  fun ι d k h' x y r s valid st m args w c ld I pw g =>
    let ⟨o, out, ⟨v, m', e, z⟩, rest⟩ := h ι d k h' x y r s valid st m args w ld I pw g
    ⟨o, out, ⟨v, m', replace_named new code same named nm (plain_ins I) c e, z⟩, rest⟩

theorem forgets_from {u k first but} (nm : own u.name = false) (h : Text.Forgets (P.with symbol F) Y u k first but) : ForgetsFrom P Y' u k first but :=
  let ⟨φ, a, b⟩ := h
  ⟨φ, fun m args x c ld I pw => let ⟨v, m', e, z⟩ := a m args x ld I pw; ⟨v, m', replace_named new code same named nm (plain_ins I) c e, z⟩, b⟩
end

theorem own_machine (s : String) : own ("fastp_machine" ++ s) := by simp [own, String.startsWith_string_iff]
theorem own_left (s : String) : own ("fastp_left" ++ s) := by simp [own, String.startsWith_string_iff]

theorem Named.own {D f} (h : Named D f) : own f := by
  rcases h with rfl | h
  · rfl
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h
    have := List.find?_some e
    simp only [beq_iff_eq] at this
    split at this <;> subst this
    exacts [own_machine _, own_left _]
theorem own_call (s : String) : own ("fastp_call" ++ s) = false := by
  have n (t : String) (c : Char) (h : t.toList[7]? = some c) (hc : c ≠ 'a') (e : t.toList <+: ("fastp_call" ++ s).toList) : False := by
    obtain ⟨r, e⟩ := e
    have := congrArg (·[7]?) e
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h] at this
    simp [String.toList_append] at this; exact hc this
  have m : ¬ "fastp_machine".toList <+: ("fastp_call" ++ s).toList := fun ⟨r, e⟩ => by have := congrArg (·[6]?) e; simp [String.toList_append] at this
  rw [Bool.eq_false_iff]
  simp only [own, ne_eq, Bool.or_eq_true, beq_iff_eq, String.startsWith_string_iff]
  exact fun h => h.elim (·.elim (fun e => n "fastp_control" 'o' rfl (by decide) (e ▸ List.prefix_rfl)) m) (n "fastp_left" 'e' rfl (by decide))

end NistP.Small.Across
