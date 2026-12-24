import Gyre.Band.Engine.Strong.Proof.Late
import Gyre.Engine.Proof.StrongTied
import Gyre.Engine.Proof.Formed
/-! # The middle game beside the late reduction -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Online (muOf)
open Gyre.Band (Shown)
open Gyre.Band.Circuit (outcome attempt_law)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces dOf Memory keyOf look Has look_cons has_cons)
open Gyre.Band.Released (Entry openAt)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {k : KeyDraw}
attribute [local irreducible] accepted third publicPart skeleton moved result

theorem script_three (sid : Sid p) (os : List (List (List Fq))) (c : Cache p) (V : View p) :
    let o₁ := os.flatMap (·.getD 0 []); let o₂ := os.flatMap (·.getD 1 []); let o₃ := os.flatMap (·.getD 2 [])
    let c₃ := (sid, V ++ [.shown o₁, .shown o₂], o₃) :: (sid, V ++ [.shown o₁], o₂) :: (sid, V, o₁) :: c
    script band sid os c 3 V = (os.find? (3 < ·.length)).elim c₃ fun o =>
      (sid, V ++ [.shown o₁, .shown o₂, .shown o₃], o.getD 3 []) :: c₃ := by
  intro o₁ o₂ o₃ c₃
  rw [show c₃ = (sid, V ++ [.shown o₁] ++ [.shown o₂], o₃) :: (sid, V ++ [.shown o₁], o₂) :: (sid, V, o₁) :: c by simp [c₃],
    show V ++ [Event.shown o₁, .shown o₂, .shown o₃] = V ++ [.shown o₁] ++ [.shown o₂] ++ [.shown o₃] by simp]
  rfl
theorem openAt_get (i : ℕ) {es : List Entry} {n : ℕ} {e : Entry} (h : es[n]? = some e) :
    ∃ e' : Entry, (openAt i es).2[n]? = some e' ∧ e'.msg = e.msg ∧ e'.shown = e.shown ∧ e'.sig = e.sig := by
  unfold openAt
  cases hi : es[i]? with
  | none => exact ⟨e, h, rfl, rfl, rfl⟩
  | some x =>
    by_cases hn : i = n
    · subst hn
      rw [hi] at h; cases h
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1, rfl, rfl, rfl⟩
    · exact ⟨e, (List.getElem?_set_ne hn).trans h, rfl, rfl, rfl⟩
theorem openAt_opened (i : ℕ) {es : List Entry} {n : ℕ} {e : Entry} (h : (openAt i es).2[n]? = some e) : n = i ∨ es[n]? = some e := by
  by_cases hn : i = n
  · exact .inl hn.symm
  · unfold openAt at h
    cases hi : es[i]? <;> rw [hi] at h
    · exact .inr h
    · exact .inr ((List.getElem?_set_ne hn).symm.trans h)
theorem openAt_length (i : ℕ) (es : List Entry) : (openAt i es).2.length = es.length := by
  unfold openAt; cases es[i]? <;> simp

variable (H E)
/-- What is known of the last opening of a set. -/
def Known (g : ℕ) (s : State p) (c : Cache p) (es : List Entry) (sid : Sid p) (V : View p) (n : ℕ) : Prop :=
  ∃ name w B M V₀ o₁ o₂ o₃ i e, sid = (.sign name w B, M) ∧ V = V₀ ++ [.shown o₁, .shown o₂, .shown o₃] ∧ s.born[g]? = some name.members ∧
    (∃ j, (s.stored j name).isSome) ∧ (skeleton band H E sid V₀).1.front.1 = 3 ∧
    accepted H E name (skeleton band H E sid V₀).1.front.2.2 o₁ o₂ o₃ = some i ∧ es[n]? = some e ∧
    ((skeleton band H E sid V₀).1.front.2.2.getD i ([], [])).2 = e.msg ∧
    fed (publicPart H E name ((skeleton band H E sid V₀).1.front.2.2.getD i ([], [])))
      (parts H E name (skeleton band H E sid V₀).1.front.2.2 o₁ o₂ o₃ i ++ [third (e.shown.2.2.getD 0)]) = .ret e.sig ∧
    look c sid V = third (e.shown.2.2.getD 0) ∧ Has c sid V ∧ Has c sid V₀ ∧ Has c sid (V₀ ++ [.shown o₁]) ∧
    Has c sid (V₀ ++ [.shown o₁, .shown o₂])
structure Tied (g : ℕ) (s : State p) (z : Side p) (zl : LSide p) : Prop where
  count : zl.1.1.2 = z.1.2 ∧ zl.2.length = z.2.1 ∧ z.1.2 = z.2.1
  rest : ∀ sid V, (∀ i, (sid, V, i) ∉ zl.1.2) → look z.1.1 sid V = look zl.1.1.1 sid V ∧ (Has z.1.1 sid V ↔ Has zl.1.1.1 sid V)
  known : ∀ sid V n, (sid, V, n) ∈ zl.1.2 → Known H E g s z.1.1 zl.2 sid V n
  opened : ∀ n e, zl.2[n]? = some e → e.opened → ∃ sid V a, (sid, V, n) ∈ zl.1.2 ∧ (sid, V, a) ∈ s.first
variable {H E}
theorem Known.mono {g s s₁ c es sid V n} (h : Known (p := p) H E g s c es sid V n) (hs : Extends s s₁) :
    Known H E g s₁ c es sid V n := by
  obtain ⟨name, w, B, M, V₀, o₁, o₂, o₃, i, e, a, b, hb, ⟨j, hj⟩, r⟩ := h
  exact ⟨name, w, B, M, V₀, o₁, o₂, o₃, i, e, a, b, hs.born_get hb, ⟨j, hs.isSome hj⟩, r⟩
theorem Tied.mono {g s s₁ z zl} (h : Tied (p := p) H E g s z zl) (hs : Extends s s₁) : Tied H E g s₁ z zl :=
  ⟨h.count, h.rest, fun _ _ _ x => (h.known _ _ _ x).mono hs, fun n e a b =>
    let ⟨sid, V, c, x, y⟩ := h.opened n e a b; ⟨sid, V, c, x, hs.first.subset y⟩⟩
/-- The mask of an accepted attempt opens. -/
theorem Tied.open {g s z zl sid V n a} (h : Tied (p := p) H E g s z zl) (hn : (sid, V, n) ∈ zl.1.2) (ha : (sid, V, a) ∈ s.first) :
    Tied H E g s z (zl.1, (openAt n zl.2).2) := by
  refine ⟨⟨h.count.1, (openAt_length _ _).trans h.count.2.1, h.count.2.2⟩, h.rest, fun sid' V' n' x => ?_, fun m e he ho => ?_⟩
  · obtain ⟨name, w, B, M, V₀, o₁, o₂, o₃, i, e, a, b, c, d, f, g, he, r⟩ := h.known _ _ _ x
    obtain ⟨e', he', e₁, e₂, e₃⟩ := openAt_get n he
    exact ⟨name, w, B, M, V₀, o₁, o₂, o₃, i, e', a, b, c, d, f, g, he', by rw [e₁, e₂, e₃]; exact r⟩
  · rcases openAt_opened n he with rfl | he
    · exact ⟨sid, V, a, hn, ha⟩
    · exact h.opened m e he ho
/-- A set begins. -/
theorem Tied.begin {g s z zl V note name w B M} (δ : ℕ → Draw) (h : Tied (p := p) H E g s z zl)
    (hm : ∀ i, ((Task.sign name w B, M), V, i) ∉ zl.1.2) (hh : ¬ Has z.1.1 (.sign name w B, M) V)
    (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (hb : s.born[g]? = some name.members)
    (hs : ∃ j, (s.stored j name).isSome) (hk : (skeleton band H E (.sign name w B, M) V).1.front.1 = 3)
    (hn : (skeleton band H E (.sign name w B, M) V).1.front.2.2 = note) (log : List Bytes) :
    let c := script band (.sign name w B, M) (fulls H E k δ z.2.1 note) z.1.1 3 V
    let zl' := begun H E k δ name (.sign name w B, M) V note zl
    look c (.sign name w B, M) V = look zl'.1.1.1 (.sign name w B, M) V ∧
      Tied H E g s ((c, z.1.2 + note.length), z.2.1 + note.length, log) zl' := by
  intro c zl'
  obtain ⟨c₁, c₂, c₃⟩ := h.count
  have facts := set_facts H E k h₁ h₂ δ z.2.1 note
  have mid : c = _ := script_three (.sign name w B, M) (fulls H E k δ z.2.1 note) z.1.1 V
  have lt := script_three (.sign name w B, M) (views H E k δ z.2.1 note) zl.1.1.1 V
  rw [flat_views H E k δ _ _ 0 (by omega), flat_views H E k δ _ _ 1 (by omega), flat_views H E k δ _ _ 2 (by omega)] at mid
  dsimp only at lt facts
  rw [views_short, Option.elim_none] at lt
  have out : zl' = begun H E k δ name (.sign name w B, M) V note zl := rfl
  clear_value c zl'
  unfold begun at out
  dsimp only at out
  rw [c₂, lt] at out
  generalize (views H E k δ z.2.1 note).flatMap (·.getD 0 []) = o₁ at *
  generalize (views H E k δ z.2.1 note).flatMap (·.getD 1 []) = o₂ at *
  generalize (views H E k δ z.2.1 note).flatMap (·.getD 2 []) = o₃ at *
  generalize hsid : ((Task.sign name w B, M) : Sid p) = sid at *
  have n₁ : ¬ (V ++ [Event.shown o₁] = V) := by simp
  have n₂ : ¬ (V ++ [Event.shown o₁, .shown o₂] = V) := by simp
  have n₃ : ¬ (V ++ [Event.shown o₁, .shown o₂] = V ++ [.shown o₁]) := by simp
  have n₄ : ¬ (V ++ [Event.shown o₁, .shown o₂, .shown o₃] = V) := by simp
  simp only [look_cons, n₁, n₂, n₃, and_false, if_false, and_self, if_true] at out
  have old : ∀ sid' V' n, (sid', V', n) ∈ zl.1.2 → ¬ (sid = sid' ∧ V = V') ∧ ¬ (sid = sid' ∧ V ++ [.shown o₁] = V') ∧
      ¬ (sid = sid' ∧ V ++ [.shown o₁, .shown o₂] = V') ∧ ¬ (sid = sid' ∧ V ++ [.shown o₁, .shown o₂, .shown o₃] = V') := by
    intro sid' V' n x
    obtain ⟨_, _, _, _, V₀, a, b, c, _, _, -, rfl, -, -, -, -, -, -, -, -, -, y₀, y₁, y₂⟩ := h.known _ _ _ x
    refine ⟨fun ⟨e, e'⟩ => hm n (e ▸ e' ▸ x), fun ⟨e, e'⟩ => hh ?_, fun ⟨e, e'⟩ => hh ?_, fun ⟨e, e'⟩ => hh ?_⟩
    · have : V = V₀ ++ [.shown a, .shown b] :=
        (List.append_inj' (show V ++ [.shown o₁] = (V₀ ++ [.shown a, .shown b]) ++ [.shown c] by simpa using e') rfl).1
      rw [this, e]; exact y₂
    · have : V = V₀ ++ [.shown a] :=
        (List.append_inj' (show V ++ [.shown o₁, .shown o₂] = (V₀ ++ [.shown a]) ++ [.shown b, .shown c] by simpa using e') rfl).1
      rw [this, e]; exact y₁
    · rw [(List.append_inj' e' rfl).1, e]; exact y₀
  have grow : ∀ (n : ℕ) (e : Entry), zl.2[n]? = some e → (zl.2 ++ entries H E k δ z.2.1 note)[n]? = some e := fun n e he => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he
  have shut : ∀ (n : ℕ) (e : Entry), (zl.2 ++ entries H E k δ z.2.1 note)[n]? = some e → e.opened → zl.2[n]? = some e := by
    intro n e he ho
    by_cases hn : n < zl.2.length
    · rwa [List.getElem?_append_left hn] at he
    · rw [List.getElem?_append_right (by omega)] at he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_getElem? he)
      simp [entries] at ho
  have len : (zl.2 ++ entries H E k δ z.2.1 note).length = z.2.1 + note.length := by simp [entries, c₂]
  have keep (c' : Cache p) (hl : ∀ sid' V' n, (sid', V', n) ∈ zl.1.2 → look c' sid' V' = look z.1.1 sid' V')
      (hh : ∀ sid' V', Has z.1.1 sid' V' → Has c' sid' V') (sid' V' n) (x : (sid', V', n) ∈ zl.1.2) :
      Known H E g s c' (zl.2 ++ entries H E k δ z.2.1 note) sid' V' n := by
    obtain ⟨name, w, B, M, V₀, a, b, b', i, e, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, y, y₂, y₀, y₁, y₃⟩ := h.known _ _ _ x
    exact ⟨name, w, B, M, V₀, a, b, b', i, e, r₁, r₂, r₃, r₄, r₅, r₆, grow _ _ r₇, r₈, r₉, (hl _ _ _ x).trans y, hh _ _ y₂, hh _ _ y₀,
      hh _ _ y₁, hh _ _ y₃⟩
  split at facts
  · rename_i ha
    rw [facts, Option.elim_none] at mid
    rw [ha, Option.elim_none] at out
    subst mid out
    refine ⟨by simp only [look_cons, n₁, n₂, and_false, if_false, and_self, if_true],
      ⟨by rw [c₁], len, by rw [c₃]⟩, fun sid' V' x => ?_, keep _ (fun sid' V' n x => ?_) fun sid' V' x => ?_, fun n e he ho => ?_⟩
    · simp only [look_cons, has_cons, (h.rest _ _ x).1, (h.rest _ _ x).2, and_self]
    · simp only [look_cons, if_neg (old _ _ _ x).1, if_neg (old _ _ _ x).2.1, if_neg (old _ _ _ x).2.2.1]
    · simp only [has_cons, x, or_true]
    · exact h.opened n e (shut n e he ho) ho
  · rename_i i ha
    obtain ⟨r, o, hr, ho, h3, hi, hf⟩ := facts
    rw [ho, Option.elim_some, h3] at mid
    rw [ha, Option.elim_some] at out
    subst mid out
    refine ⟨by simp only [look_cons, n₁, n₂, n₄, and_false, if_false, and_self, if_true],
      ⟨by rw [c₁], len, by rw [c₃]⟩, fun sid' V' x => ?_, fun sid' V' n x => ?_, fun n e he ho => ?_⟩
    · have x₁ : ¬ (sid = sid' ∧ V ++ [.shown o₁, .shown o₂, .shown o₃] = V') := by
        rintro ⟨rfl, rfl⟩; exact x _ List.mem_cons_self
      have x₂ := h.rest sid' V' fun i y => x i (List.mem_cons_of_mem _ y)
      simp only [look_cons, has_cons, x₁, if_false, false_or, x₂.1, x₂.2, and_self]
    · rcases List.mem_cons.1 x with x | x
      · cases x
        have he : (zl.2 ++ entries H E k δ z.2.1 note)[zl.1.1.2 + i]? = some ⟨note[i].2, r.1, r.2, false⟩ := by
          rw [List.getElem?_append_right (by omega), show zl.1.1.2 + i - zl.2.length = i by omega]
          simp only [results, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hr
          simp only [entries, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, hr]
        refine ⟨name, w, B, M, V, o₁, o₂, o₃, i, _, hsid.symm, rfl, hb, hs, hk, by rw [hn]; exact ha, he, ?_, by rw [hn]; exact hf, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hn, List.getD_eq_getElem _ _ hi]
        · simp only [look_cons, and_self, if_true]
        all_goals simp only [has_cons, and_self, true_or, or_true]
      · refine keep _ (fun sid' V' n x => ?_) (fun sid' V' x => ?_) _ _ _ x
        · simp only [look_cons, if_neg (old _ _ _ x).1, if_neg (old _ _ _ x).2.1, if_neg (old _ _ _ x).2.2.1, if_neg (old _ _ _ x).2.2.2]
        · simp only [has_cons, x, or_true]
    · obtain ⟨sid', V', a, x, y⟩ := h.opened n e (shut n e he ho) ho
      exact ⟨sid', V', a, List.mem_cons_of_mem _ x, y⟩
end Gyre.Engine.BandStrong
