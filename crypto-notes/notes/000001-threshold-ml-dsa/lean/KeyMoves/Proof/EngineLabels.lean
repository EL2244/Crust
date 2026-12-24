import KeyMoves.Proof.EngineActs
import KeyMoves.Proof.Members

/-! # Labels, positions and lines of working keys -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical
open SeedEngine.Setting (hiddenKeys)
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ}

/-- The number in a label of the signer. -/
def number : Word T → Option ℕ | .seed _ _ (.other n) | .link _ _ _ (.other n) => some n | _ => none
theorem number_signer {w : Word T} (h : w.signer = false) : number w = none := by
  unfold number; split <;> first | rfl | cases h
namespace Plan
abbrev Spot (π : Plan D g) := (w : Serving D g) × (π.at' w).Mark
theorem number_word {w : Serving D g} {m : (π.at' w).Mark} (h : ∀ B, m.key ≠ .inr (.inr B)) : number (π.word w m) = some (π.label w m) := by
  unfold word; split
  exacts [rfl, rfl, by rcases e : m.key with _ | _ | B <;> simp_all]
variable (ok : π.Ok C k most ε)
include ok
theorem Ok.keyed {w : Serving D g} {m} (h : π.Drawn w m) (B) : m.key ≠ .inr (.inr B) := by
  cases m with
  | engine u => intro e; have := h.1; rw [show u.key = _ from e] at this; simp [hiddenKeys, (ok.teams w).2.2.2.2.1] at this
  | _ => nofun
theorem Ok.number {w : Serving D g} {m} (h : π.Drawn w m) : number (π.word w m) = some (π.label w m) := number_word (ok.keyed h)
theorem Ok.same {c c' : π.Spot} (h : π.Drawn c.1 c.2) (e : OnEngine.number (π.word c.1 c.2) = some (π.label c'.1 c'.2)) : c = c' :=
  ok.labels (Option.some.inj ((ok.number h).symm.trans e))
theorem Ok.cell_inj (hH : Injective D.H) {c c' : π.Spot} (h : π.Drawn c.1 c.2) (h' : π.Drawn c'.1 c'.2) {z z'}
    (e : (π.cell z c.1 c.2).2 = (π.cell z' c'.1 c'.2).2) : c = c' := ok.same h (by rw [hH e, ok.number h'])
theorem Ok.mem_plus (w : Serving D g) (j) : j ∈ (π.at' w).C'.1 ↔ j.val + 1 ∈ C.plus w.1.K := by
  rw [← (ok.teams w).2.2.2.2.2.2.2.2, Team.lines, mem_image]
  exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨i, h, e⟩ => (Fin.ext (Nat.succ_injective e) : i = j) ▸ h⟩
/-- Hidden streams and pads of honest pairs lie in the private table. -/
theorem Ok.cell_none (hC : C.Ok D) {w : Serving D g} {m} (h : π.Drawn w m) (hm : ∀ rid U, m ≠ .round rid U) (z) : (π.cell z w m).1 = none := by
  have pair {a : Sym2 (π.at' w).p.Party} (q : ∀ j ∈ a, j ∉ (π.at' w).C) :
      ¬ ∃ y : (π.at' w).p.Party × (π.at' w).p.Party, a = s(y.1, y.2) ∧ y.1 ∉ (π.at' w).C ∧ y.2 ∈ (π.at' w).C :=
    fun ⟨y, e, _, c⟩ => q y.2 (e ▸ Sym2.mem_mk_right ..) c
  cases m with
  | engine u =>
    have := h.1
    simp only [cell, Team.Mark.key]
    rcases e : u.key with U | a | B <;> rw [e] at this <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton] at this
    · rw [this]; exact if_pos (inter_subset_left.trans ((ok.teams w).2.2.2.2.2.2.2.2 ▸ (hC.plus _ w.2.1).1))
    · exact dif_neg (pair this.1)
  | round rid U => exact (hm rid U rfl).elim
  | pad l a => exact dif_neg (pair fun j hj => (h.2 j hj).1)
  | probe U => exact h.elim
theorem Ok.cell_keeps (hC : C.Ok D) {w : Serving D g} {m} (h : π.Drawn w m) {z z'} (n : Next D C z z') (s : (z.2.seeds (w.1.su D)).isSome) :
    π.cell z' w m = π.cell z w m := by
  by_cases hm : ∀ rid U, m ≠ .round rid U
  · exact Prod.ext ((ok.cell_none hC h hm _).trans (ok.cell_none hC h hm _).symm) rfl
  · obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 s
    simp only [not_forall, not_not] at hm
    obtain ⟨rid, U, rfl⟩ := hm
    simp only [cell, Team.Mark.key, e, n.seeds _ _ e]
omit ok in
theorem lines_inj (t : Team) : Injective t.lines := fun _ _ e => Subtype.ext (image_injective (fun _ _ e => Fin.ext (Nat.succ_injective e)) e)
omit ok in
theorem mem_lines (t : Team) (U : t.G.Sets) (j : t.p.Party) : j.val + 1 ∈ t.lines U ↔ j ∈ U.1 := by
  rw [Team.lines, mem_image]; exact ⟨fun ⟨i, h, e⟩ => (Fin.ext (Nat.succ_injective e) : i = j) ▸ h, fun h => ⟨j, h, rfl⟩⟩
/-- The members of the family are the lines of the sets. -/
theorem Ok.family (w : Serving D g) (X) : X ∈ (D.forest w.1.K .whole w.1.L).family ↔ ∃ U, (π.at' w).lines U = X := by
  obtain ⟨-, -, hN, hf, -⟩ := ok.teams w
  rw [(w.2.2.1.2.1 rfl).1, mem_powersetCard]
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · have e : (univ.filter fun j : (π.at' w).p.Party => j.val + 1 ∈ X).image (·.val + 1) = X := by
      ext i
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨by rintro ⟨j, h, rfl⟩; exact h, fun h => ?_⟩
      have := mem_Icc.1 (a h)
      exact ⟨⟨i - 1, by rw [hN]; omega⟩, by simpa [Nat.sub_add_cancel this.1] using h, by simp [Nat.sub_add_cancel this.1]⟩
    refine ⟨⟨_, ?_⟩, e⟩
    exact (card_image_of_injective _ fun _ _ e => Fin.ext (Nat.succ_injective e)).symm.trans ((congrArg card e).trans (b.trans hf.symm))
  · rintro ⟨U, rfl⟩
    refine ⟨fun i h => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      have := j.2
      exact mem_Icc.2 ⟨by omega, by rw [← hN]; omega⟩
    · rw [Team.lines, card_image_of_injective _ fun _ _ e => Fin.ext (Nat.succ_injective e), U.2]; exact hf
theorem Ok.known_sum (w : Serving D g) (pc : Finset ℕ → T.V) :
    (((D.forest w.1.K .whole w.1.L).members.filter (· ≠ C.plus w.1.K)).map pc).sum = ∑ X with X ≠ (π.at' w).C', pc ((π.at' w).lines X) := by
  have fit := w.2.2.1.2.2.2.2
  rw [Layout.members, ← List.sum_toFinset _ ((fit.1.filter _).filter _), ← sum_image (f := pc) fun _ _ _ _ e => lines_inj _ e]
  refine sum_congr (Finset.ext fun X => ?_) fun _ _ => rfl
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_image, mem_filter, mem_univ, true_and,
    ← (ok.teams w).2.2.2.2.2.2.2.2]
  refine ⟨fun ⟨⟨_, a⟩, b⟩ => ?_, ?_⟩
  · obtain ⟨U, rfl⟩ := (ok.family w X).1 a; exact ⟨U, fun e => b (e ▸ rfl), rfl⟩
  · rintro ⟨U, b, rfl⟩
    have := (ok.family w _).2 ⟨U, rfl⟩
    exact ⟨⟨fit.2.1 _ this, this⟩, fun e => b (lines_inj _ e)⟩
theorem Ok.without (w : Serving D g) (j) : (π.at' w).without j ≠ [] := by
  obtain ⟨-, -, hN, hf, -⟩ := ok.teams w
  have := w.2.1.1.2.2.1
  obtain ⟨U, a, b⟩ := exists_subset_card_eq (s := univ.erase j) (n := (π.at' w).p.f) (by simp only [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega)
  exact List.ne_nil_of_mem (a := ⟨U, b⟩) (by simpa [Team.without] using fun h => ne_of_mem_erase (a h) rfl)
/-- A line that lies in no set without `j` is the line of `j`. -/
theorem Ok.index (w : Serving D g) (j : (π.at' w).p.Party) {n} (hn : n ∈ w.1.K.all) (h : ∀ U : (π.at' w).G.Sets, j ∉ U.1 → n ∉ (π.at' w).lines U) : n = j.val + 1 := by
  obtain ⟨J, -, hN, hf, -⟩ := ok.teams w
  have := w.2.1.1.2.2.1
  have := J.sets.1
  have := mem_Icc.1 hn
  by_contra e
  let i : (π.at' w).p.Party := ⟨n - 1, by rw [hN]; omega⟩
  have ne : i ≠ j := fun d => e (by have := congrArg Fin.val d; simp only [i] at this; omega)
  obtain ⟨U, a, b, c⟩ := exists_subsuperset_card_eq (s := {i}) (t := univ.erase j) (n := (π.at' w).p.f) (by simpa using ne) (by simpa)
    (by simp only [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega)
  refine h ⟨U, c⟩ (fun d => ne_of_mem_erase (b d) rfl) (mem_image.2 ⟨i, a (mem_singleton_self _), ?_⟩)
  simp only [i]; omega
end Plan
theorem Team.mem_without (t : Team) (j U) : U ∈ t.without j ↔ j ∉ U.1 := by simp [Team.without]

/-- What a place holds that has admitted the set-up of a working key. -/
theorem admits_of (hH : Injective D.H) {st : State T} (h : Reach D C st) (w : Serving D g) {p s j} (e : st.Admits D p (w.1.su D) s j) :
    s.K = w.1.K ∧ s.kind = .whole ∧ s.L = w.1.L ∧ j ∈ w.1.L \ w.1.K.bad D ∧ w.1.su D ∈ st.past.admitted ∧
      st.past.accepted (w.1.su D) j = some { s with admitted := false } := by
  obtain ⟨tr, h⟩ := h
  have adm := h.admitted (.head _) e.setup e.admitted
  obtain ⟨x₀, pair, a⟩ := h.agreed hH adm
  obtain ⟨K, sits⟩ := e.sits
  obtain ⟨b₁, b₂, b₃, b₄, b₅, -⟩ := a.holds st (.head _) _ s K j e.setup sits.seat
  obtain ⟨heard, list, name⟩ := a.name
  simp only [Fields.su, suOf, hH.eq_iff, Word.su.injEq, Word.rid.injEq, Task.setup.injEq] at name
  obtain ⟨⟨⟨c₁, c₂, c₃⟩, -⟩, -⟩ := name
  exact ⟨b₂.trans c₁.symm, b₃.trans c₂.symm, b₄.trans c₃.symm, c₁ ▸ c₃ ▸ b₅, adm, (h.setup_ok hH e.setup sits.seat).2⟩
/-- Each member outside `C` has accepted an admitted set-up. -/
theorem accepted_of (hH : Injective D.H) {st : State T} (h : Reach D C st) (w : Serving D g) (e : w.1.su D ∈ st.past.admitted) {j}
    (hj : j ∈ w.1.L \ w.1.K.bad D) : (st.past.accepted (w.1.su D) j).isSome := by
  obtain ⟨tr, h⟩ := h
  obtain ⟨K, kind, L, rid, list, who, a⟩ := h.accord hH e
  obtain ⟨heard, rfl⟩ := a.task
  have name := a.name
  simp only [Fields.su, suOf, hH.eq_iff, Word.su.injEq, Word.rid.injEq, Task.setup.injEq] at name
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, -⟩, -⟩ := name
  rw [(a.run j hj).2.2.2.2.2.2]; rfl
/-- A place that holds the name of a loaded key has its set-up and a genesis with its key number. -/
theorem work_of (hH : Injective D.H) {st : State T} (h : Reach D C st) (w : Serving D g) (hw : w.1.origin ≠ .first) {p y G}
    (e : (st.place p).works (w.1.kid D g) = some y) (gen : (st.place p).gen = some G) : y.su = w.1.su D ∧ G.key = g := by
  obtain ⟨tr, h⟩ := h
  obtain ⟨K, j, -, G', g', _, -, -, _, -, f⟩ := h.work_held hH (.head _) e
  cases gen.symm.trans g'
  obtain ⟨⟨K', L, heard, list, o⟩, o₁, o₂, o₃, ok⟩ := w
  cases o with
  | first => exact (hw rfl).elim
  | bare G₀ R s r =>
    rcases f with ⟨R', r', f, -⟩ | ⟨o, f, -⟩ <;> simp only [Fields.kid, hH.eq_iff, Word.bare.injEq, Word.genesis.injEq, reduceCtorEq] at f
    exact ⟨f.2.2.2.1.symm, f.1 ▸ ok⟩
  | padded G₀ o₀ e₀ =>
    rcases f with ⟨R', r', f, -⟩ | ⟨o, f, -, a, b, -⟩ <;>
      simp only [Fields.kid, hH.eq_iff, Word.padded.injEq, Word.chain.injEq, Word.order.injEq, reduceCtorEq] at f
    obtain ⟨rfl, -⟩ := f
    exact ⟨a.symm.trans ok.2.2.2, Word.genesis.inj (hH (b.symm.trans ok.2.1)) ▸ ok.1⟩

end KeyMoves.OnEngine
