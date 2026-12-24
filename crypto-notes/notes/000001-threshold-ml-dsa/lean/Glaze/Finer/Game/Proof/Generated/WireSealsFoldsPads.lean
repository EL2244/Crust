import Glaze.Finer.Game.Proof.Generated.WireSealsFoldsPlay
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFoldsPads` for cells of 11 bits and more signers.
/-! # Keys, pads, signatures and seeds of corrupt parties, at the desk and under the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Fold
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Gyre.Links (dist)
variable {Γ : Setting} {α β : Type} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z z₀ : Stock π R₀} {test : Pair → Prop} {n : Numbers} {Qr : ℕ}
variable {d : Desk π test} {F : Firsts Γ} {seen : Finset (Party Γ.ρ × Dig)} {i l : Party Γ.ρ}

theorem anyOf_some {P : α → Prop} {a} (h : anyOf P = some a) : P a := by
  unfold anyOf at h; split at h
  next e => cases h; exact e.choose_spec
  · cases h
theorem anyOf_none {P : α → Prop} (h : anyOf P = none) (a) : ¬ P a := fun e => by rw [anyOf, dif_pos ⟨a, e⟩] at h; cases h
theorem dealer_eq {U : PieceSet Γ.ρ} (h : Deals l U) : anyOf (Deals · U) = some l := by
  rcases e : anyOf (Deals · U) with _ | l'
  · exact (anyOf_none e l h).elim
  · exact congrArg some (WithTop.coe_injective ((anyOf_some e).symm.trans h))

theorem read_sim (y : Ora₆ Γ.ρ) (t : Tabs Γ) (s) {p : OnChan Γ y.Ans} (e : lawWith (low C 4 z) p t = t.read y) :
    Sim C z p t (lawWith (inner R₀ test n Qr) ((bench d t.six F).read y) s) fun a r => r = ((a.1, bench d a.2.six F), s) ∧ a.2.five = t.five :=
  .of_law (l := ro Ora₆.law y t.six) e (law_read ..) fun _ => ⟨rfl, rfl⟩
theorem mixed_sim (h : Fits C d.first F seen) (hi : i ∉ C) (hl : l ∈ C) (v t s) :
    Sim C z (d.mixed v i l) t (lawWith (inner R₀ test n Qr) (mixedKey C z v i l (bench d t.six F)) s)
      fun a r => r = ((a.1, bench d a.2.six F), s) ∧ a.2.five = t.five := by
  unfold Desk.mixed mixedKey
  rcases e : anyOf (fun y : Body Γ.ρ × (Party Γ.ρ → Shared32) => y.1 = v i ∧ ∃ run, d.first (i, run) = some y) with _ | y <;>
  rcases e' : anyOf (fun y : Body Γ.ρ × (Party Γ.ρ → Shared32) => y.1 = v i ∧ ∃ run, (bench d t.six F).first (i, run) = some y) with _ | y'
  · exact .pure ⟨rfl, rfl⟩
  · obtain ⟨a, run, b⟩ := anyOf_some e'
    rcases g : d.first (i, run) with _ | y
    · cases (h.none _ g).symm.trans b
    · obtain ⟨_, c, c', -⟩ := h.some _ _ g
      cases c.symm.trans b
      exact (anyOf_none e y ⟨c' ▸ a, run, g⟩).elim
  · obtain ⟨a, run, b⟩ := anyOf_some e
    obtain ⟨y', c, c', -⟩ := h.some _ _ b
    exact (anyOf_none e' y' ⟨c' ▸ a, run, c⟩).elim
  have k : y'.2 l = y.2 l := by
    obtain ⟨a, run, b⟩ := anyOf_some e
    obtain ⟨a', run', b'⟩ := anyOf_some e'
    rcases g : d.first (i, run') with _ | y₂
    · cases (h.none _ g).symm.trans b'
    obtain ⟨_, c, c', c''⟩ := h.some _ _ g
    cases c.symm.trans b'
    cases h.once i run run' y y₂ b g (a.trans (a'.symm.trans c'))
    cases b.symm.trans g
    exact c'' l hl
  dsimp only [Option.elim_some]
  rw [k, lawWith_map]
  have key := law_key (z := z) (i := i) hl v (y.2 l) t
  split
  next lt =>
    refine .map ((read_sim (.link v i l (y.2 l) (got C z i ((v l).tag.1 i))) t s (key.trans ?_)).mono ?_)
    · unfold point named; dsimp only; rw [min_eq_left lt.le, max_eq_right lt.le, if_pos hl, if_neg hi]
    · rintro a _ ⟨rfl, b⟩; exact ⟨rfl, b⟩
  next lt =>
    refine .map ((read_sim (.link v l i (got C z i ((v l).tag.1 i)) (y.2 l)) t s (key.trans ?_)).mono ?_)
    · unfold point named; dsimp only; rw [min_eq_right (not_lt.1 lt), max_eq_left (not_lt.1 lt), if_pos hl, if_neg hi]
    · rintro a _ ⟨rfl, b⟩; exact ⟨rfl, b⟩
theorem pads_sim (h : Fits C d.first F seen) (hi : i ∉ C) (v) (P : PieceSet Γ.ρ × Party Γ.ρ → Prop) (t s) :
    Sim C z (d.pads C v i P) t (lawWith (inner R₀ test n Qr) ((across (M := Prog (PieceSet Γ.ρ × Party Γ.ρ) fun _ => B32) fun x =>
      if x.2 ∈ C ∧ P x then call x else pure 0).serve (mixedPad C z v i) (bench d t.six F)) s)
      fun a r => r = ((a.1, bench d a.2.six F), s) ∧ a.2.five = t.five := by
  rw [lawWith_serve]
  refine .right ((Sim.across (h := Common.under (inner R₀ test n Qr) (mixedPad C z v i))
    (I := fun t' u => u = (bench d t'.six F, s) ∧ t'.five = t.five) ?_ ⟨rfl, rfl⟩).mono ?_)
  · rintro x t' _ ⟨rfl, e⟩
    by_cases c : x.2 ∈ C ∧ P x
    · rw [if_pos c, if_pos c, lawWith_call, Common.under, mixedPad, lawWith_seq]
      refine .right (((mixed_sim h hi c.1 v t' s).bind (P' := fun a r => r = ((a.1, bench d a.2.six F), s) ∧ a.2.five = t.five) ?_).mono ?_)
      · rintro a _ ⟨rfl, b⟩
        exact (read_sim (.pad (a.1.getD 0) x.1) a.2 s (lawWith_call ..)).mono fun _ _ g => ⟨g.1, g.2.trans (b.trans e)⟩
      · rintro a _ ⟨rfl, b⟩; exact ⟨rfl, rfl, b⟩
    · rw [if_neg c, if_neg c]; exact .pure ⟨rfl, rfl, e⟩
  · rintro a ⟨_, _⟩ ⟨rfl, rfl, b⟩; exact ⟨rfl, b⟩

theorem law_enter (h : Bad C d.game.log) (a : Party Γ.ρ → Item Γ.ρ) (T) : ∃ v, lawWith (inner R₀ test n Qr)
    (forMembers C none fun l => askAs l (.sign (a l))) (d.game, T) = PMF.pure (v, (d.enter C a).game, T) := by
  let E (S : Set (Party Γ.ρ)) := (({ d.game with shared := { d.board with
    signed l := if l ∈ C ∧ l ∈ S then insert (a l) (d.board.signed l) else d.board.signed l } } : Config (scheme₅ Γ test)), T)
  obtain ⟨v, e⟩ := each_adds (h := inner R₀ test n Qr) E (fun l => if l ∈ C then askAs l (.sign (a l)) else pure none) (fun l S hl => by
    by_cases c : l ∈ C
    · refine ⟨some (), ?_⟩
      rw [if_pos c, askAs, lawWith_call]
      refine (law_askAs (C := C) (g := (E S).1) h (c := some l) (by simpa using c) _ T).trans ?_
      refine (PMF.pure_map _ _).trans (congrArg (fun f => PMF.pure (some (), ({ d.game with shared := { d.board with signed := f } } : Config _), T)) ?_)
      funext k; by_cases b : k = l
      · subst b; simp [E, c, hl]
      · simp [E, b]
    · refine ⟨none, ?_⟩
      rw [if_neg c]
      refine congrArg (fun f => PMF.pure (none, ({ d.game with shared := { d.board with signed := f } } : Config _), T)) ?_
      funext k; by_cases b : k = l
      · subst b; simp [c]
      · simp [b]) id injective_id ∅ (by simp)
  refine ⟨v, ?_⟩
  have e₀ : E ∅ = (d.game, T) := by simp [E, Desk.board]
  rw [e₀] at e
  refine e.trans ?_
  simp [E, Desk.enter, Desk.setBoard]
theorem law_mail (h : Bad C d.game.log) (v) (s : PieceSet Γ.ρ × Party Γ.ρ → B32) (T) : ∃ r, lawWith (inner R₀ test n Qr)
    (across fun x : PieceSet Γ.ρ × Party Γ.ρ => if x.2 ∈ C ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 then askAs x.2 (.send v x.1 i (s x)) else pure none) (d.game, T) =
      PMF.pure (r, (d.mail v i (fun x => x.2 ∈ C ∧ i ∉ x.1.1) s).game, T) := by
  let E (S : Set (PieceSet Γ.ρ × Party Γ.ρ)) := ((d.mail v i (fun x => (x.2 ∈ C ∧ i ∉ x.1.1) ∧ x ∈ S) s).game, T)
  obtain ⟨r, e⟩ := each_adds (h := inner R₀ test n Qr) E
    (fun x => if x.2 ∈ C ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 then askAs x.2 (.send v x.1 i (s x)) else pure none) (fun x S hx => by
    obtain ⟨U, l⟩ := x
    by_cases c : l ∈ C ∧ Deals l U ∧ i ∉ U.1
    · refine ⟨some (), ?_⟩
      rw [if_pos c, askAs, lawWith_call]
      refine (law_askAs (C := C) (g := (E S).1) h (c := some l) (by simpa using c.1) _ T).trans ?_
      simp only [board, Option.mem_def, Option.some.injEq, exists_eq_left', c.2.1, if_true]
      refine (PMF.pure_map _ _).trans (congrArg (fun f => PMF.pure (some (), ({ d.game with shared := { d.board with mail := f } } : Config _), T)) ?_)
      funext ⟨v', U', k⟩; by_cases b : (v', U', k) = (v, U, i)
      · cases b; simp [dealer_eq c.2.1, c, Option.filter_some]
      · rw [update_of_ne b]
        simp only [E, Desk.mail, Desk.setBoard, Set.mem_insert_iff]
        congr 2; funext m
        simp only [decide_eq_decide]
        refine and_congr_right fun a => and_congr_right fun a' => and_congr_right fun _ => (or_iff_right fun g => b ?_).symm
        cases g; rw [a, a']
    · refine ⟨none, ?_⟩
      rw [if_neg c]
      refine congrArg (fun f => PMF.pure (none, ({ d.game with shared := { d.board with mail := f } } : Config _), T)) ?_
      funext ⟨v', U', k⟩
      rcases g : anyOf (Deals · U') with _ | m
      · simp only [g, Option.filter_none]
      · simp only [g, Option.filter_some, decide_eq_true_eq, Set.mem_insert_iff]
        congr 2
        refine propext (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun a => (or_iff_right fun b => c ?_).symm)
        cases b; exact ⟨a.1, anyOf_some (P := (Deals · U)) g, a.2⟩) (Fintype.equivFin _).symm (Equiv.injective _) ∅ (by simp)
  refine ⟨r ∘ Fintype.equivFin _, ?_⟩
  have e₀ : E ∅ = (d.game, T) := by simp [E, Desk.mail, Desk.setBoard, Desk.board]
  rw [across, lawWith_map, ← e₀, e, PMF.pure_map]
  simp [E]

end Glaze.Game.Generated.Seal.Fold
