import Rime.Mldsa87.Witness.GameControls.SeizeAll
import Rime.Mldsa87.Witness.Record
open Common.Hop Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Recorded
open Rime.Recorded (noted path_noted path_agree win_or)
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff path_of_lazy lazy_of_path)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
theorem fst_whole (x D d k least weak) : Prod.fst <$> whole (W := W) x D d k least weak =
    play setup (plain x) (final k least weak) (tallied (Φ := typed _) (winner D d)) := by
  rw [whole, host_plain]
  refine (play_map ..).symm.trans ?_
  refine congrArg (setup >>= ·) (funext fun y => ?_)
  have e : tallied (Φ := typed _) (winner D d) y.1 = (fun r => (r.1.toOption.getD d, r.2)) <$>
    tallied (Φ := typed _) (fun vk => (seized D vk).run) y.1 := Common.serve_map ..
  rw [e]
  erw [Common.serve_map]
  rw [bind_map_left]
  exact congrArg _ (funext fun r => (Functor.map_map ..).trans (id_map _))
theorem whole_ends (w : WorksIn g) (few : ρ.n ≤ 8) (t : 2 ≤ ρ.t) (n : ρ.n = ρ.t + 1) (last : ∀ j, j ≤ W.h) (hC : W.C = univ.erase W.h)
    {D : PieceSet (setting ρ W)} (hD : W.h ∈ D.1) {d} {k : Counts} {least weak e} (hN : 1 ≤ k.qRun) (hR : 1 ≤ k.qG) {o}
    (c : Path g (whole ⟨false, e⟩ D d k least weak) o) :
    (o.2 = false ∧ (2 ^ 12 ≤ k.qH → o.1 = true)) ∨ o.2 = true ∧ ¬ Passes W ∧ ∃ sid, Live.val g (pieces sid) = none := by
  have calls (vk) : Law.Calls Sum.isLeft (seized D vk).run (2 ^ 12) := Law.calls_mono (seized_calls few (width_le few n (by omega)) weighs_calls D vk) (by decide)
  rw [whole, host_plain] at c
  obtain ⟨y, c₀, c⟩ := path_bind_iff.1 c
  obtain ⟨⟨⟨v, m⟩, s⟩, c₁, c⟩ := path_bind_iff.1 c
  obtain ⟨b, c₂, rfl⟩ := path_map_iff.1 c
  obtain ⟨seed, e₀, hv⟩ := path_opening c₀
  obtain ⟨c₁, le⟩ := tally c₁
  have := walk w t n last D hD hC hN hR least weak e seed y.1 hv v s (e₀ ▸ c₁)
  cases v with
  | ok f => exact .inl ⟨decide_eq_false (p := Except.ok f = .error true) (fun h => nomatch h), fun hq => this m (by have := le _ (calls _); omega) _ c₂⟩
  | error b => exact .inr ⟨decide_eq_true (congrArg _ this.1), this.2⟩
theorem forges : Forges := by
  intro ρ hρ n W w last hC D hD d k least weak e hN hR hq
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ 2 ≤ ρ.t) ρ hρ
  have q : printed ⟨false, e⟩ _ k least weak (winner D d) = (lazy Ora.law (Prod.fst <$> whole ⟨false, e⟩ D d k least weak) (fun _ => none) true).toReal := by
    rw [printed, game_typed, fst_whole]; exact chance_on ..
  rw [q]
  refine win_or Ora.law (whole ⟨false, e⟩ D d k least weak) Prod.fst (fun o => o.1.2 = true ∨ ¬ WorksAt o.2) fun g o c => ?_
  by_cases a : WorksAt o.2
  · exact (whole_ends ⟨w, works_filled a⟩ few t n last hC hD hN hR (path_filled c)).imp (·.2 hq) fun h => .inl h.1
  · exact .inr (.inr a)
theorem works_noted {α : Type} {p : X (signer ρ W) α} {o} (w : WorksIn g) (c : Path g (noted p) o) : WorksAt o.2 := by
  have e := path_noted c
  exact ⟨fun y x m r hx hm hr => w.signs y x m r hx
      (hm.imp id (.imp (fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩) fun ⟨_, _, _, h⟩ => ⟨_, _, _, e _ h⟩))
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩)),
    fun x r hx hr => w.opens x r (hx.imp id fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩)
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩))⟩
/-- A table that gives each piece its key and label, and 0 as each digest to sign, coins and seed. -/
def chosen (key : PieceSet (setting ρ W) → Key) (lab : PieceSet (setting ρ W) → Dig) : (z : Ora (signer ρ W)) → z.Ans :=
  blank fun
    | .h (.pieceKey _ _ C) => key C
    | .h (.piece _ C _) => lab C
    | z => z.law.support_nonempty.some
theorem chosen_mem (key lab) (z : Ora (signer ρ W)) : chosen key lab z ∈ z.law.support := by
  rcases z with x | _ | _ | _
  · cases x with
    | draw _ _ x => cases x <;> first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
    | _ => first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem chosen_fits (w : Exact W) (o : WorksAt (T := signer ρ W) []) (key lab) : WorksIn (chosen (W := W) key lab) :=
  ⟨w, fun y x m r hx hm hr => o.signs y x m r hx
      (.inl (hm.elim id fun h => h.elim (fun ⟨_, _, _, _, h⟩ => h.symm) fun ⟨_, _, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm)),
    fun x r hx hr => o.opens x r (.inl (hx.elim id fun ⟨_, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm))⟩
theorem share_congr {E E' : PieceSet (setting ρ W) → Pair} {i} (S : SignerSet (setting ρ W)) (h : ∀ C, i ∉ C.1 → E C = E' C) :
    shareOf E i S = shareOf E' i S := sum_congr rfl fun C _ => by
  by_cases m : i ∈ C.1
  · simp [m]
  · rw [h C m]
theorem chosen_piece (lt : ρ.t < ρ.n) {key lab} {E : PieceSet (setting ρ W) → Pair}
    (h : ∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C)) (s sid C) :
    Live.val (chosen key lab) (piece s sid C) = some (0, E C) := by
  rw [piece, List.finRange_succ]
  simp only [pieceTries, Live.val_bind, Live.val_H, Option.bind_some, Live.val_need]
  refine (congrArg (Option.bind · _) (h C)).trans ?_
  rw [Option.bind_some, if_pos (.inl lt)]; rfl
theorem chosen_pieces (lt : ρ.t < ρ.n) {key lab} {E : PieceSet (setting ρ W) → Pair}
    (h₁ : ∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C))
    (h₂ : ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)) (sid) :
    Live.val (chosen key lab) (pieces sid) ≠ none := by
  simp only [pieces, Live.val_bind, Live.val_test, Live.val_pure]
  rw [Live.val_mapM _ _ _ (fun C => (0, E C)) fun C _ => chosen_piece lt h₁ .., Option.bind_some, if_pos fun S hS =>
    ?_]
  · nofun
  rw [share_congr (E' := E) S fun C hC => by rw [map_idx (mem_held.2 hC)]; rfl]; exact h₂ _ S hS
/-- An event that fails on each run at one table of values that the oracles can give has a chance under 1. -/
theorem lt_one {p : X (signer ρ W) Bool} (hg : ∀ z, g z ∈ z.law.support) (h : ∀ b, Path g p b → b = false) :
    (lazy Ora.law p (fun _ => none) true).toReal < 1 := by
  obtain ⟨b, hb⟩ := (fixed g p).support_nonempty
  have c := path_iff.2 hb
  rw [h b c] at c
  have m := lazy_of_path (ν := Ora.law) hg c (T := fun _ => none) fun _ _ => nofun
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  rw [ENNReal.ofReal_one]
  refine lt_of_le_of_ne (PMF.coe_le_one _ _) fun e => ?_
  rw [(PMF.apply_eq_one_iff _ _).1 e] at m
  cases m
/-- An event that fails on each run has chance 0. -/
theorem eq_zero {p : X (signer ρ W) Bool} (h : ∀ g b, Path g p b → b = false) : (lazy Ora.law p (fun _ => none) true).toReal = 0 := by
  rw [(PMF.apply_eq_zero_iff _ _).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, c⟩ := path_of_lazy m
  cases h g _ c
theorem possible : Possible := by
  intro ρ hρ n W w last hC D hD d k least weak e hN hR
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ 2 ≤ ρ.t) ρ hρ
  refine ⟨fun ⟨z, key, lab, E, h₁, h₂⟩ => lt_one (chosen_mem key lab) fun b c => ?_, fun w' ps => eq_zero fun g b c => ?_⟩
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    have f := chosen_fits w z key lab
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted f c))
    rcases whole_ends f few t n last hC hD hN hR (path_agree c (path_noted c)) with a | ⟨-, -, sid, a⟩
    · cases a.1.symm.trans h
    · exact chosen_pieces (by omega) h₁ h₂ sid a
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted (w'.fits g) c))
    rcases whole_ends (w'.fits g) few t n last hC hD hN hR (path_agree c (path_noted c)) with a | a
    · cases a.1.symm.trans h
    · exact a.2.1 ps
theorem frail : Frail := by
  obtain ⟨ρ, hρ, t, n, all⟩ := met
  obtain ⟨W₀, -, -, -, last₀, -⟩ := all ∅
  obtain ⟨W, hC, w, ⟨draw, h₁, h₂⟩, last, hD, ⟨d⟩⟩ := all (univ.erase W₀.h)
  have eh : W₀.h = W.h := le_antisymm (last _) (last₀ _)
  let W' : World ρ.n := { W with identity := { W.identity with sign := fun k c m r => if r = 1 then none else W.identity.sign k c m r } }
  have ne : (0 : Key) ≠ 1 := fun e => nomatch congrFun e 0
  refine ⟨ρ, hρ, t, n, W', ⟨fun y c m r s e => w.sound y c m r s ?_, w.valid, w.spare⟩, ⟨⟨fun y c m r _ _ hr => ?_, fun _ _ _ _ => w.opens ..⟩,
    fun _ => 0, fun _ => 0, fun _ => draw 0 0, fun _ => h₁ .., fun i S m => h₂ _ i S m fun _ _ => ⟨0, 0, rfl⟩⟩, fun w' => ?_, last, eh ▸ hC, hD,
    ⟨⟨⟨d.recoveryData.view, ⟨d.recoveryData.publicValues.rho, d.recoveryData.publicValues.sid, d.recoveryData.publicValues.ids,
      d.recoveryData.publicValues.img⟩, d.recoveryData.certifications⟩, [], [], []⟩⟩⟩
  · dsimp only [W'] at e
    split at e
    · cases e
    · exact e
  · obtain rfl : r = 0 := hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => nomatch h) fun ⟨_, _, _, _, h⟩ => nomatch h
    show (if (0 : Key) = 1 then none else W.identity.sign (W.identity.gen y).2 (context c) m.bytes 0).isSome
    rw [if_neg ne]; exact w.signs ..
  · have := w'.signs 0 [] [] 1
    dsimp only [W'] at this
    rw [if_pos rfl] at this; cases this
/-- The control for primitives that may fail. -/
theorem forgesInRun : Forges ∧ Possible ∧ Frail := ⟨forges, possible, frail⟩
end Rime.Mldsa87.MaskedForm.Witness.Controls
