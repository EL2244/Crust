import Common.Channels.Quantum.Proof.CoreReal
import Common.Channels.Quantum.Proof.CoreSound
/-! # The core bound, at fixed functions and then for functions drawn as they are read -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite Rx
open _root_.Common.Channels.Real (only_hear leaves_dead)
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ) (bad : τ.Id → Prop)
  (Z : Prog (Core Γ) Core.Ans Prop)

theorem real_full : win (lawOf fun x s => pin g (realO bad x s)) Z .init ≤
    win (layered bad false) Z (.init, startX bad (tableOf g fun _ => none) true) := by
  refine win_le_of_cp (I := Fits g bad) ?_ Z ⟨rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ => ⟨none, rfl, fun h => absurd rfl h, fun _ _ _ _ _ h => nomatch h⟩, fun _ => ⟨_, rfl, fun _ h => nomatch h⟩,
    fun _ => ⟨_, rfl, fun _ h => nomatch h⟩, fun _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩
  rintro x s ⟨⟨loc, cur, named, side⟩, u⟩ ⟨e1, e2, I⟩
  have e3 : s.named = named := I.named
  dsimp only at e1 e2 I
  subst e1 e2 e3
  rw [layered_eq, lawOf, law_pin, ← PMF.map_id (fixed ..)]
  refine Coupled.map (Cp.imp (Rel := Rx.Out g bad) ?_ fun _ _ => id)
  cases x with
  | hear i e =>
    simp only [realO, layer]
    split_ifs with hi
    · exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
    rw [fixed_map, lawWith_map]
    refine Coupled.map ((run_cp g s _ i (.inl rfl) ((code_cp hi (only_hear ..) I).left (lawWith_leaves (leaves_dead ..) _))).imp ?_)
    rintro ⟨⟨ok, l⟩, _⟩ ⟨_, u'⟩ ⟨k, T, rfl, ⟨rfl, J⟩, hl⟩
    dsimp only at hl J
    refine ⟨rfl, rfl, rfl, J.set ?_ ?_ ?_ ?_⟩ <;> rw [hl]
    exact fun _ => id
  | emit i n x =>
    simp only [realO, layer]
    split_ifs with c
    · exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
    obtain ⟨hi, al⟩ := not_or.1 c
    cases x with
    | send a y => exact send_cp hi I n _ a y
    | commit a δ => exact commit_cp hi I n _ a δ
    | release a =>
      obtain ⟨⟨e, he, hr⟩, gt⟩ := not_not.1 al
      cases e <;> cases hr
      rw [show s.cur i = _ from he]
      exact release_cp hi I n _ _ _ gt
    | passes a => exact other_cp hi I n _ _ (.inl ⟨a, rfl⟩)
    | follow m => exact other_cp hi I n _ _ (.inr ⟨m, rfl⟩)
  | prim c y =>
    simp only [realO, layer]
    split_ifs with hc
    swap
    · exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
    cases y with
    | stream j x =>
      have : primO bad s.written c (.stream j x) (s.named, s.tab) = pure ((0, 0, default), s.named, s.tab) := by
        cases c with
        | none => rfl
        | some i => exact if_pos (hc i rfl)
      simp only [RealO.run, Prog.serve, this]
      exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
    | G a j r =>
      have := hash_cp I c a j r
      rw [← lawWith_call (h := tabH bad c)] at this
      replace this := run_cp g s _ c (.inl rfl) this
      rw [lawWith_map, ← PMF.map_id (fixed ..)] at this
      rw [lawWith_map, ← PMF.map_id (fixed ..)]
      refine Coupled.map (Cp.imp (Coupled.of_map this) ?_)
      rintro ⟨y, _⟩ r' ⟨k, T, rfl, h⟩
      exact ⟨h.1, rfl, rfl, h.2⟩
    | key n i j k => exact Coupled.pure ⟨rfl, rfl, rfl, rfl, I.tag, I.com, I.padV, I.padD, I.used, I.uniq⟩
theorem core_fixed (n : ℕ) (hn : Z.Calls hears n) : win (lawOf fun x s => pin g (realO bad x s)) Z .init ≤
    win (lawOf fun x s => pin g (idealO bad x s)) Z (.init bad, fun _ => none, .init ρ) + n * ρ.N / Fintype.card Γ.Tag := by
  rw [ideal_fixed]
  exact (real_full g bad Z).trans ((late_full bad Z _).trans ((pads_full bad Z _).trans
    ((board_full g bad Z).trans (sound_full g bad Z n hn))))
theorem core : Quantum.CoreQ (O := O) (RO := RO) (Γ := Γ) := fun E bad Z n hn => by
  rw [chance, chance, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  change win (beside E (Quantum.realCoreD bad)) Z _ ≤ win (beside E (Quantum.idealCoreQ bad)) Z _ + _
  rw [win_inside, win_inside, real_open, ideal_open, win_lz, win_lz]
  refine lazy_le_of_fixed _ _ _ _ _ _ fun g => ?_
  rw [← win_pin, ← win_pin]
  exact core_fixed g bad _ n (calls_inside E hn e)
end Common.Channels.Fixed
