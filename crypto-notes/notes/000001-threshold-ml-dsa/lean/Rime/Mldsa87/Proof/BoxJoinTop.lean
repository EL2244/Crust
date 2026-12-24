import Rime.Mldsa87.Proof.BoxJoinAsk
import Rime.Mldsa87.Proof.BoxJoinMoreAct
import Rime.Mldsa87.Proof.BoxJoinMoreCommit
import Rime.Mldsa87.Proof.BoxJoinMoreKeys
import Rime.Mldsa87.Proof.BoxJoinMoreOff
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
theorem step_all (hf : Facts C' O) (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) : StepOk C' O g x := by
  cases x with
  | f y => exact step_f C' O g y
  | gm h => exact step_gm C' O g h
  | ct tk mu => exact step_ct C' O g tk mu
  | digits tk mu k => exact step_digits C' O g tk mu k
  | offset tk mu k => exact step_offset C' O g tk mu k
  | tries => exact step_tries C' O g
  | deal img => exact step_deal C' O g hf img
  | load i E => exact step_load C' O g hf i E
  | commit i S => exact step_commit C' O g hf i S
  | activate tk total lists => exact step_activate C' O g hf tk total lists
  | ask n tk mu => exact step_ask C' O g hf n tk mu
  | askOff n ct c => exact step_askOff C' O g hf n ct c
theorem fixed_second {α : Type} (g : (z : Sp W) → SV W Cn z) (p : Ideal.X ρ W.qC Cn α) :
    fixed g (second (Z₀ := (toIdeal C' O).Z) (V₀ := (toIdeal C' O).V) p) = fixed (gI g) p := fixed_via (fun _ => rfl) p
theorem rel_start (hf : Facts C' O) (g : (z : Sp W) → SV W Cn z) (i : Key × Mat) (r : Fin 64) (s : Pair) (hb : Both ρ i.2) :
    Rel C' O g ⟨⟨i.1, i.2, r, s⟩, false, none, fun _ => none, decide (¬ Both ρ i.2), .empty, ⟨fun _ => .mute, fun _ => none⟩⟩
      (⟨i.2, r, false, false, fun _ => none, .empty, fun _ => .mute⟩,
        Ideal.blank i.1 i.2 (fun _ => image i.2 s) (true && decide (¬ Lat.Good ρ.V i.2))) where
  live := by simp [hb]
  lost := by simp [hf.good i.2 hb, Ideal.blank]
  rho := rfl
  A := rfl
  kA := rfl
  star := rfl
  r := rfl
  asked := rfl
  dealt := rfl
  dealt' := rfl
  shares := rfl
  had := fun _ _ => rfl
  full := fun h => (h rfl).elim
  book := rfl
  img := rfl
  ok := Book.ok_empty
  kinds := nofun
  served := nofun
  slots := nofun
  noslot := fun _ _ => rfl
  used := fun _ _ => rfl
  given := rfl
  plans := nofun
  leadAsked := fun _ _ _ _ _ h => absurd h (Finset.notMem_empty _)
  said := nofun
theorem relate (hf : Facts C' O) (B : Caller ρ W) :
    (waits C' O (cellGet (Cn := Cn))).chance B ≤ (Ideal.world W.qC O true true .first .given).chance ((toIdeal C' O).run B) := by
  rw [Ideal.world, comp_on]
  refine dead_le (Rel C' O) Dead (fun g a s d => dead_ending g a s d) (fun g x s d => stays C' O g x s d) ?_
    (fun g x s u F F' h d le => step_all C' O hf g x s u F F' h d le) ?_ B
  · intro g a s u h
    rw [fixed_route]
    show fixed (down g) (s.ending (fun y => deep (.f y)) a) true ≤
      fixed g (second (Z₀ := (toIdeal C' O).Z) (V₀ := (toIdeal C' O).V) (Ideal.ending O .first .given a u.2)) true
    rw [fixed_second]
    unfold Front.ending Ideal.ending
    rcases e : s.img with _ | img
    · show (PMF.pure false) true ≤ _; simp
    have hd : u.2.dealt = some (image s.k.A s.k.s, ∑ C, img C) := by rw [h.dealt, e]; rfl
    simp only [hd, Option.elim_some, Core.Join.fixed_map, Core.Join.fixed_bind, h.rho, h.A, h.lost, h.given, h.live]
    rw [fixed_accepted (down g) (fun y => deep (.f y)) (hashAt g) (fun _ => rfl),
      fixed_accepted (gI g) (Ideal.read O .first u.2.slots) (hashAt g) (fun _ => rfl), PMF.pure_map, PMF.pure_bind]
    rcases acceptedAt (hashAt g) ⟨s.k.rho, s.k.A, high (∑ C, img C)⟩ a.1 a.2 with _ | x
    · simp
    · show _ ≤ (PMF.pure _) true
      by_cases hx : x ∈ s.book.given <;> simp [hx, PMF.pure_apply]
  · intro g F F' d le
    calc _ ≤ mean ((unif (Key × Mat)).bind fun i => (ρ.dist.exact.map (image i.2)).bind fun t =>
          (count (Gs ρ W)).bind fun r => PMF.pure (i, (⟨i.2, r, false, false, fun _ => none, .empty, fun _ => .mute⟩ : Relay ρ W),
            (Ideal.blank i.1 i.2 (fun _ => t) (true && decide (¬ Lat.Good ρ.V i.2)) : Ideal.State ρ W.qC))) F' := ?_
      _ = _ := congrArg (mean · F') (by rfl)
    rw [fixed_route]
    simp only [opening, Core.Join.fixed_bind, fixed_sample, Core.Join.fixed_pure, mean_bind, mean_map, mean_pure, mean_pure', if_true]
    refine mean_mono _ fun i _ => ?_
    refine (mean_comm ..).trans_le (mean_mono _ fun s _ => mean_mono _ fun r _ => ?_)
    by_cases hb : Both ρ i.2
    · exact le _ _ _ (rel_start C' O hf g i r s hb)
    · exact (d _ _ (by simp [Dead, hb])).trans_le zero_le
theorem _root_.Rime.Mldsa87.Box.joins (G : Given) : Joins := by
  intro ρ W C' Cn _ _ O B hF hC hQ hO
  have H := G.fig.1 ρ hF 2 le_rfl
  have hf : Facts C' O :=
    { V := by have := hF.2.1.1; omega
      D := fun z => H.weights.2 (by rw [z]; simp)
      Dq := H.weights.2
      t := hF.1.1
      C := hC
      w := H.weights.1
      M := H.signs.1.le
      φ := ⟨hO.1, hO.2.1.le⟩
      good := fun A hA => hA.1 }
  calc (staged C' O .peeled).chance B ≤ (waits C' O fun _ => sample (unif _)).chance B := mixes C' O G hf.M B
    _ = (waits C' O (cellGet (Cn := Cn))).chance B := draws_waits C' O G B
    _ ≤ _ := relate C' O hf B
end Rime.Mldsa87.Box.Join
