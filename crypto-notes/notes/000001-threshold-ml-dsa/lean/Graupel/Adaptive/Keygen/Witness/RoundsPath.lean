import Graupel.Adaptive.Keygen.Witness.RoundsAll
/-! # All rounds on real messages: the path on which the relay wins -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind chance_pos chance_one)
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole (Names View honest)
open Graupel.Keygen.Whole.Counting (serve_one)
open Graupel.Keygen.Links.Relay (Walk)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve)
open Wire.Control (At Fits Own Mine order turn asks seeing down mem_down)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first signing_corrupt)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {n : ℕ} {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z}
  {s : Crs (Base N)} {α : Type}

attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem path {c when ι msg} (two : 2 ≤ T) (room : T ≤ N) (most : N ≤ 128) (one : 1 ≤ n) (le : ι ≤ 21) (skip : ∀ j, when j ≠ 30)
    (few : #(Wire.Control.falling N when) < T) : ∃ q, May (simple q) (Prod.fst <$>
      (opened T J (fun _ => True) F c n (forging T J F when ι msg)).serve pot (.init _)) id := by
  obtain ⟨s, hs, r, τ, a, h, d, hd, bit, small, sum⟩ := Net.Control.course (two.trans room) most
  obtain ⟨q, quiet⟩ := Keygen.Links.Control.quiet
  let g := simple (J := J) q
  let S : Finset (Seat N) := {j | when j.party = 23}
  have party (i : Party) (lt : i.val < N) : Seat.party (⟨i, lt⟩ : Seat N) = i := Fin.ext (Net.Control.party_val most _)
  have mem (i : Party) : i ∈ S.image Seat.party ↔ i.val < N ∧ when i = 23 := by
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, e, e'⟩ => e' ▸ ⟨(Net.Control.party_val most j).trans_lt j.2, e⟩, fun ⟨lt, e⟩ => ⟨⟨i, lt⟩, (party i lt).symm ▸ e, party i lt⟩⟩
  have early : down when N 24 0 = S.image Seat.party := Finset.ext fun i => by rw [mem, mem_down]; omega
  have small' : #S < T := by
    rw [← card_image_of_injective S (Net.Control.party_inj most)]
    exact (card_le_card fun i m => mem_filter.2 ⟨mem_univ _, by rw [mem] at m; omega⟩).trans_lt few
  have fell (j : Seat N) : j.party ∈ S.image Seat.party ↔ j ∈ S := (Net.Control.party_inj most).mem_finset_image
  refine ⟨q, may_bind (may_crs hs ?_)⟩
  rw [serve_seq, flat]
  refine may_bind (may_bind (may_serve (may_mono (may_starts h one ⟨nofun, nofun, fun _ => rfl, nofun⟩) fun y ⟨calm, ready⟩ => ?_)))
  rw [List.range_eq_range']
  refine may_serve (may_mono (may_rounds (fun _ => rfl) h (by simp) ι 0 _ _ (by omega) calm ready) fun y ⟨calm, ready⟩ => may_serve (may_mono
    (may_falls most small' fallen_first (fun _ m => absurd m List.not_mem_nil) calm ready) fun y ⟨v₀, calm, ready, seats, store, gone, still⟩ => may_serve (may_mono
      (may_rounds (fun _ => rfl) h fell (21 - ι) ι _ _ (by omega) calm (Nat.zero_add ι ▸ ready)) fun ⟨b, y⟩ ⟨calm, ready⟩ => ?_)))
  rw [Nat.add_sub_cancel' le] at ready
  refine may_serve (may_mono (may_passes (fun _ => rfl) most h fell calm ready) ?_)
  rintro ⟨_, ⟨u, C⟩, v, z⟩ ⟨same, out, went⟩
  dsimp only at same out went ready
  let y := Wire.Control.pull fun x => g (.inl x)
  let W : Walk J.late := ⟨⟨y, N, fun _ _ => default, fun _ => False, True⟩, T, first, b.d,
    fun i => Moulin.Engine.nth (fun j => rows s j (a j)) i, d, fun _ => Keygen.Whole.Relay.Rates.still, d.coin,
    y (.inl (.inl (.inl (.expandA ((d.coin 0).bytes 10))))), (y (.inl (.inl (.inl (.halvesSk ((d.coin 0).bytes 12))))),
      y (.inl (.inl (.inl (.halvesOk ((d.coin 0).bytes 12)))))), 0, 0, y (.inl (.inl (.inr (.forms (d.coin 3)))))⟩
  have tied : W.Tied := ⟨by show 0 < T; omega, room, most, fun _ _ _ _ _ => rfl, ?_, fun _ _ => quiet.1, fun _ _ => quiet.2,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  swap
  · refine Eq.trans ?_ sum
    refine (sum_bij (fun (j : Seat N) _ => j.party) (fun j _ => mem_filter.2 ⟨mem_univ _, (Net.Control.party_val most j).trans_lt j.2⟩)
      (fun _ _ _ _ e => Net.Control.party_inj most e) (fun i m => ⟨_, mem_univ _, party i (mem_filter.1 m).2⟩) fun j _ => ?_).symm
    show _ = Moulin.Engine.nth (fun j => rows s j (a j)) (Seat.party j).val
    rw [Net.Control.party_val most, Moulin.Engine.nth, dif_pos j.2]; rfl
  have good {i : Party} (lt : i.val < N) (n : i ∉ S.image Seat.party) : (⟨i, lt⟩ : Seat N) ∉ S := fun m => n (party i lt ▸ (fell _).2 m)
  have start : At W (down when N 24 0) W.start v := by
    obtain ⟨_, t, _⟩ := v
    obtain rfl := same
    refine ⟨early ▸ gone, still, congrArg Prod.snd store, fun i lt n => ⟨⟨?_, fun n => absurd rfl n, congrArg (·.1.vowed i) store⟩, nofun⟩⟩
    have := (went _ (good lt (early ▸ n))).2
    rw [party, seats] at this
    refine this.trans ?_
    simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos (show i.val < N from lt)]
  refine Sure.may ((sure_late (D := S.image Seat.party) (fun i n => ?_) (even_all when msg fun i e m => ?_) (wins (W := W) ⟨rfl, rfl, rfl, rfl⟩
    tied hd bit (Keygen.Whole.Relay.Rates.sizes T N ∅ small ..) skip few start (fun i => ?_) c msg)).mono fun r e => ?_)
  · split_ifs with lt
    exacts [party i lt ▸ (went _ (good lt n)).1, out i (not_lt.1 lt)]
  · rw [if_pos ((mem i).1 m)] at e; cases e
  · rw [Wire.Control.Kept, early]
    by_cases m : i.val < N ∧ when i = 23
    · rw [if_pos m, if_pos ⟨m.1, (mem i).2 m⟩]
      refine ⟨_, rfl, ⟨?_, fun n => absurd rfl n, rfl⟩, rfl⟩
      simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos m.1,
        ready.own ⟨i, m.1⟩ ((fell _).1 ((party i m.1).symm ▸ (mem i).2 m)), h.last]
      rfl
    · rw [if_neg m, if_neg fun e => m ((mem i).1 e.2)]
  · obtain ⟨f, _, ⟨b, t, w, k, l⟩, z'⟩ := r
    refine may_ret ?_
    exact may_mono (sure_cells (z := z') e.1).may fun _ q => q.1
end Graupel.Adaptive.Keygen.Rounds.Control
