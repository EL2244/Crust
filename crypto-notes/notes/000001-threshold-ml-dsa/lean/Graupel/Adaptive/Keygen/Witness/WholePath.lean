import Graupel.Adaptive.Keygen.Witness.ManyRoundsAll
/-! # Many key generations on real messages: the path on which the relay wins -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind chance_pos)
open Graupel.Keygen.Links.Many (asks_each)
open Graupel.Keygen.Links.Relay (Walk)
open Graupel.Keygen.Whole (Names)
open Moulin.Engine (Crs Coins)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve may_each Course Stop landed)
open Rounds (Nonces Tag Message rows unread cells)
open Rounds.Control (Ground Pot pot Sits odd lateOn sure_cells)
open Wire.Control (At)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {n Q : ℕ} {α : Type}
  {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z} {s : Crs (Base N)}

attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem path {c when msg} (two : 2 ≤ T) (room : T ≤ N) (most : N ≤ 128) (one : 1 ≤ n) (cap : 1 ≤ Q) (skip : ∀ j, when j ≠ 23 ∧ when j ≠ 30)
    (few : #(Wire.Control.falling N when) < T) : ∃ q, May (Rounds.Control.simple q) (Prod.fst <$> Prog.serve pot (do
      let s ← Moulin.Engine.draws Moulin.Engine.crs
      let r ← ((embedded T J F (fun _ => .inl 0) (Rounds.Control.forging T J F when 21 msg) s).serve (ownMoves T J F n s) (.start J)).serve
        (below T J (fun _ => True) F Q) (default, [], [])
      cells J (won T J F c r.1.1 r.2) : Prog (Rounds.Below J) (Rounds.Below.Ans J) Prop) (.init _)) id := by
  obtain ⟨s, hs, r, τ, a, h, d, hd, bit, small, sum⟩ := Net.Control.course (two.trans room) most
  obtain ⟨q, quiet⟩ := Keygen.Links.Control.quiet
  let g := Rounds.Control.simple (J := J) q
  let v₀ := fresh T J F []
  have early : Wire.Control.down when N 24 0 = ∅ := Finset.ext fun i => by
    have := (skip i).1; rw [Wire.Control.mem_down]; simp only [notMem_empty, iff_false]; omega
  refine ⟨q, may_bind (Rounds.Control.may_crs hs ?_)⟩
  rw [serve_seq, flat, embedded, serve_map, Rounds.Control.forging]
  simp only [filter_false, (skip _).1, and_false, if_false, Nat.sub_self, List.range'_zero, List.foldlM_nil, pure_bind]
  rw [Common.via_bind]
  refine may_bind (may_bind (may_bind (may_serve (may_mono (may_early (u := .start J) (v := v₀) early_starts
    (Rounds.Control.may_starts h one ⟨nofun, nofun, fun _ => rfl, nofun⟩)) ?_))))
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, calm, ready⟩
  rw [Common.via_bind, List.range_eq_range']
  refine may_serve (may_mono (may_early (u := ⟨u, _, _, ∅⟩) (v := v₀) (early_rounds ..)
    (Rounds.Control.may_rounds (fun _ => rfl) h (by simp) 21 0 _ _ le_rfl calm ready)) ?_)
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, calm, ready⟩
  dsimp only at calm ready
  rw [Common.via_bind]
  refine may_serve (may_mono (may_early (u := ⟨u, _, _, ∅⟩) (v := v₀) (early_falls m) (Rounds.Control.may_falls (S := ∅) most (by simp; omega)
    (fallen_fresh []) (fun _ m => absurd m List.not_mem_nil) calm ready)) ?_)
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, -, -, ready, -⟩
  rw [Common.via_bind]
  let l := m.d
  refine may_serve (may_mono (may_passes (fun _ => rfl) most (by omega) cap h (fun e => by have := ready.len; rw [e] at this; cases this)
    (fun j => ready.sits j (notMem_empty j)) fun j => (ready.said j).tags) ?_)
  rintro ⟨_, k, _, z⟩ ⟨b, v, rfl, same, out, went⟩
  dsimp only at out went
  have party (i : Party) (lt : i.val < N) : Seat.party (⟨i, lt⟩ : Seat N) = i := Fin.ext (Net.Control.party_val most _)
  let y := Wire.Control.pull fun x => g (.inl x)
  let W : Walk J.late := ⟨⟨y, N, fun _ _ => default, fun _ => False, True⟩, T, fun _ => .inl 0, l,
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
  have nobody : fallen T N F v.2.2.2.1 = ∅ := by rw [same]; exact fallen_fresh []
  have start : At W (Wire.Control.down when N 24 0) W.start v := by
    rw [early]
    obtain ⟨b, t, _⟩ := v
    obtain rfl := same
    refine ⟨nobody, nofun, rfl, fun i lt _ => ⟨⟨?_, fun n => absurd rfl n, rfl⟩, nofun⟩⟩
    have := (went ⟨i, lt⟩).2
    rw [party] at this
    refine this.trans ?_
    simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos (show i.val < N from lt)]
  refine Sure.may ?_
  refine (sure_late (fun i => ?_) (Rounds.Control.even_all (b := fun _ => none) when msg fun _ _ => notMem_empty _) rfl List.nodup_nil nobody (Rounds.Control.wins (W := W) ⟨rfl, rfl, rfl, rfl⟩
    tied hd bit (Keygen.Whole.Relay.Rates.sizes T N ∅ small ..) (fun j => (skip j).2) few start
      (fun i => by rw [early, Wire.Control.Kept, if_neg fun e => notMem_empty _ e.2]) c msg)).mono ?_
  · split_ifs with lt
    exacts [party i lt ▸ (went ⟨i, lt⟩).1, out i (not_lt.1 lt)]
  · rintro ⟨f, _, _, z'⟩ ⟨L, v, rfl, e, -⟩
    refine Rounds.Control.may_ret (Rounds.Control.may_ret ?_)
    simp only [won, List.lookup, show ((fun _ => .inl 0 : Nonces N) == Rounds.Control.first) = true from beq_self_eq_true _, Option.elim_some]
    exact may_mono (sure_cells (z := z') e).may fun _ q => q.1
end Graupel.Adaptive.Keygen.ManyRounds.Control
