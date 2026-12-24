import Refine.Flat203.Proof.Model.Primes
/-! # The link on held keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Flat (cat)

variable [F : Frame] {g : Cell Srt → Val} {E : Type} [Field E] [Fintype E] (c : Coder E) {S : Type}

/-- The link after its rows. -/
def linkFrom {σ : Type} (T : Tape σ E) (d r w b : ℕ) (V : ℕ → ℕ → ℕ) : Soft σ (Linked E) := do
  T.grind b
  let η ← many T.drawWhole d
  let τ ← many T.drawE r
  let x ← T.dense r (layers (w + 4)) 0 (Flat.ext r (fun y => ∏ t ∈ range d, η t ^ V y t) τ, τ)
  let o ← T.bot r w x
  let t ← T.table (w + 4) true o
  pure ⟨V, η, o, t.1, t.2.1, t.2.2⟩
theorem link_eq (d r w b : ℕ) :
    (c.tape g).link d r w b true = words (d * 2 ^ r) >>= fun v => linkFrom (c.tape g) d r w b (rowsOf d r v) := rfl

/-- The rounds on leaves from two tables. The next draws, from C, share the run of the last round. -/
def leavesProt (w : ℕ) (H₁ H₂ : ℕ → E) (C : Type) [Fintype C] [Nonempty C] (o : BotOut E) : Prot C :=
  check (∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) <|
  (overCoords (Trees.eqRound 4) (List.range (w + 4)) (o.dv / ∏ k ∈ range (w + 4), (1 + o.tp k + o.rt k),
    fun k => o.tp k * o.rt k / (1 + o.tp k + o.rt k))).bind fun s =>
  .send (Fin 4 → E) fun h => check (∏ b : Fin 4, (1 + o.rb b * h b) = s.1) <| draw (Fin 2 → E) fun y =>
  (overCoords (Trees.eqRound 2) (List.range (w + 5)) (∑ b : Fin 4, eqv 2 (point y) b * h b, cat 2 (point y) s.2)).bind fun t =>
  .send (Fin 2 → E) fun m => draw (E × C) fun x =>
  let q := Function.update t.2 (w + 5) x.1
  check (t.1 + t.2 (w + 5) * ∑ i, m i + ∑ i, m i * x.1 ^ ((i : ℕ) + 1) = Flat.ext (w + 6) H₁ q * Flat.ext (w + 6) H₂ q) (ret x.2)
@[inherit_doc leavesProt]
def leavesSteps (w : ℕ) {C : Type} (d : Decode C) : List Step :=
  c.rounds (w + 4) (Decode.pi 4 c.el) ++ .msg (Decode.pi 4 c.el) :: .draw (Decode.pi 2 c.el) ::
    (c.rounds (w + 5) (Decode.pi 2 c.el) ++ [.msg (Decode.pi 2 c.el), .draw (c.el.pair d)])
theorem quiet_leaves (w : ℕ) (H₁ H₂ : ℕ → E) {C : Type} [Fintype C] [Nonempty C] (d : Decode C) (o : BotOut E) :
    Quiet g (leavesProt w H₁ H₂ C o) (leavesSteps c w d) ((c.tape g).table (w + 4) true o >>= fun t =>
      Flat.Soft.need (t.2.2 (Flat.ext (w + 6) H₁ t.2.1 * Flat.ext (w + 6) H₂ t.2.1) = t.1) >>= fun _ => via (bare g) d) := by
  refine (Quiet.check ((c.quiet_over (c.runs_eqRound 4) _ List.length_range _).bind fun s =>
    .send _ fun h => .check (.draw _ fun y => (c.quiet_over (c.runs_eqRound 2) _ List.length_range _).bind fun t =>
      .send _ fun m => .draw _ fun x => .check (.ret _)))).congr ?_
  rw [Tape.table, Tape.leafRounds, show List.range (w + 4 + 2) = List.range (w + 5) ++ [w + 5] from List.range_succ]
  simp only [c.drawMap_eq, bind_assoc, pure_bind, id, if_true, along_append, along, Tape.eqRound, c.readWholes_eq]
  refine bind_congr fun _ => bind_congr fun s => c.reads_eq 4 fun h =>
    Soft.need_congr_bind (by simp [Finset.prod_range, point]) fun _ => c.draws_eq 2 fun y => bind_congr fun t =>
    c.reads_eq 2 fun m => ?_
  rw [via_pair (source_bare g), c.draw_eq]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  rw [← Soft.need_comm, bind_pure]
  exact Soft.need_congr_bind (by simp only [Finset.sum_range, point, Fin.is_lt, dif_pos]; exact eq_comm) fun _ => rfl

/-- The link after its rows, with a + b bases. power gives the exponents of the leaves, and out what leaves. -/
def linkProt (a b r w n : ℕ) (V power : ℕ → ℕ → ℕ) (C : Type) [Fintype C] [Nonempty C] (out : BotOut E → C → S) : Prot S :=
  ground n ((Fin (a + b) → E) × (Fin r → E)) fun d =>
  let raise (c n : ℕ) (f : ℕ → ℕ) : E := ∏ t ∈ range n, point d.1 (c + t) ^ f (c + t)
  (Trees.dense r 0 (w + 4) (Flat.ext r (fun y => raise 0 (a + b) (V y)) (point d.2), point d.2)).bind fun x =>
  (Aggregate.Bottom.bottom r w x).bind fun o =>
  (leavesProt w (fun l => raise 0 a (power l)) (fun l => raise a b (power l)) C o).map (out o)
@[inherit_doc linkProt]
def linkRest (r w : ℕ) {C : Type} (d : Decode C) : List Step :=
  Aggregate.Bottom.denseSteps c.el r (layers (w + 4)) 0 ++ (Aggregate.Bottom.bottomSteps c.el r w ++ leavesSteps c w d)
theorem runs_link (a b : ℕ) {r : ℕ} (hr : 3 ≤ r) (w : ℕ) {n : ℕ} (hn : n ≠ 0) (V power : ℕ → ℕ → ℕ) {C : Type} [Fintype C]
    [Nonempty C] (d : Decode C) (out : BotOut E → C → S) :
    Runs g (linkProt a b r w n V power C out)
      (.draw (Decode.word.pair ((Decode.pi (a + b) c.el).pair (Decode.pi r c.el))) :: linkRest c r w d)
      (n :: List.replicate (rounds (linkRest c r w d)) 0)
      (linkFrom (c.tape g) (a + b) r w n V >>= fun l =>
        Flat.Soft.need (l.Leaves true (w + 6) (fun i => raised l 0 a (power i)) fun i => raised l a b (power i)) >>= fun _ =>
        via (bare g) d >>= fun x => pure (out l.bits x)) := by
  refine (Runs.ground _ hn fun d' => (c.quiet_dense hr _ _ _).bind fun x => (c.quiet_bottom _ _ _).bind fun o =>
    (quiet_leaves c w _ _ d o).map _).congr ?_
  rw [linkFrom, via_pair (source_bare g)]
  simp only [bind_assoc, pure_bind, c.drawWhole_eq]
  refine bind_congr fun _ => c.draws_eq _ fun η => c.draws_eq _ fun τ => ?_
  simp only [Linked.Leaves, raised, Nat.zero_add, if_true]

end Refine.Flat203
