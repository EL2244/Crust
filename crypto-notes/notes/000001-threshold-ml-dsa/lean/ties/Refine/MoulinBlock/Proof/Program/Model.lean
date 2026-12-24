import Refine.MoulinUnaided.Proof.Program.Model
import Refine.MoulinBlock.Proof.Program.Runs
/-! # The outputs are the model's -/
noncomputable section
namespace Refine.MoulinBlock.Runs
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_mpc moulin_block Finset
open _root_.Refine.MoulinBlock.Prog _root_.Block.Joined.Layout
open _root_.MoulinBlock.Engine (Results)
variable {k : Kind} {h : Holder} {o : Results}

theorem led {G : Moulin.Engine.Setup} {Q} : ∀ {F : _root_.MoulinBlock.Engine.Rounds G (Option Results)}, Fine Q F → Leads F o → Q o
  | .done _, f, e => f o e
  | .step .., f, ⟨y, _, e⟩ => led (f.2 y) e
theorem masks_eq : masksOf h o = Joined.auth (entryFrom (told o) (kept h o)).k := by
  rw [← auth_at, masksOf]
  refine congrArg MoulinUnaided.Runs.authOf (funext fun i => ?_)
  rcases spotAt i with ⟨b, a⟩ | l | ⟨b, a⟩ <;> rfl
/-- A row of the code, numbered by ix, is the model's row if their ties agree. -/
theorem held_eq {n w ι} (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size) (r) (ix : ι → Fin w) {tie : ι → Fp}
    (e : ∀ i, told o (.tie (.mask (ρ r) ((ix i).cast (hw r)))) = tie i) :
    let x := (rowsOf h o w ρ hw).held h.least r
    (x.1, x.2.1 ∘ ix, x.2.2 ∘ ix) = Joined.held h.least (rowFrom (kept h o) (ρ r) (fun i => (ix i).cast (hw r)) tie) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [RowsOf.held, rowsOf, Function.comp, e, Joined.held, Joined.values, rowFrom]
  · simp only [RowsOf.held, rowsOf, Function.comp, e, Joined.held, Joined.tags, rowFrom, Algebra.smul_def]
variable (z : ∀ x : Lab, x.round k = 0 → told o x = 0)
include z
theorem key_rows (b) : keyRows h o b = Joined.keyRow h.least ((entryFrom (told o) (kept h o)).key b) := by
  have e := held_eq (h := h) (o := o) (w := 9) .key (fun _ => rfl) b keyIx
    (tie := Sum.elim (tiesOf (told o) (.key b) (keyIx ∘ .inl)) 0) fun
      | .inl _ => rfl
      | .inr a => z _ (by have := a.isLt; simp [Lab.round, Mask.round, RowId.at, keyIx])
  have three (v : Fin 9 → F) : (fun i : Fin 3 => ∑ a : Fin 3, basis a * v (![6, 0, 3] i + a.castLE (by norm_num))) =
      ![∑ a, basis a * (v ∘ keyIx) (.inl (.inr a)), ∑ a, basis a * (v ∘ keyIx) (.inr a), ∑ a, basis a * (v ∘ keyIx) (.inl (.inl a))] := by
    funext i; fin_cases i <;> simp only [Fin.sum_univ_three] <;> rfl
  show _ = Joined.keyRow _ (rowFrom (kept h o) (.key b) keyIx _)
  rw [Joined.keyRow, ← show _ = Joined.held _ (rowFrom (kept h o) (.key b) keyIx _) from e]
  exact Prod.ext rfl (Prod.ext (three _) (three _))
theorem attempt_eq (a) : attemptOf h o a = Joined.attempt h.least (liveFrom (told o) (kept h o) a) := by
  have tags {n w ι} (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size) (r) (ix : ι → Fin w) {tie : ι → Fp}
      (e : ∀ i, told o (.tie (.mask (ρ r) ((ix i).cast (hw r)))) = tie i) :
      ((rowsOf h o w ρ hw).share r).2 ∘ ix = (Joined.tags (rowFrom (kept h o) (ρ r) (fun i => (ix i).cast (hw r)) tie)).2 :=
    congrArg (·.2.2) (held_eq (h := h) ρ hw r ix e)
  have digit (g i) : told o (.tie (.mask (.digit a g) i)) = 0 := z _ rfl
  have cover (g) : told o (.tie (.mask (.cover a g) 0)) = if g.val < 3 then 0 else told o (.tie (.mask (.cover a g) 0)) := by
    split_ifs with c
    exacts [z _ (by simp [Lab.round, Mask.round, RowId.at, c]), rfl]
  unfold attemptOf Joined.attempt
  refine Prod.ext (Prod.ext (funext fun x => ?_) (Prod.ext ?_ (funext fun j => Prod.ext rfl ?_))) 
    (Prod.ext ?_ (funext fun i => ?_))
  · rcases x with g | _ | _
    · exact Prod.ext rfl (tags (.digit a) (fun _ => rfl) g id (digit g))
    · exact Prod.ext rfl ((out_slots _).trans (congrArg _ (tags (fun _ : Fin 1 => .gate a) (fun _ => rfl) 0 gateIx fun _ => rfl)))
    · exact Prod.ext rfl (tags (fun _ : Fin 1 => .cell a) (fun _ => rfl) 0 id fun _ => rfl)
  · refine congrArg coords.symm (funext fun l => ?_)
    simp [Joined.values, liveFrom, rowFrom, rowsOf]
  · exact congrFun (tags (.cover a) (fun _ => rfl) j (fun _ : Unit => 0) fun _ => cover j) ()
  · dsimp only
    rw [out_slots]
    refine congrArg Joined.coefficients (funext fun i => ?_)
    simp only [Function.comp, Joined.values, liveFrom, rowFrom, rowsOf, tiesOf, Fin.cast_eq_self]
  · simp [Joined.values, liveFrom, rowFrom, rowsOf]
omit z
theorem live_iff {a} : a ∈ live o ↔ (takenBy (told o) a).isSome := by
  simp only [live, List.mem_filter, List.mem_finRange, true_and]
theorem pub_eq [Grade] (a) : (blockOf h o).1.pub a = let y := liveFrom (told o) (0 : Block.Joined.Layout.Out → Fp) a
    (fun k => Joined.coefficients y.test.tie (.inl (.inl k)), fun k => Joined.coefficients y.test.tie (.inl (.inr k))) := by
  have e : (liveFrom (told o) (0 : Block.Joined.Layout.Out → Fp) a).test.tie = (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 ∘ gateIx := rfl
  dsimp only
  rw [e, ← out_slots]
  simp only [blockOf, outSlots, Sum.elim_inl, Sum.elim_inr]
section Toss
variable (V : View) (g : Box.Toss)
theorem round_toss (c a) : ∀ j l, View.round { V with g } c a j l = V.round c a j l
  | j, x :: y :: l => by rw [View.round, View.round, round_toss c a (j + 1) l]; rfl
  | _, [] | _, [_] => by simp only [View.round]
theorem sets_toss (i c) : ∀ n T, View.sets { V with g } i c n T = V.sets i c n T
  | 0, _ => by rw [View.sets, View.sets]; rfl
  | n + 1, T => by simp only [View.sets, sets_toss i c n]; rfl
theorem segs_toss (c n) : View.segs { V with g } c n = V.segs c n := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih => rw [View.segs, View.segs, ih, round_toss]
theorem told_toss (hk : V.k = .block) {x} (hx : V.Shows x) : View.told { V with g } x = V.told x := by
  have less (c) : View.less { V with g } c = V.less c := by rw [View.less, View.less, segs_toss]
  rcases x with m | c | _ | _ | _ | _
  · refine congrArg (· - Block.Joined.Layout.cell m) ?_
    rcases m with _ | ⟨ρ, i⟩ | β | τ | τ | _ | _ | _
    · rfl
    · cases ρ with
      | bits => exact absurd (hk.symm.trans hx.1) nofun
      | gate => simp only [View.tiedTo, View.masked, View.gn, less]; rfl
      | cell =>
        refine congrArg (Box.nth · _) (funext fun j => ?_)
        simp only [View.hot, sets_toss]
      | _ => rfl
    · cases β with
      | round c a j s => simp only [View.tiedTo, View.blinded, segs_toss]
      | join => simp only [View.tiedTo, View.blinded, sets_toss]
      | _ => rfl
    · cases τ <;> rfl
    · cases τ <;> rfl
    all_goals rfl
  · exact less _
  · rfl
  · exact absurd hx (by simp [View.Shows, Kind.Deals, hk])
  all_goals rfl
theorem steps_toss {G : Moulin.Engine.Setup} (P : Placing) : ∀ f n (V : View), V.k = .block →
    steps (G := G) P none f n { V with g } = steps P none f n V
  | 0, _, _, _ => rfl
  | f + 1, n, V, hk => by
    rw [steps, steps]
    refine congrArg₂ _ (List.map_congr_left fun x hx => congrArg (P.form V.k) (told_toss V g hk ?_)) (funext fun h => ?_)
    · exact (Block.Joined.Names.mem_order (V := { V with g }).1 hx).1
    · exact if_congr Iff.rfl (steps_toss P f (n + 1) (V.hear _ _) hk) rfl
end Toss
theorem outputs : Outputs := fun Z C R t S home no K h o e => by
  have alive (a : Tn) (f) : Block.Joined.attemptsOf t (told o) f a =
      if (takenBy (told o) a).isSome then some (liveFrom (told o) f a) else none := by
    simp only [Block.Joined.attemptsOf, e, blockFrom]
    cases takenBy (told o) a <;> simp
  refine ⟨?_, fun x g y => ?_, fun a => ?_, fun a ha => ?_, fun G r x y reach => ?_⟩
  · simp only [Block.Joined.layout, kindOf, _root_.MoulinBlock.Engine.Task.to, e]; rfl
  · simp only [Block.Joined.layout, kindOf, _root_.MoulinBlock.Engine.Task.to, e]
    exact if_congr Iff.rfl (steps_toss _ _ _ _ (view₀ .block _ x y) rfl) rfl
  · rw [show (blockOf h o).2 = live o from rfl, live_iff, Block.Joined.Live, alive]
    split_ifs <;> simp [*]
  · rw [pub_eq]
    simp only [Block.Joined.pubOf, alive, if_pos (live_iff.1 ha), Option.elim]
  · obtain ⟨z, coin⟩ := led (fine_rounds r x y) reach
    simp only [Block.Joined.batchOf, e]
    refine ⟨coin, masks_eq, funext (key_rows z), fun a ha => ?_⟩
    simp only [alive, if_pos (live_iff.1 ha), Option.elim]
    exact attempt_eq z a
end Refine.MoulinBlock.Runs
