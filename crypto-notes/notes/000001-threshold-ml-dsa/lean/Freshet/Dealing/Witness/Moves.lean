import Common.Laws
import Freshet.Dealing.Statement.Opened
/-! # What the preparation's game shows to corrupt parties and takes from them -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Witness.Moves
open Common ShortLived Classical Finset Function
variable {G : Setting} (a : Rho × Mat) (s : State G) (κ : Fin G.U) (l : Party G)

/-- A dealing shows the true holding and masks of each corrupt party, and a column for a corrupt party shows its values. -/
theorem shows (j d) (hj : j ∈ G.C) :
    (¬ s.dealt κ l → (fun y => y.1.map fun o => (o.held j, o.masks j)) <$> act s κ l a .deal = do
      let c ← read (.coins κ l)
      let o ← each G.Λ fun b => sealed a.2 κ l c b; let ls ← each G.Λ fun b => listed κ l c b
      let h ← each G.N fun j => holding κ l c j; let rt ← each G.N fun j => rootOf κ l (h j) j (c.maskAt j)
      let _ ← read (.weights κ l (← read (.header κ l (fun b => (o b).1) (fun b => (o b).2) (ls, []) rt)))
      pure (some (some (h j), some (c.maskAt j)))) ∧
    ((s.proc κ l).deal = some d → s.HoldsDeal κ l d → j ∉ d.base →
      act s κ l a (.columns j) = pure (some (some fun v k => (s.proc κ l).column d v k (G.x j)), s)) :=
  ⟨fun h => by simp [act, h, hj], fun e h n => by simp only [act, e, if_pos (And.intro h n), if_pos hj]⟩
/-- A held deal shows each spare lot of an honest dealer with its opening and seed. -/
theorem spares (d) (e : (s.proc κ l).deal = some d) (h : s.HoldsDeal κ l d) : act s κ l a .spares = (some ·, s) <$> each G.N fun i => each G.Λ fun b =>
    if i ∉ G.C ∧ d.Spare i b then read (.coins κ i) >>= fun c => (fun y => some (y.1, y.2, (c.seed b).1)) <$> lot κ i c b else pure none := by
  simp only [act, e, if_pos h, bind_pure_comp]
/-- A corrupt dealer submits any dealing, a salt with a corrupt end is read, and an honest party signs each string that is no vouch. -/
theorem takes (i j sub m) : (i ∈ G.C → host a (.submit κ i sub) s = pure (true, { s with sub := update s.sub κ (update (s.sub κ) i (some sub)) })) ∧
    (i ∈ G.C ∨ j ∈ G.C → host a (.call (.salt κ i j)) s = (fun y => (some y, s)) <$> call (R := Below G) (Sum.inl (Point.salt κ i j))) ∧
    (i ∉ G.C → (∀ pk terms, m ≠ G.str pk terms) → s.MaySign i m) :=
  ⟨fun h => by simp only [host, if_pos h], fun h => if_pos h, fun h n => ⟨h, .inr n⟩⟩
/-- The last vote tests the first votes of honest listed parties alone: past the tests written here, a party with its own rows answers. -/
theorem corrupt_votes (v M φ) (listed : Finset (Party G)) (chks d tab entries π t e) (deal : (s.proc κ l).deal = some d)
    (table : (s.proc κ l).table = some (tab, entries)) (plan : (s.proc κ l).plan = some π) (key : (s.proc κ l).keys (keyOf v) = some t)
    (entry : entries v = some e) (h : s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ (s.proc κ l).v3 v = none) (base : l ∈ d.base) :
    ∃ rest : Dig → O G _, act s κ l a (.finalize v M φ listed chks) = (do
      let dig ← read (.g (.digest (List.ofFn tab ++ M)))
      let ok ← each G.N fun j => do let h ← read (.g (.check dig j (Locks.evalRow φ (G.x j)))); pure (decide (chks j = h))
      if listed.card = G.N - G.f ∧ (∀ j ∈ listed, ok j = true) ∧ ∀ j ∈ listed, j ∉ G.C → (s.proc κ j).v1 v = some (M, dig, chks j) then rest dig
      else pure (none, s)) ∧ ∀ dig, Leaves (·.1.isSome) (rest dig) := by
  have after {α β : Type} {P : β → Prop} (c : O G α) {f : α → O G β} (h : ∀ x, Leaves P (f x)) : Leaves P (c >>= f) := by
    induction c with
    | ret x => exact h x
    | draw _ _ ih | ask _ _ ih => exact ih
  apply Exists.intro
  constructor
  · simp only [act, deal, table, plan, key, entry, if_pos h, ownRow, if_pos base, bind_map_left]
    congr! 6
  · intro _
    repeat refine after _ fun _ => ?_
    rfl
/-- A party counts against a forgery only if it sent its last vote on the forged block, under the forged key. -/
theorem finalizers (pk M) (h : l ∈ s.finalizers a pk M) :
    ∃ κ v t, (s.proc κ l).keys (keyOf v) = some t ∧ (PK.of a t).encode = pk.encode ∧ (s.proc κ l).v3 v = some M :=
  let ⟨_, κ, v, t, _, x⟩ := (mem_filter.1 h).2; ⟨κ, v, t, x⟩
/-- Corrupt parties count toward each quorum. -/
theorem quorum (p : Party G → Prop) (h : G.N - G.f ≤ #{j | j ∉ G.C ∧ p j} + #G.C) : Quorum p := h
/-- A submission of a corrupt dealer names no session. -/
theorem submits_free (i sub out) : NamesAtMost (R := Move.Reply) (α := Forgery G) Move.session 0 (.ask (.submit κ i sub) fun _ => .ret out) ∅ :=
  ⟨le_rfl, fun _ => trivial⟩
/-- Among up to 128 parties, at `2^128` calls and `2^64` moves, tables that name no session add at most `2^-127`. -/
theorem added_size (h : G.N ≤ 128) : Unnumbered.added G (2 ^ 128) (2 ^ 64) ≤ 1 / 2 ^ 127 := by
  have : (G.D : ℝ) ≤ 128 := by exact_mod_cast (show (G.N - 1) / 3 + 1 ≤ 128 by omega)
  simp only [Unnumbered.added]
  push_cast at this ⊢
  linarith
end Freshet.Dealing.Witness.Moves
