import Pingo.Game.Inner.Attempts.OpensLaws
import Pingo.Game.Inner.Attempts.Link

/-! # Pingo: the call opens in one form for both sides

For each attempt of the block, the secrets are drawn and the attempt is steered once. -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation
open JointTest (Test)
variable {Γ : Family} (G : Setting Γ)

/-- The secrets of an attempt at its opening. -/
def lateLaw (i : Party Γ) (A : Finset (Party Γ)) (w : Γ.tw.W) : PMF (Late Γ) := do
  let u ← Scores.shift
  let y ← lateCommit Γ G.k.1.2 (G.d.2 i A) w u Γ.draws.start
  pure { u, held := y.2, nonce := y.1 }
/-- What the game on attempts holds of them. -/
def heldAs (i : Party Γ) (A : Finset (Party Γ)) (a : Late Γ) : (Challenge → PMF ℤ) × Pair :=
  (fun c => (lateScore Γ (G.d.2 i A) c a.held).map Prod.fst, JointTest.parts a.nonce)
theorem draw_eq (s : St Γ) (L pid b k j w) :
    s.draw G.k.pub G.d.2 L pid b k j w = (lateLaw G (L.S j) (L.team b) w).map (s.keep pid b k j) := by
  simp only [St.draw, lateLaw, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]; rfl
theorem drawer_eq (A : Team Γ) (i w) : G.drawer A i w = (lateLaw G i A.1 w).map (heldAs G i A.1) := by
  simp only [Setting.drawer, lateLaw, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]; rfl
def cellsOf (a : Late Γ) : Pad 10 := JointTest.cells (image G.k.1.2 (JointTest.parts a.nonce))
abbrev up (L : Layout Γ) (i : Fin L.size.val) : Serial := i.castLE L.size.2.le

variable (l : Ledger Γ) (L : Layout Γ) (pid : Dig) (b : Serial) (ct : Dig) (j : Place Γ) (last : Option (Bytes × Cells)) (W : Serial → Γ.tw.W)
def picking (k : Serial) (a : Late Γ) : Common.P (Option Pick) :=
  last.elim (pure none) fun y => do steer Γ.rules G.k.pub (← digest call G.k.pub.pk y.1) (cellsOf G a + y.2 k)
/-- One attempt. -/
def one (k : Serial) : Common.P (Late Γ × Option Pick) := do
  let a ← sample (lateLaw G (L.S j) (L.team b) (W k)); let p ← picking G last k a; pure (a, p)
abbrev Drawn (L : Layout Γ) := Fin L.size.val → Late Γ × Option Pick
/-- All attempts of the block. -/
def form : Common.P (Drawn L) := each _ fun i => one G L b j last W (up L i)
def outOf (k : Serial) (z : Late Γ × Option Pick) : Pad 10 × Option Challenge :=
  ((l.got (.cells pid b k j (W k))).getD 0 - cellsOf G z.1, z.2.map (·.c))
def spread (v : Drawn L) (k : Serial) : Pad 10 × Option Challenge :=
  if h : k.val < L.size.val then outOf G l pid b j W (up L ⟨k, h⟩) (v ⟨k, h⟩) else (0, none)
def answer (v : Drawn L) : Sd × Cells :=
  ((l.replied ct j).getD 0 - ∑ p, (l.got (.gate ct p j)).elim 0 (·.2), fun k => (spread G l L pid b j W v k).1)
def picks (v : Drawn L) (old : Dig → Serial → Serial → Option Challenge) :=
  update old pid (update (old pid) b fun k => (spread G l L pid b j W v k).2)
def kept (s : St Γ) (v : Fin L.size.val → Late Γ) : St Γ := (List.finRange _).foldl (fun s i => s.keep pid b (up L i) j (v i)) s
def leftAfter (s : St Γ) (v : Drawn L) : St Γ :=
  let s' := kept L pid b j s fun i => (v i).1
  last.elim s' fun y => { s' with pick := picks G l L pid b j W v s'.pick, msgs := y.1 :: s'.msgs }
variable {L pid b j} in
theorem kept_hit (s : St Γ) (v) (i) : (kept L pid b j s v).late pid b (up L i) j = some (v i) :=
  fold_hit (get := fun s : St Γ => s.late pid b (up L i) j) (i := i) (fun _ => if_pos rfl)
    (fun i' e _ => if_neg fun q => e (Fin.castLE_injective L.size.2.le (congrArg (·.2.2.1) q)).symm) _ (List.mem_finRange i) s

variable {G l L pid b ct j W}
theorem left_eq (e : l.place ct = some (pid, b, L)) (hW : ∀ k < L.size, l.twist pid b k j = some (W k)) (s : St Γ) (t : Fips) :
    G.left l (.opens ct j last) s t = (lawWith fipsRo (form G L b j last W) t).map fun r =>
      ((answer G l L pid b ct j W r.1, leftAfter G l L pid b j last W s r.1), r.2) := by
  have tw (i : Fin L.size.val) : l.twist pid b (up L i) j = some (W (up L i)) := hW _ i.2
  have fold : ((List.finRange _).foldlM (fun s k => if k < L.size then (l.twist pid b k j).elim (pure s) fun w =>
      sample (St.draw G.k.pub G.d.2 s L pid b k j w) else pure s) s : Common.P (St Γ)).Same
      (kept L pid b j s <$> each _ fun i => sample (lateLaw G (L.S j) (L.team b) (W (up L i)))) := by
    refine .trans (.of_eq ?_) (foldlM_laws _ (fun i s a => St.keep s pid b (up L i) j a) s)
    have := List.foldlM_filter (m := Common.P) (p := fun k : Serial => decide (k < L.size)) (l := List.finRange _) (init := s)
      (g := fun s k => (l.twist pid b k j).elim (pure s) fun w => sample (St.draw G.k.pub G.d.2 s L pid b k j w))
    simp only [decide_eq_true_eq] at this
    rw [← this, filter_below, List.foldlM_map]
    simp only [tw, Option.elim_some, draw_eq]
  refine Eq.trans ?_ (lawWith_map (fun v => (answer G l L pid b ct j W v, leftAfter G l L pid b j last W s v)) _ t)
  refine Eq.trans ?_ (((each_zip _ fun i => picking G last (up L i)).map _) _ fipsRo t)
  simp -implicitDefEqProofs only [Setting.left, stage, Nat.reduceLT, if_false, opens, e, Option.elim_some, lt_irrefl]
  refine (fold.left _).trans (.of_eq ?_) _ fipsRo t
  simp only [bind_map_left, map_bind, map_pure, below, tw, Option.elim_some, St.nonce, Nat.reduceLT, if_false, kept_hit]
  refine congrArg _ (funext fun v => ?_)
  have m := each_map (fun i => picking G last (up L i) (v i)) fun i p => outOf G l pid b j W (up L i) (v i, p)
  simp only [map_eq_pure_bind] at m ⊢
  refine (congrArg (· >>= _) m).trans ?_
  simp only [bind_assoc, pure_bind]
  rfl

/-- Code that calls the hash alone leaves the attempts as they are. -/
theorem below_via {α : Type} (p : Common.P α) (c : G.T.Core) (t : Fips) :
    lawWith G.below (p.via fun z => call (R := Two _ G.T.Reply) (.inl z)) (c, t) = (lawWith fipsRo p t).map fun r => (r.1, c, r.2) := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_map (fun r : α × Fips => (r.1, c, r.2)) (a, t)).symm
  | draw q k ih => simp only [Prog.via, lawWith, ih, PMF.map_bind]
  | ask x k ih =>
    refine (lawWith_call_seq G.below (.inl x) (fun r => (k r).via fun z => call (R := Two _ G.T.Reply) (.inl z)) (c, t)).trans ?_
    simp only [Test.cleanAt_hash, lawWith, PMF.bind_map, PMF.map_bind, comp_def]
    exact congrArg _ (funext fun r => ih _ _)
variable (G) in
/-- The attempt after `i` has opened. -/
def slotAfter (i : Party Γ) (z : G.T.Clean) (v : Late Γ × Option Pick) : G.T.Clean :=
  let z' := z.opened G.k.1.2 i (heldAs G i z.team.1 v.1)
  last.elim z' fun _ => { z' with closed := some (v.2.map (·.c), z.Others i (z.images · ≠ none)) }
variable (G L pid b j) in
def coreAfter (u : Sim Γ) (c : G.T.Core) (v : Drawn L) : G.T.Core := (List.finRange _).foldl (fun c' i =>
  (update c'.1 (number u L pid b (up L i)) (some (slotAfter G last (L.S j) (c.slot (number u L pid b (up L i)) (G.team L b)) (v i))),
    c'.2.1, last.elim [] (fun y => [y.1]) ++ c'.2.2)) c
theorem number_up (u : Sim Γ) {i i' : Fin L.size.val} (e : number u L pid b (up L i) = number u L pid b (up L i')) : i = i' :=
  Fin.ext (Nat.add_left_cancel e)
theorem right_eq (e : l.place ct = some (pid, b, L)) (hW : ∀ k < L.size, l.twist pid b k j = some (W k)) (u : Sim Γ) (c : G.T.Core)
    (t : Fips) (ok : ∀ k < L.size, let z := c.slot (number u L pid b k) (G.team L b)
      number u L pid b k < G.N.a ∧ z.team = G.team L b ∧
        z.Allows (last.elim (.draw (L.S j) (W k)) fun y => .last (L.S j) (W k) y.1 (y.2 k))) :
    G.right l (.opens ct j last) u c t = (lawWith fipsRo (form G L b j last W) t).map fun r =>
      ((answer G l L pid b ct j W r.1, if last.isSome then { u with pick := picks G l L pid b j W r.1 u.pick } else u),
        coreAfter G L pid b j last u c r.1, r.2) := by
  have tw (i : Fin L.size.val) : l.twist pid b (up L i) j = some (W (up L i)) := hW _ i.2
  simp only [Setting.right, fake, e, Option.elim_some, below, tw, bind_map_left, lawWith_seq, lawWith_pure]
  rw [each_state (h := fipsRo) (g := fun i => one G L b j last W (up L i)) (out := fun i => outOf G l pid b j W (up L i))
    (I := fun i c' => c'.1 (number u L pid b (up L i)) = c.1 (number u L pid b (up L i))) (put := fun i c' v =>
      (update c'.1 (number u L pid b (up L i)) (some (slotAfter G last (L.S j) (c.slot (number u L pid b (up L i)) (G.team L b)) v)),
        c'.2.1, last.elim [] (fun y => [y.1]) ++ c'.2.2)) ?_
    (fun i i' c' v n h => (update_of_ne (fun q => n (number_up u q).symm) ..).trans h) (fun _ => rfl), PMF.bind_map]
  · rfl
  intro i c' t h
  obtain ⟨few, team, ok⟩ := ok (up L i) i.2
  have same : Test.Core.slot c' (number u L pid b (up L i)) (G.team L b) = c.slot (number u L pid b (up L i)) (G.team L b) := by
    simp only [Test.Core.slot, h]
  rcases last with _ | y
  · simp only [Option.elim_none, pure_bind, lawWith_seq, lawWith_pure] at ok ⊢
    rw [run_onAttempt few (.draw (L.S j) (W (up L i))) t (same ▸ ok) (fun h => absurd h Bool.false_ne_true), same]
    simp only [Test.cleanAct, one, picking, Option.elim_none, lawWith_map, lawWith_sample, lawWith_seq, lawWith_pure, pure_bind, team,
      drawer_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_map, comp_def, slotAfter]
    rfl
  · simp only [Option.elim_some, lawWith_seq, lawWith_pure] at ok ⊢
    rw [run_onAttempt few (.last (L.S j) (W (up L i)) y.1 (y.2 (up L i))) t (same ▸ ok) (fun h => absurd h Bool.false_ne_true), same]
    simp only [Test.cleanAct, one, picking, Option.elim_some, lawWith_sample_seq, team, drawer_eq, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind, comp_def, below_via, slotAfter]
    refine congrArg _ (funext fun a => ?_)
    have ag := again_steer Γ.rules G.k.pub G.k.pub.pk y.1 (cellsOf G a + y.2 (up L i)) t
    rw [← bind_assoc, lawWith_seq, lawWith_seq _ _ fun p => pure (a, p), PMF.bind_bind, PMF.map_bind]
    refine bind_congr_support _ fun r hr => ?_
    simp only [lawWith_pure, PMF.pure_bind, PMF.pure_map, Option.getD_some]
    exact (congrArg (PMF.bind · _) (ag r hr r.2 fun _ _ e => e)).trans (PMF.pure_bind ..)
end Pingo.Game.Attempts
