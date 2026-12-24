import Ml87.Glaze.Groups.Proof.Engine.Places
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Forms` for keys on small groups.
/-! # The calls of the network as single draws -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin.Engine (Mode World Crs)
attribute [local irreducible] Prog.Same
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {L E : Type}

theorem sure_map {α β : Type} {f : α → β} {a : β} {b : α} (e : a = f b) : PMF.pure a = (PMF.pure b).map f := e ▸ (PMF.pure_map f b).symm
theorem serve_law {Q O σ τ α : Type} {R : Q → Type} {RO : O → Type} {k : (x : Q) → τ → Prog O RO (R x × τ)} {h : (x : Q) → σ → PMF (R x × σ)} (φ : σ → τ)
    (e : ∀ x u, (k x (φ u)).Same ((fun r => (r.1, φ r.2)) <$> sample (h x u))) (p : Prog Q R α) (u : σ) :
    (p.serve k (φ u)).Same ((fun r => (r.1, φ r.2)) <$> sample (lawWith h p u)) := by
  induction p using Prog.induction_do generalizing u with
  | hp a => exact sure (a, u) fun r => (r.1, φ r.2)
  | hs β l f ih =>
    rw [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq]
    exact (Prog.Same.right _ fun b => ih b u).trans (Prog.Same.sample_bind l _ fun r : α × σ => pure (r.1, φ r.2)).symm
  | hc x f ih =>
    rw [serve_seq, serve_call, lawWith_call_seq]
    refine ((e x u).left _).trans ?_
    rw [bind_map_left]
    exact (Prog.Same.right _ fun r : R x × σ => ih r.1 r.2).trans (Prog.Same.sample_bind _ _ fun r : α × σ => pure (r.1, φ r.2)).symm

variable (r : ℕ) (s : Crs (setup Γ C)) (μ : Mode (bare (setup Γ C))) (pass : World (setup Γ C) → Lane (setup Γ C) → L → PMF (Option Unit × L))
  (seated : Seat Γ C → World (setup Γ C) → L → L)
def Seats (z : Desk Γ C) (id : Sid) (c : ℕ) (a : Lane (setup Γ C)) : Prop := c ∈ z.ready ∧ z.seat (id, a.party) = none ∧ (∀ t ∈ z.task id, t = a.dg.1) ∧ Served a.dg.1
def Desk.sit (z : Desk Γ C) (id : Sid) (c : ℕ) (a : Lane (setup Γ C)) : Desk Γ C := ⟨z.ready.erase c, update z.task id a.dg.1, update z.seat (id, a.party) c⟩
def Desk.note (z : Desk Γ C) (c : ℕ) (P : Prop) : Desk Γ C := if P then { z with ready := insert c z.ready } else z
def carried : (x : Net Γ C) → Desk Γ C → World (setup Γ C) → L → PMF (x.Reply × Desk Γ C × World (setup Γ C) × L)
  | .crs, z, w, l => .pure (some s, z, w, l)
  | .start j S n, z, w, l => (acted (rules r) s μ pass (.start j ⟨.batch S 0 n 4⟩) w l).map fun y => (y.1, z, y.2)
  | .coin e d, z, w, l => (acted (rules r) s μ pass (.coin e d) w l).map fun y => (y.1, z, y.2)
  | .pass c, z, w, l => (acted (rules r) s μ pass (.pass c) w l).map fun y => (y.1, z, y.2)
  | .reply c x held, z, w, l => w.runs[c]?.elim (.pure (none, z, w, l)) fun a => if past a.dg ∈ Set.Icc 0 2 then .pure (none, z, w, l) else
      (replied μ c x held w).map fun y => (y.1, z.note c (y.1.isSome ∧ past a.dg = -1), y.2, l)
  | .seat id c, z, w, l => .pure (w.runs[c]?.elim (false, z, w, l) fun a =>
      if Seats z id c a then (true, z.sit id c a, w, seated (id, a.party, c, a.dg.1) w l) else (false, z, w, l))
def below : (x : Act (setup Γ C) ⊕ Seat Γ C) → World (setup Γ C) × L → PMF (Two Act.Reply (fun _ => Unit) x × World (setup Γ C) × L)
  | .inl x, u => acted (rules r) s μ pass x u.1 u.2
  | .inr y, u => .pure ((), u.1, seated y u.1 u.2)
theorem law_carry (x : Net Γ C) (z w) (l : L) :
    lawWith (below r s μ pass seated) (x.carry s z) (w, l) = (carried r s μ pass seated x z w l).map fun y => ((y.1, y.2.1), y.2.2) := by
  cases x with
  | crs => exact sure_map rfl
  | start | coin | pass => simp only [Net.carry, lawWith_map, lawWith_call, below, carried, PMF.map_comp]; rfl
  | reply c x held =>
    simp only [Net.carry, lawWith_call_seq, below, acted, PMF.pure_bind, List.getElem?_map, carried]
    cases w.runs[c]? with
    | none => exact sure_map rfl
    | some a =>
      simp only [Option.map_some, Option.elim_some]
      split
      · exact sure_map rfl
      · simp only [lawWith_map, lawWith_call, below, acted, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun y => by simp only [comp, Desk.note]; congr)
  | seat id c =>
    simp only [Net.carry, lawWith_call_seq, below, acted, PMF.pure_bind, List.getElem?_map, carried, PMF.pure_map]
    cases w.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.elim_some]
      by_cases h : Seats z id c a
      · rw [if_pos h, if_pos (show _ ∧ _ from h), lawWith_map, lawWith_call]; exact PMF.pure_map ..
      · rw [if_neg h, if_neg (show ¬ (_ ∧ _) from h)]; rfl

abbrev Pools (Γ : Setting) := Sid → Option (Late Γ)
/-- The late session after a seat: it is made, and the member is admitted. -/
def enrol (y : Seat Γ C) (l : Pools Γ) : Pools Γ :=
  let l := (Moulin.Engine.honest y.2.2.2.old).head?.elim l fun i₀ => if l y.1 = none ∧ Makes (· ∈ C) y.2.2.2.old (order y.2.2.2) i₀ then
    update l y.1 (some { set := y.2.2.2.old, order := order y.2.2.2, last := i₀ }) else l
  update l y.1 ((l y.1).map fun p => { p with admitted := p.admitted ∪ {y.2.1} })
def keeping (x : Run Γ) (m : Moulin.Engine.Seen (setup Γ C)) (G : ℕ) (kept : Option (List Four)) : Option (List Four) :=
  if x matches .open .. then m.map (linksIn ·.1.vals G) else kept
def feeding (c G : ℕ) : List (Run Γ) → Option (List Four) → World (setup Γ C) → PMF (Option (List Four) × World (setup Γ C))
  | [], kept, w => .pure (kept, w)
  | x :: l, kept, w => (replied μ c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 w).bind fun y =>
      feeding c G l (keeping x y.1 G kept) y.2
variable (pass : World (setup Γ C) → Lane (setup Γ C) → E × Pools Γ → PMF (Option Unit × E × Pools Γ)) (hint : Seat Γ C → World (setup Γ C) → E × Pools Γ → E × Pools Γ)
def joint : (x : (deferred (engine Γ C r)).Net) → Coupled Γ C → World (setup Γ C) → E × Pools Γ →
    PMF ((deferred (engine Γ C r)).Reply x × Coupled Γ C × World (setup Γ C) × E × Pools Γ)
  | .inl x, z, w, l => (carried r s μ pass (fun y w l => hint y w (l.1, enrol y l.2)) x z.1 w l).map fun y => (y.1, (y.2.1, z.2), y.2.2)
  | .inr y, z, w, l => (do pure (← l.2 y.1, ← z.1.seat y) : Option _).elim (.pure (none, z, w, l)) fun (p, c) =>
      (feeding μ c p.order.quartets ((spoken p y.1 y.2).drop (z.2 y).1) (z.2 y).2 w).map fun u => (u.1, (z.1, update z.2 y ((spoken p y.1 y.2).length, u.1)), u.2, l)
def beneath : (x : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ) → World (setup Γ C) × E × Pools Γ → PMF (Both Γ C x × World (setup Γ C) × E × Pools Γ)
  | .inl x, u => below r s μ pass hint x u
  | .inr x, u => ((late Γ).net (· ∈ C) x u.2.2).map fun y => (y.1, u.1, u.2.1, y.2)
theorem law_couple (x z w) (l : E × Pools Γ) :
    lawWith (beneath r s μ pass hint) (couple r s x z) (w, l) = (joint r s μ pass hint x z w l).map fun y => ((y.1, y.2.1), y.2.2) := by
  rcases x with x | y
  · simp only [couple, joint, lawWith_map, lawWith_via, PMF.map_comp]
    rw [show (fun x t => lawWith (beneath r s μ pass hint) _ t) = below r s μ pass fun y w l => hint y w (l.1, enrol y l.2) from ?_, law_carry, PMF.map_comp]
    · rfl
    funext x u
    rcases x with x | y
    · exact lawWith_call ..
    · simp only [below, enrol]
      cases (Moulin.Engine.honest y.2.2.2.old).head? <;>
        simp only [Option.elim, Prog.ret_seq, lawWith_call_seq, lawWith_call, beneath, below, pure, PMF.pure_map, PMF.pure_bind] <;> rfl
  · have fold (c G) (q : List (Run Γ)) : ∀ kept w, lawWith (beneath r s μ pass hint) (q.foldlM (fun kept x => do
        let m : Moulin.Engine.Seen _ ← call (R := Both Γ C) (.inl (.inl (feed c x)))
        pure (if x matches .open .. then m.map (linksIn ·.1.vals G) else kept)) kept) (w, l) = (feeding μ c G q kept w).map fun u => (u.1, u.2, l) := by
      induction q with
      | nil => exact fun _ _ => sure_map rfl
      | cons x q ih =>
        intro kept w
        simp only [List.foldlM_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lawWith_call_seq, beneath, below, feed, acted, PMF.bind_map, feeding, PMF.map_bind]
        exact congrArg _ (funext fun y => ih _ _)
    simp only [couple, joint, lawWith_call_seq, beneath, pure, PMF.pure_map, PMF.pure_bind]
    cases l.2 y.1 with
    | none => exact sure_map rfl
    | some p =>
      cases z.1.seat y with
      | none => exact sure_map rfl
      | some c =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.elim_some, PMF.map_comp]
        erw [lawWith_seq, fold, PMF.bind_map]
        rfl

/-- The real pass, into a store of outputs. -/
def stored (w : World (setup Γ C)) (a : Lane (setup Γ C)) (l : List (Moulin.Engine.Outputs (setup Γ C))) : PMF (Option Unit × List (Moulin.Engine.Outputs (setup Γ C))) :=
  .pure ((w.entry (rules r) s a).elim (none, l) fun e => (some (), l ++ [e]))
theorem play_eq (x : Act (setup Γ C)) (z) : play r s x z = acted (rules r) s (Moulin.Engine.real (rules r) s) (stored r s) x z.1 z.2 := by
  let h : (y : Moulin.Engine.Top (bare (setup Γ C))) → List (Moulin.Engine.Outputs (setup Γ C)) → PMF (y.Reply _ × List (Moulin.Engine.Outputs (setup Γ C))) :=
    fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => pure (some (), u ++ [e])
  have H : Hosts (O := Empty) (RO := Nothing) (Moulin.Engine.real (rules r) s) () (fun y u => sample (h y u)) id (Moulin.Engine.real (rules r) s) (stored r s) := by
    refine ⟨rfl, rfl, rfl, rfl, fun e d u => ?_, fun _ _ _ => .refl _, fun w c a l _ => ?_⟩
    · have := (mapped (O := Empty) (RO := Nothing) (d.pmf e) (·, u) id).symm; rwa [id_map] at this
    · simp only [Moulin.Engine.real, stored]
      cases w.entry (rules r) s a with
      | none => exact sure (none, l) fun y : Option Unit × _ => (y.1, id y.2)
      | some e => exact (Prog.Same.sample_pure (some (), l ++ [e]) fun y : Option Unit × _ => pure (y.1.map fun _ => (), y.2)).trans (sure (some (), l ++ [e]) fun y : Option Unit × _ => (y.1, id y.2))
  have e := ((serve_law (h := h) id (fun _ _ => by rw [show (fun r : _ × _ => (r.1, id r.2)) = id from rfl, id_map]; exact .refl _) _ z.2).symm.trans (H.acted (ρ := rules r) (s := s) x z.1 z.2))
  unfold Prog.Same at e
  have e := congrArg (PMF.map fun y => (y.1.1.1, y.1.1.2, y.1.2)) (e Unit (fun q => q.elim) ())
  simp only [lawWith_map, lawWith_sample, PMF.map_comp] at e
  exact e.trans (PMF.map_id _)

end Glaze.Game.Joined.OnEngine
