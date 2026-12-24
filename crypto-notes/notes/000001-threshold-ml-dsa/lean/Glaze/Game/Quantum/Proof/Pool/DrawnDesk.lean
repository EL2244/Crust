import Glaze.Game.Quantum.Proof.Pool.DrawnRoute
/-! # Seeds are drawn: the desk that calls the box -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Redrawn
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (PadOp Rest Paid)
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {level Qr : ℕ}

/-! ## What a call does to the bureau -/
/-- The second bureau has the same written points and seeds, and knows no more points of lists. -/
structure Calm (b b' : Bureau Γ) : Prop where
  (written : b'.written = b.written) (seeds : b'.seeds = b.seeds)
  target : ∀ k id p z, target b'.toLists k id p = some z → target b.toLists k id p = some z
theorem ends_serve (l : 2 ≤ level) {x w n} {b : Bureau Γ} (a : allowed x (w, n)) (u : Knows w b) :
    Hybrid.Ends (fun r => Knows (moved x r.1 (w, n)).1 r.2 ∧ (moved x r.1 (w, n)).1.sheet = w.sheet ∧ Calm b r.2) (Bureau.serve (V := V) C level x b) := by
  have same {b' : Bureau Γ} (e : b'.toLists = b.toLists) (e' : b'.salts = b.salts) : Knows w b' ∧ w.sheet = w.sheet ∧ Calm b b' :=
    ⟨⟨e ▸ u.made, e' ▸ u.salts, e ▸ u.opened, e ▸ u.held⟩, rfl, e ▸ rfl, e ▸ rfl, e ▸ fun _ _ _ _ => id⟩
  have pad (i j z) {δ : Type} (e : ∀ k, (z k).Ans = δ) : Hybrid.Ends (fun r => Knows w r.2 ∧ w.sheet = w.sheet ∧ Calm b r.2) (b.pad (V := V) C level i j z e) := by
    unfold Bureau.pad; split
    · cases b.pairs (z 0); exacts [.skip_map fun _ => same rfl rfl, same rfl rfl]
    · exact .skip_map fun _ => same rfl rfl
  rcases x with ⟨id, i, j, m⟩ | x | x | x
  · rw [Bureau.serve]; split; exacts [same rfl rfl, pad ..]
  · cases x <;> rw [Bureau.serve]
    · exact a.elim
    · exact a.elim
    · exact same rfl rfl
    · split_ifs; exacts [same rfl rfl, .skip_map fun _ => same rfl rfl, .skip_map fun _ => same rfl rfl]
    · split; exacts [same rfl rfl, pad ..]
    · split; exacts [same rfl rfl, pad ..]
  · cases x <;> rw [Bureau.serve]
    · exact .skip_map fun _ => same rfl rfl
    · rw [make_eq l]
      exact fun v _ => ⟨u.fixing a.1 _ v, rfl, rfl, rfl, fun _ _ _ _ => target_fixing (u.made ▸ a.1) (u.opened _ a.2.1)⟩
    · rw [show_eq l (u.salts _ a.2.2.1)]
      refine fun r _ => ⟨u.showing r, rfl, rfl, rfl, fun k _ _ _ e => (target_showing_other fun _ c => ?_).symm.trans e⟩
      have := a.1; rw [c] at this; cases k <;> cases this
    · exact a.elim
  · cases x <;> rw [Bureau.serve]
    exacts [.skip_map fun _ => same rfl rfl, a.elim, same rfl rfl]

/-! ## Written seeds, read from a list or through a route -/
def dress (W : Spot Γ → Option Dig) (b : Bureau Γ) : Bureau Γ := { b with written := spread W }
/-- Nothing is written and no seed is listed. -/
def Bare (b : Bureau Γ) : Prop := b.written = (fun _ => none) ∧ b.seeds = ∅
variable {b : Bureau Γ} (W : Spot Γ → Option Dig)
theorem commitment_patch (s : Lists Γ) (h x salt) : (lifted (V := V) (s.commitment h x salt)).via (up (patch W)) = lifted (s.commitment h x salt) := by
  unfold Lists.commitment
  dsimp only
  cases (s.opened h).filter (·.1 = salt) with
  | none => rfl
  | some y => rw [Option.elim_some]; split_ifs <;> rfl
theorem read_patch (h : Bare b) (z) : lifted (V := V) ((dress W b).read z) = (lifted (b.read z)).via (up (patch W)) := by
  have other (z : Ora₂ Γ) : lifted (V := V) (((dress W b).written z).elim (if ∃ x ∈ seedOf z, x ∈ (dress W b).seeds then mine₂ (.inr z) else
      mine₂ (.inl (.inr z))) pure) = (lifted ((b.written z).elim (if ∃ x ∈ seedOf z, x ∈ b.seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure)).via
        (up (patch W)) := by
    simp only [dress, h.1, h.2, Set.mem_empty_iff_false, and_false, exists_false, if_false, Option.elim_none, lifted, mine₂, via_call, ground, up, patch]
    cases spread W z <;> rfl
  have := other z
  cases z <;> first | exact (commitment_patch ..).symm | exact this
theorem serve_patch (h : Bare b) (x) : Bureau.serve (V := V) C 5 x (dress W b) = (fun r => (r.1, dress W r.2)) <$> (Bureau.serve C 4 x b).via (up (patch W)) := by
  have pad (i j z) {δ : Type} (e : ∀ k, (z k).Ans = δ) : (dress W b).pad (V := V) C 5 i j z e =
      (fun r => (r.1, dress W r.2)) <$> (b.pad C 4 i j z e).via (up (patch W)) := by
    unfold Bureau.pad
    by_cases c : i ∉ C ∧ j ∉ C
    · rw [if_pos ⟨by omega, c⟩, if_pos ⟨by omega, c⟩]
      show (b.pairs (z 0)).elim _ _ = _
      cases b.pairs (z 0) <;> rfl
    · rw [if_neg fun u => c u.2, if_neg fun u => c u.2, read_patch W h, via_map, Functor.map_map]; rfl
  have session (z : Ora Γ) : (Bureau.session (V := V) z).via (up (patch W)) = Bureau.session z := by cases z <;> rfl
  rcases x with ⟨id, i, j, m⟩ | x | x | x
  · simp only [Bureau.serve]; split; exacts [rfl, pad ..]
  · cases x <;> simp only [Bureau.serve]
    · rw [via_map, session, Functor.map_map]
    · rw [read_patch W h, via_map, Functor.map_map]
    · rfl
    · rename_i i j ct n
      by_cases d : i = j
      · rw [if_pos d, if_pos d]; rfl
      rw [if_neg d, if_neg d]
      by_cases c : i ∉ C ∧ j ∉ C
      · rw [if_pos ⟨by omega, c⟩, if_pos ⟨by omega, c⟩]
        show _ <$> cell b.masks _ _ = _
        unfold cell
        cases b.masks (min i j, max i j, ct, n) <;> rfl
      · rw [if_neg fun u => c u.2, if_neg fun u => c u.2]; rfl
    · split; exacts [rfl, pad ..]
    · split; exacts [rfl, pad ..]
  · cases x <;> simp only [Bureau.serve]
    · simp only [Bureau.look, via_map, commitment_patch, Functor.map_map, Nat.reduceLeDiff]; rfl
    · simp only [Bureau.make, Nat.reduceLeDiff, if_true]; rfl
    · rename_i g
      simp only [Bureau.show, Nat.reduceLeDiff, if_true, cell]
      show _ <$> (b.salts g).elim _ _ = _
      cases b.salts g <;> rfl
    · rfl
  · cases x <;> simp only [Bureau.serve]
    exacts [by rw [read_patch W h, via_map, Functor.map_map], rfl, rfl]

/-! ## The desk -/
/-- The secret of party i in the point of a seed. -/
def secretAt (i : Party Γ.ρ) : Ora₂ Γ → Option B32 | .toss _ _ l => (l i).map (·.2.2) | .checkSeed _ _ l => (l i).map (·.2) | _ => none
/-- The points of a list that are not in A, once each. -/
def fresh (A : Set (Spot Γ)) : List (Spot Γ) → List (Spot Γ)
  | [] => [] | z :: l => if z ∈ A then fresh A l else z :: fresh (insert z A) l
def points (s : Lists Γ) (k : Bool) (w : Scene Γ) (id : B32) : List (Spot Γ) := (List.finRange Γ.ρ.N).filterMap fun i => (ready s k w id i).map (·.2)
/-- The new points that the secret r completes. -/
def listing (k : Bool) (w : Scene Γ) (id : B32) (i : Party Γ.ρ) (s : Bureau Γ × Set (Spot Γ)) (r : B32) : List (Spot Γ) :=
  (fresh s.2 (points (showing 4 s.1 (kind k, id, i) r).toLists k w id)).filter fun z => secretAt i z.1 = some r
variable (C) in
/-- The bureau of level four, which reads seeds from the box and lets the box draw the secrets that open. -/
def boxDesk : Desk Γ V (Boxed (Γ := Γ) V) where
  β := Bureau Γ × Set (Spot Γ)
  serve x s := (fun r => (r.1, r.2, s.2)) <$> (Bureau.serve C 4 x s.1).via (up route)
  read s z := (lifted (s.1.read z)).via (up route)
  hash y := (ground (.inl (.inl y))).via (up route)
  session z := (Bureau.session z).via (up route)
  own z := (ground (.inr (.inl z))).via (up route)
  hold k id S cms s := (·, s.2) <$> (s.1.hold 4 k id S cms).via (up route)
  opening k w id i s := .ask (.other (.inl (.set ((Common.unif B32).map fun r => (listing k w id i s r, r))))) fun
    | some y => pure (y.2, showing 4 s.1 (kind k, id, i) y.2, s.2 ∪ {z | z ∈ y.1})
    | none => (fun r => (r.1, r.2, s.2)) <$> (s.1.show 4 (kind k, id, i)).via (up route)
theorem slot_ground (x) : Slot (fun _ => true) 1 (ground (V := V) (Γ := Γ) x) := .inr ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_session (z : Ora Γ) : Slot (fun _ => true) 1 (Bureau.session (V := V) z) := by cases z <;> exact slot_ground _
abbrev asks : Redraw.Call (Spot Γ) B32 ⊕ Floor Γ Z → Bool := Sum.elim (· matches .ask _) fun _ => true
theorem priced (row : Γ.ρ ∈ rows) : (boxDesk (V := V) C).Priced asks (fun | .other x => asks x | _ => false) 0 0 1 := by
  have pass {α : Type} {p : Work V Γ α} {n} (h : Paid (weighs 0 0 1) p n) :
      Law.Calls (fun | .other x => asks x | _ => false) (p.via (up route) : On Γ (Boxed V) α) n := by
    refine Hybrid.Count.calls (fun _ => rfl) (Hybrid.Count.via (fun x => ?_) h)
    rcases x with c | c | x | x | (x | z) | x <;> try exact ⟨le_rfl, fun _ => trivial⟩
    cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  refine ⟨⟨fun _ _ => slot_up plain_route (slot_read ..), fun _ => slot_up plain_route (slot_ground _), fun _ => slot_up plain_route (slot_session _),
    fun _ => slot_up plain_route (slot_ground _)⟩, fun x s => Law.calls_map.2 (pass (Tally.paid_bureau ..)), fun _ _ => pass (Tally.paid_read ..),
    fun _ => pass ⟨le_rfl, fun _ => trivial⟩, fun _ => pass (Tally.paid_session _),
    fun _ _ _ _ _ => Law.calls_map.2 (pass (Tally.paid_hold (Hybrid.Count.rows_le row).1 ..)), fun k w id i s => ⟨le_rfl, fun r => ?_⟩⟩
  cases r
  exacts [Law.calls_map.2 (pass (Hybrid.Count.map (Tally.paid_cell ..))), trivial]

end Glaze.Game.Quantum.Pool.Seeds.Redrawn
