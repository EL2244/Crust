import RobustTables.Proof.Ends.Plan

/-! # The games as runs of the player beside one host, under a fixed function in place of the hash -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State post)
open MoulinTables.Wire.Ends.Real (low low_hash law_hashes)
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true)
open Firm Boards
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-! ## Couplings and supports -/
section
variable {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β}
theorem and_left (c : Coupled Rel 1 0 μ μ') {P : α → Prop} (h : ∀ a ∈ μ.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 e => by
  rw [mean_congr μ (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with u
  exacts [h1 a, zero_le_one, e a b ⟨r, u⟩, zero_le]
theorem and_right (c : Coupled Rel 1 0 μ μ') {P : β → Prop} (h : ∀ b ∈ μ'.support, P b) : Coupled (fun a b => Rel a b ∧ P b) 1 0 μ μ' := fun F F' h1 e => by
  rw [mean_congr μ' (g' := fun b => if P b then F' b else 1) fun b hb => (if_pos (h b hb)).symm]
  refine c F _ h1 fun a b r => ?_
  split_ifs with u
  exacts [e a b ⟨r, u⟩, h1 a]
/-- Each value of the right side has a partner. -/
theorem partner_right (c : Coupled Rel 1 0 μ μ') : ∀ b ∈ μ'.support, ∃ a, Rel a b := by
  have one := c (fun _ => 1) (fun b => ind (∃ a, Rel a b)) (fun _ => le_rfl) fun a b r => (ind_pos ⟨a, r⟩).ge
  rw [mean_const, one_mul, add_zero, ← mean_ind_add_not μ' fun b => ∃ a, Rel a b] at one
  have := (ENNReal.add_le_add_iff_left (mean_ind_ne_top _ _)).1 (one.trans_eq (add_zero _).symm)
  exact fun b hb => not_not.1 ((mean_ind_eq_zero _ _).1 (le_antisymm this zero_le) b hb)
/-- Each value of the left side has a partner. -/
theorem partner_left (c : Coupled Rel 1 0 μ μ') : ∀ a ∈ μ.support, ∃ b, Rel a b := by
  have z := c (fun a => ind (¬ ∃ b, Rel a b)) (fun _ => 0) (fun _ => ind_le_one _) fun a b r => (ind_neg (not_not.2 ⟨b, r⟩)).le
  rw [mean_const, mul_zero, add_zero] at z
  exact fun a ha => not_not.1 ((mean_ind_eq_zero _ _).1 (le_antisymm z zero_le) a ha)
end

/-! ## Hosts -/
variable (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The tables of the further oracles. -/
abbrev Cells (X : Firm p) := Wire.Ends.Real.Low X.R
def boardHost (h : Host' X) : (x : Bytes ⊕ Post' X) → Board X.R → Code' X.R (Two (fun _ => Out) Post'.Reply x × Board X.R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
/-- What answers the calls of the caller. -/
def belowOf (h : Host' X) := under (low (R := X.R) g) (boardHost h)
/-- The caller beside a board, as a host of the low game. -/
def aboveOf (h : Host' X) := under (belowOf g h) (outerHost N C C' Q key)
def lowHost (mv : X.Host) : (x : Bytes ⊕ X.Low) → Spare × X.Core × Vault p →
    With X.R Bytes (fun _ => Out) (Two (fun _ => Out) Low.Reply x × Spare × X.Core × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => lowMove C' mv key x s
/-- The low game as a host. -/
def lowBy (mv : X.Host) := under (low (R := X.R) g) (lowHost C' key mv)
def lowerHost : (x : Bytes ⊕ X.Low) → Spare × X.Core × Notes X.R → X.LowerCode (Two (fun _ => Out) Low.Reply x × Spare × X.Core × Notes X.R)
  | .inl z, s => (·, s) <$> base (.inl z)
  | .inr x, s => lowerMove C C' Q x s
/-- The translator beside the base game, as a host of the low game. -/
def lowerBy := under (both (Table.law (R := X.R)) (baseHost C C' Q key g)) (lowerHost (X := X) C C' Q)

theorem below_hash (h : Host' X) (z : Bytes) (t) : lawWith (belowOf g h) (post' (.inl z)) t = .pure (g z, t) := by
  simp only [post', lawWith_call, belowOf, under, boardHost, lawWith_map, low_hash, PMF.pure_map]
theorem below_probe (gt : Board X.R → Probe X → Prop) (h : Host X.R) (y : Probe X) (B : Board X.R) (T : Cells X) :
    lawWith (belowOf g (Boards.probing C' gt h)) (post' (.inr (.inr y))) (B, T) =
      (lawWith (low g) (y.truth C') T).map fun r => (r.1 ∧ gt B y, B, r.2) := by
  simp only [post', lawWith_call, belowOf, under, boardHost, Boards.probing, lawWith_map, PMF.map_comp]
  rfl
theorem below_post (gt : Board X.R → Probe X → Prop) (h : Host X.R) (x : Post X.R) (B : Board X.R) (T : Cells X) :
    lawWith (belowOf g (Boards.probing C' gt h)) (post' (.inr (.inl x))) (B, T) = (lawWith (low g) (h x B) T).map fun r => (r.1.1, r.1.2, r.2) :=
  lawWith_call ..
/-- Code with no tests runs as beside the board with no tests. -/
theorem below_raise {α : Type} (gt : Board X.R → Probe X → Prop) (h : Host X.R) (c : Caller X.R α) (t) :
    lawWith (belowOf g (Boards.probing C' gt h)) (raise c) t = lawWith (under (low g) (Wire.Ends.Real.boardHost h)) c t := by
  rw [raise, lawWith_via]
  congr 1
  funext x t
  rcases x with z | x <;> exact lawWith_call ..
theorem relay_below : Wire.Ends.Relay.below (R := X.R) g C C' = under (low g) (Wire.Ends.Real.boardHost (lockBoard C C')) := by
  funext x t
  rcases x with z | x <;> rfl

variable {α : Type} (A : X.LowPlayer α) (test : X.Test α)
theorem run_outer (h : Host' X) : under' g (run' h (outer N C C' Q key A test)) =
    mean (lawWith (aboveOf g N C C' Q key h) A (({}, fun _ _ => none, {}), {}, fun _ => none, ())) fun r =>
      under' g (test r.1 ⟨r.2.1.2.2.desk, r.2.1.2.1⟩ r.2.1.2.2.vault) := by
  have e (D : Caller' X Prop) : run' h D = Prod.fst <$> aside Table.law (D.serve (boardHost h) {}) := by
    unfold run'; congr 3
  rw [under', fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, outer, mean_lawWith_seq]
  refine (mean_lawWith_serve (belowOf g h) (outerHost N C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (law_hashes g (below_hash g h) _ _)).trans ?_
  rw [mean_map, under', ← mean_ind_true]
theorem low_game (mv : X.Host) : under' g (lowGame C' key mv A test) =
    mean (lawWith (lowBy g C' key mv) A (({}, {}, {}), fun _ => none, ())) fun r => under' g (test r.1 r.2.1.2.1 r.2.1.2.2) := by
  have e : lowRun C' mv key A = aside Table.law (A.serve (lowHost C' key mv) ({}, {}, {})) := by
    unfold lowRun; congr 2
  rw [under', fixed_true, lowGame, e, mean_lawWith_seq, mean_aside]
  refine (mean_lawWith_serve (low g) (lowHost C' key mv) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  rw [under', fixed_true]
theorem base_game (last : α → Book p → P Prop) : under' g (do let r ← baseRun C C' Q key (lower C C' Q A); last r.1 r.2.2.1) =
    mean (lawWith (lowerBy g C C' Q key) A (({}, {}, {}), fun _ => none, ({}, fun _ => none), {}, {})) fun r => under' g (last r.1 r.2.2.2.2.1) := by
  have e : lower C C' Q A = Prod.fst <$> aside Table.law (A.serve (lowerHost C C' Q) ({}, {}, {})) := by
    unfold lower; congr 3
  simp only [under', fixed_bind, bind_true]
  rw [baseRun, fixed_lawWith]
  have h : (fun (x : Bytes ⊕ Base p) s => fixed (V := fun _ => Out) g (match x, s with
      | .inl z, s => (·, s) <$> call z | .inr x, s => baseMove C C' Q key x s)) = baseHost C C' Q key g := by
    funext x s
    rcases x with x | x
    · simp only [fixed_map, fixed_call, PMF.pure_map, baseHost]
    · rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl

/-! ## Moves on messages, in one form -/
theorem lowMove_wire (mv : X.Host) (x : Wire.Move X.R) (U : Spare) (W : X.Core) (V : Vault p) : lowMove C' mv key (.wire x) (U, W, V) =
    if Lets U W.desk x then (fun r => (r.1, past U x, ⟨r.2.1, noted W.seen r.2.1 x r.1⟩, r.2.2)) <$> mv x (W.desk, V) else pure (refusal x, U, W, V) := by
  cases x with
  | call x named => exact if_congr Iff.rfl rfl rfl
  | _ => exact (if_pos trivial).symm
theorem lowerMove_wire (x : Wire.Move X.R) (U : Spare) (W : X.Core) (M : Notes X.R) : lowerMove C C' Q (.wire x) (U, W, M) =
    if Lets U W.desk x then (fun r => (r.1, past U x, ⟨r.2.1, noted W.seen r.2.1 x r.1⟩, r.2.2)) <$> relayed (relay C C' Q x (W.desk, M))
    else pure (refusal x, U, W, M) := by
  cases x with
  | call x named => exact if_congr Iff.rfl rfl rfl
  | _ => exact (if_pos trivial).symm
/-- A reveal keeps the records. -/
theorem Side.reveal {U : Spare} {S : Seen p} {s : State X.R} (h : Side key g U S s) (made y v) : Side key g (U.reveal made y v).2 S s := by
  unfold Spare.reveal
  split_ifs with e
  · exact ⟨h.seen, h.all, h.used, fun z hz u => u.elim (fun a => e.2.1 (a ▸ hz)) (h.apart z hz)⟩
  · exact h
theorem Side.first : Side key g {} (fun _ _ => none) ({} : State X.R) := ⟨nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩

end RobustTables.Ends
