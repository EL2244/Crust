import RobustTables.Proof.Blame.Plan
import RobustTables.Proof.Sworn.Counts
import RobustTables.Proof.Sworn.Shapes

/-! # Blame with accounts as messages: the calls on names and steps -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits Costs costs_iff)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Lucky
open Counting Shaping

/-- A call on a name or a step costs one. -/
def marks : Y.Oracle C → ℕ | .inr (.inl (.name ..)) | .inr (.inl (.step ..)) => 1 | _ => 0
def inward : Y.Inner C → ℕ | .inr z => marks (.inr z) | .inl _ => 0
/-- An account costs the parts of its message. -/
def parts : (Y.accounting C).Act → ℕ | .prove _ _ S _ => Checks.depth (G := (Y.accounting C).toChecks) S + 2 | .answer .. => 0
def fee : Bytes ⊕ Y.Deed C → ℕ | .inl _ => 0 | .inr x => if x.Tries then 1 else Y.deep + 3

section Ports
variable {Z α : Type} {A : Z → Type}
theorem costs_left {Z' : Type} {V : Z' → Type} {c : Z ⊕ Z' → ℕ} (h : ∀ z, c (.inl z) = 0) (x : Prog Z A α) : Costs c (lift (V := V) x) 0 :=
  Costs.via (c := fun _ => 0) (fun z => Costs.call (h z).le) (Costs.zero ..)
variable (Z) in
/-- The cost of accounts alone. -/
abbrev acting : (Z ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → ℕ := Sum.elim (fun _ => 0) parts
theorem port_free (x : Prog Z A α) : Costs (acting Z) (port (Y := Y) (C := C) x) 0 := costs_left (fun _ => rfl) _
theorem service_free (x : Y.Γ.Call p.N) : Costs (acting (C := C) Z) (service (A := A) x) 0 := costs_left (fun _ => rfl) _
theorem free_seq {β : Type} {c : Z → ℕ} {x : Prog Z A α} {f : α → Prog Z A β} {n : ℕ} (h : Costs c x 0) (k : ∀ a, Costs c (f a) n) : Costs c (x >>= f) n :=
  h.bind k (zero_add _).le
variable {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (E : Ports Y C Z A) (F : X.Front) (O : Y.Oath C)
include fine ok
/-- Each statement has at most `deep` levels, whatever the weights are. -/
theorem statement_seq {β : Type} (j y) {f : Y.Statement → Y.Over C Z A β} {n : ℕ}
    (k : ∀ S, Checks.depth (G := (Y.accounting C).toChecks) S ≤ Y.deep → Costs (acting Z) (f S) n) :
    Costs (acting Z) (port (statement E.early E.late F j y) >>= f) n := by
  have hT : p.T - p.f ≤ 128 := by
    have := fine.ok.holders
    have := fine.ok.profile.sizes.1
    omega
  have deep {S : Y.Statement} (h : ∀ r, Shaping.Fair Y r (S r)) : Checks.depth (G := (Y.accounting C).toChecks) S ≤ Y.deep := Finset.sup_le fun r _ => (h r).deep
  have map {γ : Type} (x : Prog Z A γ) (g : γ → Y.Statement) (h : ∀ w r, Shaping.Fair Y r (g w r)) : Costs (acting Z) (port (g <$> x) >>= f) n := by
    rw [port, lift, lift, via_map, via_map, bind_map_left]
    exact free_seq (port_free x) fun w => k _ (deep (h w))
  rcases y with (_ | _) | _ | _
  · exact map _ _ fun w => fair_sums ok _ w _
  · exact k _ (deep (fair_keys ok _ _))
  · exact map _ _ fun w => fair_lanes ok hT _ _ w _
  · exact map _ _ fun w => fair_row ok _ _ _ w _ _
theorem acting_deed (strict) (x : Y.Deed C) : Costs (acting Z) (deed C' E F O strict x) (if x.Tries then 0 else Y.deep + 2) := by
  cases x with
  | move | fix => trivial
  | ask | pairs => exact ((port_free _).le (Nat.zero_le _)).map
  | keys => exact ((service_free _).le (Nat.zero_le _)).map
  | secret j => exact Costs.ite ((service_free _).le (Nat.zero_le _)).map trivial
  | prove j y =>
    show Costs _ (proving C' E F O j y) (Y.deep + 2)
    unfold proving
    cases O.fixed with
    | none => trivial
    | some k =>
      cases O.proved j y with
      | some r => trivial
      | none =>
        refine Costs.ite trivial (free_seq (port_free _) fun _ => Costs.ite (free_seq (port_free _) fun _ => ?_) trivial)
        refine statement_seq fine ok E F j y fun S hS => free_seq (port_free _) fun st => ?_
        refine Costs.bind (a := Y.deep + 2) (b := 0) (Costs.call (Nat.add_le_add_right hS 2)) (fun t => free_seq ?_ fun _ => trivial) le_rfl
        cases t with
        | none => trivial
        | some t => exact free_seq (port_free _) fun _ => (service_free _).map
  | answer l z σ =>
    refine Costs.map (Costs.le (a := 0) ?_ (Nat.zero_le _))
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Costs.ite (free_seq (port_free _) fun _ => free_seq (service_free _) fun _ =>
        Costs.ite (free_seq (port_free _) fun _ => Costs.map (Costs.call le_rfl)) trivial) trivial
  | sign j l y mine ψ =>
    exact Costs.map (Costs.le (a := 0) (Costs.ite trivial (free_seq (port_free _) fun _ => free_seq (port_free _) fun _ =>
      Costs.ite (free_seq (port_free _) fun _ => service_free _) trivial)) (Nat.zero_le _))
  | point g j l y ψ ψ' σ σ' =>
    refine Costs.map (Costs.le (a := 0) ?_ (Nat.zero_le _))
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Costs.ite (free_seq (port_free _) fun _ => free_seq (service_free _) fun _ => free_seq (service_free _) fun _ =>
        Costs.ite (port_free _).map trivial) trivial
end Ports

theorem priced (F : X.Front) : Priced (falsePorts (Y := Y) (C := C) F) inward 0 0 1 0 1 where
  early z := costs_play _ le_rfl
  late z := costs_play _ le_rfl
  extra z := by
    cases z with
    | pad l y k => exact free_seq (costs_own _ le_rfl) fun _ => Costs.ite (costs_play _ (Nat.zero_le _)).map (costs_own _ (Nat.zero_le _))
    | _ => exact costs_own _ (by simp [inward, marks])
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ (Nat.zero_le _)
  summary z := costs_own _ le_rfl
  world src side := free_seq (costs_own _ le_rfl) fun _ => costs_foldlM (a := 0) (fun _ y => (costs_play (.late (.masks y)) le_rfl).map) _ _
  told j y := by cases y <;> exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
/-- The costs of ports and of accounts. -/
abbrev both : (Y.Inner C ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → ℕ := fun x => atop Y C inward 0 x + acting _ x
theorem costs_steps {Z : Type} {A : Z → Type} {c : Z → ℕ} {G : Checks} {Dg : Type} (S : G.Statement) {hash : ℕ → Dg → G.Part → Prog Z A (Dg × G.Coins)}
    (h : ∀ r g e, Costs c (hash r g e) 1) {next : G.Talk → Prog Z A G.Part} (hn : ∀ t, Costs c (next t) 0) (n g t) : Costs c (Checks.talk S hash next n g t) n := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact free_seq (hn t) fun _ => (h _ _ _).bind (b := n) (fun _ => Costs.ite trivial (ih _ _)) (by omega)
theorem costs_down {α : Type} {x : Y.Over C (Y.Inner C) Inner.Val α} {n} (hx : Costs both x n) (L b) : Costs inward (lowered (own (V := Extra.Val)) x L b) n := by
  refine Costs.serve (c := Sum.elim inward (signs Y 0)) ?_ (Costs.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (Costs.call le_rfl).map
    · cases z with
      | sign => exact (Costs.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · exact (Costs.call le_rfl).map
    · exact (costs_steps S (fun r g e => costs_lift (costs_own _ le_rfl)) (fun _ => Costs.sample _ _) ..).bind (b := 0) (fun _ => trivial) (zero_add _).ge
    · exact fun _ _ => trivial
variable {C' : Finset p.Party} (Q : ℕ) (key : Key) {ε : ℝ}
theorem costs_feigned (fine : X.Fine C C' ε) (ok : Y.Ok C) (x : Bytes ⊕ Y.Deed C) (u) : Costs both (feigned' C' x u) (fee x) := by
  have one {α : Type} (y : Prog (Y.Inner C) Inner.Val α) (h : Costs inward y 0) (n) : Costs both (port (Y := Y) (C := C) y) n :=
    ((costs_port h).add (port_free y)).le (Nat.zero_le _)
  have rest (x : Y.Deed C) (s : X.Front × Set Item × Prop) (O) : Costs both ((fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x) (fee (.inr x)) :=
    (((costs_deed (priced s.1) C' s.1 O 0 True x).add (acting_deed fine ok _ s.1 O True x)).le (by simp only [fee]; split_ifs <;> omega)).map
  obtain ⟨⟨F, made⟩, O⟩ := u
  rcases x with z | x
  · exact (one (lift (call _)) ⟨le_rfl, fun _ => trivial⟩ _).map
  · cases x with
    | move x =>
      refine Costs.ite trivial ?_
      cases x <;> exact (one _ (costs_play _ le_rfl) _).map
    | _ => exact rest _ (F, made) O
/-- The calls on names and steps that one call of the network makes. -/
theorem costs_whole (fine : X.Fine C C' ε) (ok : Y.Ok C) (x : Bytes ⊕ Y.Deed C) (u : Upper Y C) : Costs marks (whole C' Q key x u) (fee x) := by
  refine Costs.map (Costs.serve (c := inward) ?_ (Costs.serve (c := inward) ?_ (costs_down (costs_feigned fine ok x _) _ _) _) _)
  · rintro ((z | z) | z) s
    exacts [(Costs.call le_rfl).map, costs_left (fun _ => rfl) _, (Costs.call le_rfl).map]
  · rintro (z | z | z) N <;> exact (Costs.call le_rfl).map
theorem routed_free {α : Type} (x : X.Whole α) : Costs marks (routed (Y := Y) (C := C) x) 0 := by
  have pads (l : Label p) : Costs marks (keyed (Y := Y) (C := C) l) 0 :=
    free_seq (Costs.call le_rfl) fun _ => by
      refine (costs_foldlM (a := 0) (fun _ e => ?_) _ _).le (by simp)
      exact Costs.map (p := Ledger.extra (.inl (.pad l e _))) ⟨le_rfl, fun _ => trivial⟩
  refine Costs.via (c := fun _ => 0) (fun z => ?_) (Costs.zero ..)
  split
  exacts [pads _, pads _, Costs.call le_rfl]
/-- The values for a name are formed with no such call. -/
theorem valuing_free (u : Upper Y C) (x : Bytes ⊕ Y.Deed C) : Costs marks (valuing C' key u x) 0 := by
  have v (s : X.State) (k : X.Side × Y.Streams C) (j c) : Costs marks (do
      let S ← statement (truePorts (Y := Y) (C := C) key s).early (truePorts key s).late s.1 j c
      valOf C' k.2 j S <$> trueWorld key s (sourcesOf c) k.1) 0 := by
    refine free_seq ?_ fun S => Costs.map (free_seq (Costs.call le_rfl) fun _ => free_seq ((costs_foldlM (a := 0) ?_ _ _).le (by simp)) fun _ =>
      (costs_foldlM (a := 0) (fun _ _ => (routed_free _).map) _ _).le (by simp))
    · rcases c with (_ | _) | _ | _
      exacts [(routed_free _).map, trivial, (routed_free _).map, (routed_free _).map]
    · rintro W (n | n | n) <;> exact (routed_free _).map
  unfold valuing
  dsimp only
  split
  exacts [v .., v .., trivial]
theorem costs_fee {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : Costs fee A (h' + (Y.deep + 3) * m) :=
  (weighed hA 1 (Y.deep + 3)).mono (by rintro (z | x) <;> exact le_rfl) (by omega)
end Lucky

end RobustTables.Blame
