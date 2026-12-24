import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Counts

/-! # The cost of each call, for any ports -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal Costs costs_iff)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Sworn.Counting (costs_foldlM costs_lift costs_talk signs forger_calls)
namespace Counting
variable {Q α : Type} {A : Q → Type} {c : Q → ℕ}

/-- Costs of code with signatures and accounts. -/
abbrev atop (J : X.Knit) (C : Finset p.Party) (c : Q → ℕ) (s : ℕ) : (Q ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → ℕ :=
  Sum.elim (Sum.elim c (signs J.Y s)) fun _ => 0
theorem costs_port {s n} {x : Prog Q A α} (h : Costs c x n) : Costs (atop J C c s) (port (J := J) (C := C) x) n := costs_lift (costs_lift h)
theorem costs_service {s n} (x : J.Y.Γ.Call p.N) (h : signs J.Y s x ≤ n) : Costs (atop J C c s) (service (A := A) x) n := ⟨h, fun _ => trivial⟩
theorem costs_act {s} (x : Groups.Act (J.accounting C)) : Costs (atop J C c s) (act (A := A) x) 0 := ⟨le_rfl, fun _ => trivial⟩

/-- The costs of the ports: `a` for an oracle of the game below, `b` for another move, `d` for a digest, `e` for the digest of a summary, and `u` for any further oracle. -/
structure Priced (E : Ports J C Q A) (c : Q → ℕ) (a b d e u : ℕ) : Prop where
  early : ∀ z, Costs c (E.early z) a
  late : ∀ z, Costs c (E.late z) a
  extra : ∀ z, Costs c (E.extra (.inl z)) u
  keys : Costs c (E.extra (.inr ())) 0
  name : ∀ j y, Costs c (E.extra (.inl (.name j y))) d
  sketch : ∀ j y, Costs c (E.extra (.inl (.sketch j y))) d
  summary : ∀ z, Costs c (E.extra (.inl (.summary z))) e
  world : ∀ src runs side, Costs c (E.world src runs side) (src.disputes.length * b)
  told : ∀ j y, Costs c (E.told j y) b
  holds : ∀ j n l, Costs c (E.holds j n l) b
  chain : ∀ z, Costs c (E.chain z) a
variable {E : Ports J C Q A} {a b d e u : ℕ} (h : Priced E c a b d e u) (U : Sets p.Party p.f) (B : J.Board) (O : J.Oath C) (s : ℕ)
include h
theorem costs_stated (j y) : Costs c (stated E B j y) (b + a) := by
  rcases y with y | y
  · refine (h.told ..).bind (b := a) (fun _ => Costs.ite (Costs.map ?_) trivial) le_rfl
    rcases y with (_ | _) | _ | _
    exacts [(h.early _).map, trivial, (h.late _).map, (h.late _).map]
  · trivial
theorem costs_sources (y : J.Matter) (side) : Costs c (E.world (sourcesOf y).1 (sourcesOf y).2 side) b := by
  refine (h.world _ _ _).le ?_
  rcases y with ((_ | _) | _ | _) | _ <;> simp [sourcesOf, Ledger.sourcesOf]
theorem costs_proving (j y) : Costs (atop J C c s) (proving U E B O j y) (a + 2 * b + d + e + s) := by
  unfold proving
  cases O.fixed with
  | none => trivial
  | some k =>
    cases O.proved j y with
    | some r => trivial
    | none =>
      refine Costs.ite trivial ((costs_port (costs_stated h B ..)).bind (b := b + d + e + s) (fun S => ?_) (by omega))
      cases S.filter fun S => decide (Allowed C S) with
      | none => trivial
      | some S =>
        refine (costs_port (costs_sources h ..)).bind (b := d + e + s) (fun _ => ?_) (by omega)
        refine (costs_port (h.name ..)).bind (b := e + s) (fun _ => ?_) (by omega)
        refine (costs_act _).bind (b := e + s) (fun t => ?_) (by omega)
        refine Costs.bind (a := e + s) (b := 0) ?_ (fun _ => trivial) le_rfl
        cases t with
        | none => trivial
        | some t => exact (costs_port (h.summary _)).bind (fun _ => (costs_service _ le_rfl).map) le_rfl
theorem costs_answering (l z σ) : Costs (atop J C c s) (answering U E B O l z σ) (e + J.Y.most * b) := by
  unfold answering
  cases O.fixed with
  | none => trivial
  | some k =>
    dsimp only [Option.elim]
    split_ifs with w
    · refine (costs_port (h.summary _)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => Costs.ite ?_ trivial) (zero_add _).le) le_rfl
      exact (costs_port ((h.world ..).le (Nat.mul_le_mul_right b w.2.1.1.2.2))).bind (b := 0) (fun _ => (costs_act _).map) le_rfl
    · trivial
theorem costs_signing (j l y mine ψ) : Costs (atop J C c s) (signing E j l y mine ψ) (2 * b + d + s) :=
  Costs.ite trivial ((costs_port (h.told ..)).bind (b := b + d + s) (fun _ => (costs_port (h.holds ..)).bind (b := d + s) (fun _ =>
    Costs.ite ((costs_port (h.sketch ..)).bind (fun _ => costs_service _ le_rfl) le_rfl) trivial) (by omega)) (by omega))
theorem costs_pointing (strict g j l y ψ ψ' σ σ') : Costs (atop J C c s) (pointing U E O strict g j l y ψ ψ' σ σ') (d + b) := by
  unfold pointing
  cases O.fixed with
  | none => trivial
  | some k =>
    refine Costs.ite ((costs_port (h.sketch ..)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind
      (fun _ => Costs.ite ?_ trivial) (zero_add _).le) (zero_add _).le) le_rfl) trivial
    exact (costs_port ((h.world ..).le (by simp))).map
/-- The cost of a call that is no move of the game below. -/
theorem costs_deed (strict) (x : J.Deed C) :
    Costs (atop J C c s) (deed U E B O strict x) (if x.Tries then u else a + (J.Y.most + 2) * b + d + e + s) := by
  have two : 2 * b ≤ (J.Y.most + 2) * b := Nat.mul_le_mul_right b (by omega)
  have most : J.Y.most * b ≤ (J.Y.most + 2) * b := Nat.mul_le_mul_right b (by omega)
  cases x with
  | move x => trivial
  | ask z => exact (costs_port (h.extra z)).map
  | pairs => exact (costs_port (h.keys.le (Nat.zero_le _))).map
  | keys => exact (costs_service _ (Nat.zero_le _)).map
  | secret j => exact Costs.ite (costs_service _ (Nat.zero_le _)).map trivial
  | fix => trivial
  | prove j y => exact (costs_proving h U B O s j y).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + s; omega)
  | answer l z σ => exact ((costs_answering h U B O s l z σ).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + s; omega)).map
  | sign j l y mine ψ => exact ((costs_signing h s j l y mine ψ).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + s; omega)).map
  | point g j l y ψ ψ' σ σ' => exact ((costs_pointing h U O s strict g j l y ψ ψ' σ σ').le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + s; omega)).map
/-- The records cost one call of an oracle at most, and none after such a call. -/
theorem costs_recorded (x : J.R.Turn C) (r : x.Reply) : Costs c (Knit.recorded E B x r) (if Course.Calls.Tries (.inr (.inr x) : J.R.Calls C) then 0 else a) := by
  cases x with
  | start j n y => cases r with
    | none => trivial
    | some m => exact (h.chain _).map
  | reply j n y => cases r with
    | none => trivial
    | some m =>
      simp only [Knit.recorded]
      cases B.records j n with
      | none => trivial
      | some t => exact (h.chain _).map
  | root j n y => cases r <;> trivial
  | _ => trivial
/-- The cost of a move of the game below. -/
theorem costs_moving {σ : Type} {play : (x : X.Move ⊕ J.R.Turn C) → Prog Q A (Course.Calls.Reply (.inr x) × σ)}
    (hp : ∀ x, Costs c (play x) (if Course.Calls.Tries (.inr x : J.R.Calls C) then a else b)) (t : σ) (x : X.Move ⊕ J.R.Turn C) :
    Costs c (moving E B play t x) (if Course.Calls.Tries (.inr x : J.R.Calls C) then a else a + b) := by
  have up (x : X.Move ⊕ J.R.Turn C) : Costs c (play x) (if Course.Calls.Tries (.inr x : J.R.Calls C) then a else a + b) :=
    (hp x).le (by split_ifs <;> omega)
  rcases x with x | x
  · cases x with
    | name y m k => exact (up (.inl (Ledger.trimmed (.name y (placed J y m) k)))).map
    | _ => exact Costs.ite trivial (up _).map
  · refine (hp (.inr x)).bind (fun r => (costs_recorded h B x r.1).bind (b := 0) (fun _ => trivial) le_rfl) ?_
    split_ifs <;> omega
omit h
/-- Signatures and simulated accounts cost nothing below. -/
theorem costs_lowered {ex : (z : J.Extra C) → Prog Q A z.Val} (h : ∀ r g e, Costs c (ex (.inl (.step r g e))) 0) {x : J.Over C Q A α} {n}
    (hx : Costs (atop J C c 0) x n) (L b) : Costs c (lowered ex x L b) n := by
  refine Costs.serve (c := Sum.elim c (signs J.Y 0)) ?_ (Costs.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (Costs.call le_rfl).map
    · cases z with
      | sign => exact (Costs.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · exact (Costs.call le_rfl).map
    · exact (costs_talk (flat C S) (fun r g e => costs_lift (h r g e)) (fun _ => Costs.sample _ _) ..).bind (b := 0) (fun _ => trivial) le_rfl
    · exact fun _ _ => trivial
end Counting

end RobustTables.Knitting
