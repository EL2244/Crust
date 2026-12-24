import RobustTables.Proof.Joined.Whole.CountsPays

/-! # The cost of each call, for any ports -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Counting (signs)
namespace Counting
variable {Q α : Type} {A : Q → Type} {c : Q → ℕ}

/-- Costs of code with signatures and accounts. -/
abbrev atop (J : Y.firm.Knit) (C : Finset p.Party) (c : Q → ℕ) (s : ℕ) : (Q ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (accounting J.toJoint C) → ℕ :=
  Sum.elim (Sum.elim c (signs J.Y s)) fun _ => 0
theorem pays_port {s n} {x : Prog Q A α} (h : Pays c x n) : Pays (atop J C c s) (port (J := J) (C := C) x) n := h.lift.lift
theorem pays_service {s n} (x : J.Y.Γ.Call p.N) (h : signs J.Y s x ≤ n) : Pays (atop J C c s) (service (A := A) x) n := ⟨h, fun _ => trivial⟩
theorem pays_act {s} (x : Groups.Act (accounting J.toJoint C)) : Pays (atop J C c s) (act (A := A) x) 0 := ⟨le_rfl, fun _ => trivial⟩

/-- The costs of the ports: a for an oracle of the game below, b for another move, r for a look at the pieces of a batch, d for a digest, e for the digest
of a summary, and u for any further oracle. -/
structure Priced (P : Ports J C Q A) (c : Q → ℕ) (a b r d e u : ℕ) : Prop where
  early : ∀ z, Pays c (P.early z) a
  late : ∀ z, Pays c (P.late z) a
  extra : ∀ z, Pays c (P.extra (.inl z)) u
  keys : Pays c (P.extra (.inr ())) 0
  name : ∀ j y, Pays c (P.extra (.inl (.name j y))) d
  sketch : ∀ j y, Pays c (P.extra (.inl (.sketch j y))) d
  summary : ∀ z, Pays c (P.extra (.inl (.summary z))) e
  world : ∀ src side, Pays c (P.world src side) (src.disputes.length * b + src.batches.length * r)
  told : ∀ j y, Pays c (P.told j y) b
  holds : ∀ j n l, Pays c (P.holds j n l) b
  chain : ∀ z, Pays c (P.chain z) a
/-- The deeds that ask for an account, an answer or a signature. -/
def Asks : Deed E J → Bool | .prove .. | .answer .. | .sign .. => true | _ => false
/-- The steps of a run after which the record calls the chain. -/
def Chains : Chain.Act E J.R → Bool | .run (.start ..) | .run (.reply ..) => true | _ => false
variable {P : Ports J C Q A} {a b r d e u : ℕ} (h : Priced P c a b r d e u) (X : Rules F C C') (many : ℕ) (L : Book' C C' J) (O : Oath J C) (s : ℕ)
include h
theorem pays_stated (j y) : Pays c (stated P L j y) (b + a) := by
  rcases y with y | y
  · refine (h.told ..).bind (b := a) (fun _ => Pays.ite (Pays.map ?_) trivial) le_rfl
    rcases y with (_ | _) | _ | _
    exacts [(h.early _).map, trivial, (h.late _).map, (h.late _).map]
  · trivial
theorem pays_world {src : Sources Y} (w : L.Stands many src) (side) : Pays c (P.world src side) (J.Y.most * b + many * r) :=
  (h.world _ _).le (Nat.add_le_add (Nat.mul_le_mul_right b w.2.2.2.2.2.1) (Nat.mul_le_mul_right r w.2.2.2.2.1))
theorem pays_proving (j y) : Pays (atop J C c s) (proving X many P L O j y) (b + a + (J.Y.most * b + many * r) + d + e + s) := by
  unfold proving
  cases O.fixed with
  | none => trivial
  | some k =>
    cases O.proved j y with
    | some v => trivial
    | none =>
      dsimp only [Option.elim]
      split_ifs with w
      · trivial
      refine (pays_port (pays_stated h L ..)).bind (b := J.Y.most * b + many * r + d + e + s) (fun S => ?_) (by omega)
      cases S.filter fun S => decide (Allowed C S) with
      | none => trivial
      | some S =>
        refine (pays_port (pays_world h many L (not_not.1 (not_or.1 w).2) _)).bind (b := d + e + s) (fun _ => ?_) (by omega)
        refine (pays_port (h.name ..)).bind (b := e + s) (fun _ => ?_) (by omega)
        refine (pays_act _).bind (b := e + s) (fun t => ?_) (by omega)
        refine Pays.bind (a := e + s) (b := 0) ?_ (fun _ => trivial) le_rfl
        cases t with
        | none => trivial
        | some t => exact (pays_port (h.summary _)).bind (fun _ => (pays_service _ le_rfl).map) le_rfl
theorem pays_answering (l z σ) : Pays (atop J C c s) (answering X many P L O l z σ) (e + (J.Y.most * b + many * r)) := by
  unfold answering
  cases O.fixed with
  | none => trivial
  | some k =>
    dsimp only [Option.elim]
    split_ifs with w
    · refine (pays_port (h.summary _)).bind (fun _ => (pays_service (n := 0) _ le_rfl).bind (fun _ => Pays.ite ?_ trivial) (zero_add _).le) le_rfl
      exact (pays_port (pays_world h many L w.2.1 _)).bind (b := 0) (fun _ => (pays_act _).map) le_rfl
    · trivial
theorem pays_signing (j l y mine ψ) : Pays (atop J C c s) (signing P j l y mine ψ) (2 * b + d + s) :=
  Pays.ite trivial ((pays_port (h.told ..)).bind (b := b + d + s) (fun _ => (pays_port (h.holds ..)).bind (b := d + s) (fun _ =>
    Pays.ite ((pays_port (h.sketch ..)).bind (fun _ => pays_service _ le_rfl) le_rfl) trivial) (by omega)) (by omega))
theorem pays_pointing (strict g j l y ψ ψ' σ σ') : Pays (atop J C c s) (pointing (C' := C') P O strict g j l y ψ ψ' σ σ') (d + b) := by
  unfold pointing
  cases O.fixed with
  | none => trivial
  | some k =>
    refine Pays.ite ((pays_port (h.sketch ..)).bind (fun _ => (pays_service (n := 0) _ le_rfl).bind (fun _ => (pays_service (n := 0) _ le_rfl).bind
      (fun _ => Pays.ite ?_ trivial) (zero_add _).le) (zero_add _).le) le_rfl) trivial
    exact (pays_port ((h.world ..).le (by simp))).map
/-- The cost of a call that is no move of the game below. -/
theorem pays_deed (strict) (x : Deed E J) : Pays (atop J C c s) (deed X many P L O strict x)
    ((if x.Tries then u else a + (J.Y.most + 2) * b + d + e) + if Asks x then many * r + s else 0) := by
  have two : (J.Y.most + 2) * b = J.Y.most * b + 2 * b := Nat.add_mul ..
  cases x with
  | move x => trivial
  | ask z => exact (pays_port (h.extra z)).map
  | pairs => exact (pays_port (h.keys.le (Nat.zero_le _))).map
  | keys => exact (pays_service _ (Nat.zero_le _)).map
  | secret j => exact Pays.ite (pays_service _ (Nat.zero_le _)).map trivial
  | fix => trivial
  | prove j y => exact (pays_proving h X many L O s j y).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + (many * r + s); omega)
  | answer l z σ => exact ((pays_answering h X many L O s l z σ).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + (many * r + s); omega)).map
  | sign j l y mine ψ => exact ((pays_signing h s j l y mine ψ).le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + (many * r + s); omega)).map
  | point g j l y ψ ψ' σ σ' => exact ((pays_pointing h O s strict g j l y ψ ψ' σ σ').le (by show _ ≤ a + (J.Y.most + 2) * b + d + e + 0; omega)).map
/-- The records cost one call of an oracle at most. -/
theorem pays_recorded (x : J.R.Turn C) (v : x.Reply) : Pays c (recorded P L x v) (if Chains (.run x : Chain.Act E J.R) then a else 0) := by
  cases x with
  | start j n y => cases v with
    | none => trivial
    | some m => exact (h.chain _).map
  | reply j n y => cases v with
    | none => trivial
    | some m =>
      simp only [recorded]
      cases L.records j n with
      | none => trivial
      | some t => exact (h.chain _).map
  | root j n y => cases v <;> trivial
  | _ => trivial
/-- The cost of a move of the game below, where k gives the cost of the code that plays it. -/
theorem pays_moving {σ : Type} {play : (x : Chain.Act E J.R) → Prog Q A (x.Reply × σ)} {k : Chain.Act E J.R → ℕ} (hp : ∀ x, Pays c (play x) (k x))
    (key : ∀ n n', k (.batch (.key n')) ≤ k (.batch (.key n))) (t : σ) (x : Chain.Act E J.R) :
    Pays c (moving X P L play t x) (k x + if Chains x then a else 0) := by
  rcases x with x | x | ⟨j, y⟩
  · cases x with
    | key n => exact ((hp _).le (key _ _)).map
    | move y => exact Pays.ite trivial (hp _).map
    | _ => exact (hp _).map
  · exact (hp (.run x)).bind (fun v => (pays_recorded (E := E) h L x v.1).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
  · trivial
omit h
/-- Signatures and simulated accounts cost nothing below. -/
theorem pays_lowered {ex : (z : Added J C) → Prog Q A z.Val} (h : ∀ r g e, Pays c (ex (.inl (.step r g e))) 0) {x : Over J C Q A α} {n}
    (hx : Pays (atop J C c 0) x n) (L b) : Pays c (lowered ex x L b) n := by
  refine Pays.serve (c := Sum.elim c (signs J.Y 0)) ?_ (Pays.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (Pays.call le_rfl).map
    · cases z with
      | sign => exact (Pays.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · exact (Pays.call le_rfl).map
    · exact (Pays.talk (flat C S) (fun r g e => (h r g e).lift) (fun _ => Pays.sample _ _) ..).bind (b := 0) (fun _ => trivial) le_rfl
    · exact fun _ => trivial
end Counting

end RobustTables.Whole.Knit.Hop
