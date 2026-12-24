import RobustTables.Proof.Sworn.Plan
import RobustTables.Proof.After.Counts

/-! # The cost of each call, for any ports -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal Costs costs_iff)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Counting
variable {Q α : Type} {A : Q → Type} {c : Q → ℕ}

theorem costs_foldlM {β γ : Type} {f : β → γ → Prog Q A β} {a : ℕ} (hf : ∀ x y, Costs c (f x y) a) (l : List γ) (x : β) :
    Costs c (l.foldlM f x) (l.length * a) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih =>
    rw [List.foldlM_cons]
    exact (hf x y).bind ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_lift {Z : Type} {V : Z → Type} {d : Z → ℕ} {x : Prog Q A α} {n} (h : Costs c x n) : Costs (Sum.elim c d) (lift (V := V) x) n :=
  Costs.via (fun _ => Costs.call le_rfl) h
/-- The chain of an account costs nothing if its steps cost nothing. -/
theorem costs_talk {G : Checks} {Dg : Type} (S : G.Statement) {hash : ℕ → Dg → G.Part → Prog Q A (Dg × G.Coins)} (h : ∀ r g e, Costs c (hash r g e) 0)
    {next : G.Talk → Prog Q A G.Part} (hn : ∀ t, Costs c (next t) 0) (n g t) : Costs c (Checks.talk S hash next n g t) 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact (hn t).bind (b := 0) (fun _ => (h _ _ _).bind (b := 0) (fun _ => Costs.ite trivial (ih _ _)) le_rfl) le_rfl

/-- A signature costs `s`. -/
def signs (Y : X.Ledger) (s : ℕ) : Y.Γ.Call p.N → ℕ | .sign .. => s | _ => 0
/-- Costs of code with signatures and accounts. -/
abbrev atop (Y : X.Ledger) (C : Finset p.Party) (c : Q → ℕ) (s : ℕ) : (Q ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → ℕ :=
  Sum.elim (Sum.elim c (signs Y s)) fun _ => 0
theorem costs_port {s n} {x : Prog Q A α} (h : Costs c x n) : Costs (atop Y C c s) (port (Y := Y) (C := C) x) n := costs_lift (costs_lift h)
theorem costs_service {s n} (x : Y.Γ.Call p.N) (h : signs Y s x ≤ n) : Costs (atop Y C c s) (service (A := A) x) n := ⟨h, fun _ => trivial⟩
theorem costs_act {s} (x : (Y.accounting C).Act) : Costs (atop Y C c s) (act (A := A) x) 0 := ⟨le_rfl, fun _ => trivial⟩

/-- The costs of the ports: `a` for an oracle of the game below, `b` for another move, `d` for a digest, `e` for the digest of a summary, and `u` for any further oracle. -/
structure Priced (E : Ports Y C Q A) (c : Q → ℕ) (a b d e u : ℕ) : Prop where
  early : ∀ z, Costs c (E.early z) a
  late : ∀ z, Costs c (E.late z) a
  extra : ∀ z, Costs c (E.extra (.inl z)) u
  keys : Costs c (E.extra (.inr ())) 0
  name : ∀ j y, Costs c (E.extra (.inl (.name j y))) d
  sketch : ∀ j y, Costs c (E.extra (.inl (.sketch j y))) d
  summary : ∀ z, Costs c (E.extra (.inl (.summary z))) e
  world : ∀ src side, Costs c (E.world src side) (src.disputes.length * b)
  told : ∀ j y, Costs c (E.told j y) b
  holds : ∀ j n l, Costs c (E.holds j n l) b
variable {E : Ports Y C Q A} {a b d e u : ℕ} (h : Priced E c a b d e u) (C' : Finset p.Party) (F : X.Front) (O : Y.Oath C) (s : ℕ)
include h
theorem costs_statement (j y) : Costs c (statement (Y := Y) E.early E.late F j y) a := by
  rcases y with (_ | _) | _ | _
  exacts [(h.early _).map, trivial, (h.late _).map, (h.late _).map]
theorem costs_sources (y : X.Fore ⊕ X.Aft) (side) : Costs c (E.world (sourcesOf y) side) b := by
  refine (h.world _ _).le ?_
  rcases y with (_ | _) | _ | _ <;> simp [sourcesOf]
theorem costs_proving (j y) : Costs (atop Y C c s) (proving C' E F O j y) (a + 2 * b + d + e + s) := by
  unfold proving
  cases O.fixed with
  | none => trivial
  | some k =>
    cases O.proved j y with
    | some r => trivial
    | none =>
      refine Costs.ite trivial ((costs_port (h.told ..)).bind (b := a + b + d + e + s) (fun _ => Costs.ite ?_ trivial) (by omega))
      refine (costs_port (costs_sources h ..)).bind (b := a + d + e + s) (fun _ => ?_) (by omega)
      refine (costs_port (costs_statement h ..)).bind (b := d + e + s) (fun _ => ?_) (by omega)
      refine (costs_port (h.name ..)).bind (b := e + s) (fun _ => ?_) (by omega)
      refine (costs_act _).bind (b := e + s) (fun t => ?_) (by omega)
      refine Costs.bind (a := e + s) (b := 0) ?_ (fun _ => trivial) le_rfl
      cases t with
      | none => trivial
      | some t => exact (costs_port (h.summary _)).bind (fun _ => (costs_service _ le_rfl).map) le_rfl
theorem costs_answering (l z σ) : Costs (atop Y C c s) (answering C' E F O l z σ) (e + Y.most * b) := by
  unfold answering
  cases O.fixed with
  | none => trivial
  | some k =>
    dsimp only [Option.elim]
    split_ifs with w
    · refine (costs_port (h.summary _)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => Costs.ite ?_ trivial) (zero_add _).le) le_rfl
      exact (costs_port ((h.world ..).le (Nat.mul_le_mul_right b w.2.1.2.2))).bind (b := 0) (fun _ => (costs_act _).map) le_rfl
    · trivial
theorem costs_signing (j l y mine ψ) : Costs (atop Y C c s) (signing E j l y mine ψ) (2 * b + d + s) :=
  Costs.ite trivial ((costs_port (h.told ..)).bind (b := b + d + s) (fun _ => (costs_port (h.holds ..)).bind (b := d + s) (fun _ =>
    Costs.ite ((costs_port (h.sketch ..)).bind (fun _ => costs_service _ le_rfl) le_rfl) trivial) (by omega)) (by omega))
theorem costs_pointing (strict g j l y ψ ψ' σ σ') : Costs (atop Y C c s) (pointing C' E O strict g j l y ψ ψ' σ σ') (d + b) := by
  unfold pointing
  cases O.fixed with
  | none => trivial
  | some k =>
    refine Costs.ite ((costs_port (h.sketch ..)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind
      (fun _ => Costs.ite ?_ trivial) (zero_add _).le) (zero_add _).le) le_rfl) trivial
    exact (costs_port ((h.world ..).le (by simp))).map
/-- The cost of a call that is no move of the game below. -/
theorem costs_deed (strict) (x : Y.Deed C) :
    Costs (atop Y C c s) (deed C' E F O strict x) (if x.Tries then u else a + (Y.most + 2) * b + d + e + s) := by
  have two : 2 * b ≤ (Y.most + 2) * b := Nat.mul_le_mul_right b (by omega)
  have most : Y.most * b ≤ (Y.most + 2) * b := Nat.mul_le_mul_right b (by omega)
  cases x with
  | move x => trivial
  | ask z => exact (costs_port (h.extra z)).map
  | pairs => exact (costs_port (h.keys.le (Nat.zero_le _))).map
  | keys => exact (costs_service _ (Nat.zero_le _)).map
  | secret j => exact Costs.ite (costs_service _ (Nat.zero_le _)).map trivial
  | fix => trivial
  | prove j y => exact (costs_proving h C' F O s j y).le (by show _ ≤ a + (Y.most + 2) * b + d + e + s; omega)
  | answer l z σ => exact ((costs_answering h C' F O s l z σ).le (by show _ ≤ a + (Y.most + 2) * b + d + e + s; omega)).map
  | sign j l y mine ψ => exact ((costs_signing h s j l y mine ψ).le (by show _ ≤ a + (Y.most + 2) * b + d + e + s; omega)).map
  | point g j l y ψ ψ' σ σ' => exact ((costs_pointing h C' O s strict g j l y ψ ψ' σ σ').le (by show _ ≤ a + (Y.most + 2) * b + d + e + s; omega)).map
omit h
/-- Signatures and simulated accounts cost nothing below. -/
theorem costs_lowered {ex : (z : Y.Extra C) → Prog Q A z.Val} (h : ∀ r g e, Costs c (ex (.inl (.step r g e))) 0) {x : Y.Over C Q A α} {n}
    (hx : Costs (atop Y C c 0) x n) (L b) : Costs c (lowered ex x L b) n := by
  refine Costs.serve (c := Sum.elim c (signs Y 0)) ?_ (Costs.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (Costs.call le_rfl).map
    · cases z with
      | sign => exact (Costs.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · exact (Costs.call le_rfl).map
    · exact (costs_talk S (fun r g e => costs_lift (h r g e)) (fun _ => Costs.sample _ _) ..).bind (b := 0) (fun _ => trivial) le_rfl
    · exact fun _ _ => trivial
end Counting

end RobustTables.Sworn
