import RobustTables.Proof.Coded.Plan
import RobustTables.Proof.Sworn.Counts

/-! # Accounts on finite data: the cost of each call, for any ports -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Costs costs_iff)
open RobustTools (Checks Accounting)
open RobustTables.Sworn.Counting (costs_foldlM costs_lift signs forger_calls)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Counting
variable {Q α : Type} {A : Q → Type} {c : Q → ℕ}

theorem costs_mapM {β γ : Type} {f : β → Prog Q A γ} {a : ℕ} (hf : ∀ x, Costs c (f x) a) (l : List β) : Costs c (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    rw [List.mapM_cons]
    exact (hf y).bind (fun _ => ih.bind (b := 0) (fun _ => trivial) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_reads {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {ask : H × G.Dg → Prog Q A (Pieces G)} {a : ℕ} (h : ∀ z, Costs c (ask z) a) (L) :
    Costs c (reads ask L) (L.length * a) := Costs.map (costs_mapM (fun z => (h z).map) L)
/-- The chain of an account costs nothing if its steps cost nothing. -/
theorem costs_talk {G : Checks} {W : G.Rg → Type} {Dg : Type} (S : Sheets G W) {hash : ℕ → Dg → Part G → Prog Q A (Dg × G.Coins)}
    (h : ∀ r g e, Costs c (hash r g e) 0) {next : Talk G → Prog Q A (Part G)} (hn : ∀ t, Costs c (next t) 0) (n g t) : Costs c (talk S hash next n g t) 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact (hn t).bind (b := 0) (fun _ => (h _ _ _).bind (b := 0) (fun _ => Costs.ite trivial (ih _ _)) le_rfl) le_rfl

/-- A step of an account costs `a` for each label that it reads. -/
def acts (a : ℕ) : Act (Y.accounting C) X.WireOf → ℕ | .prove .. => a | .answer _ _ _ L _ => (L.length + 1) * a
/-- Costs of code with signatures and accounts. -/
abbrev atop (Y : X.Ledger) [Y.Letters] (C : Finset p.Party) (c : Q → ℕ) (s a : ℕ) : (Q ⊕ Y.Γ.Call p.N) ⊕ Act (Y.accounting C) X.WireOf → ℕ :=
  Sum.elim (Sum.elim c (signs Y s)) (acts a)
variable {s a : ℕ}
theorem costs_port {n} {x : Prog Q A α} (h : Costs c x n) : Costs (atop Y C c s a) (port (Y := Y) (C := C) x) n := costs_lift (costs_lift h)
theorem costs_service {n} (x : Y.Γ.Call p.N) (h : signs Y s x ≤ n) : Costs (atop Y C c s a) (service (A := A) x) n := ⟨h, fun _ => trivial⟩
theorem costs_act (x : Act (Y.accounting C) X.WireOf) : Costs (atop Y C c s a) (act (A := A) x) (acts a x) := ⟨le_rfl, fun _ => trivial⟩

/-- All ports are free but for the table of known streams. -/
structure Priced (E : Ports Y C Q A) (c : Q → ℕ) (k : ℕ) : Prop where
  early : ∀ z, Costs c (E.early z) 0
  late : ∀ z, Costs c (E.late z) 0
  extra : ∀ z, Costs c (E.extra z) 0
  known : ∀ z, Costs c (E.known z) k
  world : ∀ src side, Costs c (E.world src side) 0
  told : ∀ j y, Costs c (E.told j y) 0
  holds : ∀ j n l, Costs c (E.holds j n l) 0
variable {E : Ports Y C Q A} {k : ℕ} (h : Priced E c k) (C' : Finset p.Party) (F : X.Front) (O : Oath Y C)
include h
theorem costs_statement (j y) : Costs c (statement (Y := Y) E.early E.late F j y) 0 := by
  rcases y with (_ | _) | _ | _
  exacts [(h.early _).map, trivial, (h.late _).map, (h.late _).map]
theorem costs_masksAt (n z) : Costs c (masksAt E n z) k := by
  unfold masksAt
  cases n.masks.lookup z
  exacts [h.known _, trivial]
theorem costs_veilAt (n z) : Costs c (veilAt E n z) k := by
  unfold veilAt
  cases n.veils.lookup z
  exacts [h.known _, trivial]
theorem costs_proving (j y) : Costs (atop Y C c s a) (proving C' E F O j y) (k + a + s) := by
  unfold proving
  cases O.fixed with
  | none => trivial
  | some n =>
    cases O.proved j y with
    | some r => trivial
    | none =>
      refine Costs.ite trivial ((costs_port (h.told ..)).bind (fun _ => Costs.ite ?_ trivial) (zero_add _).le)
      refine (costs_port (h.world ..)).bind (fun _ => ?_) (zero_add _).le
      refine (costs_port (costs_statement h ..)).bind (fun _ => ?_) (zero_add _).le
      refine (costs_port (h.extra _)).bind (fun _ => ?_) (zero_add _).le
      refine (costs_port (costs_masksAt h ..)).bind (b := a + s) (fun _ => ?_) (by omega)
      refine (costs_act _).bind (b := s) (fun t => ?_) le_rfl
      refine Costs.bind (a := s) (b := 0) ?_ (fun _ => trivial) le_rfl
      cases t with
      | none => trivial
      | some t => exact (costs_port (h.extra _)).bind (fun _ => (costs_service _ le_rfl).map) (zero_add _).le
theorem costs_answering (l z σ) : Costs (atop Y C c s a) (answering C' E F O l z σ) ((z.labels.length + 1) * (k + a)) := by
  unfold answering
  cases O.fixed with
  | none => trivial
  | some n =>
    refine Costs.ite ((costs_port (h.extra _)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => Costs.ite ?_ trivial) (zero_add _).le)
      (zero_add _).le) trivial
    refine (costs_port (h.world ..)).bind (fun _ => ?_) (zero_add _).le
    refine (costs_port (costs_reads (costs_masksAt h n) _)).bind (b := k + (z.labels.length + 1) * a) (fun _ => ?_) (le_of_eq (by ring))
    exact (costs_port (costs_veilAt h ..)).bind (fun _ => (costs_act _).map) le_rfl
theorem costs_signing (j l y mine ψ) : Costs (atop Y C c s a) (signing E j l y mine ψ) s :=
  Costs.ite trivial ((costs_port (h.told ..)).bind (fun _ => (costs_port (h.holds ..)).bind (fun _ =>
    Costs.ite ((costs_port (h.extra _)).bind (fun _ => costs_service _ le_rfl) (zero_add _).le) trivial) (zero_add _).le) (zero_add _).le)
theorem costs_pointing (strict g j l y ψ ψ' σ σ') : Costs (atop Y C c s a) (pointing C' E O strict g j l y ψ ψ' σ σ') 0 := by
  unfold pointing
  cases O.fixed with
  | none => trivial
  | some n =>
    refine Costs.ite ((costs_port (h.extra _)).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind (fun _ => (costs_service (n := 0) _ le_rfl).bind
      (fun _ => Costs.ite ?_ trivial) (zero_add _).le) (zero_add _).le) (zero_add _).le) trivial
    exact (costs_port (h.world ..)).map
/-- The cost of a call that is no move of the game below. -/
theorem costs_deed (strict) (x : Deed Y C) :
    Costs (atop Y C c s a) (deed C' E F O strict x) (Deed.reads (.inr x) * (k + a) + if x.Tries then 0 else s) := by
  cases x with
  | move x => trivial
  | ask z => exact ((costs_port (h.extra _)).le (Nat.zero_le _)).map
  | known z => exact ((costs_port (h.known z)).le (by simp [Deed.reads, Deed.Tries])).map
  | pairs => exact ((costs_port (h.extra _)).le (Nat.zero_le _)).map
  | keys => exact (costs_service _ (Nat.zero_le _)).map
  | secret j => exact Costs.ite (costs_service _ (Nat.zero_le _)).map trivial
  | fix => trivial
  | prove j y => exact (costs_proving h C' F O j y).le (by simp [Deed.reads, Deed.Tries])
  | answer l z σ => exact ((costs_answering h C' F O l z σ).le (by simp [Deed.reads])).map
  | sign j l y mine ψ => exact ((costs_signing h j l y mine ψ).le (by simp [Deed.reads, Deed.Tries])).map
  | point g j l y ψ ψ' σ σ' => exact ((costs_pointing h C' O strict g j l y ψ ψ' σ σ').le (Nat.zero_le _)).map
end Counting

end RobustTables.Coded.Sworn
