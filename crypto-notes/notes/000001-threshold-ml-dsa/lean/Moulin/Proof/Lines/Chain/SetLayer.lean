import Shared.Games.Base.Mean
import Shared.Games.Lists.Base
import Moulin.Proof.Chain.SetBase
import Moulin.Proof.Lines.Chain.SetCell
open Common Common.Hop Shared.Gauss.Core.Anew Moulin.Proof.Chain.SetAt
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.SetAt
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Common (Nothing)
open Shared.Gauss.Core.Anew (Low askLow down look fixed_peek fixed_sample down_askLow)
attribute [local irreducible] least moved first
variable {α : Type} (C : Caps)
abbrev W := Vec 6 Fq
abbrev blank : Cover := fun _ => none
def mode : Bool → Mode | true => .set | false => .sim

def listed (r : Row) (A : Mat) (mu : Bytes) (aw : Fin 768 → Fp) (sh : Digits) : PMF (List Bytes × W) :=
  (unif W).map fun w => ((List.finRange 16).map (points r A mu (digits w aw sh)), w)
def opening (r : Row) (pk : PK) (msg : Bytes) (aw : Fin 768 → Fp) (sh : Digits) : Low W (Bytes × W × Option Pick) :=
  digest askLow pk msg >>= fun mu => .ask (.inl (.set (listed r pk.A mu aw sh))) fun z =>
    (fun p => (mu, z.elim 0 Prod.snd, p)) <$> pickOffset r askLow pk.A mu (digits (z.elim 0 Prod.snd) aw sh)
def quiet (s : Pair) (r : Row) (pk : PK) (T : W) (u : Use) (t : Attempts) :
    PMF (Option (u.Value × List (ℕ × (Slot → Attempt)) × List (ℕ × Kit.Pub))) :=
  (fixed (fun _ => 0) (late C .sim s r pk T u (t, blank))).map (Option.map fun y => (y.1, y.2.1.blocks, y.2.1.drawn))
def tries (s : Pair) (r : Row) (pk : PK) (T : W) : (u : Use) → Attempts → Low W (Option (u.Value × Attempts))
  | .commit no i msg aw sh, t => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then (fun x => some (x.2.1,
        { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) <$> opening r pk msg aw sh
      else pure none
    | _ => pure none
  | u, t => Option.map (fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩)) <$> sample (quiet C s r pk T u t)
def host : (x : Ask) → Pair × State → Low W (x.Reply × Pair × State)
  | .f y, σ => (·, σ) <$> askLow y
  | .opens cls rho, σ =>
    pure (if σ.2.named = none then (some σ.2.T, σ.1, { σ.2 with named := some (cls, rho) }) else (none, σ))
  | .use u, σ => match σ.2.named with
    | some (cls, rho) => (fun | some x => (some x.1, σ.1, { σ.2 with tries := x.2 }) | none => (none, σ)) <$>
        tries C σ.1 cls.row (σ.2.pk rho) σ.2.T u σ.2.tries
    | none => pure (none, σ)
def kept (σ : Pair × State) : Bool := decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → Good n.1 σ.2.A))
def close (o : Claim) (σ : Pair × State) : Low W Bool := (· && kept σ) <$> (ending o σ.2).via askLow
def begin : PMF (Mat × Pair × State) := (unif Mat).bind fun A => keyLaw.map fun s => (A, s, .start A (image A s))
def proj (σ : Pair × State) : (Pair × State) × ℕ × Cover := ((σ.1, { σ.2 with set := blank }), σ.2.tries.mus.length, σ.2.set)

section Via
variable {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out)
theorem via_steer (r A mu wt) : (pickOffset r call A mu wt : Common.P _).via H = pickOffset r H A mu wt := by
  simp only [pickOffset, Hop.via_bind, Hop.via_map, Hop.via_pure, via_each, via_call]
theorem via_forges (pk mus m σ) : (forges call pk mus m σ : Common.P _).via H = forges H pk mus m σ := by
  simp only [forges, Hop.via_bind, Hop.via_pure, Listed.via_verify, Listed.via_digest]
end Via
theorem via_ending (o : Claim) (s : State) : (ending o { s with set := blank }).via (read s.set) = ending o s := by
  obtain ⟨A, T, named, t, set⟩ := s
  obtain ⟨f, l⟩ := o
  rcases named with _ | n; · rfl
  rcases f with _ | f; · rfl
  exact (Hop.via_bind ..).trans (congrArg₂ _ (via_forges ..) rfl)
variable {G : Bytes → Out}
theorem fixed_read (X : Cover) (p : Common.P α) : fixed G (p.via (read X)) = fixed (look G X) p :=
  fixed_via (fun y => fixed_peek G X y) p
theorem fixed_digest (X : Cover) (k m) : fixed G (digest (read X) k m) = fixed (look G X) (digest call k m) := by
  rw [← Listed.via_digest, fixed_read]
theorem fixed_steer (X : Cover) (r A mu wt) : fixed G (pickOffset r (read X) A mu wt) = fixed (look G X) (pickOffset r call A mu wt) := by
  rw [← via_steer, fixed_read]
attribute [local irreducible] pickOffset digest
theorem room (r A mu aw sh) (x : Bytes) : ((listed r A mu aw sh).map fun z => x ∈ z.1) True ≤ .ofReal eCell := by
  refine le_trans (le_of_eq ?_) (Cell.cells r A mu aw sh x)
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, Shared.Gauss.Numbers.chance]
  refine congrArg _ (Set.ext fun w => ?_)
  simp only [Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, List.mem_map, List.mem_finRange, true_and,
    Set.mem_ofPred_eq]

variable (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem written (X : Cover) (y : Fin 16 → Bytes) {β : Type} (F : Cover → PMF β) :
    ((unif (Fin ((List.finRange 16).map y).length → Out)).bind fun v =>
      F (if new then Redraw.write X ((List.finRange 16).map y) v else X)) =
    (unif (Fin 16 → Out)).bind fun o => F (if mode new = .set then X.put y o else X) := by
  cases new
  · simp only [mode, Bool.false_eq_true, if_false, reduceCtorEq, PMF.bind_const]
  · simp only [mode, if_true]
    exact (PMF.bind_map ..).symm.trans ((congrArg (PMF.bind · F) (unif_write X y)).trans (PMF.bind_map ..))
theorem down_opening (r pk msg aw sh) {c : ℕ} (hc : c < C.opens) (X : Cover) :
    Shared.Gauss.Core.Anew.down C.opens eCell new g (opening r pk msg aw sh) (c, X) =
      (fixed (look (fun y => g (.inr y)) X) (digest call pk msg)).bind fun mu => (unif W).bind fun w =>
        (unif (Fin 16 → Out)).bind fun o => let X' := if mode new = .set then X.put (points r pk.A mu (digits w aw sh)) o else X
          (fixed (look (fun y => g (.inr y)) X') (pickOffset r call pk.A mu (digits w aw sh))).map fun p => ((mu, w, p), c + 1, X') := by
  rw [opening, Shared.Gauss.Core.Anew.down_bind, ← Listed.via_digest, down_via, PMF.bind_map]
  refine congrArg _ (funext fun mu => ?_)
  refine (down_set _ _ _ _ ⟨hc, room r pk.A mu aw sh⟩ _).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_)))
  dsimp only [comp, Option.elim]
  simp only [down_map, ← via_steer askLow, down_via, PMF.map_comp]
  generalize points r pk.A mu (digits w aw sh) = y
  exact written new X y fun X' => (fixed (look (fun y => g (.inr y)) X') (pickOffset r call pk.A mu (digits w aw sh))).map
    fun p => ((mu, w, p), c + 1, X')
theorem quiet_eq (s r pk T) (u : Use) (hu : ∀ no i m aw sh, u ≠ .commit no i m aw sh) (t : Attempts) (X : Cover) :
    fixed G (late C (mode new) s r pk T u (t, X)) =
      (quiet C s r pk T u t).map (Option.map fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩, X)) := by
  have hm : mode new ≠ .split := by cases new <;> nofun
  have hs : Mode.sim ≠ .split := nofun
  cases u with
  | commit no i m aw sh => exact (hu _ _ _ _ _ rfl).elim
  | draw no =>
    show fixed G (simulate C r pk T (.draw no) (t, X)) =
      PMF.map _ (PMF.map _ (fixed _ (simulate C r pk T (.draw no) (t, blank))))
    simp only [simulate]; split_ifs
    · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_pure, PMF.pure_map]; rfl
  | block no a =>
    show fixed G (simulate C r pk T (.block no a) (t, X)) =
      PMF.map _ (PMF.map _ (fixed _ (simulate C r pk T (.block no a) (t, blank))))
    simp only [simulate]; split
    · split_ifs
      · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
      · simp only [fixed_pure, PMF.pure_map]; rfl
    · simp only [fixed_pure, PMF.pure_map]; rfl
  | test no i c =>
    show fixed G (simulate C r pk T (.test no i c) (t, X)) =
      PMF.map _ (PMF.map _ (fixed _ (simulate C r pk T (.test no i c) (t, blank))))
    simp only [simulate]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map, fixed_sample, PMF.map_comp, fixed_pure, PMF.pure_map] <;> rfl
  | release no i =>
    simp only [quiet, late, if_neg hm, if_neg hs]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨mu, w, _ | p, c, gv⟩ | _⟩ <;> dsimp only <;>
      (try split_ifs) <;> simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map] <;> rfl
def carry {β : Type} (t : Attempts) (X : Cover) : Option (β × Attempts × Cover) → Option (β × Attempts) × ℕ × Cover
  | some y => (some (y.1, y.2.1), y.2.1.mus.length, y.2.2)
  | none => (none, t.mus.length, X)
theorem tries_eq (s r pk T) (u : Use) (t : Attempts) (X : Cover) :
    Shared.Gauss.Core.Anew.down C.opens eCell new g (tries C s r pk T u t) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
  have calm (u : Use) (hu : ∀ no i m aw sh, u ≠ .commit no i m aw sh) : Shared.Gauss.Core.Anew.down C.opens eCell new g
      (Option.map (fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩)) <$> (sample (quiet C s r pk T u t) : Low W _)) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
    rw [down_map, down_sample, quiet_eq C new s r pk T u hu, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
  cases u with
  | draw no => exact calm _ nofun
  | block no a => exact calm _ nofun
  | test no i c => exact calm _ nofun
  | release no i => exact calm _ nofun
  | commit no i msg aw sh =>
    simp only [tries, late]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> dsimp only <;>
      try exact (PMF.pure_map (carry t X) none).symm
    by_cases h : t.mus.length < C.opens
    swap; · rw [if_neg h, if_neg h]; exact (PMF.pure_map (carry t X) none).symm
    rw [if_pos h, if_pos h]
    simp only [down_map, down_opening C new g r pk msg aw sh h, fixed_bind, fixed_sample, fixed_pure, fixed_digest, fixed_steer,
      PMF.map_bind, PMF.map_comp, PMF.pure_map]
    rfl
theorem code_eq (s) : code C (mode new) s = late C (mode new) s := by cases new <;> rfl
theorem host_eq (x : Ask) (σ : Pair × State) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (host C x (proj σ).1) (proj σ).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode new) σ.1) x σ.2)).map
        fun r => (r.1, proj r.2) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y =>
    simp only [host, reply, down_map, down_askLow, fixed_map, PMF.pure_map]
    rw [show fixed _ (read set y) = _ from fixed_peek _ set y]
    simp only [PMF.pure_map]; rfl
  | opens cls rho =>
    simp only [host, reply, down_pure, map_pure, fixed_pure, PMF.pure_map]
    cases named <;> rfl
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · simp only [host, reply, proj, down_pure, map_pure, fixed_pure, PMF.pure_map]
    · simp only [host, reply, proj, down_map, code_eq, tries_eq, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
theorem close_eq (o : Claim) (σ : Pair × State) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (close o (proj σ).1) (proj σ).2).map Prod.fst =
      fixed (fun y => g (.inr y)) ((· && kept σ) <$> ending o σ.2) := by
  rw [close, down_map, down_via, fixed_map, ← via_ending o σ.2, fixed_read, PMF.map_comp, PMF.map_comp]; rfl
theorem chance_eq (T : Tools) (B : Inner) :
    (Redraw.game Out new C.opens eCell).chance ((layer begin (host C) close).run B) = (core C (mode new) true).chance B := by
  refine chance_proj T proj (fun G => ?_) (host_eq C new) (close_eq C new) B
  refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (PMF.map_bind ..).symm)
  refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  exact congrArg keyLaw.bind (funext fun s => (PMF.pure_map (fun y : Mat × Pair × State => (y.1, proj y.2)) (A, s, State.start A (image A s))).symm)
end Moulin.Proof.Lines.Chain.SetAt
