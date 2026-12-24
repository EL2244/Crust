import Moulin.Proof.Chain.SetLayer
import MoulinMajority.Proof.Reduction.SetCell
open Common.Hop Shared.Gauss.Core.Anew
noncomputable section
namespace MoulinMajority.Reduction.SetAt
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.SetAt MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open Common (Nothing)
open Shared.Gauss.Core.Anew (Low askLow down look fixed_peek fixed_sample down_askLow)
attribute [local irreducible] least moved first
variable (C : Caps)

def listed (r : Row) (A : Mat) (mu : Bytes) (Wq : Vec 6 Fq) : PMF (List Bytes × W) :=
  (unif W).map fun w => ((List.finRange 16).map (points r A mu (enc' 14 (w + Wq))), w)
def opening (r : Row) (pk : PK) (msg : Bytes) (Wq : Vec 6 Fq) : Low W (Bytes × W × Option Pick) :=
  digest askLow pk msg >>= fun mu => .ask (.inl (.set (listed r pk.A mu Wq))) fun z =>
    (fun p => (mu, z.elim 0 Prod.snd, p)) <$> pickOffset r askLow pk.A mu (enc' 14 (z.elim 0 Prod.snd + Wq))
def quiet (s : Pair) (r : Row) (pk : PK) (T : W) (u : Use) (t : Attempts) : PMF (Option (u.Value × List (ℕ × (Fin 4 → Attempt)))) :=
  (fixed (fun _ => 0) (late C .sim s r pk T u (t, blank))).map (Option.map fun y => (y.1, y.2.1.blocks))
def tries (s : Pair) (r : Row) (pk : PK) (T : W) : (u : Use) → Attempts → Low W (Option (u.Value × Attempts))
  | .commit no i msg Wq, t => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then (fun x => some (x.2.1,
        { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) <$> opening r pk msg Wq
      else pure none
    | _ => pure none
  | u, t => Option.map (fun y => (y.1, ⟨y.2, t.mus⟩)) <$> sample (quiet C s r pk T u t)
def host : (x : Ask) → Pair × State → Low W (x.Reply × Pair × State)
  | .hashCall y, σ => (·, σ) <$> askLow y
  | .publish cls rho, σ =>
    pure (if σ.2.named = none then (some σ.2.T, σ.1, { σ.2 with named := some (cls, rho) }) else (none, σ))
  | .use u, σ => match σ.2.named with
    | some (cls, rho) => (fun | some x => (some x.1, σ.1, { σ.2 with tries := x.2 }) | none => (none, σ)) <$>
        tries C σ.1 cls.row (σ.2.pk rho) σ.2.T u σ.2.tries
    | none => pure (none, σ)

variable {G : Bytes → Out}
attribute [local irreducible] pickOffset digest
theorem room (r A mu Wq) (x : Bytes) : ((listed r A mu Wq).map fun z => x ∈ z.1) True ≤ .ofReal eCell := by
  refine le_trans (le_of_eq ?_) (Cell.cells r A mu Wq x)
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, Shared.Gauss.Numbers.chance]
  refine congrArg _ (Set.ext fun w => ?_)
  simp only [Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, List.mem_map, List.mem_finRange, true_and,
    Set.mem_ofPred_eq]

variable (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem down_opening (r pk msg Wq) {c : ℕ} (hc : c < C.opens) (X : Cover) :
    Shared.Gauss.Core.Anew.down C.opens eCell new g (opening r pk msg Wq) (c, X) =
      (fixed (look (fun y => g (.inr y)) X) (digest call pk msg)).bind fun mu => (unif W).bind fun w =>
        (unif (Fin 16 → Out)).bind fun o => let X' := if mode new = .set then X.put (points r pk.A mu (enc' 14 (w + Wq))) o else X
          (fixed (look (fun y => g (.inr y)) X') (pickOffset r call pk.A mu (enc' 14 (w + Wq)))).map fun p => ((mu, w, p), c + 1, X') := by
  rw [opening, Shared.Gauss.Core.Anew.down_bind, ← Listed.via_digest, down_via, PMF.bind_map]
  refine congrArg _ (funext fun mu => ?_)
  refine (down_set _ _ _ _ ⟨hc, room r pk.A mu Wq⟩ _).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_)))
  dsimp only [comp, Option.elim]
  simp only [down_map, ← via_steer askLow, down_via, PMF.map_comp]
  generalize points r pk.A mu (enc' 14 (w + Wq)) = y
  exact written new X y fun X' => (fixed (look (fun y => g (.inr y)) X') (pickOffset r call pk.A mu (enc' 14 (w + Wq)))).map
    fun p => ((mu, w, p), c + 1, X')
theorem quiet_eq (s r pk T) (u : Use) (hu : ∀ no i m Wq, u ≠ .commit no i m Wq) (t : Attempts) (X : Cover) :
    fixed G (late C (mode new) s r pk T u (t, X)) =
      (quiet C s r pk T u t).map (Option.map fun y => (y.1, ⟨y.2, t.mus⟩, X)) := by
  have hm : mode new ≠ .split := by cases new <;> nofun
  have hs : Mode.sim ≠ .split := nofun
  cases u with
  | commit no i m Wq => exact (hu _ _ _ _ rfl).elim
  | block no a =>
    show fixed G (simulate C r pk T (.block no a) (t, X)) =
      PMF.map _ (PMF.map _ (fixed _ (simulate C r pk T (.block no a) (t, blank))))
    simp only [simulate]; split_ifs
    · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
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
theorem tries_eq (s r pk T) (u : Use) (t : Attempts) (X : Cover) :
    Shared.Gauss.Core.Anew.down C.opens eCell new g (tries C s r pk T u t) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
  have calm (u : Use) (hu : ∀ no i m Wq, u ≠ .commit no i m Wq) : Shared.Gauss.Core.Anew.down C.opens eCell new g
      (Option.map (fun y => (y.1, ⟨y.2, t.mus⟩)) <$> (sample (quiet C s r pk T u t) : Low W _)) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
    rw [down_map, down_sample, quiet_eq C new s r pk T u hu, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
  cases u with
  | block no a => exact calm _ nofun
  | test no i c => exact calm _ nofun
  | release no i => exact calm _ nofun
  | commit no i msg Wq =>
    simp only [tries, late]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> dsimp only <;>
      try exact (PMF.pure_map (carry t X) none).symm
    by_cases h : t.mus.length < C.opens
    swap; · rw [if_neg h, if_neg h]; exact (PMF.pure_map (carry t X) none).symm
    rw [if_pos h, if_pos h]
    simp only [down_map, down_opening C new g r pk msg Wq h, fixed_bind, fixed_sample, fixed_pure, fixed_digest, fixed_steer,
      PMF.map_bind, PMF.map_comp, PMF.pure_map]
    rfl
theorem code_eq (s) : code C (mode new) s = late C (mode new) s := by cases new <;> rfl
theorem host_eq (x : Ask) (σ : Pair × State) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (host C x (proj σ).1) (proj σ).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode new) σ.1) x σ.2)).map
        fun r => (r.1, proj r.2) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | hashCall y =>
    simp only [host, reply, down_map, down_askLow, fixed_map, PMF.pure_map]
    rw [show fixed _ (Chain.read set y) = _ from fixed_peek _ set y]
    simp only [PMF.pure_map]; rfl
  | publish cls rho =>
    simp only [host, reply, down_pure, map_pure, fixed_pure, PMF.pure_map]
    cases named <;> rfl
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · simp only [host, reply, proj, down_pure, map_pure, fixed_pure, PMF.pure_map]
    · simp only [host, reply, proj, down_map, code_eq, tries_eq, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
theorem chance_eq (T : Tools) (B : Inner) :
    (Redraw.game Out new C.opens eCell).chance ((layer begin (host C) close).run B) = (core C (mode new) true).chance B := by
  refine chance_proj T proj (fun G => ?_) (host_eq C new) (close_eq C new) B
  refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (PMF.map_bind ..).symm)
  refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  exact congrArg keyLaw.bind (funext fun s => (PMF.pure_map (fun y : Mat × Pair × State => (y.1, proj y.2)) (A, s, State.start A (image A s))).symm)
end MoulinMajority.Reduction.SetAt
