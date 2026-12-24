import Graupel.Flat.Tamper.Proof.AgreeRun
import Graupel.Flat.Tamper.Proof.AgreeStages
open Common.Hop
/-! # Flat Graupel after a choice and a change: from uniform pads to sums over the honest signers -/
noncomputable section
namespace Graupel.Flat.Tamper.Agreeing
open Classical Function Common
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Up (avg_under first_under first_on val_call val_route law_side val_lost compare' fix_comp beside)
open Graupel.Tamper (Change Named Short Only)
open Graupel.Flat.Agree Stages
open Graupel.Flat.Agree.Ground hiding val first
open Keygen (fill blank)
open scoped ENNReal
variable {E : Evaluator} (D : Drawing) (G : Ground E)

def first := (Ground.padded G.C).under (middle D G.F G.T G.C) G.g
def below := (Ground.drawn G.g).under (holders D G.F G.T G.C) G.top
def second := (below D G).under (toSums D G.F G.C) G.own
/-- The states of both games, in the stage (u, b). -/
def one (u : Option Unit) (b : Option Bool) (s : Left E) : (first D G).σ := ((u, b, s.1), s.2)
def two (u : Option Unit) (b : Option Bool) (s : Right) : (second D G).σ := ((u, b.map fun _ => true, s.1), (u, b, s.2.1), s.2.2)
variable {D G}
theorem one_step {u b x} (h : Open Op.isOra u b x) (s F) :
    avg ((first D G).host (.inl (.inl x)) (one D G u b s)) F = avg (G.HL x s) fun r => F (r.1, one D G u b r.2) := under_step h ..
theorem two_step {u b x} (h : Open Op.isOra u b x) (s F) :
    avg ((second D G).host (.inl (.inl x)) (two D G u b s)) F = avg (G.HR x s) fun r => F (r.1, two D G u b r.2) := by
  have only : u.isNone ∧ b.isSome ∨ Only Sums.Call.isOra (imitating G.F G.C x s.1) := by
    by_cases o : x.isOra
    swap; · exact .inl ⟨h.1.resolve_right o, h.2.resolve_right o⟩
    rcases x with (z | c) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases o
    · exact .inr ⟨rfl, fun _ => trivial⟩
    · refine .inr (Only.map _ ?_)
      unfold cell
      rw [← Commit.read_via]
      exact only_side _
  refine (avg_under ..).trans (Eq.trans ?_ (avg_under ..).symm)
  refine (congrArg (val _ _ · _) (if_pos h.1)).trans ((val_map ..).trans ?_)
  refine (congrArg (fun p => val _ _ (Prog.via IdealKeygen.widen p) _) (if_pos
    (show (b.map fun _ => true).isSome ∨ x.isOra by simpa using h.2))).trans ((congrArg (val _ _ · _) (Common.via_map ..)).trans ((val_map ..).trans ?_))
  exact val_wide _ _ only ..

/-! ## The change and the choice -/
variable (d : Dealt) (x : Change) (c : D.X)
abbrev moved : Dealt := moveDealt G.C x (G.top (.inr (place x G.F.name d.table))) d
theorem one_change (s m F) : avg ((first D G).host (.inl (.inr x)) (one D G none none ((d, s), m))) F =
    F ((), one D G none (some (decide (Short (x.moved d.κ)))) ((moved (G := G) d x, s), m)) :=
  (under_change ..).trans ((val_map ..).trans ((val_ask ..).trans ((avg_pure ..).trans (val_ret ..))))
theorem two_change (l t r F) : avg ((second D G).host (.inl (.inr x)) (two D G none none (l, (d, t), r))) F =
    F ((), two D G none (some (decide (Short (x.moved d.κ)))) (l, (moved (G := G) d x, t), r)) := by
  refine (avg_under ..).trans ((val_ask ..).trans ((under_change ..).trans ?_))
  exact (val_map ..).trans ((val_ask ..).trans ((avg_pure ..).trans ((val_ret ..).trans (val_ret ..))))
theorem one_choice (s m F) : avg ((first D G).host (.inr c) (one D G (some ()) none ((d, s), m))) F =
    avg (D.draw c d.κ) fun y => F (some y.1, one D G none none ((putDealt y d, s), m)) :=
  (under_choice ..).trans ((val_map ..).trans (val_sample ..))
theorem two_choice (l t r F) : avg ((second D G).host (.inr c) (two D G (some ()) none (l, (d, t), r))) F =
    avg (D.draw c d.κ) fun y => F (some y.1, two D G none none (l, (putDealt y d, t), r)) := by
  refine (avg_under ..).trans ((val_ask ..).trans ((under_choice ..).trans ?_))
  exact (val_map ..).trans ((val_sample ..).trans (congrArg _ (funext fun y => val_ret ..)))

/-! ## The three stages -/
theorem one_after (b p s) : val (first D G).host (first D G).fin p (one D G none (some b) s) =
    val G.HL (fun a s => if b then (leftBox G.F G.T G.C G.g).fin a s else 0) (Graupel.Tamper.erase (IdealKeygen.erase p)) s := by
  refine val_after (one D G none (some b)) (fun x s F => one_step ⟨.inl rfl, .inl rfl⟩ s F)
    (fun _ _ _ => (avg_under ..).trans (val_ret ..)) (fun _ _ _ => (avg_under ..).trans (val_ret ..)) (fun a s => ?_) p s
  refine (val_map ..).trans ?_
  cases b
  swap; · rfl
  refine val_lost (fun _ => True) (fun _ _ _ _ _ => trivial) (fun a t _ => ?_) _ _ trivial
  exact (Up.fin_on ..).trans (PMF.pure_apply_of_ne _ _ nofun)
theorem two_after (p s) : val (second D G).host (second D G).fin p (two D G none (some true) s) =
    val G.HR (rightBox G.F G.T G.C G.g).fin (Graupel.Tamper.erase (IdealKeygen.erase p)) s := by
  refine val_after (two D G none (some true)) (fun x s F => two_step ⟨.inl rfl, .inl rfl⟩ s F)
    (fun _ _ _ => (avg_under ..).trans (val_ret ..)) (fun _ _ _ => (avg_under ..).trans (val_ret ..)) (fun a s => ?_) p s
  exact (val_ret ..).trans ((val_map ..).trans (Eq.symm (by exact val_ret ..)))
theorem one_lost {u} (a s) : (first D G).fin a (one D G u none s) = 0 :=
  (val_ret ..).trans ((Up.fin_on ..).trans (PMF.pure_apply_of_ne _ _ nofun))
theorem ora_le {u b x} (o : Op.isOra x) (d : Dealt) (F F') (le : ∀ r, Exact G.F G.top x r →
    F (r, one D G u b (left { G with d := d } start)) ≤ F' (r, two D G u b (right { G with d := d } start))) :
    avg ((first D G).host (.inl (.inl x)) (one D G u b (left { G with d := d } start))) F ≤
      avg ((second D G).host (.inl (.inl x)) (two D G u b (right { G with d := d } start))) F' := by
  rw [one_step ⟨.inr o, .inr o⟩, two_step ⟨.inr o, .inr o⟩]
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases o
  refine sim_ora (G := { G with d := d }) z _ _ fun r w e => ?_
  have same : w = start := by rcases z with z | z; exacts [e.2, e]
  exact same ▸ le r e.exact.1
theorem changes_le (d : Dealt) (t : Table) (same : t.toTable = d.table.toTable ∧ t.zMatrix = d.table.zMatrix) (p)
    (h : Changes G.F G.T G.N G.C G.top t (IdealKeygen.erase p)) :
    val (first D G).host (first D G).fin p (one D G none none (left { G with d := d } start)) ≤
      val (second D G).host (second D G).fin p (two D G none none (right { G with d := d } start)) := by
  induction p with
  | ret a => exact (val_ret ..).trans_le ((one_lost ..).trans_le zero_le)
  | draw q k ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b)).trans_eq (val_draw ..).symm)
  | ask y k ih =>
    rw [val_ask, val_ask]
    rcases y with (x | x) | c
    · exact ora_le h.1 d _ _ fun r e => ih r (h.2 r e)
    · refine (one_change ..).trans_le (le_of_le_of_eq ?_ (two_change ..).symm)
      cases pass : decide (Short (x.moved d.κ))
      · refine (one_after ..).trans_le (le_of_eq_of_le ?_ zero_le)
        exact val_lost (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => rfl) _ _ trivial
      refine (one_after ..).trans_le (le_of_le_of_eq ?_ (two_after ..).symm)
      have e : changed x t (G.top (.inr (place x G.F.name t))) = (moved (G := G) d x).table := by
        obtain ⟨t, W, M⟩ := t
        obtain ⟨rfl, rfl⟩ := same
        rfl
      obtain ⟨follows, quiet⟩ := h
      rw [e] at follows
      exact Handle.run_le { G with d := moved d x } _ _ start inv_start follows quiet nofun
    · exact (avg_under ..).trans_le ((val_ret ..).trans_le ((ih _ h).trans_eq ((avg_under ..).trans (val_ret ..)).symm))
theorem chooses_le (d : Dealt) (p) (h : Chooses D G.F G.T G.N G.C G.top (blank d.table) p) :
    val (first D G).host (first D G).fin p (one D G (some ()) none (left { G with d := d } start)) ≤
      val (second D G).host (second D G).fin p (two D G (some ()) none (right { G with d := d } start)) := by
  induction p with
  | ret a => exact (val_ret ..).trans_le ((one_lost ..).trans_le zero_le)
  | draw q k ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b)).trans_eq (val_draw ..).symm)
  | ask y k ih =>
    rw [val_ask, val_ask]
    rcases y with (x | x) | c
    · exact ora_le h.1 d _ _ fun r e => ih r (h.2 r e)
    · exact h.elim
    · refine (one_choice ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) (two_choice ..).symm)
      exact changes_le (putDealt y d) (fill y.1 (blank d.table)) ⟨rfl, rfl⟩ _ (h y.1)

/-! ## The whole run -/
theorem one_first (F) : avg (first D G).first F = avg (leftBox G.F G.T G.C G.g).first fun y =>
    F (Prod.map blank id y.1, one D G (some ()) none y.2) := by
  refine (first_under ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (first_under ..).symm)
  exact (val_map ..).trans (val_map ..)
theorem two_first (F) : avg (second D G).first F = avg (rightBox G.F G.T G.C G.g).first fun y =>
    F (Prod.map blank id y.1, two D G (some ()) none y.2) := by
  refine (first_under ..).trans ((first_under ..).trans (Eq.trans (congrArg _ (funext fun y => ?_))
    ((first_under ..).trans (first_under ..)).symm))
  refine (val_map ..).trans ((val_map ..).trans (congrArg (val _ · _ _) (funext₂ fun r t => ?_)))
  exact (val_ret ..).trans (Eq.symm (by exact val_ret ..))
theorem worth_le (B) (h : Obeys D G.F G.T G.N G.C B) : (first D G).worth B ≤ (second D G).worth B := by
  refine (one_first _).trans_le ((G.left_first _).trans_le (le_of_le_of_eq ?_ ((two_first _).trans (G.right_first _)).symm))
  exact avg_le_avg fun d _ => chooses_le d _ (h _ (blank d.table, d.z))
end Agreeing
open Common Graupel.Proof Graupel.Flat.Agree Graupel.Flat.Agree.Ground Agreeing in
theorem agrees_holds : Agrees := fun D E F T N C B _ obeys => by
  have := cells_countable
  rw [← chance_comp, ← chance_comp, ← chance_comp]
  let P := leftPart F T C; let P' := rightPart F T C
  refine Up.compare' (Γ := (middle D F T C).comp _) (Γ' := (toSums D F C).comp ((holders D F T C).comp _))
    ⟨P.e, P.m, P.inj, P.law⟩ ⟨P'.e, P'.m, P'.inj, P'.law⟩ B B fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  obtain ⟨y, -⟩ := (leftBox F T C g).first.support_nonempty
  convert worth_le (G := ⟨F, T, N, C, g, y.2.1.1⟩) B obeys using 2
  · exact (Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (congrArg _ (none _)))
  · exact (Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (Up.fix_comp ..))
end Graupel.Flat.Tamper
