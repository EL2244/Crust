import Graupel.Moves.Proof.SumCount
import Graupel.Moves.Proof.SumFresh
import Graupel.Moves.Proof.SumKnown
/-! # Across resharing under adaptive corruption: the rules over the box lie between the real sums and the ideal signer -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Nothing)
open Graupel.Tamper (above)
open Graupel.Proof.Up (still fixed_still)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (serve_le signer)
open Graupel.Falls.Sums.Offset (tail stages_le val_route staying staying_move staying_choose)
open scoped ENNReal
attribute [local irreducible] each
variable {L : Line} {S : Source} (g : (z : Top) → z.Ans engine) {E : Evaluator} (rel : Bool) {κ : Up.Keys engine}

variable (E) in
/-- Each change that passes leaves the bounds on phases. -/
def Fine (κ : Up.Keys engine) : Prop := ∀ d : Change, d.passes κ → (Graupel.setup E 1 128 ∅).Exact (d.low κ)
variable (E κ) in
/-- The keys before and after the choice. -/
def Stage (b : Bool) (κ' : Up.Keys engine) : Prop := κ'.x' = κ.x' ∧ κ'.k.pk = κ'.table.pk ∧ if b then Fine E κ' else κ' = κ
/-- The record in which only corruptions took place, and the state in which no sum was asked for. -/
abbrev waiting (C : L.Place → Finset Party) : Deal.Record L := { Deal.Record.start with fallen := C }
abbrev only {Y : Type} (r : Deal.Record L) : Tries L Y := { Tries.start with deal := r }
theorem sound_only {Y T} {r : Deal.Record L} (few : ∀ c, #(r.fallen c) < L.t c) : Sound E T (only r : Tries L Y) :=
  ⟨few, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => rfl⟩
theorem tame {d : Change} (a : d.passes κ) : (Box.Call.change (L := L) (d.table (.above κ.table)) d.shares).Tame (ringElement κ.x') := fun z => by
  obtain ⟨v, short, e⟩ := (of_decide_eq_true a).2.2.2.2.1 z
  refine ⟨v, short, Eq.trans ?_ e⟩
  show _ = (zeroRow (d.table (.above κ.table)) z).1 + (zeroRow (d.table (.above κ.table)) z).2 * ringElement κ.x' - (0 + 0 + 0 * ringElement κ.x')
  ring
section
variable {key : RQ} {r : Deal.Record L} {m : Seat L} (a : r.Falls m) (A : Coins L) (st : Deal.Stock L) (D : Cells L)
theorem veil_change (T v u F) : val (withCoins (veilHost key (realBox E))) F (ask (.change T v)) (A, (none, r, st), D, u) =
    F () (A, (some T, r.dealt, st.changed v), D, u) := (val_veil ..).trans ((val_table ..).trans (val_pure ..))
theorem box_change (T v u F) : val (withCoins (flooded E key)) F (ask (.change T v)) (A, u, (none, r, st), D) =
    F () (A, u, (some T, r.dealt, st.changed v), D) := by
  refine (val_left ..).trans ((avg_under ..).trans ((val_map ..).trans ?_))
  exact (Up.val_call _ (Box.Call.change T v) ..).trans ((avg_under ..).trans (val_pure ..))
include a
theorem veil_fall (F) : val (withCoins (veilHost key (realBox E))) F (ask (.fall m)) (A, (none, r, st), D, [], fun _ => none) =
    F (st.share m, fun _ => none) (A, (none, r.fall m, st), D, [], fun _ => none) := by
  refine (val_veil ..).trans ?_
  simp only [toVeil, if_pos a]
  exact (val_map ..).trans ((val_left _ _ (Ask.corrupt m) ..).trans (avg_pure ..))
theorem box_fall (F) : val (withCoins (flooded E key)) F (ask (.fall m)) (A, (r.fallen, [], fun _ => none), (none, r, st), D) =
    F (st.share m, fun _ => none) (A, ((r.fall m).fallen, [], fun _ => none), (none, r.fall m, st), D) := by
  refine (val_left ..).trans ((avg_under ..).trans ((val_bind ..).trans ((Up.val_call ..).trans ((avg_under ..).trans ?_))))
  simp only [Box.host, if_pos a]
  exact (val_map ..).trans ((val_pure ..).trans ((val_map ..).trans ((val_sample ..).trans (avg_pure ..))))
end
variable (fine : ∀ c, ∀ y ∈ (S.draw c (above κ)).support, Fine E (After.put κ y)) (sized : ∀ c : L.Place, 0 < L.t c)

/-! ## The real side -/
theorem val_raise {α : Type} (F) (p : Prog _ (Two Nothing (Cell.Ans (L := L))) α) (u) :
    val (split (still g)) F (raise p) u = val (ground g) F p u :=
  val_route id (fun | .inl e => e.elim | .inr _ => fun _ _ => (Up.val_call ..).trans (Eq.symm (Up.val_call ..))) F p u
theorem real_after (ex : (Graupel.setup E 1 128 ∅).Exact κ) {r : Deal.Record L} (few : ∀ c, #(r.fallen c) < L.t c) (st D p) :
    tail (ground g) (fun b _ => indB b) (fun x (s : Up.Keys engine × Tries L (Vec 5 Fq) × Deal.Stock L × List Bytes) =>
        (fun r => (r.1, s.1, r.2)) <$> (plain E s.1).serve E (.above s.1.table) x s.2)
      (fun o s => Up.forges s.1.table (plain E s.1).up o (if rel then s.2.2.2 else s.2.1.mus)) p (κ, only r, st, []) (fun _ => none, D, ()) ≤
    tail (withCoins (veilHost (ringElement κ.x') (realBox E))) (fun b _ => indB b) (midHost g E) (midLast g rel) p
      (κ, only r, ⟨fun _ => none, fun _ => none, []⟩) (fun _ => none, (some (.above κ.table), r, st), D, [], fun _ => none) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun s u s' u' => ∃ t st fr T D W K T' l, s = (κ, t, st, fr) ∧ u = (T, D, ()) ∧ s' = (κ, t, ⟨W, K, fr⟩) ∧
    u' = (T', (some (.above κ.table), t.deal, st), D, l, W) ∧ Sound E (.above κ.table) t ∧ Core (· ∈ t.taken) t.deal.fallen T T' W K l) ?_ ?_
    _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, [], rfl, rfl, rfl, rfl, sound_only few, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun⟩
  · rintro x _ _ _ _ F F' ⟨t, st, fr, T, D, W, K, T', l, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
    exact step_all g ex x _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  · rintro o _ _ _ _ ⟨t, st, fr, T, D, W, K, T', l, rfl, rfl, rfl, rfl, -⟩
    exact (Up.val_yields (Up.yields_forges ((reads_plain g E κ).yields _ _) _ _ _)).trans_le (Eq.ge (val_pure ..))
include fine sized in
theorem real_le (pk : κ.k.pk = κ.table.pk) (st p) :
    tail (ground g) (fun b _ => indB b) (sums L E S rel).host (sums L E S rel).last p (.inl (false, κ, .start, st, []))
      (fun _ => none, fun _ => none, ()) ≤
    tail (withCoins (veilHost (ringElement κ.x') (realBox E))) (fun b _ => indB b) (mid L S g E rel κ).host (mid L S g E rel κ).last p
      (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
      (fun _ => none, (none, .start, st), fun _ => none, [], fun _ => none) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C, t = (κ', only (waiting C), st, []) ∧ u = (fun _ => none, fun _ => none, ()) ∧
    t' = (κ', only (waiting C), ⟨fun _ => none, fun _ => none, []⟩) ∧
    u' = (fun _ => none, (none, waiting C, st), fun _ => none, [], fun _ => none) ∧ (∀ c, #(C c) < L.t c) ∧ Stage E κ b κ')
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, fun _ => ∅, rfl, rfl, rfl, rfl, sized, rfl, pk, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, now⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, rfl, rfl, rfl, rfl, few, now⟩
    cases x
    case ora z =>
      refine ((val_map ..).trans (val_ora (E := E) (T := .above κ'.table) (c := plain E κ') (reads_plain g E κ') ..)).trans_le
        ((same _).trans_eq ?_)
      exact Eq.symm ((val_map ..).trans (val_ora (reads_boxed E g κ' _) ..))
    case fall m =>
      refine (val_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
      by_cases a : (waiting C).Falls m
      swap; · rw [no_fall _ a, no_fall _ a, val_pure, val_pure]; exact same _
      refine ((val_fall _ _ a _).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_ (Eq.symm ((val_fall _ _ a _).trans
        ((val_map ..).trans (veil_fall a ..)))))
      exact go _ _ _ _ _ ⟨κ', _, rfl, rfl, rfl, rfl, few_fall (r := waiting C) few a, now⟩
    all_goals exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
  · rintro c _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, -, pk', rfl⟩ go
    refine ((val_map ..).trans (val_sample ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact avg_le_avg fun y hy => go _ _ _ _ _ ⟨_, C, rfl, rfl, rfl, rfl, few, rfl, pk', fine c y hy⟩
  · rintro d _ _ _ _ p ⟨κ', C, rfl, rfl, rfl, rfl, few, same, -, ok⟩
    refine (val_pure ..).trans_le ?_
    by_cases a : d.passes κ'
    swap; · exact (if_neg a).trans_le zero_le
    refine (if_pos a).trans_le (le_of_le_of_eq ?_ (Eq.symm ((congrArg (val _ _ · _) (if_pos ⟨a, same ▸ tame a⟩)).trans
      ((val_map ..).trans ((veil_change ..).trans (if_pos rfl))))))
    rw [← same]
    exact real_after g rel (κ := d.low κ') (ok d a) (r := (waiting C).dealt) few _ _ p

/-! ## The simulated side -/
theorem staying_ora (z) (A : Coins L) (D s) :
    split (staying S g rel).host (.inl (.inl (.inl (.ora z)))) (A, D, .inl s) = .pure (g z, A, D, .inl s) := by
  have e : (staying S g rel).host (.inl (.inl (.ora z))) (.inl s) = .pure (g z, .inl s) := rfl
  exact (congrArg (PMF.map _) e).trans (PMF.pure_map ..)
theorem val_widen {α : Type} (F) (p : Below L α) (A D s) : val (split (staying S g rel).host) F (p.via After.widen) (A, D, .inr (true, s)) =
    val (split (signer g rel)) (fun a u => F a (u.1, u.2.1, .inr (true, u.2.2))) p (A, D, s) := by
  refine val_route (H := split (staying S g rel).host) (fun (u : Coins L × Cells L × _) => (u.1, u.2.1, .inr (true, u.2.2))) ?_ F p (A, D, s)
  rintro (x | z | z) F ⟨A, D, s⟩
  · refine (split_left ..).trans (Eq.trans ?_ (split_left ..).symm)
    exact (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans (avg_map ..)
  all_goals exact (Up.val_call ..).trans ((avg_map ..).trans (Eq.symm ((Up.val_call ..).trans (avg_map ..))))
theorem sim_after (pk : κ.k.pk = κ.table.pk) (ex : (Graupel.setup E 1 128 ∅).Exact κ) {r : Deal.Record L} (few : ∀ c, #(r.fallen c) < L.t c)
    (st T D p) : tail (withCoins (flooded E (ringElement κ.x'))) (fun b _ => indB b) (midHost g E) (midLast g rel) p
      (κ, only r, ⟨fun _ => none, fun _ => none, []⟩) (T, (r.fallen, [], fun _ => none), (some (.above κ.table), r, st), D) ≤
    tail (split (staying S g rel).host) (fun o u => (staying S g rel).fin o u.2.2)
      (fun x (s : Table × Tries L Falls.Sums.Own × Held L) =>
        ((fun r => (r.1, s.1, r.2)) <$> (calling E s.1).serve E s.1 x s.2).via After.widen) (fun o _ => pure o) p
      (.above κ.table, only r, ⟨st, [], fun _ => none, fun _ => none⟩) (T, D, .inr (true, (κ.k, engine.key κ.x), (.start, ()), .start)) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun a b a' b' => ∃ t φ K fr st l W m u s T D, a = (κ, t, ⟨W, K, fr⟩) ∧
    b = (T, (t.deal.fallen, l, W), (some (.above κ.table), t.deal, st), D) ∧ a' = (.above κ.table, t.put φ, ⟨st, l, W, m⟩) ∧
    b' = (T, D, .inr (true, (κ.k, engine.key κ.x), (u, ()), s)) ∧ Sound E (.above κ.table) t ∧ Tied κ t φ K fr m u s) ?_ ?_
    _ _ _ _ _ ⟨_, fun _ => (none, 0), _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, sound_only few, .start r⟩
  · rintro x _ _ _ _ F F' ⟨t, φ, K, fr, st, l, W, m, u, s, T, D, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ ((val_widen ..).trans (val_map ..)).symm)
    exact known_all g rel ex pk x _ _ _ _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  rintro o _ _ _ _ ⟨t, φ, K, fr, st, l, W, m, u, s, T, D, rfl, rfl, rfl, rfl, -, c⟩
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
  show _ ≤ ((Signer.sign caps engine rel).fix g).fin o ((κ.k, engine.key κ.x), (u, ()), s)
  refine le_of_le_of_eq ?_ ((Up.fin_on ..).trans ((Hops.Tool.Hyb.avg_ind _).symm.trans ((fixed_still ..).trans
    (Up.val_yields (Sign.yields_forges _ _ _ _ (v := Up.hashOf g) fun _ => (Up.reads_still (g := g)).yields _ _ _))))).symm
  rw [pk]
  cases rel
  · exact (congrArg (fun l => indB (Sign.forgesOf _ _ o l)) c.mus).ge
  · rcases o with _ | o
    · exact le_rfl
    simp only [Sign.forgesOf, Option.elim, if_true, indB, decide_eq_true_eq]
    split_ifs with a b
    exacts [le_rfl, (b ⟨a.1, fun q => a.2 (c.freed q)⟩).elim, zero_le, le_rfl]
include fine sized in
theorem sim_le (pk : κ.k.pk = κ.table.pk) (st p) :
    tail (withCoins (flooded E (ringElement κ.x'))) (fun b _ => indB b) (mid L S g E rel κ).host (mid L S g E rel κ).last p
      (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
      (fun _ => none, (fun _ => ∅, [], fun _ => none), (none, .start, st), fun _ => none) ≤
    tail (split (staying S g rel).host) (fun o u => (staying S g rel).fin o u.2.2) (toSign L E S).host (toSign L E S).last p
      (.inl (false, fill 0 (.above κ.table), .start, ⟨st, [], fun _ => none, fun _ => none⟩))
      (fun _ => none, fun _ => none, .inl (false, κ)) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C, t = (κ', only (waiting C), ⟨fun _ => none, fun _ => none, []⟩) ∧
    u = (fun _ => none, (C, [], fun _ => none), (none, waiting C, st), fun _ => none) ∧
    t' = (if b then .above κ'.table else fill 0 (.above κ'.table), only (waiting C), ⟨st, [], fun _ => none, fun _ => none⟩) ∧
    u' = (fun _ => none, fun _ => none, .inl (b, κ')) ∧ (∀ c, #(C c) < L.t c) ∧ Stage E κ b κ')
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, fun _ => ∅, rfl, rfl, rfl, rfl, sized, rfl, pk, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, now⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, rfl, rfl, rfl, rfl, few, now⟩
    cases x
    case ora z =>
      refine ((val_map ..).trans (val_ora (reads_boxed E g κ' _) ..)).trans_le ((same _).trans_eq (Eq.symm ?_))
      exact (val_ask ..).trans ((congrArg (avg · _) (staying_ora g rel z ..)).trans ((avg_pure ..).trans (val_ret ..)))
    case fall m =>
      refine (val_map ..).trans_le ?_
      simp only [Call.isEarly, if_true]
      by_cases a : (waiting C).Falls m
      swap
      · rw [no_fall _ a, no_fall _ a]; exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
      refine ((val_fall _ _ a _).trans ((val_map ..).trans (box_fall a ..))).trans_le ?_
      rw [Code.serve, if_pos a]
      refine le_of_le_of_eq ?_ (Eq.symm ((val_draw ..).trans ((avg_pure ..).trans (val_ret ..))))
      exact go _ _ _ _ _ ⟨κ', _, rfl, rfl, rfl, rfl, few_fall (r := waiting C) few a, now⟩
    all_goals exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
  · rintro c _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, -, pk', rfl⟩ go
    refine ((val_map ..).trans (val_sample ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (split_left ..)).symm)
    refine le_of_le_of_eq (avg_le_avg fun y hy => ?_) ((congrArg (avg · _) (staying_choose g rel ..)).trans (avg_map ..)).symm
    exact go y.1 _ _ _ _ ⟨After.put κ' y, C, rfl, rfl, rfl, rfl, few, rfl, pk', fine c y hy⟩
  · rintro d _ _ _ _ p ⟨κ', C, rfl, rfl, rfl, rfl, few, same, pk', ok⟩
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((split_left (staying S g rel).host (.inl (.inr d.shift)) ..).trans
      ((congrArg (avg · _) (staying_move g rel ..)).trans ((avg_pure ..).trans (if_pos rfl))))).symm
    by_cases a : d.passes κ'
    swap; · exact ((congrArg (val _ _ · _) (if_neg fun c => a c.1)).trans (val_pure ..)).trans_le zero_le
    refine ((congrArg (val _ _ · _) (if_pos ⟨a, same ▸ tame a⟩)).trans ((val_map ..).trans ((box_change ..).trans (if_pos rfl)))).trans_le ?_
    have e : Tamper.shifted d.shift (κ'.k, seedOf κ'.x) = ((d.low κ').k, engine.key (d.low κ').x) :=
      congrArg (Prod.mk (d.gamma.move κ'.k)) (Tamper.seedOf_add κ'.x d.seed).symm
    rw [e, ← same]
    exact sim_after g rel (κ := d.low κ') pk' (ok d a) (r := (waiting C).dealt) few _ _ _ p
end Graupel.Reshare.Moves.Sums
