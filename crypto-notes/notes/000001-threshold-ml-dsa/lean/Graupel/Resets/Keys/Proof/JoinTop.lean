import Graupel.Resets.Keys.Proof.JoinAfter
/-! # Under copies, after influenced keys: padded messages are formed from sums -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law run_forges seen fixed_raise lowT low_eq start_table)
open Graupel.Falls.Wide.Scene (Low)
open Graupel.Resets.Wide (Setting Memory Dealt Scene Store Top table imitating ownT own_eq dealing)
open Graupel.Resets.Wide.Scene (Left store fell)
open Graupel.Adaptive.After (rest rest_kept rest_under rest_widen sim_widen lawWith_widen staged_val sums_host earlySums)
open Graupel.Proof.Up (beside)
open Graupel.Adaptive (shares)
open Graupel.Tamper (above)
open scoped ENNReal
namespace Join
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (g : (z : Table') → z.Ans)
  (junk : Bytes → Digest)

attribute [local irreducible] rest in
/-- The order on the last stages. -/
theorem moved_le (G : Scene E) (r p) : let L := bottom.under (leftLayer rel G.F G.n G.N G.C) (seen G.g G.junk)
    let M := (sums S E G.n rel).fix (lowT G.g)
    val L.host L.fin p ((G.dealt, .start, leftAt r), ()) ≤ rest (σ := Setting E × Memory E × Store E) (beside (ownT G.g) M.host) M.fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> (imitating s.1).serve s.1 x s.2).via Adaptive.After.widen) (fun a _ => pure (id a)) p
      (G.P, .start, store) (.inr (true, G.κ, fell G.C)) := by
  intro L M
  have late (x t) : M.host (.inl (.inl x)) (.inr (true, G.κ, t)) = (G.sums x t).map fun r => (r.1, .inr (true, G.κ, r.2)) :=
    (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans
      ((congrArg _ (sums_host rel G.g G.toScene (low_eq _).symm x t)).trans (PMF.map_comp ..)))
  refine (left_after G rel p _ _).trans ((scene_le G rel p (inv_at G r)).trans ?_)
  rw [Wide.Scene.right, ← own_eq]
  refine le_trans (le_of_eq ?_) (rest_widen (μ := M.σ) (fun t => .inr (true, G.κ, t)) late (ownT G.g) M.fin
    (fun x (s : Setting E × Memory E × Store E) => (fun r => (r.1, s.1, r.2)) <$> (imitating s.1).serve s.1 x s.2) p
    (G.P, .start, store) (fell G.C))
  refine Eq.trans ?_ (rest_kept _ _ (fun (P : Setting E) => (imitating P).serve P) (fun _ a _ => pure a) G.P p _ _).symm
  refine congrArg (rest _ · _ _ _ _ _) (funext₂ fun o t => ?_)
  have e : fixed G.low _ = _ := run_forges G.low_top G.κ.1.table o (if rel then t.2 else t.1.mus)
  rw [← low_eq] at e
  refine Eq.symm ((show M.fin o (.inr (true, G.κ, t)) = ((Sums.sums E G.n rel).fix (lowT G.g)).fin o (G.κ, t) from rfl).trans
    ((Up.fin_on ..).trans ?_))
  exact (congrArg (· true) e).trans ((avg_true _).symm.trans (avg_pure ..))
/-- The scene for the dealt keys κ. -/
abbrev scene (κ : Dealt) : Scene E := ⟨⟨F, n, N, (κ.keys, κ.share), g, junk⟩, C, κ.K⟩
theorem early_host (G : Falls.Wide.Scene E) (b x t) : ((sums S E G.n rel).fix (lowT G.g)).host (.inl (.inl x)) (.inl (b, G.κ, t)) =
    (earlySums G x t).map fun r => (r.1, .inl (b, G.κ, r.2)) := by
  refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
  unfold earlySums; dsimp only; split_ifs
  · exact (congrArg _ (sums_host rel G.g G (low_eq _).symm x t)).trans (PMF.map_comp ..)
  · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
attribute [local irreducible] Tamper.Change.passes each rest in
/-- The order from states before the change. The table T on the right has the halves c0 of the keys once the choice is made. -/
theorem run_le (p) (b : Bool) (κ r T) (e1 : ∀ y, fill y T = fill y (.above κ.keys.table)) (e2 : b → T = .above κ.keys.table) :
    let L := bottom.under (idealPads S F n N C rel) (seen g junk)
    let M := ((sums S E n rel).fix (lowT g)).under (imitate S F n N C) (ownT g)
    val L.host L.fin p (.inl (b, κ, .start, leftAt r), ()) ≤
      val M.host M.fin p (.inl (b, (T, κ.K), .start, store), .inl (b, (κ.keys, κ.share), fell C)) := by
  let G := scene F n N C g junk
  let M := (sums S E n rel).fix (lowT g)
  let Pre (b : Bool) (t : Dealt × Memory E × Left E) (t' : (Table × (Party × Party → Key)) × Memory E × Store E) (w : Unit × M.σ) :=
    ∃ κ r T, t = (κ, .start, leftAt r) ∧ t' = ((T, κ.K), .start, store) ∧ w.2 = .inl (b, (κ.keys, κ.share), fell C) ∧
      (∀ y, fill y T = fill y (.above κ.keys.table)) ∧ (b → T = .above κ.keys.table)
  let j := simJudge (beside (seen g junk) bottom.host) (beside (ownT g) M.host)
  refine staged_val bottom (seen g junk) M (ownT g) Pre (fun _ => rfl) ?_ ?_ ?_ p b _ _ () _ ⟨κ, r, T, rfl, rfl, rfl, e1, e2⟩
  · rintro b x _ _ ⟨⟨⟩, _⟩ ⟨κ, r, T, rfl, rfl, ⟨⟩, e1, e2⟩
    refine j.mapL (sim_widen (μ := M.σ) (fun t => .inl (b, (κ.keys, κ.share), t)) (early_host S rel (G κ).toScene b) (ownT g)
      (Judge.mapR _ (early_step (G κ) ⟨⟨F, n, N, T⟩, C, κ.K⟩ x r (fell C))
        (post := fun (a : _ × Memory E × Left E) (a' : _ × (Table × (Party × Party → Key)) × Memory E × Store E) (w : Unit × Low) =>
          a.1 = a'.1 ∧ (∃ r, a.2 = (.start, leftAt r)) ∧ a'.2 = ((T, κ.K), .start, store) ∧ w.2 = fell C)
        fun _ _ _ ⟨u, a1, a2, a3⟩ => ⟨u, a1, congrArg _ a2, a3⟩)) ?_
    rintro a a' w ⟨_, e, u, ⟨r, a1⟩, a2, rfl⟩
    exact ⟨u, κ, r, T, congrArg _ a1, a2, e, e1, e2⟩
  · rintro c _ _ ⟨⟨⟩, _⟩ ⟨κ, r, T, rfl, rfl, ⟨⟩, e1, -⟩
    refine sim_of (S.draw c (above κ.keys)) (fun y => ((y.1, { κ with keys := put κ.keys y }, .start, leftAt r), ()))
      (fun y => ((y.1, (fill y.1 T, κ.K), .start, store), .inl (true, (put κ.keys y, κ.share), fell C))) rfl ?_
      fun y => ⟨rfl, _, r, _, rfl, rfl, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
    have e : M.host (.inr c) (.inl (false, (κ.keys, κ.share), fell C)) =
      (S.draw c (above κ.keys)).map fun y => (some y.1, .inl (true, (put κ.keys y, κ.share), fell C)) := rfl
    exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
  · rintro d _ _ ⟨⟨⟩, _⟩ ⟨κ, r, _, rfl, rfl, ⟨⟩, -, e2⟩
    obtain rfl := e2 rfl
    let h := handle F n N d (d.table (.above κ.keys.table)); let κ' := moved C d κ
    let G' := scene (named F h) n N C g junk κ'
    refine sim_of (.pure ()) (fun _ => ((d.passes κ.keys, h, κ', .start, leftAt r), ()))
      (fun _ => ((true, G'.P, .start, store), .inr (d.passes κ.keys, G'.κ, fell C))) (Eq.symm (PMF.pure_map ..)) ?_
      fun _ u => ⟨rfl, fun p => ?_⟩
    · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
    have u : d.passes κ.keys = true := u
    dsimp only; rw [u]
    exact ((rest_kept (σ := Dealt × Memory E × Left E) _ _ (fun h => (leftLayer rel (named F h) n N C).host)
      (fun h => (leftLayer rel (named F h) n N C).last) h p _ ()).trans
      (rest_under bottom (leftLayer rel (named F h) n N C) ..)).trans_le (moved_le S rel G' r p)
theorem worth_joined (hC : #C < n) (B) : (Game.fix (idealPads S F n N C rel) (seen g junk)).worth B ≤
    (((sums S E n rel).fix (lowT g)).under (imitate S F n N C) (ownT g)).worth B := by
  let G := scene F n N C g junk
  let M := (sums S E n rel).fix (lowT g)
  let top (z : Top) := g (.top z)
  have e (κ) : (Game.fix (idealPads S F n N C rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ =>
      (unif _).bind fun a => (unif _).bind fun K => let κ' : Dealt := ⟨κ, shares n (ringElement κ.x') a, K⟩
        .pure ((blank κ.table.toPublic, (κ'.handed C).2), .inl (false, κ', .start, leftAt (.start _))) :=
    (fixed_raise (G κ).toScene _).trans ((congrArg _ ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..))).trans
      (Wide.fixed_dealing n (G κ).toScene _))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), .start, [])) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans ((congrArg _ (raise_lower _)).trans (_root_.map_bind ..)))).trans
      (_root_.map_bind ..)))).trans ((fixed_bind ..).trans rfl)
  refine le_of_le_of_eq ?_ (Up.first_under M (imitate S F n N C) (ownT g) _).symm
  rw [Up.Fix.worth, e .some, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  let κ (K) : Dealt := ⟨k, shares n (ringElement k.x') a, K⟩
  have first := (lawWith_widen (μ := M.σ) (fun t => .inl (false, ((κ 0).keys, (κ 0).share), t)) (early_host S rel (G (κ 0)).toScene false)
    (ownT g) _ _).trans (congrArg _ ((law_early (G (κ 0)) (first_early _ (blank k.table.toPublic)) _).trans ((G (κ 0)).run_first hC _)))
  refine (avg_bind ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  refine le_of_le_of_eq ?_ (congrArg (avg · _) ((lawWith_map ..).trans (congrArg _ first))).symm
  refine le_of_le_of_eq ?_ ((avg_map ..).trans ((avg_map ..).trans (avg_bind ..))).symm
  refine avg_le_avg fun K _ => (avg_pure ..).trans_le (le_of_le_of_eq ((val_bottom ..).trans_le ?_) (avg_pure ..).symm)
  refine run_le S F n N C rel g junk _ false (κ K) _ _ (fun y => ?_) nofun
  rw [← start_table u]; rfl
end Join
open Wide in
theorem joins_le : Joins := fun S E F n N C rel B hC _ _ => by
  beta_reduce
  rw [← chance_comp]
  let L := leftTables F n N C rel; let R := rightTables F n N C rel
  refine Up.compare' (Γ := idealPads S F n N C rel) (Γ' := (imitate S F n N C).comp (sums S E n rel)) ⟨L.e, L.m, L.inj, L.law⟩
    ⟨R.e, R.m, R.inj, R.law⟩ B B fun g => ?_
  convert Join.worth_joined S F n N C rel (fun z => g (.inl z)) (fun x => g (.inr x)) hC B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((sums S E n rel).fix a).under (imitate S F n N C) b)
      (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Resets.After
