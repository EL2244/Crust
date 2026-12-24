import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.Resharing.Release.Clear
import Graupel.Reshare.Strong.Statement.Generated
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing after the ideal key generation: the record in the clear, for each goal -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Release (serve_leaves via_leaves)
open Graupel.Reshare.Release (Well step_well)
open Graupel.Reshare.AfterKeygen (Phase Rings entries handles)
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Test Opens Clear)
open Graupel.IdealKeygen (Choice Correct fill)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {α : Type}
attribute [local irreducible] rings Short
namespace Reading
theorem stays {t : Table} (x : Move (scheme F)) (g : Config (scheme F)) (h : ∀ s, Well t (g.state s).1) :
    Leaves (fun r => ∀ s, Well t (r.2.state s).1) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : (_ × (scheme F).State) × _ => Well t r.1.2.1) (serve_leaves (P := fun r : _ × (scheme F).State => Well t r.2.1) _
      (via_leaves _ (Leaves.map _ (serve_leaves _ ((step_well (h i) run x).mono fun _ u => u.1) _))) _) ?_
    rintro ⟨⟨y, s⟩, z⟩ u j
    by_cases e : j = i
    · subst e; exact (congrArg (fun y : (scheme F).State => Well t y.1) (dif_pos rfl)).mpr u
    · exact (congrArg (fun y : (scheme F).State => Well t y.1) (dif_neg e)).mpr (h j)
/-- On keys for which the evaluator is right, the two tests give the same entries. -/
theorem same_entries {κ : Keys} (right : E.Right κ) {core} (h : ∀ s, Well κ.table (core s)) (x r) :
    entries F Clear κ core x r = entries F Opens κ core x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals rfl
  unfold entries
  dsimp only
  cases held : (core i).held with
  | none => rfl
  | some s =>
  dsimp only [Option.elim]
  cases told : s.run run with
  | told t rid view live =>
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l =>
        obtain ⟨table, sound⟩ := (h i).2 s held
        have now := sound.run run
        rw [told] at now
        obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 b k m
        have iff (α) (block : k.1.block = E.eval κ.table α) : Opens κ s.secrets b k l ↔
            (let r := rejectionTest (generate (seedOf κ.sk) α) b.position k.2.2 κ.s κ.Γ; l = r.1 ∧ r.2 (rangeOf l)) := by
          have test := right.test α b.position k.2.2 s.secrets.id (block ▸ passes) good
          unfold Opens
          rw [table, block]
          exact Graupel.Release.reads_phase E κ test.1 (test.2 _)
        exact if_congr ⟨fun c => (iff α₀ (table ▸ made)).2 (c α₀ (table ▸ made)), fun o α' block' => (iff α' block').1 o⟩ rfl rfl
  | _ => rfl
/-- The change left long errors, or the phases agree and the evaluator is right for the keys, or will be. -/
inductive Agree : Phase F → Phase F → Prop
  | dealt {κ} : (∀ c : Choice, ∀ κ' ∈ (c.draw κ).support, ∀ d : Change, Short (d.moved κ') → E.Right (d.moved κ')) → Agree (.dealt κ) (.dealt κ)
  | drawn {κ} : (∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)) → Agree (.drawn κ) (.drawn κ)
  | long {κ h g l l' f} : ¬ Short κ → Agree (.running κ h g l f) (.running κ h g l' f)
  | right {κ h g l f} : E.Right κ → (∀ s, Well κ.table (g.state s).1) → Agree (.running κ h g l f) (.running κ h g l f)
variable (win : Win E L kem α) (k : Rings L kem) (x : Party → RQ)
/-- The rest of the game, from the phase s. -/
def rest (test : Test E) (p : Prog (AfterKeygen.Call F) (Reply F) α) (s : Phase F) : Prog Oracles Oracles.Ans Prop :=
  p.serve (course F C test).answer ((k, x), s) >>= fun r => ((course F C test).ended r.2).elim (pure False) fun e => win e.1 e.2.2 r.1 e.2.1
theorem rest_eq (G) (p) : ∀ s s', Agree F s s' → fixed G (rest F C win k x Clear p s) = fixed G (rest F C win k x Opens p s') := by
  induction p with
  | ret a =>
    rintro _ _ (_ | _ | long | _)
    any_goals rfl
    have no {P : Prop} : ¬ (Short _ ∧ P) := fun c => long c.1
    exact congrArg (fixed G) ((congrArg (Option.elim · _ _) (if_neg no)).trans (congrArg (Option.elim · _ _) (if_neg no)).symm)
  | draw q f ih => exact fun s s' h => congrArg q.bind (funext fun b => ih b s s' h)
  | ask y f ih =>
    intro s s' h
    have step (test s) : fixed G (rest F C win k x test (.ask y f) s) = (fixed G (AfterKeygen.answer F C test k x y s)).bind fun r =>
        fixed G (rest F C win k x test (f r.1) r.2) := (congrArg _ ((Law.bind_assoc ..).trans (Text.map_then ..))).trans (fixed_bind ..)
    have both {β : Type} (q : PMF β) {u u' : β → PMF Prop} (e : ∀ b ∈ q.support, u b = u' b) : q.bind u = q.bind u' :=
      PMF.ext fun v => (PMF.bind_apply ..).trans (Eq.trans (tsum_congr fun b => by
        by_cases m : b ∈ q.support
        exacts [by rw [e b m], by rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]]) (PMF.bind_apply ..).symm)
    rw [step, step]
    rcases h with @⟨κ, h⟩ | @⟨κ, h⟩ | @⟨κ, _, g, l, l', _, h⟩ | @⟨κ, _, g, l, _, h, well⟩ <;> rcases y with (y | d) | c <;>
      simp only [AfterKeygen.answer, fixed_map, PMF.bind_map, fixed_pure, PMF.pure_bind]
    · exact both _ fun _ _ => ih _ _ _ (.dealt h)
    · exact ih _ _ _ (.dealt h)
    · exact both _ fun κ' m => ih _ _ _ (.drawn (h c κ' (by simpa using m)))
    · exact both _ fun _ _ => ih _ _ _ (.drawn h)
    · refine ih _ _ _ (if ok : Short (d.moved κ) then .right (h d ok) fun s => ⟨rfl, fun st m => ?_⟩ else .long ok)
      simp only [AfterKeygen.changed, AfterKeygen.machines, cores] at m
      split_ifs at m <;> cases m
      exact ⟨rfl, rfl, fun _ => trivial, nofun⟩
    · exact ih _ _ _ (.drawn h)
    · exact both _ fun _ _ => ih _ _ _ (.long h)
    · exact ih _ _ _ (.long h)
    · exact ih _ _ _ (.long h)
    · refine both _ fun r m => ?_
      rw [comp_apply, comp_apply, same_entries F h well]
      exact ih _ _ _ (.right h (Graupel.Out.leaves_fixed G (stays F y g well) r m))
    · exact ih _ _ _ (.right h well)
    · exact ih _ _ _ (.right h well)
omit F C win k x in
/-- Two games that agree at each table on all keys outside a set of chance ε. -/
theorem near {f f' : Rings L kem → Keys → Prog Oracles Oracles.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (pos : 0 ≤ ε)
    (same : ∀ G k κ, ¬ bad κ → fixed G (f k κ) = fixed G (f' k κ)) (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Oracles.dist).Pr (closed (rings L kem) >>= fun k => keyGen.via baseOracle >>= f k) ≤
      (Env.random Oracles.dist).Pr (closed (rings L kem) >>= fun k => keyGen.via baseOracle >>= f' k) + ε := by
  have form (p : Prog Oracles Oracles.Ans Prop) : (Env.random Oracles.dist).Pr p =
      (lazy Oracles.dist ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide, ← Graupel.Out.law_random]; rfl
  have few : lazy Oracles.dist ((fun κ => decide (bad κ)) <$> keyGen.via baseOracle) (fun _ => none) true ≤ .ofReal ε := by
    have : lazy Oracles.dist (keyGen.via baseOracle) (fun _ => none) = keyGenDist :=
      Moment.tables.1 _ _ _ _ Oracles.Ans Oracle.dist Oracles.dist Sum.inl (fun _ => id) keyGen Sum.inl_injective fun _ => PMF.map_id _
    refine le_of_eq_of_le ?_ h
    rw [lazy_map, this, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun κ => by simp)
  rw [form, form, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl few))
  refine (lazy_le Oracles.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [Text.then_map]
  rw [one_mul, add_zero, fixed_bind, fixed_bind, bind_true, bind_true, ← Hyb.avg_const (fixed G (closed (rings L kem))) (fixed G (_ <$> _) true),
    ← Hyb.avg_add]
  refine avg_le_avg fun k _ => ?_
  rw [fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, map_true, ← Hyb.avg_add]
  refine avg_le_avg fun κ _ => ?_
  by_cases u : bad κ
  · exact le_add_left ((PMF.coe_le_one ..).trans_eq (by simp [indB, u]))
  · rw [fixed_map, fixed_map, same G k κ u]; exact le_self_add
end Reading
open Reading in
theorem inClear : InClear := fun E L kem F C α win A ε pos right => by
  let f (test : Test E) (k : Rings L kem) (κ : Keys) : Prog Oracles Oracles.Ans Prop := sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a =>
    let x (i : Party) := ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k
    rest F C win k x test (A (AfterKeygen.view F (issued C k) κ.table x)) (.dealt κ)
  have form (test) : (course F C test).success win A =
      (Env.random Oracles.dist).Pr (closed (rings L kem) >>= fun k => keyGen.via baseOracle >>= f test k) := by
    refine congrArg (Env.random Oracles.dist).Pr ?_
    simp only [f, AfterKeygen.dealing, Hop.via_bind, via_sample, Hop.via_pure, Text.then_assoc, Text.pure_then]
    rfl
  have same (G k) (κ : Keys) (u : ¬ ∃ b Γ w, let κ' : Keys := { κ with table := fill b κ.table, Γ, sk := (κ.sk.1, w) }
      ∑ k, (Γ k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ Short κ' ∧ ¬ E.Right κ') : fixed G (f Clear k κ) = fixed G (f Opens k κ) := by
    refine congrArg (PMF.bind _) (funext fun a => rest_eq F C win k _ G _ _ _ (.dealt fun c κ' m d pass => ?_))
    obtain ⟨b, Γ, w, near, rfl⟩ := IdealKeygen.of_draw m
    exact by_contra fun v => u ⟨(b.1 + d.sk, b.2 + d.ok), Γ + d.gamma.1, w + d.seed, IdealKeygen.moved_near near d.gamma, pass, v⟩
  have a := near pos same right
  have b := near pos (fun G k κ u => (same G k κ u).symm) right
  rw [← form, ← form] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Graupel.Reshare.Strong.Generated
