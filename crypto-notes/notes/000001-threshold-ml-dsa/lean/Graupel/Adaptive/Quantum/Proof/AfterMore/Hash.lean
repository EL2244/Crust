import Graupel.Adaptive.Quantum.Proof.AfterMore.HashTraced
import Graupel.Adaptive.Quantum.Proof.AfterMore.SeedsRaised
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Solvers
import Graupel.Adaptive.Quantum.Witness.StrongAfterSmall
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # After an altered dealer: the strong form by hashes -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Function Common Common.Threshold Graupel.Falls Graupel.Proof.Hops.Tool Graupel.Adaptive.After.Mirror
open Common (avg avg_pure Game Gains Sends onSide onBelow)
open Graupel.Adaptive.After.Strong.Front
open Graupel.Adaptive.Strong (Mark ask pointGoal hashGoal)
open Graupel.Adaptive.Strong.Control (sure_hash sure_point sure_valid sure_fine)
open Graupel.Adaptive.Strong.Split (hashOf sure lost sum_le First Second Off spot clashing fixed_clashing heads excused_of)
open Graupel.Control (Sure sure_map)
open Graupel.Falls.Mirror (begin pure_le watch)
open Graupel.Marked.Up (head48 take_head48)
open Graupel.OneMore (unpack)
open Graupel.OneMore.Up (boxed Fine either yields_marked)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test Answered Opens Clear)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (X : Plays F T N dealer (Forgery types × Sig))
attribute [local irreducible] Tamper.Short
namespace Hash
/-- The list that the layer listing gives. -/
def listed (both : Bool) (y : Forgery types × Sig) : Many := (y.1.origin, y.1.msg, if both then [y.1.sig, y.2] else [y.1.sig])
theorem run_listing (both) : (listing F T N both).run X = fun i => listed both <$> X i := funext fun i => by
  have pass (U) (p : Prog _ (Reply dealer F T N) (Forgery types × Sig)) : Prod.fst <$> (p.serve (listing F T N both).host () >>= fun r =>
      (listing F T N both).last r.1 r.2).serve (keeps (listing F T N both).ν) U = listed both <$> p := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  exact pass _ (X i)
/-- Two different valid signatures with one hash, and two points whose answers begin with the same 48 bytes. -/
def twiceGoal (_ : List Mark) : Goal (scheme F T N) (Forgery types × Sig) := fun y c => (model F T N).valid c.log 4 y.1 >>= fun ok =>
  accepts ask 55 y.1.origin.key y.1.msg y.2 >>= fun ok' => pure (ok ∧ ok' ∧ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig)
def clashGoal (_ : List Mark) : Goal (scheme F T N) (Forgery types × Sig) := fun y _ => (· = true) <$> clashing y
theorem sure_twice {g l y c} : Sure g (twiceGoal F T N l y c) (· = (First F T N g y c ∧ Second g y)) :=
  (sure_valid _).next ((sure_fine ..).next rfl)
theorem run_eq {α : Type} (test) (win : List Mark → Goal (scheme F T N) α) (A : Plays F T N dealer α) :
    (fromKeys dealer F T N test win).chance A = (Env.random Query.law).Pr (run F T N test A >>= fun r =>
      (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> win r.2.2 r.1 r.2.1.g) := by
  rw [keyed_eq, run, LawfulMonad.bind_assoc]
/-- A win by hashes is a win by points of the first signature, or two signatures have one hash. -/
theorem hashes_le (test) : (fromKeys dealer F T N test (hashGoal F T N)).chance X ≤
    Strong.forge F T N test ((listing F T N false).run X) + Strong.success F T N Opens (twiceGoal F T N) X := by
  have e₁ : Strong.forge F T N test ((listing F T N false).run X) = (Env.random Query.law).Pr (run F T N test X >>= fun r =>
      (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> pointGoal F T N r.2.2 (listed false r.1) r.2.1.g) := by
    rw [← (tied dealer E F T N test).2, run_eq, run_listing]
    simp only [run, Text.serve_map, LawfulMonad.bind_assoc, bind_map_left]
  have e₂ : Strong.success F T N Opens (twiceGoal F T N) X = (Env.random Query.law).Pr (run F T N test X >>= fun r =>
      (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> twiceGoal F T N r.2.2 r.1 r.2.1.g) := by
    rw [← run_eq, blind_eq F T N test (win := twiceGoal F T N) (fun _ => twiceGoal F T N []) fun _ => rfl]
    unfold Strong.success
    refine congrArg (Env.random Query.law).Pr (bind_congr fun y => ?_)
    have := congrArg (· >>= fun (r : _ × Play F T N) => (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$> twiceGoal F T N [] r.1 r.2.g)
      (stripped F T N Opens test (X y.1) ⟨false, false, y.2.1, y.2.2, []⟩)
    exact (bm ..).symm.trans (this.trans (bm ..))
  rw [e₁, e₂, run_eq]
  refine Live.random_le _ fun g => Live.fixed_le ((sure_along test X).mono fun r w => ?_)
  have a := (sure_hash (g := g) (c := r.2.1.g) (k := r.2.2) r.1).image (f := fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won)
  by_cases u : r.2.1.changed ∧ Short r.2.1.κ ∧ First F T N g r.1 r.2.1.g ∧
    (¬ Adaptive.Strong.Excused F T N r.2.1.g.log r.2.2 r.1.1.origin r.1.1.msg r.1.1.sig.ct ∨ Second g r.1)
  swap; · rw [Live.fixed_zero (a.mono fun _ e => e ▸ u)]; exact zero_le
  obtain ⟨ch, ok, ⟨fine, prot⟩, new | two⟩ := u
  · have off : Off F T N g r.2.2 (listed false r.1) r.2.1.g.log := ⟨prot, .inl
      ⟨_, List.mem_singleton_self _, fine, fun m => new (fine.1.2.symm ▸ excused_of ((if_pos ch).mp w) m)⟩⟩
    exact (PMF.coe_le_one ..).trans (le_add_right (Live.fixed_one (sure_map.2 ((sure_point _).mono fun _ e =>
      And.intro ch (And.intro ok (e ▸ off))))).ge)
  · have both : First F T N g r.1 r.2.1.g ∧ Second g r.1 := ⟨⟨fine, prot⟩, two⟩
    exact (PMF.coe_le_one ..).trans (le_add_left (Live.fixed_one (sure_map.2 ((sure_twice F T N).mono fun _ e =>
      And.intro ch (And.intro ok (e ▸ both))))).ge)
theorem twice_le : Strong.success F T N Opens (twiceGoal F T N) X ≤
    World.rom.msis65 ((Solver.msis F T N).run X) + Strong.success F T N Opens (clashGoal F T N) X := by
  have e : (Solver.msis F T N).run X = (Strong.toMsis dealer F T N 2).run ((listing F T N true).run X) := composes ..
  rw [e, run_listing, success_eq, success_eq, msis_eq]
  refine sum_le fun g => ?_
  rw [fixed_whole, fixed_whole, show fixed g (solver F T N 2 _) = fixed g (Strong.Front.whole F T N _ fun ρ =>
    solving F T N 2 (g (.inl (.expandA ρ)))) from rfl, fixed_whole, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  rw [Text.serve_map, fixed_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨mat, start⟩ := started F T N g ρ d hd
  obtain ⟨-, -, pub, kept⟩ := Key.serve_keeps g (J := fun s : Play F T N => s.κ.table.pk = d.1.1.pk ∧ Strong.Front.Kept F T N d.1.1.pk s.g)
    (kept_step F T N g Opens _) (leaves_true _) _ start r hr
  obtain ⟨⟨⟨o, m, x⟩, x'⟩, s⟩ := r
  have three (a) : fixed g (solving F T N 2 (g (.inl (.expandA ρ))) (a, s)) = _ := ((yields_marked (δ := Bool) (ev := fixed g)
    (v := hashOf g) (hash := ask) (fun _ _ => rfl) 2 _ a).map _).fixed
  have two : fixed g (twiceGoal F T N (s.record.map (·, none)) (⟨o, m, x⟩, x') s.g) =
      .pure (First F T N g (⟨o, m, x⟩, x') s.g ∧ Second g (⟨o, m, x⟩, x')) := by
    refine PMF.ext fun b => ?_
    by_cases u : b = (First F T N g (⟨o, m, x⟩, x') s.g ∧ Second g (⟨o, m, x⟩, x'))
    · subst u
      refine (PMF.apply_eq_one_iff ..).2 (Set.eq_singleton_iff_unique_mem.2 ⟨?_, Graupel.Control.More.sure_fixed (sure_twice F T N)⟩) |>.trans
        (PMF.pure_apply_self _).symm
      obtain ⟨b, u⟩ := (fixed g (twiceGoal F T N (s.record.map (·, none)) (⟨o, m, x⟩, x') s.g)).support_nonempty
      exact Graupel.Control.More.sure_fixed (sure_twice F T N) b u ▸ u
    · rw [PMF.pure_apply_of_ne _ _ u]
      exact (PMF.apply_eq_zero_iff ..).2 fun v => u (Graupel.Control.More.sure_fixed (sure_twice F T N) b v)
  simp only [comp_apply, Strong.Front.verdict, clashGoal, three, two, fixed_map, fixed_clashing, PMF.pure_map]
  refine lost fun ⟨ch, short, ⟨ok, prot⟩, ok', ct, ne⟩ => ?_
  have key : o.key = s.g.log.pub.pk := kept.origin F T N prot
  dsimp only at ok ok' ct ne pub
  by_cases same : highOf (hashOf g) o.key x = highOf (hashOf g) o.key x'
  · refine le_add_right (sure ?_)
    rw [← mat, ← pub]
    rw [key] at ok ok' same
    refine (either (v := hashOf g) (pk := s.g.log.pub.pk) (a := (o, m, [x, x'])) (by simp [ok, ok']) (by simp [ne.symm])).resolve_left fun e => ?_
    simp [boxed, OneMore.Up.marks, same, unpack] at e
  · exact le_add_left (sure ⟨ch, short, decide_eq_true ⟨fun e => same (Games.encodings.2.1 (List.append_cancel_left e)),
      ok.1.2.symm.trans (ct.symm.trans ok'.1.2)⟩⟩)
/-- The game that is won by such points. -/
abbrev clash : Game (Given E) (Reply dealer F T N) (Forgery types × Sig) :=
  .on Query.law (starting F T N) (serving dealer F T N) fun y _ => clashing y
attribute [local irreducible] opening in
theorem clash_ge : Strong.success F T N Opens (clashGoal F T N) X ≤ (clash F T N).chance X := by
  refine (success_play F T N _ _ X).trans_le (le_of_le_of_eq ?_ (chance_on ..).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun g => ?_)
  refine Out.play_le g (fun (s : Play F T N) (u : Now F T N) => s = ⟨u.chosen, u.changed, u.κ, u.s.g, u.s.entries⟩)
    (opening_le F T N (fun y => ⟨false, false, y.1, y.2, []⟩) (fun y => ⟨false, false, y.1, begin F T N y.2⟩) g _ fun _ => rfl) ?_ ?_ X
  · rintro ((x | d) | c) _ ⟨a, b, κ, s⟩ G G' rfl le
    · cases b
      · erw [answer_early, serving, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ rfl
      · erw [answer_late, serving, fixed_map, fixed_map, avg_map, avg_map, ← Falls.Mirror.hosting_fst F T N g x s.g s.hashed, host,
          fixed_map, avg_map, avg_map]
        exact avg_le_avg fun r _ => le _ _ _ rfl
    · cases a <;> cases b <;> exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
    · cases a
      · exact (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ =>
          (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))) (avg_bind ..).symm)
      · exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
  · rintro y _ u rfl
    rw [Strong.Front.verdict, clashGoal, fixed_map, fixed_map, fixed_clashing, PMF.pure_map, PMF.pure_map]
    exact pure_le fun h => of_decide_eq_true h.2.2
theorem spread_on {I Q α σ I' Q' α' σ' Z D : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {f h l f' h' l' w} {m : (z : Z) → V z → D} {γ} (u : Spread (Game.on (I := I) (R := R) (α := α) (σ := σ) ν f h l) w m γ) :
    Spread (Game.on (I := I') (R := R') (α := α') (σ := σ') ν f' h' l') w m γ := u
theorem spread : Spread (clash F T N) watch heads (1 / 2 ^ 384) := spread_on (Adaptive.Strong.Split.spread F T N)
set_option exponentiation.threshold 600 in
theorem clash_rare {M : ℕ} (b : Sends (isOracle F T N) X M) {v : Gains} (gains : v.Bounds (isOracle F T N) X) :
    (clash F T N).chance X ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 384) := by
  have steps : (clash F T N).Steps (isOracle F T N) (onSide watch) (fun _ => True) (2 ^ 15) := Proof.Up.steps_of
    (fun _ => Falls.Mirror.calls_lower (Law.calls_map.2 (Law.calls_mono (opening_calls F T N) (Nat.zero_le _))))
    (fun x s hx => Falls.Mirror.calls_lower (Law.calls_mono (serving_calls F T N x s hx).1 (by decide)))
    fun y _ => Falls.Mirror.calls_lower (by
      have again (x) : Law.Calls watch (recompute ask y.1.origin.key y.1.msg x) 3 :=
        calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
          calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
      exact calls_le (again _) (fun _ => calls_add (again _) fun _ => calls_add (calls_one _) fun _ => calls_add (m := 0)
        (calls_one _) fun _ => calls_pure _) (by decide))
  refine collide_le _ _ _ X watch (isOracle F T N) _ heads (fun _ _ => True) (leaves_true _) (fun _ _ _ _ _ => leaves_true _)
    (fun _ _ _ _ _ => leaves_true _) (fun y _ L _ => ?_) v 1 _ _ (by positivity) ?_ gains (spread F T N)
    ((owns _ _ _ _ _ _ _ _ (clash F T N) (isOracle F T N) (onSide watch) X M b).1 _ _ steps)
  · intro _ _ _ _ _ _ o o' u apart
    obtain ⟨ne, e⟩ := of_decide_eq_true u
    exact ne (Oracle.H.inj (Sum.inl.inj (apart ⟨_, o⟩ (.tail _ (.head _)) ⟨_, o'⟩ (.head _)
      (List.ofFn_injective ((take_head48 _).symm.trans (e.trans (take_head48 _)))))))
  · rintro (((z | _ | _ | _) | _) | _) ⟨a, _ | _, κ, s⟩ hx <;> try cases hx
    all_goals exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
set_option exponentiation.threshold 600 in
theorem limit_eq (x y q d h M ε) : let c := calls (q + (h + 11)) M; limit F T N x y X q d h M ε =
    World.rom.msis65 ((Solver.msis F T N).run X) + (d * q + c) * c / 2 ^ 379 +
      Strong.limit F T N x y 1 ((listing F T N false).run X) (d * q + c) ε := by
  have zero : World.rom.msis65 ((Strong.Solver.msis F T N 1).run ((listing F T N false).run X)) = 0 := by
    rw [Strong.Solver.run_msis]
    refine Strong.Control.no_msis F T N 1 fun i => (congrArg (Leaves _) (run_first F T N _ _ i)).mpr ?_
    refine (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun a _ => Leaves.map _ ?_
    rcases a.2.2 with _ | ⟨s, l⟩
    · exact ⟨0, nofun⟩
    refine (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _) (P := fun e : Prop × Sig => e.2 = s)).bind fun e u => ⟨s.z, fun s' m => ?_⟩
    obtain ⟨e', m', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
    rw [List.mem_singleton.1 (List.mem_filter.1 m').1, u]
  have e1 : (Solver.collision F T N).run X = _ := composes ..
  have e2 : (Solver.opening F T N).run X = _ := composes ..
  have e3 : (Solver.circular F T N).run X = _ := composes ..
  have e4 : (Solver.generator F T N).run X = _ := composes ..
  have e5 (m) : (Solver.lock F T N m).run X = _ := composes ..
  have e6 : (Solver.forger F T N).run X = _ := composes ..
  intro c
  unfold limit Strong.limit
  simp only [e1, e2, e3, e4, e5, e6, zero, zero_add]
  rfl
theorem profile_listing (both) : (listing F T N both).Profile (isOracle F T N) (isOracle F T N) id :=
  fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem own_listing (both) {M : ℕ} (sends : Sends (isOracle F T N) X M) :
    (listing F T N both).Own (isOracle F T N) (onBelow (isOracle F T N)) X (0 * (M + 2)) :=
  (owns _ _ _ _ _ _ _ _ (listing F T N both) _ _ X M sends).1 _ _ (Proof.Up.steps_of (fun _ => trivial)
    (fun _ _ hx => ⟨(congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le, fun _ => trivial⟩) fun _ _ => trivial)
end Hash
open Hash
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Leaves limit Strong.limit Strong.forge Strong.success in
theorem hashed : Hashed := fun E F T N X ε q d h M t l l' e ok gains parts sends => by
  have eq : (listing F T N false).run X = fun i => listed false <$> X i := run_listing F T N X false
  have p := profile_listing F T N false
  have own := own_listing F T N X false sends
  have sends' : Sends (isOracle F T N) ((listing F T N false).run X) M := by rw [eq]; exact fun i => Law.calls_map.2 (sends i)
  have short : ∀ i, Leaves (fun a : Many => a.2.2.length ≤ 1) ((listing F T N false).run X i) := by
    rw [eq]; exact fun i => Leaves.map _ (Leaves.of_forall (fun _ => le_rfl) _)
  have g := Adaptive.Strong.gains_more ((passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 ⟨()⟩ _ _ _ own gains)
  have x := Adaptive.Strong.parts_more ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ ⟨()⟩ p own parts)
  rw [zero_mul, add_zero] at g x
  obtain ⟨a1, a2, a3⟩ := Strong.points_le t l l' e ok g x sends' 1 short
  have two := (twice_le F T N X).trans (add_le_add le_rfl ((clash_ge F T N X).trans ((clash_rare F T N X sends gains).trans
    ((Adaptive.Strong.small_collide M q d h).trans (?_ : _ ≤ (d * q + calls (q + (h + 11)) M) * calls (q + (h + 11)) M / 2 ^ 379)))))
  · simp only [mul_one] at a1 a2 a3
    have fit (test : Test E) {ε : ℝ} (a : Strong.forge F T N test ((listing F T N false).run X) ≤ _) :=
      ((hashes_le F T N X test).trans ((add_le_add a two).trans_eq (add_comm ..))).trans_eq
        (limit_eq F T N X (advantage Graupel.generator) (World.rom.nma65 true) q d h M ε).symm
    exact ⟨fit _ a1, fit _ a2, fit _ a3⟩
  have c : calls (q + (h + 7)) M ≤ calls (q + (h + 11)) M := by unfold calls; push_cast; linarith
  have c0 : 0 ≤ calls (q + (h + 7)) M := by unfold calls; positivity
  exact div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl c) c c0 (add_nonneg (by positivity) (c0.trans c))) (by positivity)
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls limit Strong.limit in
theorem byHashes : ByHashes := fun x u y v E F T N B ε q d h M t l l' e ok caps sends => by
  obtain ⟨a1, a2, a3⟩ := hashed E F T N _ ε q d h M t l l' e ok (Adaptive.Strong.raised_meets caps).1 (Adaptive.Strong.raised_meets caps).2 sends
  have D0 : (0 : ℝ) ≤ d * q + calls (q + (h + 11)) M := by unfold calls; positivity
  have rises {ε : ℝ} (e : 0 ≤ ε) : limit F T N (advantage Graupel.generator) (World.rom.nma65 true) B.shadow q d h M ε ≤
      limit F T N x y B.shadow q d h M ε := by
    exact (limit_eq F T N _ _ _ q d h M ε).trans_le ((add_le_add le_rfl (Strong.Solver.rises F T N 1 _ u v D0 e)).trans_eq
      (limit_eq F T N _ x y q d h M ε).symm)
  exact ⟨a1.trans (rises e), a2.trans (rises e), a3.trans (rises (by positivity))⟩
end Graupel.Adaptive.After.More
