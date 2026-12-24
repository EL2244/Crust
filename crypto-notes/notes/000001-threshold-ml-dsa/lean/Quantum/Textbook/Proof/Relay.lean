import Quantum.Textbook.Proof.Basic
import Quantum.Proof.SearchTop
import Quantum.Proof.LooksTop
import Quantum.Proof.RangeTop
import Quantum.Proof.RangeDepthTop
import Common.OracleGames.Proof.RuleTop
import Quantum.Witness.Grover
/-! # Search, collisions and small range, from the rules on relays

One relay serves all three. It renames each query of the algorithm, and hands the output to a last program. -/
noncomputable section
namespace Quantum.Textbook
open Classical Common Function
open scoped ENNReal
variable {X G α β : Type} {V : X → Type} {RG : G → Type}

/-- A program of the game, as a program of a relay with no oracle of its own. -/
abbrev left (t : Prog G RG β) : Prog (G ⊕ Empty) (Two RG fun _ => Unit) β := t.via fun g => call (R := Two RG fun _ => Unit) (.inl g)
theorem down_left (ν) (t : Prog G RG β) (T) : down ν ((·, ()) <$> left t) T = (fun b => ((b, ()), T)) <$> t := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem calls_left {c : G → Bool} {t : Prog G RG β} {n} (h : Law.Calls c t n) : Law.Calls (Sum.elim c fun _ => false) (left t) n := by
  induction t generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (e : X → G) (m : (x : X) → RG (e x) → V x) (fin : α → Prog G RG Bool)
def simple : Relay (Frame.Reply (α := α) V Unit) RG := ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
  | .start, _ => .ret ((), ())
  | .call x, _ => .ask (.inl (e x)) fun r => .ret (m x r, ())
  | .finish a, _ => (·, ()) <$> left (fin a)⟩
theorem simple_run (p : Prog X V α) :
    (simple e m fin).run (framed fun _ => p) = (p.via fun x => m x <$> call (e x)).bind fin := by
  rw [Relay.run_eq]
  show (simple e m fin).go (Prog.bind _ _) () (fun _ => none) = _
  generalize (fun _ => none : Side (simple e m fin).V) = T
  induction p with
  | ret a => exact (congrArg (Prog.bind · _) (down_left _ (fin a) T)).trans ((Law.map_bind ..).trans (bind_ret _))
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (e x)) (funext fun r => ih _)
theorem simple_fits {a c : G → Bool} {n : ℕ} (ha : ∀ x, a (e x)) (hn : ∀ y, Law.Calls c (fin y) n) (p : Prog X V α) :
    (simple e m fin).Fits (Frame.mark fun _ => true) a c (framed fun _ => p) 1 n := by
  refine fits_of_own _ (fun | .call x, _, _ => ⟨.ask (.inl (e x)) fun r => .ret (m x r), ⟨ha x, one_pos, fun _ => trivial⟩, rfl⟩) ?_
  refine (if_neg (by simp [Frame.mark])).mpr ?_
  show Law.Own _ _ _ (Prog.bind _ _) () n
  induction p with
  | ret y =>
    exact (if_neg (by simp [Frame.mark])).mpr (Law.spends_map.2 (Law.calls_iff.1 (calls_left (hn y))))
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact (if_pos rfl).mpr ih
theorem framed_caps {A : Attacker Unit X V α} {q d h} (c : Queries A q d h) :
    A.framed.Caps (Frame.mark fun _ => true) 1 q d h ∧ A.framed.shadow () = framed fun _ => A.shadow () :=
  ⟨(framed_holds _ _ _ _ A _ 1 q d h).2 c, (framed_holds _ _ _ _ A (fun _ => true) 1 q d h).1⟩
theorem framed_calls {p : Prog X V α} {n} (c : Calls p n) : Law.Calls (Frame.mark fun _ => true) (framed fun _ : Unit => p) n :=
  relayed.2 _ _ _ _ _ _ _ fun _ => c

/-- A host that answers renamed queries from an oracle and keeps its state. -/
theorem fixed_rename {Z σ : Type} {W : Z → Type} (g : (z : Z) → W z) (host : (x : G) → σ → Prog Z W (RG x × σ)) (v : (x : X) → RG (e x))
    (s : σ) (hv : ∀ x, fixed g (host (e x) s) = .pure (v x, s)) (p : Prog X V α) (K : α → Prog G RG β) :
    fixed g (((p.via fun x => m x <$> call (e x)).bind K).serve host s) =
      (fixed (fun x => m x (v x)) p).bind fun a => fixed g ((K a).serve host s) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g ((K a).serve host s)).symm
  | draw p k ih => simp only [Prog.via, Prog.bind, Prog.serve, Common.fixed, ih, PMF.bind_bind]
  | ask x k ih =>
    show fixed g ((host (e x) s).bind _) = _
    rw [fixed_bind', hv, PMF.pure_bind]; exact ih _
theorem avg_bool (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg]

variable {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
/-- The game Search on one uniform oracle. -/
def needle (B : X → Set Y) : Search.Game Unit (fun _ : Empty => Unit) fun _ : X => Y :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif Y, fun _ x => .ret (B x)⟩
abbrev looks : Relay (Frame.Reply (α := X) (fun _ : X => Y) Unit) (Search.Call.Reply (fun _ : Empty => Unit) fun _ : X => Y) :=
  simple .ask (fun _ y => y) fun x => .ask (.look x) fun _ => .ret false
instance : ∀ c, Countable (Search.Both (fun _ : Empty => Unit) (fun _ : X => Y) c) := fun | .inl _ => inferInstance | .inr _ => inferInstance
theorem search_eq (B : X → Set Y) (p : Program X Y X) :
    search B p = (Search.chance (needle B) fun _ => (fun _ => ()) <$> looks.run (framed fun _ => p)).toReal := by
  let ν : (c : Empty ⊕ X) → PMF (Search.Both (fun _ : Empty => Unit) (fun _ : X => Y) c) := fun | .inl _ => .pure () | .inr _ => unif Y
  rw [search, pr_eq, random, ← lazy_rename (R := fun _ => Y) _ ν .inr (fun _ y => y) Sum.inr_injective fun _ => PMF.map_id _,
    simple_run, Search.chance, ← avg_bool]
  refine congrArg _ (Eq.trans (Wit.avg_eq ν _ _ _ _ fun g => ?_) (congrArg (avg · _) (congrArg (lazy · _ _)
    (funext fun c => by cases c <;> rfl))))
  rw [fixed_via (v := fun x => g (.inr x)) fun _ => rfl]
  show avg (fixed _ (p.bind _)) _ = avg ((PMF.pure ()).bind fun _ => fixed g (Prog.bind (Prog.serve _ _ _) _)) _
  rw [PMF.pure_bind, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, fixed_bind', fixed_bind',
    fixed_rename _ _ g Search.answer (fun x => g (.inr x)) [] fun _ => rfl, PMF.bind_bind, avg_bind, avg_bind]
  refine tsum_congr fun x => congrArg _ ?_
  by_cases h : g (.inr x) ∈ B x <;>
    simp [needle, Search.answer, Search.others, Prog.bind, Prog.serve, List.anyM, pure, bind, Functor.map, call, Common.fixed, h,
      avg_pure, ind]
theorem search_holds : Search := fun X Y _ _ B ε A q d h hB c => by
  have hε : 0 ≤ ε := by
    obtain ⟨x, -⟩ := (fixed (fun _ => Classical.arbitrary Y) (A.shadow ())).support_nonempty
    exact (pr_nonneg _ _).trans (hB x)
  have := searchRule _ _ _ A.framed _ 1 q d h (framed_caps c).1 1 1 ε _ _ _ _ _ (needle B) (fun _ => .ofReal ε) (fun _ => looks)
    (fun _ x => ⟨trivial, (ENNReal.le_ofReal_iff_toReal_le (by rw [show B x = {y | y ∈ B x} from rfl, measure_eq]; exact avg_ne_top _ _) hε).2 (hB x)⟩)
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    (fun _ => by rw [(framed_caps c).2]; exact simple_fits _ _ _ (fun _ => rfl) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
  rw [(framed_caps c).2] at this
  rw [search_eq]
  refine (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this).trans (le_of_eq ?_)
  simp [add_comm]

abbrev pairs : Relay (Frame.Reply (α := X × X) (fun _ : X => Y) Unit) fun _ : Probe X => Y :=
  simple .ask (fun _ y => y) fun x => .ask (.look x.1) fun _ => .ask (.look x.2) fun _ => .ret false
theorem collision_eq (p : Program X Y (X × X)) : collision p =
    Collide.chance (.pure ()) (fun _ => unif Y) (fun (_ : Unit) _ y => y) fun _ => (fun _ => ()) <$> pairs.run (framed fun _ => p) := by
  rw [collision, pr_eq, random, simple_run, Collide.chance, ← avg_bool]
  refine congrArg _ (Wit.avg_eq _ _ _ _ _ fun g => ?_)
  show avg (fixed _ (p.bind _)) _ = avg ((PMF.pure ()).bind fun _ => fixed g (Prog.bind (Prog.serve _ _ _) _)) _
  rw [PMF.pure_bind, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, fixed_bind', fixed_bind',
    fixed_rename (RG := fun c : Probe X => (fun _ => Y) c.point) _ _ g Collide.answer g [] fun _ => rfl, PMF.bind_bind, avg_bind, avg_bind]
  refine tsum_congr fun x => congrArg _ ?_
  by_cases h : x.1 = x.2 <;> by_cases h' : g x.1 = g x.2 <;>
    simp [Collide.answer, Probe.point, Prog.bind, Prog.serve, pure, bind, Functor.map, call, Common.fixed, h, h', avg_pure, ind, eq_comm]
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, _, .inl ⟨rfl, rfl⟩, h⟩
  · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ (⟨rfl, e⟩ | ⟨rfl, e⟩)
    exacts [rfl, (h' e.symm).elim, (h' e).elim, rfl]
theorem spread : Collide.Spread (fun _ : X => unif Y) (fun (_ : Unit) _ y => y) (1 / Fintype.card Y) := fun _ _ _ y _ => by
  rw [show {a : Y | a = y} = {y} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
omit [Fintype Y] [Nonempty Y] in
theorem pairs_fits (p : Program X Y (X × X)) :
    pairs.Fits (Frame.mark fun _ => true) (· matches .ask _) (fun _ => true) (framed fun _ => p) 1 2 :=
  simple_fits _ _ _ (fun _ => rfl) (fun _ => by exact ⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _
theorem collision_holds : Collision := fun X Y _ _ => by
  refine ⟨fun A q d h c => ?_, fun p n c => ?_⟩
  · have := looks_rules.1 _ _ _ A.framed _ 1 q d h (framed_caps c).1 1 2 (1 / Fintype.card Y) (by positivity) _ _ _ _
      (.pure ()) _ _ (fun _ => pairs) spread fun _ => by rw [(framed_caps c).2]; exact pairs_fits _
    rw [(framed_caps c).2] at this
    rw [collision_eq]
    refine (this.trans (min_le_right _ _)).trans (le_of_eq ?_)
    norm_num [collisionBound]; ring
  · have := (counted.2.1 _ _ _ _ _ n 1 2 (1 / Fintype.card Y) (framed_calls c)).2.2.2 (by positivity) _ _ _ _
      (.pure ()) _ _ (fun _ => pairs) spread fun _ => pairs_fits _
    rw [collision_eq]
    exact this.trans (le_of_eq (by push_cast; ring))

abbrev plain : Relay (Frame.Reply (α := Bool) (fun _ : X => Y × Z) Unit) fun _ : Probe X => Y × Z := simple .ask (fun _ y => y) .ret
theorem via_via {Q : Type} {R : Q → Type} (h : (x : X) → Prog G RG (V x)) (h' : (x : G) → Prog Q R (RG x)) (p : Prog X V α) :
    (p.via h).via h' = p.via fun x => (h x).via h' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => simp only [Prog.via, via_bind, ih]
theorem via_call (p : Prog X V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem factor_point (D : Prog (Probe X) (fun _ => Y × Z) Bool) : let p : Program X (Y × Z) Bool := D.via fun c => call c.point
    SmallRange.chance (Z := fun _ => Z) (fun _ => ()) false D = pr (random p) (· = true) ∧
    SmallRange.chance (Z := fun _ => Z) (fun _ => ()) true D = pr (random (p.via factored)) (· = true) := by
  simp only [pr_true, SmallRange.chance, fst_serve]
  refine ⟨rfl, congrArg (fun q : PMF Bool => (q true).toReal) ?_⟩
  rw [random, ← lazy_rename (R := Two (fun _ : X => Y) fun _ : Y => Z) (R' := SmallRange.Cell X Y fun _ : Unit => Z) _
    (fun | .inl _ => unif Y | .inr _ => unif Z) (Sum.map id fun y => ((), y))
    (fun | .inl _, y => y | .inr _, z => z) (Sum.map_injective.2 ⟨injective_id, fun _ _ h => congrArg Prod.snd h⟩)
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _), via_via, via_via]
  exact congrArg (lazy · _ _) (funext fun c => by cases c <;> rfl)
theorem factor_eq (p : Program X (Y × Z) Bool) :
    SmallRange.chance (Z := fun _ => Z) (fun _ => ()) false (plain.run (framed fun _ => p)) = pr (random p) (· = true) ∧
    SmallRange.chance (Z := fun _ => Z) (fun _ => ()) true (plain.run (framed fun _ => p)) = pr (random (p.via factored)) (· = true) := by
  have e : ((plain.run (framed fun _ => p)).via fun c => call c.point) = p := by
    rw [simple_run, bind_ret, via_via]; exact via_call p
  simpa only [e] using factor_point (plain.run (framed fun _ => p))
omit [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] in
theorem plain_fits (p : Program X (Y × Z) Bool) :
    plain.Fits (Frame.mark fun _ => true) (· matches .ask _) (fun _ => true) (framed fun _ => p) 1 0 :=
  simple_fits _ _ _ (fun _ => rfl) (fun _ => by trivial) _
theorem abs_of_near {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (h : Near a b 0 e ∧ Near b a 0 e) : |b - a| ≤ e := by
  simp only [Near, add_zero] at h
  have h1 := (Real.sqrt_le_sqrt_iff (by positivity)).1 h.1
  have h2 := (Real.sqrt_le_sqrt_iff (by positivity)).1 h.2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem smallRange : SmallRange := fun X Y Z _ _ _ _ => by
  refine ⟨fun A q d h c => ⟨?_, ?_⟩, fun p n c => ?_⟩
  · have := smallRangeRule _ _ A.framed _ 1 q d h (framed_caps c).1 1 0 _ Fintype.card_pos X Unit Y (fun _ => Z) (fun _ => ()) plain
      le_rfl (by rw [(framed_caps c).2]; exact plain_fits _)
    rw [(framed_caps c).2, (factor_eq _).1, (factor_eq _).2] at this
    simpa using abs_of_near (pr_nonneg _ _) (pr_nonneg _ _) (by positivity) this
  · have := smallRangeDepthRule _ _ A.framed _ 1 q d h (framed_caps c).1 1 0 _ Fintype.card_pos X Unit Y (fun _ => Z) (fun _ => ()) plain
      le_rfl (by rw [(framed_caps c).2]; exact plain_fits _)
    rw [(framed_caps c).2, (factor_eq _).1, (factor_eq _).2] at this
    simp only [Near, add_zero, Nat.cast_one, mul_one, Nat.cast_zero, one_mul, zero_add] at this
    exact abs_sub_le_iff.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  · have := (counted.2.2 _ _ _ _ n 1 0 0 _ 0 (framed_calls c)).2 Fintype.card_pos X Unit Y (fun _ => Z) (fun _ => ()) plain
      le_rfl (plain_fits _)
    rw [(factor_eq _).1, (factor_eq _).2] at this
    have pos : (0 : ℝ) ≤ n * (n - 1) := by cases n <;> simp; positivity
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at this
    exact abs_of_near (pr_nonneg _ _) (pr_nonneg _ _) (by positivity) this
end Quantum.Textbook
