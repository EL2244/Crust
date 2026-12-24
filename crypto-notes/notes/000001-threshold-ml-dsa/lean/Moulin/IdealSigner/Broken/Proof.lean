import Moulin.IdealSigner.Broken.Values
import Moulin.IdealSigner.Main
import Moulin.IdealSigner.Proof.Released.WrapMoves
import Moulin.Proof.Chain.BridgeCode
import Moulin.Proof.Chain.TopSecret
import Common.Threshold.Proof.Blame
/-! # The caller wins against the changed signer and gets nothing from the simulator -/
noncomputable section
namespace Moulin.IdealSigner.Broken
open Common Classical Function
open IdealSigner.Witness (Stuck get_set)
open Common.Hop (chance_on leaves_bind)
open Shared.Gauss.Core (leaves_ite leaves_any')
open Shared.Gauss.Four (Ends ends_bind ends_then ends_pure)
open scoped ENNReal
attribute [local irreducible] ranked hashPoint pick digest each maskedImage reduceQ sampleInBall nearest steep

theorem same : Same := fun _ => rfl
theorem meets : Meets := by
  refine ⟨fun α a b => ⟨by norm_num, by norm_num, a, b⟩, fun _ => ?_, fun _ => ?_⟩
  · iterate 3 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    refine ⟨le_rfl, fun _ => ?_⟩
    iterate 4 refine ⟨le_rfl, fun _ => ?_⟩
    trivial
  · iterate 8 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    trivial

/-! ## The simulator releases nothing on the steep challenge -/
/-- Picks are small at place 0, and no test was on a pick. -/
def Off : Stage → Prop
  | .made => True | .opened p => ∀ x ∈ p, (x.c 0).natAbs ≤ 1 | .tested p c _ => ∀ x ∈ p, x.c ≠ c | .spent => False
def Unanswered : (x : Call) → x.Reply → Prop | .release .., r => r = none | _, _ => True
theorem steep_big : ¬ (steep 0).natAbs ≤ 1 := by unfold steep; decide +kernel
theorem stuck (i sd₀) (x : Call) (hx : ∀ no j c, x = .test no j c → c = steep) (u : State × Table) (h : Stuck Off u.1) :
    Leaves (fun y => Stuck Off y.2.1 ∧ Unanswered x y.1) (simulate caps i sd₀ x u) := by
  obtain ⟨σ, T⟩ := u
  rcases x with (z | z | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [simulate]
  · exact Hop.leaves_map _ fun _ => ⟨h, trivial⟩
  · exact leaves_ite (fun _ => ⟨h, trivial⟩) fun _ _ => ⟨h, trivial⟩
  · exact fun _ => ⟨h, trivial⟩
  · exact leaves_ite (fun _ _ => ⟨h, trivial⟩) fun _ => ⟨h, trivial⟩
  · split
    · split_ifs
      exacts [⟨h, trivial⟩, fun _ => ⟨h, trivial⟩]
    · exact ⟨h, trivial⟩
  · split; exacts [fun _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · split; exacts [fun _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · refine leaves_ite (fun _ _ => ⟨fun b hb j => ?_, trivial⟩) fun _ => ⟨h, trivial⟩
    rcases List.mem_append.1 hb with hb | hb
    exacts [h b hb j, List.mem_singleton.1 hb ▸ trivial]
  · split
    · refine leaves_ite (fun c => leaves_any' _ fun _ => leaves_any' _ fun o => ?_) fun _ => ⟨h, trivial⟩
      refine leaves_bind (Proof.Trees.leaves_each (E := fun c : Poly => (c 0).natAbs ≤ 1) fun _ =>
        Hop.leaves_map _ fun o => by rcases sampleInBall_trit o 0 with e | e | e <;> simp [e]) fun c hc => leaves_any' _ fun _ => leaves_any' _ fun _ => ⟨h.set _ _ ?_, trivial⟩
      intro x hx
      obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hc l
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      exact fun _ => ⟨h.set _ _ fun x m e => steep_big (hx _ _ _ rfl ▸ e ▸ this x m), trivial⟩
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      exact leaves_ite (fun e => (this _ rfl e).elim) fun _ => ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
theorem empty_handed {β : Type} (last : Output → Instance → State × Table → Code β) {E : β → Prop}
    (l : ∀ i u, Leaves E (last ⟨none, []⟩ i u)) (i) : Leaves E ((reduction caps last).run namer i) := by
  have go {x k} {s : (reduction caps last).σ} {F : Output × (reduction caps last).σ → Prop} (hx : ∀ no j c, x = .test no j c → c = steep)
      (h : Stuck Off s.2.1) (next : ∀ y : x.Reply × State × Table, Stuck Off y.2.1 ∧ Unanswered x y.1 →
        Leaves F ((k y.1).serve (reduction caps last).host (s.1, y.2))) :
      Leaves F ((Prog.ask x k : Prog Call Call.Reply Output).serve (reduction caps last).host s) := by
    change Leaves F (((fun y => (y.1, s.1, y.2)) <$> simulate caps s.1.1 s.1.2 x s.2) >>= fun y => (k y.1).serve _ y.2)
    rw [bind_map_left]
    exact leaves_bind (stuck _ _ x hx s.2 h) next
  refine leaves_bind (Proof.Chain.leaves_served (leaves_bind (P := fun y => Stuck Off y.2.2.1) (fun _ => nofun) fun y h =>
    leaves_bind (P := fun r => r.1 = ⟨none, []⟩) ?_ fun r e => ?_) _ _) fun _ e => e
  · refine go nofun h fun _ h => ?_
    iterate 5 refine go nofun h.1 fun _ h => ?_
    refine go (fun _ _ _ e => by cases e; rfl) h.1 fun _ h => go nofun h.1 fun y h => ?_
    obtain ⟨r, σ⟩ := y
    obtain rfl : r = none := h.2
    exact rfl
  · obtain ⟨o, s⟩ := r
    obtain rfl : o = _ := e
    exact l _ _
theorem lattices_zero : toLattices caps namer = 0 := by
  have v (a t) : Leaves Not ((distinguisher caps).run namer (a, t)) := empty_handed _ (fun i u => by
    unfold lastVerdict wins
    rcases u.1.key with _ | ⟨pk, t⟩
    · exact Bool.false_ne_true
    · exact fun h => (@of_decide_eq_true _ (_) h).elim id fun ⟨_, m, _⟩ => nomatch m) _
  have w (a t) : Leaves (·.1 = []) ((solver caps).run namer (a, t)) := empty_handed _ (fun i u => by
    unfold lastTarget
    rcases u.1.key with _ | ⟨pk, t⟩ <;> exact rfl) _
  have b : (World.rom.stmsis65 fun a t => (solver caps).run namer (a, t)) = 0 :=
    Threshold.Witness.pr_zero _ _ <| leaves_any' _ fun a => leaves_any' _ fun t => leaves_bind (w a t) fun x e o o' => by rintro ⟨h, -⟩; simp [e] at h
  have c : (World.rom.mlwe65 fun a t => (distinguisher caps).run namer (a, t)) = 0 := by
    unfold World.mlwe65 World.mlwe lwe
    exact sub_eq_zero.2 ((Threshold.Witness.pr_zero _ _ (leaves_any' _ fun a => leaves_any' _ fun t => v _ _)).trans
      (Threshold.Witness.pr_zero _ _ (leaves_any' _ fun a => leaves_any' _ fun t => v _ _)).symm)
  rw [toLattices, b, c, add_zero]
theorem floor {α : ℝ} (h : 2 ≤ α) (h' : α ≤ 2 ^ 16) : bound 0 1 α 0 ≤ 1 / 2 ^ 96 := by
  have a : ((0 : ℝ) + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) ≤ 1 / 2 ^ 2000 :=
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [zero_add]; exact (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))
      (show (1 / 2 : ℝ) ≤ 511 / 512 by norm_num)).trans_eq (by
      rw [zero_add, ← Real.sqrt_eq_rpow, show (1 / 2 ^ 4000 : ℝ) = (1 / 2 ^ 2000) ^ 2 by rw [div_pow, ← pow_mul, one_pow], Real.sqrt_sq (by positivity)])
  have a' : (1 / 2 ^ 2000 : ℝ) ≤ 1 / 2 ^ 198 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have a0 : (0 : ℝ) ≤ ((0 : ℝ) + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) := by positivity
  have z : (1 / 2 ^ 1000 : ℝ) ≤ 1 / 2 ^ 98 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have e : (1 / 2 : ℝ) ≤ 1 - 1 / α := by linarith [one_div_le_one_div_of_le two_pos h]
  have x : Real.exp ((1 + (0 : ℕ)) * α / 10 ^ 12) ≤ 2 := by
    rw [← Real.exp_log two_pos]
    exact Real.exp_le_exp.2 (by have := Real.log_two_gt_d9; push_cast; linarith)
  unfold bound
  generalize ((0 : ℝ) + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) = y at a a0 ⊢
  generalize (1 / 2 ^ 2000 : ℝ) = y' at a a'
  generalize (1 / 2 ^ 1000 : ℝ) = y'' at z ⊢
  have b : (1.0023 * y + (1 + (1 : ℕ)) / 2 ^ 198) ^ (1 - 1 / α) ≤ 1 / 2 ^ 98 :=
    ((Real.rpow_le_rpow (by positivity) (show _ ≤ (1 / 2 ^ 98 : ℝ) ^ 2 by push_cast; norm_num at a' ⊢; linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) e)).trans_eq (by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)])
  calc _ ≤ Real.exp ((1 + (0 : ℕ)) * α / 10 ^ 12) * (1 / 2 ^ 98 + 1 / 2 ^ 98) := mul_le_mul_of_nonneg_left (add_le_add b z) (Real.exp_pos _).le
    _ ≤ 2 * (1 / 2 ^ 98 + 1 / 2 ^ 98) := mul_le_mul_of_nonneg_right x (by positivity)
    _ = _ := by norm_num

/-! ## The changed signer -/
def loose (x : Call) (σ : Pair × State) : Prog Oracle Oracle.Answer (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> anyChallenge caps σ.1 x σ.2
theorem serve_loose (x k) (σ : Pair × State) : (Prog.ask x k : Prog Call Call.Reply Output).serve loose σ =
    anyChallenge caps σ.1 x σ.2 >>= fun y => (k y.1).serve loose (σ.1, y.2) := by
  change loose x σ >>= _ = _
  rw [loose, bind_map_left]
theorem elsewhere {s x σ} (h : ∀ no j, x ≠ .release no j) : anyChallenge caps s x σ = answer caps s x σ := by
  cases x <;> first | rfl | exact (h _ _ rfl).elim
/-- The last step of the caller, and its last two, three and four steps. -/
def last₁ (A : Mat) (t : Vec 6 Fq) : Prog Call Call.Reply Output := .ask (.release (0, .small) 0) fun z =>
  pure ⟨none, z.join.toList.map fun z => (nearest z, centred (t - A.app (modq (nearest z))))⟩
def last₂ (A : Mat) (t : Vec 6 Fq) : Prog Call Call.Reply Output := .ask (.test (0, .small) 0 steep) fun _ => last₁ A t
def last₃ (A : Mat) (t : Vec 6 Fq) : Prog Call Call.Reply Output := .ask (.commit (0, .small) 0 [] 0 0) fun _ => last₂ A t
def last₄ (A : Mat) (t : Vec 6 Fq) : Prog Call Call.Reply Output := .ask (.block (0, .small) 0) fun _ => last₃ A t
abbrev verdict (r : Output × Pair × State) : Prog Oracle Oracle.Answer Bool := wins (call <| Oracle.hash ·) .mu r.1 r.2.2
theorem up {α : Type} {p : PMF α} {E : α → Prop} {n m : ℕ} {φ : α → ℝ≥0∞} (h : 1 ≤ n * mean p fun a => ind (E a))
    (h' : ∀ a ∈ p.support, E a → 1 ≤ m * φ a) : 1 ≤ (n * m : ℕ) * mean p φ := by
  rw [Nat.cast_mul, mul_assoc, ← mean_mul p m]
  refine h.trans (mul_le_mul_right (mean_mono _ fun a ha => ?_) _)
  by_cases c : E a
  exacts [(ind_pos c).trans_le (h' a ha c), (ind_neg c).trans_le zero_le]
theorem all {α : Type} {p : PMF α} {m : ℝ≥0∞} {φ} (h : ∀ a, 1 ≤ m * φ a) : 1 ≤ m * mean p φ := by
  rw [← mean_mul]; exact le_mean _ fun a _ => h a
variable {g : (z : Oracle) → z.Answer} {s : Pair} {pk : PK} {A : Mat}
theorem released (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hA : pk.A = A) {σ : State} {τ : Attempt} {p v} (hσ : σ.key = some (pk, image A s))
    (at' : σ.attempt (0, .small) 0 = some { τ with stage := .tested p steep v }) (pass : Accepts Row.small v τ.r)
    (near : nearest (τ.y.1 + scale steep (modq s.1)) = s.1) : Ends g ((last₁ A (image A s)).serve loose (s, σ) >>= verdict) (· = true) := by
  rw [last₁, serve_loose, anyChallenge, at']
  simp only [pure_bind]
  rw [if_pos (show Accepts Size.small.row v τ.r from pass)]
  change Ends g (wins _ .mu ⟨none, [(nearest (τ.y.1 + scale steep (modq s.1)),
    centred (image A s - A.app (modq (nearest (τ.y.1 + scale steep (modq s.1))))))]⟩ (σ.setAttempt (0, .small) 0 { τ with stage := .spent })) _
  intro r hr
  rw [near, fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_true] at hr
  · exact (PMF.mem_support_pure_iff ..).1 hr
  · have e : centred (image A s - A.app (modq s.1)) = s.2 := by
      rw [image, add_sub_cancel_left]
      funext i
      have := abs_le.1 (size_le_iff_abs.1 hs.2 i)
      exact (ZMod.valMinAbs_spec ..).2 ⟨rfl, by simp only [q]; push_cast at this ⊢; omega, by simp only [q]; push_cast at this ⊢; omega⟩
    exact ⟨_, hσ, .inr ⟨s, by rw [e]; exact List.mem_singleton_self _, hs, hA ▸ rfl⟩⟩
theorem attempted (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hA : pk.A = A) {σ : State} {x E r a e y} (hσ : σ.key = some (pk, image A s))
    (log : σ.log = []) (at' : σ.attempt (0, .small) 0 = some ⟨x, E, r, a, e, y, .made⟩) (mid : 2 ^ 42 ≤ E ∧ E ≤ 2 ^ 43 + 2 ^ 33)
    (near : nearest (y.1 + scale steep (modq s.1)) = s.1) : Ends g ((last₃ A (image A s)).serve loose (s, σ) >>= verdict) (· = true) := by
  rw [last₃, serve_loose, elsewhere (by exact nofun), answer, hσ, at']
  simp only [log, List.length_nil, Nat.zero_lt_one, if_true, LawfulMonad.bind_assoc, pure_bind]
  refine ends_then fun mu => ends_then fun p => ?_
  have g1 := get_set at' ⟨x, E, r, a, e, y, .opened p⟩
  rw [last₂, serve_loose, elsewhere (by exact nofun), answer]
  erw [g1]
  simp only [form_zero, zero_add, pure_bind]
  exact released (τ := ⟨x, E, r, a, e, y, .made⟩) hs hA hσ (get_set g1 _) (accepts_mid mid r) near
theorem blocked (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hA : pk.A = A) {σ : State} (hσ : σ.key = some (pk, image A s))
    (log : σ.log = []) (none : σ.blocks = []) : 1 ≤ (8 : ℕ) * fixed g ((last₄ A (image A s)).serve loose (s, σ) >>= verdict) true := by
  rw [last₄, serve_loose, elsewhere (by exact nofun), answer,
    if_pos ⟨Option.isSome_iff_exists.2 ⟨_, hσ⟩, by rw [none]; rfl, by rw [none]; exact Nat.zero_lt_one⟩]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine good_chance.trans (mul_le_mul_right (mean_mono _ fun b _ => mean_mono _ fun d _ => ?_) _)
  by_cases good : Mid (b.2 0).1 ∧ ¬ Long b.1 (d 0).1
  swap; · exact (ind_neg good).trans_le zero_le
  rw [ind_pos good]
  refine ((PMF.apply_eq_one_iff ..).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, ?_⟩)).ge
  refine attempted hs hA hσ log (by simp [State.attempt, none]; rfl) (mid_range good.1) (nearest_eq hs.1 fun i => ?_)
  obtain ⟨y, hy, e⟩ := short good.2 i
  refine ⟨y, hy, ?_⟩
  rw [Pi.add_apply, scale_steep, ← e, sub_zero]; rfl
theorem finds : 1 / 2 ^ 17 ≤ (gameWith (anyChallenge caps)).chance namer := by
  suffices h : ∀ g, 1 ≤ (7 * (2048 * 8) : ℕ) * fixed g (sample Stock.key >>= fun s => (namer ()).serve loose (s, .empty) >>= verdict) true by
    have := lazy_mul Oracle.law (p := pure true) _ fun g => (PMF.coe_le_one ..).trans (h g)
    rw [show lazy Oracle.law (pure true) (fun _ => none) = .pure true by simp [lazy], PMF.pure_apply_self] at this
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    rw [gameWith, chance_on, div_le_iff₀' (by positivity)]
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg)
  refine fun g => up Rates.test_chance fun s hs test => ?_
  change _ ≤ _ * fixed g ((Prog.ask (Call.mask 0 0) _).serve _ _ >>= _) true
  rw [serve_loose, elsewhere (by exact nofun), answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]
  refine all fun _ => all fun sd => up Rates.inner_chance fun κ _ inner => ?_
  let A := g (.expandA sd.rho)
  have kept := Rates.kept_of (A := A) hs test inner
  let t := reduceQ (maskedImage A s κ)
  have ht : t = image A s := Released.Wrap.reduce_masked (Stock.key_short hs) kept.2
  let σ : State := ⟨[(0, ⟨0, some sd, false⟩)], true, if Moulin.Kept (testBits s) (maskedImage A s κ) then some (.of (sd.rho, A) t, t) else none, [], []⟩
  have := blocked (g := g) (pk := .of (sd.rho, A) t) (σ := σ) (Stock.key_short hs) rfl (ht ▸ if_pos kept) rfl rfl
  rw [show image (PK.of (sd.rho, A) t).A s = t from ht.symm] at this
  exact this
theorem falls : Falls := by
  refine ⟨finds, fun α a b => lattices_zero ▸ floor a b, ?_⟩
  exact ((secure_classical caps 2 namer 1 7 (meets.1 2 one_lt_two (by norm_num)) meets.2.1 meets.2.2 (by norm_num)).2.1).trans
    (lattices_zero ▸ floor le_rfl (by norm_num))
end Moulin.IdealSigner.Broken
