import Quantum.Textbook.Proof.Basic
import Quantum.Proof.ReprogramTop
import Quantum.Proof.Prune
import Common.OracleGames.Proof.ReprogramTop
import Common.OracleGames.Proof.ReprogramLaw
import Common.OracleGames.Witness.Rule
/-! # Adaptive reprogramming with masses bounded on every path

Both worlds contain the run that projects each reprogrammed cell on its uniform state. World true exceeds that run by
lost mass alone, and world false lies at a squared distance of the same size. -/
noncomputable section
namespace Quantum.Textbook
open Classical Common Joint Reset
open scoped ENNReal
variable {X D Y α : Type} {S : Regs} [Fintype Y] [Nonempty Y]

theorem sharp_finite [Fintype X] (T : Tr S X D Y α) (ψ) (E : α → Bool) {J q d n m : ℕ} {ε : ℝ≥0∞} (hψ : mass ψ = 1)
    (hc : T.Caps isAsk (Law.Plain isAsk · J) q d n) (hm : ReprogramMany.Sets ε T.skel m) (b : Bool) {t : ℝ} (ht : 0 < t) :
    hit b (T.shadow ψ) E ≤ hit (!b) (T.shadow ψ) E + (.ofReal t + (J * q + n : ℕ) * m * ε * .ofReal (1 / (4 * t) + 1 / 2)) := by
  simp only [(tied X D Y α S T ψ E J q d n hψ hc).1]
  have g := good degrees norms J T q d n hc
  set Ψ : State X Y S := fun _ => ψ
  set K : ℝ≥0∞ := (J * q + n : ℕ) * m * ε
  have h1 : N Ψ = 1 := by rw [N, nrm_const, hψ, ENNReal.ofReal_one]
  have d0 : Deg 0 Ψ := .junta ∅ _ le_rfl fun _ _ _ => rfl
  have k := off_le_sets degrees norms _ ε .keep nofun g 0 Ψ m d0 (zero_add _).le hm
  have k' := off_le_sets degrees norms _ ε .proj nofun g 0 Ψ m d0 (zero_add _).le hm
  rw [h1, mul_one] at k k'
  have one (E : α → Bool) : ev .keep (Reset.ind E) T Ψ ≤ ev .new (Reset.ind E) T Ψ + (.ofReal t + K * .ofReal (1 / (4 * t) + 1 / 2)) := by
    refine half (N_ne_top Ψ) ((quad_run norms E g .keep nofun).total Ψ) ((quad_run norms E g .new nofun).total Ψ) ?_
    have a := signed_runs norms E ht g Ψ Ψ
    rw [show N (Ψ - Ψ) = 0 by simp [N, nrm], h1, zero_add] at a
    have e : ENNReal.ofReal (1 / (2 * t)) + 1 = 2 * .ofReal (1 / (4 * t) + 1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; field_simp; ring
    calc _ ≤ ev .keep (Reset.ind E) T Ψ + (ev .proj (Reset.ind fun a => !E a) T Ψ + K) :=
          add_le_add_right ((new_runs norms (fun a => !E a) g Ψ).2.trans (add_le_add_right k' _)) _
      _ = ev .keep (Reset.ind E) T Ψ + ev .proj (Reset.ind fun a => !E a) T Ψ + K := (add_assoc ..).symm
      _ ≤ ev .new (Reset.ind E) T Ψ + ev .keep (Reset.ind fun a => !E a) T Ψ +
          (.ofReal t * (1 + 1) + .ofReal (1 / (2 * t)) * K) + K :=
          add_le_add_left (a.trans (add_le_add (add_le_add_left (new_runs norms E g Ψ).1 _)
            (add_le_add_right (mul_le_mul_right k _) _))) _
      _ = ev .new (Reset.ind E) T Ψ + ev .keep (Reset.ind fun a => !E a) T Ψ +
          (2 * .ofReal t + (.ofReal (1 / (2 * t)) + 1) * K) := by ring
      _ = _ := by rw [e]; ring
  cases b
  · exact one E
  · exact Reset.flip (N_ne_top Ψ) ((quad_run norms E g .keep nofun).total Ψ) ((quad_run norms E g .new nofun).total Ψ) (one _)
theorem sharp_tree (T : Tr S X D Y α) (ψ) (E : α → Bool) {J q d n m : ℕ} {ε : ℝ≥0∞} (hψ : mass ψ = 1)
    (hc : T.Caps isAsk (Law.Plain isAsk · J) q d n) (hm : ReprogramMany.Sets ε T.skel m) (b : Bool) {t : ℝ} (ht : 0 < t) :
    hit b (T.shadow ψ) E ≤ hit (!b) (T.shadow ψ) E + (.ofReal t + (J * q + n : ℕ) * m * ε * .ofReal (1 / (4 * t) + 1 / 2)) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨F, hF⟩ := Reset.part J T q d n η (by exact_mod_cast hη) hc
  obtain ⟨T', caps, sim, skel⟩ := hF {x // x ∈ F} Subtype.val fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have near (b : Bool) := (sim ψ).between Subtype.val_injective b (fun a => if E a then 1 else 0) (fun a => by split <;> simp) fun _ => none
  have e : (fun a : Option α => a.elim (0 : ℝ≥0∞) fun a => if E a then 1 else 0) = fun a => if a.elim false E then 1 else 0 := by
    funext a; cases a <;> [simp; rfl]
  simp only [fun a => congrFun e a] at near
  exact (near b).2.trans (add_le_add_left ((sharp_finite T' ψ (·.elim false E) hψ caps (skel.sets ε m hm) b ht).trans
    (add_le_add_left (near _).1 _)) _)
theorem sharp (T : Tr S X D Y Bool) (ψ) {q d h m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hψ : mass ψ = 1)
    (hc : T.Caps isAsk (Law.Plain isAsk · 1) q d h) (hm : ReprogramMany.Sets (.ofReal ε) (T.shadow ψ) m) :
    |ReprogramMany.chance false (T.shadow ψ) - ReprogramMany.chance true (T.shadow ψ)| ≤ √(m * (q + h) * ε) + m * (q + h) * ε / 2 := by
  obtain ⟨T', caps, paths, alike⟩ := prune _ _ _ S T ψ isAsk ⟨_, _, _, _, _, hc, fun _ hf => ⟨1, hf⟩⟩
  have same (b) : hit b (T'.shadow ψ) id = hit b (T.shadow ψ) id := by
    simp only [hit_mean, mean, alike.lawWith_eq]
  have one (b : Bool) : ReprogramMany.chance b (T.shadow ψ) - ReprogramMany.chance (!b) (T.shadow ψ) ≤ √(m * (q + h) * ε) + m * (q + h) * ε / 2 := by
    rw [chance_eq, chance_eq, ← same, ← same, ← one_mul (m * (q + h) * ε : ℝ)]
    nth_rewrite 2 [one_mul]
    refine with_count zero_le_one (by positivity) fun t ht => ?_
    have := sharp_tree T' ψ id hψ (caps _ _ _ _ _ hc) (sets_of_paths paths hm) b (half_pos ht)
    rw [← ENNReal.ofReal_toReal (hit_ne_top (!b) _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast m] at this
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) this).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  exact abs_sub_le_iff.2 ⟨one false, one true⟩

theorem fits_self {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R α) : (through R).Fits o o o p 1 0 :=
  fits_through (fun _ h => h) (by simpa using calls_none p)
/-- The two worlds part only where a drawn list holds a point that was read before. -/
theorem lists_counted {ε : ℝ≥0∞} {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) (b : Bool) (p : ReprogramMany.Player X D Y α) :
    ∀ (n m : ℕ) (T : X → Option Y) (s : Finset X), (∀ x ∉ s, T x = none) → Law.Calls isAsk p n → ReprogramMany.Sets ε p m →
    avg (ReprogramMany.law b p T) φ ≤ avg (ReprogramMany.law (!b) p T) φ + m * (s.card + n : ℕ) * ε := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => le_self_add
  | draw p k ih =>
    intro n m T s hT c hm
    simp only [ReprogramMany.law, avg_bind]
    rw [← psum_const p (m * (s.card + n : ℕ) * ε), ← wsum_add]
    exact wsum_le fun y hy => ih y n m T s hT (c y hy) (hm y hy)
  | ask x k ih =>
    intro n m T s hT c hm
    cases x with
    | ask x =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from c.1)
      cases e : T x with
      | some y =>
        simp only [ReprogramMany.law, e]
        exact (ih y n m T s hT (c.2 y) (hm y)).trans (by gcongr; omega)
      | none =>
        simp only [ReprogramMany.law, e, avg_bind]
        rw [← psum_const (unif Y) (m * (s.card + (n + 1) : ℕ) * ε), ← wsum_add]
        refine wsum_le fun y _ => (ih y n m _ (insert x s) (fun x' hx => ?_) (c.2 y) (hm y)).trans ?_
        · rw [Function.update_of_ne fun h => hx (by simp [h])]; exact hT x' fun h => hx (by simp [h])
        · have : (insert x s).card + n ≤ s.card + (n + 1) := by have := Finset.card_insert_le x s; omega
          gcongr
    | set p =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hm.1)
      have hit : ∑' z, p z * ∑ x ∈ s, ind (fun z : List X × D => x ∈ z.1) z ≤ s.card * ε := by
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine (Finset.sum_le_sum fun x _ => le_trans (le_of_eq ?_) (hm.2.1 x)).trans (by simp)
        rw [PMF.map_apply]
        exact tsum_congr fun z => by by_cases e : x ∈ z.1 <;> simp [ind, e]
      simp only [ReprogramMany.law, avg_bind]
      calc _ ≤ ∑' z, p z * (avg (ReprogramMany.law (!b) (k z) fun x => if (!b) ∧ x ∈ z.1 then none else T x) φ +
            (m * (s.card + n : ℕ) * ε + ∑ x ∈ s, ind (fun z : List X × D => x ∈ z.1) z)) := wsum_le fun z hz => by
            by_cases e : ∃ x ∈ s, x ∈ z.1
            · obtain ⟨x, hx, e⟩ := e
              refine (avg_le_one _ hφ).trans (le_add_left (le_add_left (le_trans (by simp [ind, e])
                (Finset.single_le_sum (f := fun x => ind (fun z : List X × D => x ∈ z.1) z) (fun _ _ => zero_le) hx))))
            · have same (b : Bool) : (fun x => if b ∧ x ∈ z.1 then none else T x) = T := funext fun x => by
                split_ifs with h
                exacts [(hT x fun hx => e ⟨x, hx, h.2⟩).symm, rfl]
              rw [same, same, ← add_assoc]
              exact (ih z n m T s hT (c.2 z) (hm.2.2 z hz)).trans le_self_add
        _ ≤ _ := by
            rw [wsum_add, wsum_add, psum_const, Nat.cast_succ, add_mul, add_mul, one_mul]
            gcongr
            exact hit.trans (by gcongr; simp)
theorem reprogrammingLists : ReprogrammingLists := fun X D Y _ _ m ε hε => by
  refine ⟨fun A q d h c hm => ?_, fun p n c hm => ?_⟩
  swap
  · have one (b : Bool) : ReprogramMany.chance b p ≤ ReprogramMany.chance (!b) p + m * n * ε := by
      have := lists_counted (ind_le (· = true)) b p n m (fun _ => none) ∅ (fun _ _ => rfl) c hm
      rw [avg_true, avg_true, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (ReprogramMany.law (!b) p _) true),
        ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast] at this
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
      simpa [ReprogramMany.chance] using ENNReal.toReal_le_of_le_ofReal (by positivity) this
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one false), sub_le_iff_le_add'.2 (one true)⟩
  have e : (fun x : ReprogramMany.Call X D => x matches .ask _) = isAsk := rfl
  refine ⟨sharp (A.tree ()) A.start hε c.1 (c.2 ()) hm, fun b => ?_⟩
  have := reprogramManyRule _ _ A _ 1 q d h c 1 0 m ε hε X D Y (through _) (fits_self _ _) (by rw [run_through]; exact hm)
  rw [run_through] at this
  simp only [Near, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, mul_comm (q + h : ℝ) m] at this
  cases b
  exacts [this.1, this.2]
omit [Nonempty Y] [Fintype Y] in
theorem sets_tr {ε} {p : Reprogram.Player X D Y α} {m} (h : Reprogram.Sets ε p m) : ReprogramMany.Sets ε (tr toFresh fromFresh p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | ask x => exact fun y => ih y (h y)
    | set p =>
      refine ⟨h.1, fun x => le_trans (le_of_eq ?_) (h.2.1 x), fun z hz => ?_⟩
      · rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
        exact tsum_congr fun z => by simp [one]
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        exact ih y (h.2.2 y hy)
theorem serve_tr {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (r : (x : Q) → R' (e x) → R x) (p : Prog Q R β) :
    (p.serve (fun x (_ : Unit) => (.ask (e x) fun y => .ret (r x y, ()) : Prog Q' R' _)) ()).bind (fun a => .ret a.1) = tr e r p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (e x)) (funext fun y => ih _)
theorem lawOn_whole [Fintype X] (b : Bool) (p : Reprogram.Player X D Y α) (T : X → Option Y) :
    Reprogram.law b p T = (unif (X → Y)).bind fun g => Reprogram.lawOn b p (Reprogram.atop T g) := by
  induction p generalizing T with
  | ret a => simp only [Reprogram.law, Reprogram.lawOn, PMF.bind_const]
  | draw p k ih => simp only [Reprogram.law, Reprogram.lawOn, ih]; exact PMF.bind_comm _ _ _
  | ask x k ih =>
    cases x with
    | ask x =>
      cases e : T x with
      | some y =>
        have o (g : X → Y) : Reprogram.atop T g x = y := by simp [Reprogram.atop, e]
        simp only [Reprogram.law, Reprogram.lawOn, e, o, ih]
      | none =>
        refine (Reprogram.law_ask_none b k e).trans (Eq.trans ?_ (Reprogram.unif_update x _))
        refine congrArg _ (funext fun y => ?_)
        rw [ih]
        refine congrArg _ (funext fun g => ?_)
        have o : Reprogram.atop T (Function.update g x y) = Function.update (Reprogram.atop T g) x y := by
          funext x'; by_cases h : x' = x
          · subst h; simp [Reprogram.atop, e]
          · simp [Reprogram.atop, Function.update_of_ne h]
        simp only [Reprogram.lawOn, o, Reprogram.atop_update, Function.update_self]
    | set p =>
      simp only [Reprogram.law, Reprogram.lawOn]
      refine Eq.trans ?_ (PMF.bind_comm _ _ _)
      refine congrArg _ (funext fun z => Eq.trans ?_ (PMF.bind_comm _ _ _))
      refine congrArg _ (funext fun y => ?_)
      rw [ih]
      cases b
      · rfl
      · simp only [if_true, Reprogram.atop_update]
theorem reprogramming : Reprogramming := fun X D Y _ _ m ε hε => by
  refine ⟨fun A q d h c => ⟨fun hm => ?_, fun P hP hm hM => ?_⟩, fun p n c hm => ?_, fun {_} p b => lawOn_whole b p _⟩
  · let T : Tr A.S X (X × D) Y Bool := (A.tree ()).serve (fun x (_ : Unit) => .ask (toFresh x) fun y => .ret (fromFresh x y, ()))
      (fun a _ => .ret a) ()
    have sh : T.shadow A.start = tr toFresh fromFresh (A.shadow ()) :=
      (shadow_serve_eq _ (every_true _ fun f => stays_unit f) A.start ()).symm.trans (serve_tr _ _ _)
    have mark (x : Reprogram.Call X D) : isAsk (toFresh x) = (x matches .ask _) := by cases x <;> rfl
    have := sharp T A.start hε c.1 (caps_rename mark (fun _ => by trivial) (c.2 ()) fun f hf =>
      plain_served (pointwise_rename mark) hf ()) (by rw [sh]; exact sets_tr hm)
    rw [sh] at this
    simpa only [Reprogram.gap, Reprogram.chance, ReprogramMany.chance, law_tr, ← Reprogram.forgets X D Y] using this
  · have := reprogramRule _ _ A _ 1 q d h c 1 0 m P hP X D Y (through _) (fits_self _ _) (by rw [run_through]; exact hm)
      (by rw [run_through]; exact hM)
    rw [run_through] at this
    simpa only [Nat.cast_one, one_mul, Nat.cast_zero, zero_add] using this
  · exact Reprogram.counted X D Y p n m ε hε c hm
end Quantum.Textbook
