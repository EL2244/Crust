import Rep3.EndToEnd.Defs
/-! Keys that are drawn when first used may as well be drawn at the start, and so may the coins of key generation. -/
namespace Faest.Rep3.E2E.Keys
open Prog hiding pure bind
variable {N α β σ : Type} {n : Nat}

/-- The mean over the values of `κ` at the listed names. -/
noncomputable def over : List N → ((N → BitVec n) → Rat) → Rat
  | [], Φ => Φ fun _ => 0
  | x :: L, Φ => avg fun v => over L fun κ => Φ (upd κ x v)

theorem over_const (L : List N) (c : Rat) : over (n := n) L (fun _ => c) = c := by
  induction L <;> simp [over, *]

theorem over_avg [Enum α] (L : List N) (Φ : α → (N → BitVec n) → Rat) :
    over L (fun κ => avg fun a => Φ a κ) = avg fun a => over L (Φ a) := by
  induction L generalizing Φ with
  | nil => rfl
  | cons x L ih => simp only [over, ih]; exact avg_comm _

theorem over_mono (L : List N) {Φ Ψ : (N → BitVec n) → Rat} (h : ∀ κ, Φ κ ≤ Ψ κ) : over L Φ ≤ over L Ψ := by
  induction L generalizing Φ Ψ with
  | nil => exact h _
  | cons x L ih => exact avg_mono fun _ => ih fun _ => h _

theorem over_again {L : List N} {x} (h : x ∈ L) (Φ : (N → BitVec n) → Rat) :
    over L Φ = avg fun v => over L fun κ => Φ (upd κ x v) := by
  induction L generalizing Φ with
  | nil => cases h
  | cons y L ih =>
    by_cases e : x = y
    · subst e
      have (κ : N → BitVec n) (v w) : upd (upd κ x w) x v = upd κ x v := by funext z; unfold upd; split <;> rfl
      simp only [over, this, avg_const]
    · have (κ : N → BitVec n) (v w) : upd (upd κ y w) x v = upd (upd κ x v) y w := by funext z; unfold upd; grind
      simp only [over, this]
      rw [avg_comm]
      exact avg_congr fun w => ih ((List.mem_cons.1 h).resolve_left e) _

def Mean (Φ : (N → BitVec n) → Rat) (r : Rat) : Prop := ∃ L : List N, ∀ L', L ⊆ L' → over L' Φ = r

theorem Mean.const (c : Rat) : Mean (fun _ : N → BitVec n => c) c := ⟨[], fun _ _ => over_const _ _⟩

theorem Mean.average [Enum α] {Φ : α → (N → BitVec n) → Rat} {r : α → Rat} (h : ∀ a, Mean (Φ a) (r a)) :
    Mean (fun κ => avg fun a => Φ a κ) (avg r) := by
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice h
  exact ⟨Enum.elems.flatMap L, fun L' sub => (over_avg _ _).trans (avg_congr fun a =>
    hL a L' fun _ m => sub (List.mem_flatMap.2 ⟨a, Enum.complete a, m⟩))⟩

theorem Mean.expected (p : Prog Sig.empty α) {Φ : α → (N → BitVec n) → Rat} {r : α → Rat} (h : ∀ a, Mean (Φ a) (r a)) :
    Mean (fun κ => p.expect fun a => Φ a κ) (p.expect r) := by
  induction p with
  | pure a => exact h a
  | unif m k ih => simp only [expect_unif]; exact .average ih
  | query q => exact nomatch q

theorem Mean.le {Φ Ψ : (N → BitVec n) → Rat} {r s} (a : Mean Φ r) (b : Mean Ψ s) (h : ∀ κ, Φ κ ≤ Ψ κ) : r ≤ s := by
  obtain ⟨L, a⟩ := a
  obtain ⟨L', b⟩ := b
  rw [← a (L ++ L') (by simp), ← b (L ++ L') (by simp)]
  exact over_mono _ h

section
variable [BEq N]

def patch (c : List (N × BitVec n)) (κ : N → BitVec n) : N → BitVec n := fun x => (c.lookup x).getD (κ x)

theorem lazily_simulate {S S' : Sig} (h : Handler S S' σ) (s) (x : N) (c) :
    (Group.lazily (bits n) x c).simulate h s = (Group.lazily (bits n) x c).bind fun a => .pure (a, s) := by
  unfold Group.lazily; split <;> rfl

theorem lazily_lift {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (x : N) (c) :
    (Group.lazily (bits n) x c).lift g = Group.lazily (bits n) x c := by
  unfold Group.lazily; split <;> rfl

theorem Mean.lazy [LawfulBEq N] (Ψ : BitVec n → (N → BitVec n) → Rat) {r : BitVec n × List (N × BitVec n) → Rat} (x c)
    (h : ∀ v c, Mean (fun κ => Ψ v (patch c κ)) (r (v, c))) :
    Mean (fun κ => Ψ (patch c κ x) (patch c κ)) ((Group.lazily (bits n) x c).expect r) := by
  unfold Group.lazily
  split
  next v e =>
    have : ∀ κ, patch c κ x = v := by simp [patch, e]
    simp only [this]; exact h v c
  next e =>
    simp only [bind_eq, pure_eq, expect_bind, expect_pure, expect_bits]
    obtain ⟨L, hL⟩ := Mean.average fun v => h v ((x, v) :: c)
    refine ⟨x :: L, fun L' sub => ?_⟩
    rw [← hL L' fun _ m => sub (.tail _ m), over_again (sub (.head _)), over_avg]
    refine avg_congr fun v => congrArg _ (funext fun κ => ?_)
    have : patch c (upd κ x v) = patch ((x, v) :: c) κ := funext fun y => by
      by_cases q : y = x
      · simp [patch, q, e, upd]
      · simp [patch, q, upd, List.lookup_cons, beq_eq_false_iff_ne.2 q]
    rw [this]; simp [patch]

end
variable (D : Scenario)

theorem mean_keys (h : Handler (Boxes D.C) Sig.empty σ) (f : α → σ → Rat) (p : Prog (Needs D.C) α) (c s) :
    Mean (fun κ : KeyFn D.C => ((p.lift (S := Needs D.C) (D.fixKeys (patch c κ))).simulate h s).expect fun r => f r.1 r.2)
      (((p.simulate (keys D.C) c).simulate h s).expect fun r => f r.1.1 r.2) := by
  induction p generalizing c s with
  | pure a => exact .const (f a s)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact .average fun i => ih i c s
  | query q k ih =>
    cases q with
    | box m =>
      simp only [lift_query, simulate_query, Scenario.fixKeys, keys, ask, query_bind, pure_eq, pure_bind', expect_bind]
      exact .expected _ fun r => ih r.1 c r.2
    | key x =>
      simp only [lift_query, simulate_query, Scenario.fixKeys, keys, pure_bind', simulate_bind, lazily_simulate, expect_bind, expect_pure]
      exact Mean.lazy (fun v κ => (((k v).lift (S := Needs D.C) (D.fixKeys κ)).simulate h s).expect fun r => f r.1 r.2) x c
        fun v c => ih v c s

theorem mean_prf (f : α → Rat) (p : Prog (Static.PrfSig (trio D.C)) α) (c) :
    Mean (fun κ : KeyFn D.C => (p.lift (S := Static.PrfSig (trio D.C)) (D.fixPrf (patch c κ))).expect f)
      (Thr.ex D.H (p.simulate (Static.realPrf D.prf) c) fun r => f r.1) := by
  have lz (x : Static.KeyName (trio D.C)) (c g) :
      Thr.ex D.H (Group.lazily (bits (2 * D.C.P.lam)) x c) g = (Group.lazily (bits (2 * D.C.P.lam)) x c).expect g := by
    rw [Thr.ex, Thr.under, lazily_lift]
  induction p generalizing c with
  | pure a => exact .const (f a)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif, Thr.ex_unif]; exact .average fun i => ih i c
  | query q k ih =>
    cases q with
    | ro q => exact ih (D.H q) c
    | coins x y =>
      simp only [simulate_query, Static.realPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure, lz]
      exact Mean.lazy (fun v κ => ((k (D.prf.coins v y)).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect f) x c
        fun v c => ih _ c
    | mask x y =>
      simp only [simulate_query, Static.realPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure, lz]
      exact Mean.lazy (fun v κ => ((k (D.prf.mask v y)).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect f) x c
        fun v c => ih _ c

/-! ## Key generation runs at most once -/
variable (M : Simulation D.C)

def generation : Prog Sig.empty Output := D.runProgram .keyGen ⟨0, 0⟩ fun _ => []

theorem already (kg) (X : Prog (Boxes D.C) α) (s : Boxed D.C) (h : (s .keyGen).2.isSome = true) :
    X.simulate (D.idealBoxes M (D.runWith kg)) s = X.simulate (D.idealBoxes M D.runProgram) s := by
  induction X generalizing s with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i s h)
  | query m k ih =>
    simp only [simulate_query, Scenario.idealBoxes, bind_assoc', pure_bind']
    refine congrArg _ (funext fun I => ?_)
    by_cases e : m.job = .keyGen
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
      simp only [e, ho, pure_bind']
      exact ih _ _ (by simp)
    · simp only [Scenario.runWith, ite_eq_right e]
      exact congrArg _ (funext fun out => ih _ _ (by rwa [update_other _ _ (Ne.symm e)]))

theorem upfront (X : Prog (Boxes D.C) α) (s f) : (X.simulate (D.idealBoxes M D.runProgram) s).expect f =
    (generation D).expect fun kg => (X.simulate (D.idealBoxes M (D.runWith kg)) s).expect f := by
  induction X generalizing s with
  | pure a => simp only [simulate_pure, expect_const]
  | unif m k ih => simp only [simulate_unif, expect_unif, ih]; exact (expect_avg_comm _ _).symm
  | query m k ih =>
    simp only [simulate_query, Scenario.idealBoxes, expect_bind, expect_pure]
    rw [expect_comm (generation D)]
    refine congrArg _ (funext fun I => ?_)
    split
    · simp only [expect_bind, expect_pure]
      by_cases e : m.job = .keyGen
      · simp only [e, Scenario.runWith, ite_true, expect_pure]
        refine congrArg (generation D).expect (funext fun kg => ?_)
        rw [already D M kg _ _ (by simp)]
      · simp only [Scenario.runWith, ite_eq_right e, ih]
        exact expect_comm _ _ _
    · exact ih _ _

end Faest.Rep3.E2E.Keys
