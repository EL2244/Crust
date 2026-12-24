import ExactSeeds.Shares.Witness.FurtherMacs
import Common.Tools.Law
/-! # Contrast in the game: the test of MACs holds

Let `i` and `j` be two honest holders, and let a program never start `j` on a run that names it as an approver. Then nothing that the parties show
reads the MACs of `j` toward `i`. Each sum that the program gives to `i` for a run with the approver `j` is a guess of a uniform MAC. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open scoped ENNReal

/-- Hosts `h δ` answer as `h₀` does, but on barred calls and on an event `E` that has chance `ε` over `δ` at each test. A program with `n` tests
and no barred call then tells them apart with chance at most `n ε`. -/
theorem guess_le {Q Q' α σ τ D : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ)) (p : PMF D)
    {h : D → (x : Q) → σ → Prog Q' R' (R x × σ)} {h₀ : (x : Q) → σ → Prog Q' R' (R x × σ)} {E : D → Q → σ → Prop}
    {test barred : Q → Bool} {ε : ℝ≥0∞} (same : ∀ δ x s, barred x = false → ¬ E δ x s → h δ x s = h₀ x s)
    (rare : ∀ x s, mean p (fun δ => ind (E δ x s)) ≤ (test x).toNat * ε) {φ : (α × σ) × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1)
    (B : Prog Q R α) : ∀ n s t, B.Calls test n → B.Calls barred 0 →
      mean p (fun δ => mean (lawWith g (B.serve (h δ) s) t) φ) ≤ mean (lawWith g (B.serve h₀ s) t) φ + n * ε := by
  induction B using Prog.induction_do with
  | hp a => exact fun n s t _ _ => le_trans (le_of_eq_of_le (by rfl) (mean_const _ _).le) le_self_add
  | hs β l k ih =>
    intro n s t c b
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun y _ => ih y n s t (c y) (b y)
  | hc x k ih =>
    intro n s t c b
    have free : barred x = false := by simpa using b.1
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    calc _ ≤ mean p fun δ => ind (E δ x s) + mean (lawWith g (h₀ x s) t) fun r => mean (lawWith g ((k r.1.1).serve (h δ) r.1.2) r.2) φ := by
          refine mean_mono _ fun δ _ => ?_
          by_cases e : E δ x s
          · exact (mean_le_one _ fun _ => mean_le_one _ one).trans ((ind_pos e).ge.trans le_self_add)
          · rw [same δ x s free e]; exact le_add_self
      _ ≤ (test x).toNat * ε + mean (lawWith g (h₀ x s) t) fun r =>
            mean (lawWith g ((k r.1.1).serve h₀ r.1.2) r.2) φ + (n - (test x).toNat : ℕ) * ε := by
          rw [mean_add, mean_comm]
          exact add_le_add (rare x s) (mean_mono _ fun r _ => ih _ _ _ _ (c.2 _) (Nat.zero_sub _ ▸ b.2 _))
      _ = _ := by rw [mean_add_const, add_left_comm, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- The order of acts reads MACs at a start only, and their test only for a run that waits. -/
theorem front_macs {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle hash pk)
    (side : G.Side ρ Q R τ) {macs admits} (x) (m : G.Mem ρ) (st : τ)
    (hm : ∀ i r, x = .inr (.start i r) → ∀ m' g st', macs m' i (m.first r g) st' = side.macs m' i (m.first r g) st')
    (ha : ∀ i n y u, x = .inr (.approved i n y) → (m.runs i)[n]? = some (some (false, u)) → admits m i u y st = side.admits m i u y st) :
    front up oracle hash pk { side with macs := macs, admits := admits } x (m, st) = front up oracle hash pk side x (m, st) := by
  rcases x with (y | z) | ask
  · rfl
  · rfl
  cases ask with
  | start i r => simp only [front, hm i r rfl]; rfl
  | approved i n y =>
    simp only [front]; split
    · rename_i u e
      rw [ha i n y u rfl e]; rfl
    · rfl
  | _ => rfl

section Refusing
variable (ρ) {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (i j : G.H)
/-- The parties, but that holder `i` refuses each sum of MACs for a run with the approver `j`. -/
def refusing (hid : G.Streams) : G.Side ρ Q R (State Γ.N (Held ρ)) :=
  { parties ρ C cap hash a s hid with
    admits := fun m l u y st => if l = i ∧ j ∈ u.req.S then pure (False, st) else (parties ρ C cap hash a s hid).admits m l u y st }
/-- The streams with `δ` added to each MAC of `j` toward `i`. -/
def raise (δ : G.Mac) : G.Streams ≃ G.Streams where
  toFun t := { t with mac := fun g l v => t.mac g l v + if l = j ∧ v = i then δ else 0 }
  invFun t := { t with mac := fun g l v => t.mac g l v - if l = j ∧ v = i then δ else 0 }
  left_inv t := by simp
  right_inv t := by simp
variable {C i j}
theorem raise_other (δ : G.Mac) (hid known : G.Streams) (g) {l v : G.H} (n : ¬ (l = j ∧ v = i)) :
    ((raise i j δ hid).mix C known).mac g l v = (hid.mix C known).mac g l v := by simp only [raise, Streams.mix, Equiv.coe_fn_mk, if_neg n, add_zero]
theorem raise_sum (hi : i ∉ C) (hj : j ∉ C) {S : Finset G.H} (h : j ∈ S) (δ : G.Mac) (hid known : G.Streams) (g) :
    ∑ l ∈ S, ((raise i j δ hid).mix C known).mac g l i = ∑ l ∈ S, (hid.mix C known).mac g l i + δ := by
  rw [← sum_erase_add _ _ h, ← sum_erase_add _ _ h, add_assoc,
    sum_congr rfl fun l hl => raise_other δ hid known g fun e => ne_of_mem_erase hl e.1]
  simp [raise, Streams.mix, hi, hj]
end Refusing

variable (W : World) (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (i j : G.H) {α : Type}
/-- The chance that a program ends in `P` against parties with uniform hidden streams. -/
def chanceOver (side : G.Streams → Parties G ρ W) (B : G.Caller ρ W α) (P : α × G.Mem ρ × State Γ.N (Held ρ) → Prop) : ℝ :=
  W.Pr (sample (unif G.Streams) >>= fun hid => P <$> endsOver W (a, image a.2 s) (side hid) B)
/-- The program never starts `j` on a run that names it as an approver. -/
def Unstarted (B : G.Caller ρ W α) : Prop := B.Calls (fun | .inr (.start l r) => l = j ∧ j ∈ r.S | _ => false) 0
/-- It asks `i` for at most `n` tests of MACs. -/
def Tests (B : G.Caller ρ W α) (n : ℕ) : Prop := B.Calls (fun | .inr (.approved l ..) => l = i | _ => false) n
variable {C i j}
/-- **The parties differ from the refusing ones by a guess of a MAC.** -/
theorem macs_hold (hi : i ∉ C) (hj : j ∉ C) (ne : j ≠ i) {B : G.Caller ρ W α} {n : ℕ} (b : Unstarted W j B) (c : Tests W i B n) (P) :
    chanceOver W a s (parties ρ C cap (hashIn G W) a s) B P ≤
      chanceOver W a s (refusing ρ C cap (hashIn G W) a s i j) B P + n / Fintype.card G.Mac := by
  let E (hid : G.Streams) (δ : G.Mac) (x : (W.Q ⊕ G.Hash) ⊕ G.Ask ρ) (z : G.Mem ρ × State Γ.N (Held ρ)) : Prop :=
    ∃ k y u, x = .inr (.approved i k y) ∧ (z.1.runs i)[k]? = some (some (false, u)) ∧ j ∈ u.req.S ∧
      y = ∑ l ∈ u.req.S.erase i, ((raise i j δ hid).mix C z.1.streams).mac u.g l i
  have one (hid t) := guess_le (under W.env.answer (keeps G.uniform)) (unif G.Mac) (E := E hid) (ε := (Fintype.card G.Mac : ℝ≥0∞)⁻¹)
    (h := fun δ => actsOver W (a, image a.2 s) (parties ρ C cap (hashIn G W) a s (raise i j δ hid)))
    (h₀ := actsOver W (a, image a.2 s) (refusing ρ C cap (hashIn G W) a s i j hid)) (φ := fun r => ind (P r.1))
    (fun δ x z free e => front_macs _ _ _ _ (refusing ρ C cap (hashIn G W) a s i j hid) x z.1 z.2 (fun l r hx m g st => ?_)
      fun l k y u hx hu => ?_) (fun x z => ?_) (fun _ => ind_le_one _) B n (Mem.start G ρ, State.start (Held.empty ρ)) t c b
  · let F (side : Parties G ρ W) (t) := mean (lawWith (under W.env.answer (keeps G.uniform)) (B.serve (actsOver W (a, image a.2 s) side)
      (Mem.start G ρ, State.start (Held.empty ρ))) (fun _ => none, t)) fun r => ind (P r.1)
    have form (side : G.Streams → Parties G ρ W) :
        chanceOver W a s side B P = (mean W.env.start fun t => mean (unif G.Streams) fun hid => F (side hid) t).toReal := by
      simp only [F, chanceOver, World.Pr, Env.pr_eq_mean, mean_lawWith_sample_seq, mean_lawWith_map, endsOver, aside, mean_lawWith_serve]
    rw [form, form]
    rw [show (n / Fintype.card G.Mac : ℝ) = (n * (Fintype.card G.Mac : ℝ≥0∞)⁻¹).toReal by simp [div_eq_mul_inv]]
    refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (ENNReal.mul_ne_top (by simp) (by simp)) ?_
    rw [← mean_add_const]
    refine mean_mono _ fun t _ => ?_
    rw [← mean_add_const, ← mean_const (unif G.Mac) (mean (unif G.Streams) _), mean_congr _ fun δ _ =>
      (mean_unif_equiv (raise i j δ) fun hid => F (parties ρ C cap (hashIn G W) a s hid) t).symm, mean_comm]
    exact mean_mono _ fun hid _ => one hid _
  · subst hx
    refine congrArg (fun y => pure (y, st)) (funext fun v => ite_congr rfl (fun h => raise_other δ hid _ _ fun q => ?_) fun _ => rfl)
    simp only [decide_eq_false_iff_not] at free
    exact free ⟨q.1, q.1 ▸ h.1⟩
  · subst hx
    simp only [refusing, parties]
    split_ifs with q
    · obtain ⟨rfl, q⟩ := q
      exact congrArg (fun y => pure (y, z.2)) (eq_false fun k => e ⟨_, y, u, rfl, hu, q, k⟩)
    · rw [sum_congr rfl fun v hv => raise_other δ hid _ _ fun k : v = j ∧ l = i => q ⟨k.2, k.1 ▸ mem_of_mem_erase hv⟩]
  · by_cases e : ∃ δ, E hid δ x z
    · obtain ⟨-, k, y, u, rfl, hu, hs, -⟩ := e
      refine (mean_ind_mono _ (E' := (· = y - ∑ l ∈ u.req.S.erase i, (hid.mix C z.1.streams).mac u.g l i)) ?_).trans ?_
      · rintro δ - ⟨_, _, u', e, hu', -, rfl⟩
        cases e
        cases hu.symm.trans hu'
        rw [raise_sum hi hj (mem_erase.2 ⟨ne, hs⟩), add_sub_cancel_left]
      · simp [mean_ind_eq]
    · exact ((mean_ind_eq_zero _ _).2 fun δ _ k => e ⟨δ, k⟩).le.trans zero_le
theorem chanceOver_zero {side : G.Streams → Parties G ρ W} {B : G.Caller ρ W α} {P}
    (h : ∀ hid, Leaves (fun r => ¬ P r) (endsOver W (a, image a.2 s) (side hid) B)) : chanceOver W a s side B P = 0 := by
  rw [chanceOver, World.Pr, Env.pr_eq_mean, mean_congr _ fun t _ => (mean_ind_eq_zero _ _).2 (lawWith_leaves (P := Not) ?_ t),
    mean_const, ENNReal.toReal_zero]
  exact fun hid => leaves_bind (k := fun r => pure (P r)) (h hid) fun _ => id

variable (i) in
/-- The program `B` names a run and a sum, and holder `i` tests this sum for this run. -/
def thenTest (B : G.Caller ρ W (ℕ × G.Mac)) : G.Caller ρ W (ℕ × G.Answer ρ) := B >>= fun y => (y.1, ·) <$> asks W (.approved i y.1 y.2)
variable (i j) in
/-- The last test has passed on a run with the approver `j`: holder `i` has sent its message, and the run goes on. -/
def Admitted (r : (ℕ × G.Answer ρ) × G.Mem ρ × State Γ.N (Held ρ)) : Prop :=
  (∃ y, r.1.2 = .sent y) ∧ ∃ u, (r.2.1.runs i)[r.1.1]? = some (some (true, u)) ∧ j ∈ u.req.S
/-- **Contrast.** Let `i` and `j` be honest, and let any program compute a sum from all that it has seen. It may drive all parties, but it never
starts `j` as an approver. If it has asked `i` for `n` earlier tests, the sum passes on a run with the approver `j` with chance at most `n + 1`
over the number of MACs. -/
theorem sum_guessed (hi : i ∉ C) (hj : j ∉ C) (ne : j ≠ i) {B : G.Caller ρ W (ℕ × G.Mac)} {n : ℕ} (b : Unstarted W j B)
    (c : Tests W i B n) : chanceOver W a s (parties ρ C cap (hashIn G W) a s) (thenTest W i B) (Admitted i j) ≤
      (n + 1) / Fintype.card G.Mac := by
  have := macs_hold W cap a s hi hj ne (B := thenTest W i B) (n := n + 1)
    (Prog.Calls.bind (b := 0) b fun _ => And.intro le_rfl fun _ => trivial)
    (Prog.Calls.bind (b := 1) c fun _ => And.intro (by simp) fun _ => trivial) (Admitted i j)
  rw [chanceOver_zero (side := refusing ρ C cap (hashIn G W) a s i j), zero_add, Nat.cast_succ] at this
  · exact this
  intro hid
  refine leaves_bind (k := fun r : _ × _ => pure r.1) (leaves_served (P := fun r => ¬ Admitted i j r) ?_ _ _) fun _ h => h
  simp only [thenTest, asks, serve_seq, serve_map, serve_call]
  refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) ?_
  rintro ⟨⟨k, y⟩, m, st⟩ -
  refine leaves_bind (k := fun r => pure _) (P := fun r => ¬ Admitted i j ((k, r.1), r.2)) ?_ fun _ => id
  have shut (z) : Leaves (fun r => ¬ Admitted i j ((k, r.1), r.2)) (closes (refusing ρ C cap (hashIn G W) a s i j hid) m i k z) :=
    leaves_bind (k := fun _ => pure _) (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ h => nomatch h.1
  simp only [actsOver, front]
  split
  · rename_i u e
    by_cases q : j ∈ u.req.S
    · simp only [refusing, q, and_self, if_true, pure_bind, if_false]
      exact shut _
    · simp only [refusing, q, and_false, if_false, parties, pure_bind]
      split_ifs
      · refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ ⟨_, u', h, h'⟩ => q ?_
        simp only [Mem.put, update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, Option.some.injEq] at h
        split_ifs at h
        cases h; exact h'
      · exact shut _
  · exact fun h => nomatch h.1

/-- **The event of the contrast can occur.** Without the test, a program that never starts holder 1 and has asked for no earlier test gets each
sum through at holder 2, on a run with the approver 1. -/
theorem Picks.untested_admits {σ : Slots} {G : Engine (voted σ)} (x : Picks G ρ) (W : World) {cap : ℕ} (a : Rho × Mat) (s : Pair)
    (l : 0 < G.most) (cp : 1 ≤ cap) (F : _ → G.Mac) (hid) : let B := (fun y => (0, F y)) <$> x.opening W
      Unstarted W 1 B ∧ Tests W 2 B 0 ∧
        Leaves (Admitted 2 1) (endsOver W (a, image a.2 s) (untested ρ {0} cap (hashIn G W) a s hid) (thenTest W 2 B)) := by
  refine ⟨?_, ?_, ?_⟩
  iterate 2 simp [Unstarted, Tests, Picks.opening, asks, call, Functor.map, bind, Prog.bind, pure, Prog.Calls]
  have k : Picks.Orderly cap a s (untested ρ {0} cap (hashIn G W) a s hid) := ⟨rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩
  rw [thenTest, bind_map_left]
  refine leaves_bind (k := fun r : _ × _ => pure r.1) (x.opening_waits (P := fun r => Admitted 2 1 r.1) _ k l cp
    (fun g g₀ o h T => ?_) _) fun _ h => h
  have go : (x.view g g₀).Goes (image a.2 s) := ⟨fun e => (nomatch e), fun _ e => nomatch e⟩
  refine Goes.plain (k := fun r => pure (0, r)) ((x.acts_admitted _ k _ g g₀ h rfl).trans rfl) ⟨⟨_, rfl⟩, x.view g g₀, ?_, ?_⟩
  · simp [Mem.put, Picks.waiting, go]
  · simp [Picks.view, Mem.first, Picks.request]
/-- **The same program against the parties of the statement.** With the test of MACs, the program of the control gets a message of Top with
chance at most one over the number of MACs, whatever function gives its sum. -/
theorem Picks.tested_top {σ : Slots} {G : Engine (voted σ)} (x : Picks G ρ) (W : World) {cap : ℕ} (a : Rho × Mat) (s : Pair)
    (l : 0 < G.most) (cp : 1 ≤ cap) (F) : chanceOver W a s (parties ρ {0} cap (hashIn G W) a s) (x.unapproved W F ⟨0, l⟩ (a, image a.2 s))
      (·.1 ≠ none) ≤ 1 / Fintype.card G.Mac := by
  have := macs_hold W cap a s (C := {0}) (i := 2) (j := 1) (by simp) (by simp) (by simp) (B := x.unapproved W F ⟨0, l⟩ (a, image a.2 s))
    (n := 1) ?_ ?_ (·.1 ≠ none)
  rw [chanceOver_zero (side := refusing ρ {0} cap (hashIn G W) a s 2 1), zero_add, Nat.cast_one] at this
  · exact this
  · intro hid
    have k : Picks.Orderly cap a s (refusing ρ {0} cap (hashIn G W) a s 2 1 hid) := ⟨rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩
    refine leaves_bind (k := fun r : _ × _ => pure r.1) (x.opening_waits (P := fun r => r.1.1 = none) _ k l cp (fun g g₀ o h T => ?_) _)
      fun _ h n => n h
    have r : ((x.waiting g g₀).runs 2)[0]? = some (some (false, x.view g g₀)) := by simp [Picks.waiting]
    refine .step (leaves_served (P := fun r => r.1 = .stopped) ?_ _ _) fun r e => by rw [e]; rfl
    simp only [actsOver, front, r, refusing, show 1 ∈ (x.view g g₀).req.S by simp [Picks.view, Mem.first, Picks.request], and_self, if_true,
      pure_bind, if_false]
    exact leaves_bind (k := fun _ => pure _) (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
  all_goals simp [Unstarted, Tests, Picks.unapproved, Picks.opening, asks, call, bind, Prog.bind, pure, Prog.Calls]
end ExactSeeds.Shares.Witness
