import Sylvanite.Witness.PrfTools
import Sylvanite.Spec.Final.Poprf
/-!
The POPRF game can be won. Whoever predicts an output without a ticket for it wins against every
simulator; so does anyone who can compute the function from the public key, or from answers under
another tag. The advantage is at least the chance of predicting, less the chance `μ` of a guess.
-/
open ENNReal
namespace Sylvanite.Witness
open Sylvanite.Comp hiding pure
open Privacy Final Final.Model Final.Scheme
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak)

/-- Runs `c`, then asks for the output at `p` and tells whether `c` predicted it. -/
def predict (c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)) (p : Triple) :
    M.Adv Srv (Srv.Ans Leak) Bool := do
  let o ← c
  let r ← call (RG := Srv.Ans Leak) (.value p.1 p.2.1 p.2.2)
  pure (decide (o.isSome ∧ o = r.2))

/-- The calls that give a ticket for `p` or touch its value, if a request gives `n` tickets. -/
def touches (n : ℕ) (p : Triple) : Srv → ℕ
  | .corrupt i => if i = p.1 then 1 else 0
  | .eval i t _ => if (i, t) = (p.1, p.2.1) ∧ n ≠ 0 then 1 else 0
  | .value i t _ | .check i t _ _ | .session i t _ _ =>
    if (i, t) = (p.1, p.2.1) then 1 else 0
  | _ => 0

/-- No ticket for `p`, and no value drawn there. -/
structure Fresh (n : ℕ) (p : Triple) (b : Book) (f : Fn) : Prop where
  corrupt : p.1 ∉ b.corrupt
  cnt : b.cnt p.1 p.2.1 * n = 0
  used : p ∉ f.used
  table : f.table.get p = none

variable {S X} {p : Triple} {b : Book}

theorem rand_fresh {p' : Triple} {f : Fn} (h : Fresh S.nOut p b f) (e : p' ≠ p) :
    ∀ o ∈ (S.rand p' f).support, Fresh S.nOut p b o.2 := by
  intro o ho
  simp only [rand, PMF.support_map] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  refine ⟨h.1, h.2, h.3, ?_⟩
  rcases mem_support_ro _ ha with ⟨-, e'⟩ | ⟨-, -, e'⟩ <;> simp only [e']
  exacts [h.4, (Log.get_cons_ne e.symm _ _).trans h.4]

theorem rands_fresh {i t} (e : (i, t) ≠ (p.1, p.2.1)) (xs : List Bytes) {f : Fn} (h : Fresh S.nOut p b f) :
    ∀ o ∈ (S.rands i t xs f).support, Fresh S.nOut p b o.2 := by
  induction xs generalizing f with
  | nil => intro o ho; simp [rands] at ho; subst ho; exact h
  | cons x xs ih =>
    intro o ho
    simp only [rands, PMF.mem_support_bind_iff, PMF.support_map] at ho
    obtain ⟨a, ha, c, hc, rfl⟩ := ho
    exact ih (rand_fresh h (fun c => e (by rw [← c])) a ha) c hc

theorem limited_fresh (p' : Triple) (f : Fn) (h : Fresh S.nOut p b f) :
    Always (fun o => Fresh S.nOut p b o.2) (S.limited (Q' := Q') (R' := R') b p' f) := by
  by_cases e : p' = p
  · subst e
    rw [limited, if_neg (not_or.2 ⟨h.1, h.3⟩), h.2, if_neg (by simp)]
    exact ⟨h.1, h.2, h.3, h.4⟩
  unfold limited
  split_ifs
  · exact (Always.coin (rand_fresh h e)).map fun _ => id
  · exact (Always.coin (rand_fresh (f := { f with used := p' :: f.used })
      ⟨h.1, h.2, by simp [h.3, Ne.symm e], h.4⟩ e)).map fun _ => id
  · exact ⟨h.1, h.2, h.3, h.4⟩

theorem simStep_fresh (q) (s : X.σ × Fn) (h : Fresh S.nOut p b s.2) :
    Always (fun o => Fresh S.nOut p b o.2.2) (S.simStep X b q s) := by
  refine (Always.sim (I := Fresh S.nOut p b) (w := fun _ => 0) (fun q f _ hf => ?_) (Cost.zero _) h).map
    fun _ => id
  rcases q with q | q
  · exact (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).map fun _ _ => hf
  · exact (limited_fresh q f hf).subst _

theorem Fresh.book {b' : Book} {f} (h : Fresh S.nOut p b f) (h1 : p.1 ∉ b'.corrupt)
    (h2 : b'.cnt p.1 p.2.1 * S.nOut = 0) : Fresh S.nOut p b' f := ⟨h1, h2, h.3, h.4⟩

theorem answer_fresh {f r} (h : Fresh S.nOut p b f) (e : ¬ ((r.1, r.2.1) = (p.1, p.2.1) ∧ S.nOut ≠ 0)) :
    Fresh S.nOut p (b.answer r) f := by
  unfold Book.answer
  split_ifs
  · exact h
  refine h.book h.1 ?_
  by_cases c : S.nOut = 0
  · simp [c]
  · simpa only [if_neg fun e' => e ⟨Eq.symm e', c⟩, add_zero] using h.2

theorem step_fresh (q) (s : Book × X.σ × Fn) (hq : Sum.elim (fun _ => 0) (touches S.nOut p) q = 0)
    (h : Fresh S.nOut p s.1 s.2.2) : Always (fun o => Fresh S.nOut p o.2.1 o.2.2.2) (S.idealStep X q s) := by
  rcases q with q | q
  · exact (simStep_fresh _ _ h).map fun _ => id
  have ne : ∀ {a : Prop} [Decidable a], (if a then 1 else 0) = 0 → ¬ a := fun h c => by simp [c] at h
  cases q with
  | key | upkeep | start | finish =>
    exact (simStep_fresh _ _ h).map fun _ h => ⟨h.1, h.2, h.3, h.4⟩
  | corrupt i =>
    have h' : Fresh S.nOut p (S.note s.1 (.corrupt i) none) s.2.2 := by
      simp only [note]
      split_ifs
      exacts [h.book (by simp [h.1, Ne.symm (ne hq)]) h.2, h]
    exact (simStep_fresh _ _ h').map fun _ => id
  | eval i t req =>
    refine Always.map (P := fun o => Fresh S.nOut p (S.note s.1 (.eval i t req) o.1) o.2.2)
      ((simStep_fresh _ _ h).bind ?_) fun _ => id
    rintro ⟨⟨l, _ | _⟩, s'⟩ h'
    · exact h'
    · exact (simStep_fresh _ _ (answer_fresh (r := (i, t, S.reqId req)) h' (ne hq))).map fun _ => id
  | value i t x =>
    refine Always.map (P := fun o => Fresh S.nOut p s.1 o.2.2) ((simStep_fresh _ _ h).bind ?_)
      fun _ h => ⟨h.1, h.2, h.3, h.4⟩
    rintro ⟨⟨l, _ | _⟩, s'⟩ h'
    · exact h'
    · exact (Always.coin (rand_fresh h' fun c => ne hq (by rw [← c]))).map fun _ => id
  | check i t x y =>
    refine Always.map (P := fun o => Fresh S.nOut p s.1 o.2.2) ((simStep_fresh _ _ h).bind ?_)
      fun _ h => ⟨h.1, h.2, h.3, h.4⟩
    rintro ⟨⟨l, ok⟩, s'⟩ h'
    exact (Always.coin (rand_fresh h' fun c => ne hq (by rw [← c]))).bind fun o ho =>
      (simStep_fresh _ (s'.1, o.2) ho).map fun _ => id
  | session i t xs shown =>
    refine Always.map (P := fun o => Fresh S.nOut p s.1 o.2.2) ((simStep_fresh _ _ h).bind ?_)
      fun _ h => ⟨h.1, h.2, h.3, h.4⟩
    rintro ⟨⟨l, req, resp, ok⟩, s'⟩ h'
    dsimp only
    split_ifs
    · exact h'
    · exact (Always.coin (rands_fresh (ne hq) xs h')).map fun _ => id

variable (S X)

/-- In the ideal world a prediction without a ticket is a guess, whatever the simulator. -/
theorem ideal_predict {c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)} (hc : Calls c (touches S.nOut p) 0)
    {μ : ℝ≥0∞} (hμ : ∀ y, S.out y ≤ μ) : S.ideal X (predict c p) true ≤ μ := by
  rw [← pr_true_eq, ideal, Model.run, pr_bind_ex]
  refine ex_le_of_le _ fun s₀ _ => ?_
  rw [Pr_map, predict, sim_bind, map_bind]
  refine (Always.sim (I := fun s => Fresh S.nOut p s.1 s.2.2) step_fresh hc
    ⟨by simp, by simp, by simp, rfl⟩).pr_le _ (fun a s h => ?_) _
  simp only [call, sim_bind, sim_ask, idealStep, idealCall, map_bind, bind_map_left, bind_assoc]
  refine (simStep_fresh _ _ h).pr_le _ ?_ _
  rintro ⟨⟨l, _ | _⟩, s'⟩ s h'
  · rcases a with ⟨_ | y, a⟩ <;> simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, bind_map_left, run_bind, run_coin, rand,
      ro_of_none _ h'.4, PMF.map_comp, PMF.bind_map, Function.comp_def, sim_pure, pure_def]
    simp only [run_map, run_pure, PMF.pure_map, pr_bind_ex, Pr_pure, decide_eq_true_eq]
    rcases a.1 with _ | y
    · simp [Ex]
    · refine le_trans (le_of_eq ?_) (hμ y)
      simp [Ex]

/-- **POPRF is won by a prediction without a ticket**, against every simulator. -/
theorem predict_le_poprf {c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)}
    (hc : Calls c (touches S.nOut p) 0) {μ : ℝ≥0∞} (hμ : ∀ y, S.out y ≤ μ) :
    S.real (predict c p) true ≤ S.poprfAdv X (predict c p) + μ :=
  (le_add_adv _ _).trans ((add_le_add (ideal_predict S X hc hμ) le_rfl).trans_eq (add_comm ..))

/-! ### Two ways to predict, in the random-oracle model -/
section rom
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The probability that KeyGen returns a key on which `play` returns `true`. -/
noncomputable def onKey (play : S.SK → Bytes → Comp Q R Bool) : ℝ≥0∞ :=
  out (unif R) (coin S.seed >>= S.keyGen >>= fun k => k.2.elim (pure false) fun k => play k.1 k.2)
    [] true

/-- `sk` and `pk` can come out of KeyGen under the hash function `H`. -/
def Honest (H : ∀ q, R q) (sk : S.SK) (pk : Bytes) : Prop :=
  ∃ seed ∈ S.seed.support, ∃ l, (l, some (sk, pk)) ∈ ((S.keyGen seed).eval H).support

variable {τ : Type}

theorem onKey_le (pre : S.SK → Bytes → Comp Q R τ) (E : τ → Bool)
    (rest : S.SK → Bytes → τ → Comp Q R Bool)
    (h : ∀ H sk pk, Honest S H sk pk → ∀ a ∈ ((pre sk pk).eval H).support, E a →
      ∀ b ∈ ((rest sk pk a).eval H).support, b = true) :
    onKey S (fun sk pk => E <$> pre sk pk) ≤ onKey S fun sk pk => pre sk pk >>= rest sk pk := by
  let c : Comp Q R (Option ((S.SK × Bytes) × τ)) := coin S.seed >>= S.keyGen >>= fun k =>
    k.2.elim (pure none) fun k => (fun a => some (k, a)) <$> pre k.1 k.2
  let k : Option ((S.SK × Bytes) × τ) → Comp Q R Bool := fun a =>
    a.elim (pure false) fun a => rest a.1.1 a.1.2 a.2
  let e : Option ((S.SK × Bytes) × τ) → Bool := fun a => a.elim false fun a => E a.2
  have e1 : onKey S (fun sk pk => E <$> pre sk pk) = out (unif R) (e <$> c) [] true := by
    simp only [onKey, c, map_bind]
    congr 3; funext k; rcases k with ⟨l, _ | k⟩
    · rfl
    · simp [e]
  have e2 : (onKey S fun sk pk => pre sk pk >>= rest sk pk) = out (unif R) (c >>= k) [] true := by
    simp only [onKey, c, bind_assoc]
    congr 3; funext seed; congr 1; funext k; rcases k with ⟨l, _ | k⟩
    · rfl
    · simp only [Option.elim, bind_map_left]; rfl
  rw [e1, e2, ← pr_true_eq, out, run_map, PMF.map_comp, Pr_map]
  refine le_trans (le_of_eq ?_) (pr_le_out (unif R) c k (e · = true) ?_ [])
  · rw [out, Pr_map]; rfl
  rintro H (_ | a) ha he
  · cases he
  simp only [c, eval_bind, PMF.mem_support_bind_iff] at ha
  obtain ⟨⟨l, _ | k⟩, ⟨seed, hs, hk⟩, ha⟩ := ha
  · simp at ha
  simp only [Option.elim, eval_map, PMF.support_map, Set.mem_image, Option.some.injEq] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact h H _ _ ⟨seed, by simpa using hs, l, hk⟩ b hb he

/-- A game that starts by asking for a key. -/
theorem onKey_le_real {f : S.SK → Bytes → Comp Q R Bool}
    {rest : List Leak × Option (Bytes × Bytes) → (rom Q R).Adv Srv (Srv.Ans Leak) Bool}
    (h : ∀ l sk pk L, out (unif R) (f sk pk) L true ≤ out (unif R) (down (Prod.fst <$>
        serve S.servers (rest ([l], some (pk, S.ref sk))) { keys := [some (sk, pk)] })) L true) :
    onKey S f ≤ S.real (call (RG := Srv.Ans Leak) (.key none) >>= rest) true := by
  rw [real, rom_run, onKey, ← pr_true_eq, ← pr_true_eq]
  simp only [serve_bind, serve_call, servers, newSeed, map_bind, down_bind, down_hon, bind_assoc,
    bind_map_left, out_bind, pr_bind_ex]
  refine ex_mono _ fun a _ => ex_mono _ fun ⟨⟨l, k⟩, L⟩ _ => ?_
  rcases k with _ | k
  · simp
  · simpa [ex_pure, pr_true_eq] using h l k.1 k.2 L

variable (t' : Bytes) (start : Bytes → Bytes → Comp Q R (Option (Bytes × τ)))
  (fin : τ → Bytes → Comp Q R (Option Bytes))

/-- Makes a request from the public key, has it answered under the tag `t'`, and finishes. -/
def viaTag : M.Adv Srv (Srv.Ans Leak) (Option Bytes) := do
  let k ← call (RG := Srv.Ans Leak) (.key none)
  let some k := k.2 | pure none
  let some a ← alone (hon (start k.1 k.2)) | pure none
  let r ← call (RG := Srv.Ans Leak) (.eval 0 t' a.1)
  let some r := r.2 | pure none
  alone (hon (fin a.2 r))

/-- Computes a value from the public key alone. -/
def offline (guess : Bytes → Bytes → Comp Q R (Option Bytes)) :
    M.Adv Srv (Srv.Ans Leak) (Option Bytes) := do
  let k ← call (RG := Srv.Ans Leak) (.key none)
  let some k := k.2 | pure none
  alone (hon (guess k.1 k.2))

variable {t x : Bytes} {μ : ℝ≥0∞} (X : Simulator (rom Q R) M' Leak)

/-- **If the function can be computed from the public key, POPRF is lost**: the advantage is at
least the probability that KeyGen and Evaluate succeed, less `μ`. -/
theorem offline_wins {guess : Bytes → Bytes → Comp Q R (Option Bytes)}
    (h : ∀ H sk pk, Honest S H sk pk → ∀ l y, (l, some y) ∈ ((S.evaluate sk t x).eval H).support →
      ∀ o ∈ ((guess pk (S.ref sk)).eval H).support, o = some y) (hμ : ∀ y, S.out y ≤ μ) :
    onKey S (fun sk _ => (·.2.isSome) <$> S.evaluate sk t x)
      ≤ S.poprfAdv X (predict (offline guess) (0, t, x)) + μ := by
  refine le_trans ?_ (predict_le_poprf S X ?_ hμ)
  · refine (onKey_le S _ _ (fun sk pk r =>
      (fun o => decide (o.isSome ∧ o = r.2)) <$> guess pk (S.ref sk)) ?_).trans ?_
    · rintro H sk pk hk ⟨l, _ | y⟩ hy he b hb
      · cases he
      simp only [eval_map, PMF.support_map, Set.mem_image] at hb
      obtain ⟨o, ho, rfl⟩ := hb
      simp [h H sk pk hk l y hy o ho]
    rw [predict, offline, bind_assoc]
    refine onKey_le_real S fun l sk pk L => le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    simp only [map_def]
    rw [out_comm]
    simp [servers, Scheme.onKey, map_def]
  · exact .bind' (m := 0) (Cost.ask _) (fun k => by
      split
      exacts [calls_alone _ _, .pure _ _]) le_rfl

/-- An adversary without a time bound evaluates the function that the public key defines. So no
bound can hold without a computational assumption. -/
theorem fn_wins (h : ∀ H, S.Consistent H) (hd : ∀ H pk ref, ∃ o, (S.fn pk ref t x).eval H = PMF.pure o)
    (hμ : ∀ y, S.out y ≤ μ) :
    onKey S (fun sk _ => (·.2.isSome) <$> S.evaluate sk t x)
      ≤ S.poprfAdv X (predict (offline fun pk ref => S.fn pk ref t x) (0, t, x)) + μ := by
  refine offline_wins S X (fun H sk pk ⟨s, hs, l, hk⟩ l' y hy o ho => ?_) hμ
  obtain ⟨v, hv⟩ := hd H pk (S.ref sk)
  have : some y ∈ ((S.fn pk (S.ref sk) t x).eval H).support := by
    rw [h H s hs l sk pk hk, PMF.support_map]; exact ⟨_, hy, rfl⟩
  rw [hv, PMF.mem_support_pure_iff] at this ho
  rw [ho, this]

/-- **An answer that gives an output it was not counted for loses POPRF**: one under another tag,
or any if requests give no tickets. -/
theorem viaTag_wins (ht : t' ≠ t ∨ S.nOut = 0) (hμ : ∀ y, S.out y ≤ μ) :
    onKey S (fun sk pk => do
        let o ← start pk (S.ref sk) >>= fun a => a.elim (pure none) fun a =>
          S.blindEval sk t' a.1 >>= fun r => r.2.elim (pure none) (fin a.2)
        (fun y => decide (o.isSome ∧ o = y.2)) <$> S.evaluate sk t x)
      ≤ S.poprfAdv X (predict (viaTag t' start fin) (0, t, x)) + μ := by
  refine le_trans ?_ (predict_le_poprf S X ?_ hμ)
  · rw [predict, viaTag, bind_assoc]
    refine onKey_le_real S fun l sk pk L => le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    simp only [serve_bind, serve_alone, down_bind, down_hon, map_def, bind_assoc, pure_bind',
      down_pure]
    refine out_congr _ _ (fun a L => ?_) L
    rcases a with _ | a
    · simp [servers, Scheme.onKey, map_def]
    simp only [Option.elim, serve_bind, serve_call, servers, Scheme.onKey, down_bind, down_hon,
      map_def, bind_assoc, pure_bind', List.getElem?_cons_zero]
    refine out_congr _ _ (fun r L => ?_) L
    rcases r with ⟨l, _ | r⟩ <;> simp [map_def]
  · refine .bind' (m := 0) (Cost.ask _) (fun k => ?_) le_rfl
    split
    swap; · exact .pure _ _
    refine .bind' (m := 0) (calls_alone _ _) (fun a => ?_) le_rfl
    split
    swap; · exact .pure _ _
    refine .bind' (m := 0) (Cost.ask _) (fun r => ?_) (by rcases ht with h | h <;> simp [touches, h])
    split
    exacts [calls_alone _ _, .pure _ _]

/-- The probability that an honest session on `x :: xs` returns the value of Evaluate at `x`. -/
noncomputable def works (t x : Bytes) (xs : List Bytes) : ℝ≥0∞ :=
  onKey S fun sk pk => do
    let o := (← S.session sk pk t (x :: xs)).2.2.2.bind List.head?
    (fun y => decide (o.isSome ∧ o = y.2)) <$> S.evaluate sk t x

/-- The honest client, up to its request and after the response. -/
def clientStart (t : Bytes) (xs : List Bytes) (pk ref : Bytes) : Comp Q R (Option (Bytes × S.St)) := do
  let some ck := (← S.validate pk (some ref)).2 | pure none
  Prod.snd <$> S.blind ck t xs
def clientFin (st : S.St) (resp : Bytes) : Comp Q R (Option Bytes) :=
  (·.1.2.bind List.head?) <$> S.finalize st resp

theorem works_eq (xs) : works S t x xs = onKey S (fun sk pk => do
    let o ← clientStart S t (x :: xs) pk (S.ref sk) >>= fun a => a.elim (pure none) fun a =>
      S.blindEval sk t a.1 >>= fun r => r.2.elim (pure none) (clientFin S a.2)
    (fun y => decide (o.isSome ∧ o = y.2)) <$> S.evaluate sk t x) := by
  unfold works
  refine congrArg _ (funext₂ fun sk pk => ?_)
  simp only [session, request, clientStart, bind_assoc]
  refine congrArg _ (funext fun ⟨_, ck⟩ => ?_)
  rcases ck with _ | ck
  · rfl
  simp only [bind_map_left]
  refine congrArg _ (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | ⟨req, st⟩
  · rfl
  simp only [Option.elim, bind_assoc]
  refine congrArg _ (funext fun ⟨_, r⟩ => ?_)
  rcases r with _ | r
  · rfl
  simp only [clientFin, bind_assoc, bind_map_left]
  rfl

/-- The server ignores the tag and uses `t₀`. -/
def oneTag (t₀ : Bytes) : Scheme Q R Leak :=
  { S with
    blindEval := fun sk _ => S.blindEval sk t₀
    evaluate := fun sk _ => S.evaluate sk t₀
    verify := fun sk _ => S.verify sk t₀ }

/-- **A server that ignores the tag loses POPRF** to an honest client. -/
theorem oneTag_broken {t₀ : Bytes} (ht : t₀ ≠ t) (xs) (hμ : ∀ y, S.out y ≤ μ) :
    works S t₀ x xs ≤ (oneTag S t₀).poprfAdv X
      (predict (viaTag t₀ (clientStart S t₀ (x :: xs)) (clientFin S)) (0, t, x)) + μ :=
  (works_eq S xs).trans_le (viaTag_wins (oneTag S t₀) t₀ _ _ X (.inl ht) hμ)

/-- **No simulator succeeds without tickets**: the count of outputs per request is needed. -/
theorem noTicket_broken (xs) (hμ : ∀ y, S.out y ≤ μ) :
    works S t x xs ≤ Scheme.poprfAdv { S with nOut := 0 } X
      (predict (viaTag t (clientStart S t (x :: xs)) (clientFin S)) (0, t, x)) + μ :=
  (works_eq S xs).trans_le (viaTag_wins { S with nOut := 0 } t _ _ X (.inr rfl) hμ)

end rom
end Sylvanite.Witness
