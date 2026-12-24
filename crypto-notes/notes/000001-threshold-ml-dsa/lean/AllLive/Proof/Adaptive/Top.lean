import AllLive.Proof.Adaptive.Own
import AllLive.Proof.All
/-! # Adaptive corruption, by a sum over the sets that may be corrupted -/
noncomputable section
namespace AllLive.Proof
namespace Guess
open Classical Common Common.Hop Function Adaptive
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {C : Finset G.Party} {a b : G.Party → Dig}
attribute [local irreducible] load commit reveal flag respond deal

def high : (x : Ora G.r G.κ ⊕ Act G) → Adaptive.State G → G.Code (Adaptive.Reply G x × Adaptive.State G)
  | .inl z, t => (·, t) <$> call z | .inr x, t => Adaptive.step x t
variable (C) in
def middle : (x : Ora G.r G.κ ⊕ Act G) → Adaptive.State G → Below C (Adaptive.Reply G x × Adaptive.State G)
  | .inl z, t => (·, t) <$> call (Sum.inl z) | .inr x, t => relay C x t
variable (C) in
/-- A win in which all corrupted parties lie in `C`. -/
def within (o : Output) (t : Adaptive.State G) : G.Code Bool := (· && decide (t.taken ⊆ C)) <$> Adaptive.verdict o t
abbrev Moves (G : Setting) := Prog (Ora G.r G.κ ⊕ Act G) (Adaptive.Reply G)
theorem high_grows (x) (t : Adaptive.State G) : Leaves (fun y => t.taken ⊆ y.2.taken) (high x t) := by
  rcases x with z | x | i
  · exact leaves_map _ fun _ => Subset.rfl
  · have := leaves_bind (P' := fun y : _ × Adaptive.State G => t.taken ⊆ y.2.taken) (f := pure) (ask_keeps (t := t) x)
      fun y h => (h.2.1.ge : t.taken ⊆ y.2.taken)
    rwa [bind_pure] at this
  · exact subset_insert ..
variable (g : (z : Ora G.r G.κ) → z.Ans)
theorem dead (p : Moves G Output) (t : Adaptive.State G) (h : ¬ t.taken ⊆ C) :
    val (fun x s => fixed g (high x s)) (fun o s => fixed g (within C o s) true) p t = 0 :=
  Rime.Share.val_dead (fun t => ¬ t.taken ⊆ C) (fun o s d => by simp [within, fixed_map, d])
    (fun x s d y hy e => d ((leaves_fixed (high_grows x s) y hy).trans e)) p t h
theorem unbound {t : Adaptive.State G} (c : #C = G.r.T - 1) (ok : G.r.Ok) (s : t.taken ⊆ C) {ctx msg} (h : Adaptive.Unbound t ctx msg) :
    AllLive.Unbound (theirs C t).bound ctx msg := fun ssid => by
  by_contra n
  push Not at n
  have k : #Cᶜ = G.r.h := by have := ok.size; rw [card_compl, Fintype.card_fin, c, Row.h]; omega
  refine (h ssid).not_ge (k ▸ card_le_card fun i hi => ?_)
  have hi := mem_compl.1 hi
  exact mem_filter.2 ⟨mem_univ _, fun e => hi (s e), (List.mem_filter.1 (n i hi)).1⟩
theorem last_le (c : #C = G.r.T - 1) (ok : G.r.Ok) (o) (t : Adaptive.State G) (s : t.taken ⊆ C) :
    fixed g (within C o t) true ≤ fixed g (AllLive.verdict (G := G.under C) o (theirs C t)) true := by
  unfold within Adaptive.verdict AllLive.verdict
  rw [show (theirs C t).dealt = t.s.dealt from rfl]
  cases t.s.dealt with
  | none => exact le_rfl
  | some d =>
    simp only [fixed_map, fixed_bind, PMF.map_bind, bind_true, fixed_pure, PMF.pure_map]
    refine avg_le_avg fun _ _ => avg_le_avg fun y _ => ?_
    simp only [PMF.pure_apply]
    split_ifs with h h'
    · rfl
    · simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h h'
      exact (h' ⟨h.1.1, h.1.2.1, unbound c ok s h.1.2.2.2⟩).elim
    · exact zero_le
    · rfl
theorem run_le (c : #C = G.r.T - 1) (ok : G.r.Ok) (p : Moves G Output) (t : Adaptive.State G) (I : Inv C a b t) :
    val (fun x s => fixed g (high x s)) (fun o s => fixed g (within C o s) true) p t ≤
      fixed g ((p.serve (middle C) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) >>= fun y => AllLive.verdict (G := G.under C) y.1.1 y.2.2.2) true := by
  induction p generalizing t with
  | ret o => rw [val_ret]; exact last_le g c ok o t I.taken
  | draw q k ih => rw [val_draw]; exact (avg_le_avg fun y _ => ih y t I).trans_eq (bind_true ..).symm
  | ask x k ih =>
    rw [val_ask]
    by_cases hx : ∃ i ∉ C, x = .inr (.corrupt i)
    · obtain ⟨i, hi, rfl⟩ := hx
      exact (avg_pure ..).trans_le ((dead g _ _ fun e => hi (e (mem_insert_self ..))).trans_le zero_le)
    have e : (middle C x (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> high x t := by
      rcases x with z | x
      · rfl
      · exact relay_eq I x fun i e => by_contra fun n => hx ⟨i, n, e ▸ rfl⟩
    have keep : ∀ y ∈ (fixed g (high x t)).support, Inv C a b y.2 := by
      rcases x with z | x | i
      · exact leaves_fixed (leaves_map _ fun _ => I)
      · exact fun y hy => let h := leaves_fixed (ask_keeps x) y hy
          ⟨h.1 ▸ I.own, h.1 ▸ I.other, h.2.1 ▸ I.taken, h.2.2 I.named⟩
      · intro y hy
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨I.own, I.other, insert_subset (by_contra fun n => hx ⟨i, n, rfl⟩) I.taken, I.named⟩
    refine (avg_le_avg fun y hy => ih y.1 y.2 (keep y hy)).trans_eq ?_
    rw [Prog.serve, Law.serve_bind, e, bind_eq, Law.bind_assoc, Law.map_bind, ← bind_eq, fixed_bind, bind_true]
    rfl
theorem guess_run (A : Adaptive.Adversary G) (ek) : (guess C).run A ek = sample (unif (G.Party → Dig)) >>= fun a =>
    Prod.fst <$> (A fun i => (ek i).getD (G.κ.gen (a i)).1).serve (middle C) (start a 0) := by
  have up {α : Type} (p : Below C α) (T) : (plain C p).serve (keeps (guess C).ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  have e : (guess C).host = fun x t => (middle C x t).via fun y => call (Sum.inl y) := by
    funext x t; rcases x with z | x <;> rfl
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  have := up (Prod.fst <$> (A fun i => (ek i).getD (G.κ.gen (a i)).1).serve (middle C) (start a 0)) fun _ => none
  rw [plain, Common.via_map, Common.via_serve] at this
  rw [e]
  exact (congrArg (Prod.fst <$> ·) this).trans ((Functor.map_map ..).trans (id_map _))
theorem avg_seeds (F : (G.Party → Dig) → ℝ≥0∞) :
    avg (unif _) F = avg (unif _) fun b => avg (unif _) fun a => F (C.piecewise a b) := by
  have e : (unif ((G.Party → Dig) × (G.Party → Dig))).map (fun y => (C.piecewise y.2 y.1, C.piecewise y.1 y.2)) = unif _ :=
    Rime.unif_map_invol fun y => by ext i <;> by_cases h : i ∈ C <;> simp [h]
  have pair (Φ : (G.Party → Dig) × (G.Party → Dig) → ℝ≥0∞) : avg (unif _) Φ = avg (unif _) fun b => avg (unif _) fun a => Φ (b, a) := by
    simp only [avg, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [ENNReal.tsum_prod', Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  calc _ = avg (unif ((G.Party → Dig) × (G.Party → Dig))) fun y => F y.1 := by simp only [pair, avg_const]
    _ = _ := by rw [← e, avg_map, pair]; rfl
theorem avg_swap {α β : Type} (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun x => avg q (F x)) = avg q fun y => avg p (F · y) := by
  simp only [avg, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
def opening : G.Code ((G.Party → G.κ.EK) × Adaptive.State G) := do
  let seeds ← sample (unif (G.Party → Dig)); let bytes ← sample (unif Dig)
  pure (fun i => (G.κ.gen (seeds i)).1, start seeds bytes)
theorem within_le (c : #C = G.r.T - 1) (ok : G.r.Ok) (A : Adaptive.Adversary G) :
    lazy Ora.law (play opening high (within C) A) (fun _ => none) true ≤ .ofReal ((AllLive.game (G.under C)).chance ((guess C).run A)) := by
  have e : (AllLive.game (G.under C)).host = fun x s => lower (low C x s) := by funext x s; rcases x with z | x <;> rfl
  have e' : AllLive.game (G.under C) = .on Ora.law (do
      let seeds ← sample (unif (G.Party → Dig)); let bytes ← sample (unif Dig)
      pure (shown (G := G.under C) fun i => (G.κ.gen (seeds i)).1, seeds, bytes, .start)) (low C) fun o s => AllLive.verdict (G := G.under C) o s.2.2 :=
    congrArg (fun h => (⟨Low C, _, _, Ora.law, _, h, _⟩ : Game (Input (G.under C)) (AllLive.Reply (G.under C)) Output)) e
  have (z : Ora G.r G.κ) : Countable z.Ans := by
    rcases z with y | x
    · exact inferInstanceAs (Countable Out)
    · cases x <;> infer_instance
  rw [e', chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (lazy_le _ _ _ (pure false) 1 0 fun g => ?_).trans (by simp [lazy_pure]; rfl)
  rw [one_mul, add_zero]
  refine le_trans ?_ le_self_add
  have hl : fixed g (play opening high (within C) A) true = avg (unif _) fun s => avg (unif Dig) fun y =>
      val (fun x s => fixed g (high x s)) (fun o s => fixed g (within C o s) true) (A fun i => (G.κ.gen (s i)).1) (start s y) :=
    (bind_true ..).trans (congrArg _ (funext fun s => (bind_true ..).trans (congrArg _ (funext fun y => fixed_run ..))))
  rw [hl, avg_seeds (C := C)]
  refine (avg_le_avg fun b _ => ?_).trans_eq (bind_true ..).symm
  refine (avg_swap ..).trans_le ((avg_le_avg fun y _ => ?_).trans_eq (bind_true ..).symm)
  show _ ≤ fixed g (((guess C).run A _).serve (low C) (b, y, .start) >>= _) true
  rw [guess_run]
  refine (avg_le_avg fun a _ => ?_).trans_eq (bind_true ..).symm
  refine (run_le (a := a) (b := b) g c ok _ _ ⟨fun i h => piecewise_eq_of_mem _ _ _ h, fun i h => piecewise_eq_of_notMem _ _ _ h,
    empty_subset _, fun _ _ e => by simp [start, State.start] at e⟩).trans_eq ?_
  have m : mine C a (start (C.piecewise a b) y) = start a 0 := by simp [mine, start, State.start]
  have k : theirs C (start (C.piecewise a b) y) = .start := by simp [theirs, start, State.start]
  have s : (fun i => (G.κ.gen (C.piecewise a b i)).1) = fun i => (shown (G := G.under C) (fun i => (G.κ.gen (b i)).1) i).getD (G.κ.gen (a i)).1 := by
    funext i; by_cases h : i ∈ C <;> simp [shown, h]
  rw [m, k, s]
  refine congrArg (fixed g · true) ?_
  generalize hp : (A _).serve (middle C) (start a 0) = p
  show _ = Prog.bind ((Prod.fst <$> (A _).serve (middle C) (start a 0)).serve (low C) (b, y, .start)) _
  rw [hp]
  exact ((congrArg (Prog.bind · fun r : Output × Low C => AllLive.verdict (G := G.under C) r.1 r.2.2.2)
    (Law.serve_bind (h := low C) p (fun z => .ret z.1) (b, y, .start))).trans
    (Law.bind_assoc ..)).symm
theorem union (ok : G.r.Ok) (A : Adaptive.Adversary G) : lazy Ora.law (play opening high Adaptive.verdict A) (fun _ => none) true ≤
    ∑ C ∈ powersetCard (G.r.T - 1) univ, lazy Ora.law (play opening high (within C) A) (fun _ => none) true := by
  let P := play opening high (fun o t => (·, t.taken) <$> Adaptive.verdict o t) A
  have e (f : Bool → Finset G.Party → Bool) : lazy Ora.law (play opening high (fun o t => (f · t.taken) <$> Adaptive.verdict o t) A)
      (fun _ => none) true = avg (lazy Ora.law P fun _ => none) fun y => indB (f y.1 y.2) := by
    have : play opening high (fun o t => (f · t.taken) <$> Adaptive.verdict o t) A = (fun y => f y.1 y.2) <$> P := by
      simp only [P, play, _root_.map_bind, Functor.map_map]
    rw [this, lazy_map, ← avg_true, avg_map]; rfl
  have v : Adaptive.verdict (G := G) = fun o t => (· && decide (#t.taken < G.r.T)) <$> Adaptive.verdict o t := by
    funext o t; unfold Adaptive.verdict; split
    · simp only [_root_.map_bind, map_pure]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg Prog.ret ?_))
      by_cases h : #t.taken < G.r.T <;> simp [h]
    · rfl
  rw [v, e fun b F => b && decide (#F < G.r.T)]
  refine le_of_le_of_eq ?_ (sum_congr rfl fun C _ => (e fun b F => b && decide (F ⊆ C)).symm)
  simp only [avg]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← mul_sum]; refine mul_le_mul_right ?_ _
  unfold indB; split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨D, h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ y.2) (n := G.r.T - 1) (by omega)
      (by have := ok.size; rw [card_univ, Fintype.card_fin]; omega)
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_powersetCard.2 ⟨subset_univ D, h2⟩))
    simp [h.1, h1]
  · exact zero_le
theorem sum_le (ok : G.r.Ok) (A : Adaptive.Adversary G) : (Adaptive.game G).chance A ≤
    ∑ C ∈ powersetCard (G.r.T - 1) univ, (AllLive.game (G.under C)).chance ((guess C).run A) := by
  have e : (Adaptive.game G).host = fun x s => lower (high x s) := by funext x s; rcases x with z | x <;> rfl
  have e' : Adaptive.game G = .on Ora.law opening high Adaptive.verdict :=
    congrArg (fun h => (⟨_, _, _, Ora.law, _, h, _⟩ : Game (G.Party → G.κ.EK) (Adaptive.Reply G) Output)) e
  rw [e', chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun _ _ => chance_nonneg ..) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => chance_nonneg ..]
  exact (union ok A).trans (sum_le_sum fun C h => within_le (mem_powersetCard.1 h).2 ok A)

/-! ## Counts -/
theorem calls_load {rec i dk p} : Law.Calls (fun _ => true) (load (r := G.r) (κ := G.κ) rec i dk p) (effort G.r) := by
  unfold load
  exact Law.calls_mono (n := 1 + (1 + (1 + (1 + (1 + 0))))) (calls_add (calls_one _) fun _ => calls_ite (calls_add (calls_one _) fun _ =>
    calls_ite (calls_add (calls_one _) fun _ => calls_ite (calls_map _ (Rel.calls_groupOf _)) (calls_pure _)) (calls_pure _))
    (calls_pure _)) (by unfold effort; omega)
theorem calls_step (x : Act G) (t) : Law.Calls (fun _ => true) (Adaptive.step x t) (effort G.r) := by
  have req (x : Req (G.under ∅)) : Law.Calls (fun _ => true) (answer (G := G.under ∅) (State.keys (G := G) t x) (fun ek => deal (fun u => H (.deal t.bytes u))
      (encapsulate (fun u => H (.deal t.bytes u)) ek) ek) (fun d i => load d.record i (G.κ.gen (t.seeds i)).2) x t.s) (effort G.r) :=
    Rel.calls_request (G := G.under ∅) (fun _ => Rel.calls_dealCode (fun _ => calls_one _)
      (fun _ => calls_map _ (calls_one _)) _) (fun _ _ _ => calls_load) x _
  rcases x with x | i
  · rw [Adaptive.step]; refine calls_ite (calls_pure _) ?_
    cases x with
    | commit i =>
      rw [run]; split
      · exact calls_ite (calls_le (n := 0) (calls_sample _) (fun _ => calls_add (m := 0) (Rel.calls_commit _ _) fun _ => calls_pure _)
          (by unfold effort; omega)) (calls_pure _)
      · exact calls_pure _
    | _ => exact calls_map _ (req _)
  · exact calls_pure _
theorem calls_relay {c : Ora G.r G.κ ⊕ Req (G.under C) → Bool} {n k : ℕ} (h : ∀ z, (c (.inl z)).toNat ≤ k) (h' : ∀ x, (c (.inr x)).toNat ≤ n)
    (l : k * effort G.r ≤ n) (x t) : Law.Calls c (relay C x t) n := by
  have o (x t) : Law.Calls c (Adaptive.own C x t) n :=
    Law.calls_mono (calls_via (k := k) (calls_step x t) fun z => calls_call _ (by simpa using h z)) l
  have s (x) : Law.Calls c (send C x) n := calls_call _ (h' x)
  rcases x with x | i
  · rw [relay]; refine calls_ite (o ..) ?_
    cases x <;> rw [forward] <;> first | exact calls_map _ (s _) | exact calls_ite (calls_pure _) (calls_map _ (s _)) |
      exact calls_ite (calls_map _ (s _)) (calls_pure _)
  · exact o ..
theorem counted {A : Adaptive.Adversary G} {q M : ℕ} (h : Adaptive.Counted A q M) :
    AllLive.Counted ((guess C).run A) (q + G.r.work * M) M := by
  have w : 1 * effort G.r ≤ G.r.work := by unfold effort Row.work; nlinarith
  refine ⟨fun ek => ?_, fun ek => ?_⟩ <;> rw [guess_run] <;> refine fun a _ => calls_map _ ?_
  · refine Rel.calls_serve_two (fun x s => ?_) (h.1 _) (h.2 _) _
    rcases x with z | x
    · exact calls_map _ (calls_one _)
    · exact calls_relay (k := 1) (fun _ => le_rfl) (fun _ => Nat.zero_le _) w x s
  · have := Rel.calls_serve_two (c := fun y => !y.isLeft) (o := fun y => !y.isLeft) (w := 0) (h := middle C) (M := q) (fun x s => by
      rcases x with z | x
      · exact calls_map _ (calls_call _ le_rfl)
      · exact calls_relay (k := 0) (fun _ => le_rfl) (fun _ => le_rfl) (by simp) x s) (h.2 fun i => (ek i).getD (G.κ.gen (a i)).1)
      (by simpa using h.1 _) (start a 0)
    simpa using this
end Guess
theorem adaptive : AllLive.Adaptive := fun _ A ok => ⟨Guess.sum_le ok A, fun _ _ _ => Guess.counted⟩
theorem adaptiveBound : AdaptiveBound := fun G α F A q M Qh ok hα π0 qs cnt qc hQ =>
  (Guess.sum_le ok A).trans (Finset.sum_le_sum fun C h => by
    have c := (Finset.mem_powersetCard.1 h).2
    have := ok.size
    exact claim (G.under C) Cᶜ α (F C) _ _ M Qh ok (by show C.card < G.r.T; omega) disjoint_compl_left
      (by rw [Finset.card_compl, Fintype.card_fin, c]; show G.r.N - (G.r.T - 1) = G.r.N - G.r.T + 1; omega) hα π0 qs (Guess.counted cnt) qc
      (by show q + G.r.work * M + G.r.work * (M + 2) ≤ Qh; nlinarith))
end AllLive.Proof
