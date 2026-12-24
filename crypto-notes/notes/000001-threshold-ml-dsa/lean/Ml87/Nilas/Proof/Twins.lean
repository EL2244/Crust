import Ml87.Nilas.Proof.UFrame
import Ml87.Nilas.Proof.Eval
import Ml87.Nilas.Proof.Steps.All
import Ml87.Nilas.Proof.Steps.LateRel
-- A copy of `Nilas.Proof.Twins` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Two runs with one hash of different lists, or one key id under different hashes

Either needs two of the game's own points with one 64-byte answer. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b : ℕ}

/-! ## Each run's hash and key id are the table's -/
variable (g : (x : Point I.PK P.b) → x.Ans)
def Named (r : Run I.PK P.b) : Prop := r.h = g (.list r.L) ∧ ∀ o, r.opened = some o → o.kid = g (.key r.h o.S o.ds o.salt o.terms)
def Tied (G : State P I) : Prop := ∀ ℓ r, G.runs ℓ = some r → ℓ < G.next ∧ Named g r
variable {g}
theorem Tied.put {G : State P I} (h : Tied g G) {ℓ r r'} (e : G.runs ℓ = some r) (k : Named g r → Named g r') (log) :
    Tied g { G with runs := update G.runs ℓ (some r'), log := log } := fun m q hq => by
  by_cases c : m = ℓ
  · subst c; obtain rfl := Option.some.inj ((update_self m (some r') G.runs).symm.trans hq)
    exact ⟨(h m r e).1, k (h m r e).2⟩
  · exact h m q ((update_of_ne c ..).symm.trans hq)
/-- The step leaves the list, the hash and the opened key. -/
def Same (r : Run IK b) {α : Type} (x : Result IK b α) : Prop := x.2.L = r.L ∧ x.2.h = r.h ∧ x.2.opened = r.opened
theorem Same.named {r : Run I.PK P.b} {α : Type} {x : Result I.PK P.b α} (h : Same r x) (k : Named g r) : Named g x.2 := by
  unfold Named; rw [h.1, h.2.1, h.2.2]; exact k
theorem tied_onRun {α : Type} (ℓ : ℕ) {G : State P I} (h : Tied g G) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (k : ∀ r, Leaves (Same r) (f r)) : Leaves (fun y => Tied g y.2) (onRun P I ℓ G f) :=
  (leaves_onRun ℓ G k).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact h
    · rw [e']; exact h.put e k.named _
variable {a : Rho × Mat}
theorem same_commit (y op) (r : Run I.PK P.b) : Leaves (Same r) (commit P a y op r) := by
  unfold commit; split
  · exact leaves_ite (fun _ => leaves_seq _ fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem same_finish (ops) (r : Run I.PK P.b) : Leaves (Same r) (finish P a ops r) := by
  unfold finish; split
  · exact leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem same_reveal (n salt ds sum ctx M) (r : Run I.PK P.b) : Leaves (Same r) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal; split
  · exact leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite
      (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ =>
        ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem same_answer (n ops) (r : Run I.PK P.b) : Leaves (Same r) (answer P a n ops r) := by
  unfold answer; split
  · exact leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem tied_step (x : Move P I) {s : Held P I} (h : Tied g s.2) : ∀ y ∈ (fixed g (Plan.step P I x s)).support, Tied g y.2.2 := by
  have pass {p : Full P I (x.Reply × State P I)} (e : Nilas.host P I s.1.1 x s.2 = p) (l : Leaves (fun y => Tied g y.2) p) :
      ∀ y ∈ (fixed g (Plan.step P I x s)).support, Tied g y.2.2 := leaves_fixed g (Leaves.map _ (leaves_via (e ▸ l) _))
  cases x with
  | point x => exact pass rfl (Leaves.map _ (Leaves.of_forall (fun _ => h) _))
  | offer p L i =>
    intro y hy
    simp only [Plan.step, Nilas.host] at hy
    split at hy
    · split_ifs at hy
      · simp only [Hop.via_bind, lift_via, via_sample, Hop.via_pure, fixed_map, fixed_bind, PMF.mem_support_map_iff,
          PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hy
        obtain ⟨_, ⟨w, -, op, -, z, hz, rfl⟩, rfl⟩ := hy
        rw [fixed_eval g (show NoDraw (offer P s.1.1 p L i w op) from fun _ _ => trivial), PMF.mem_support_pure_iff] at hz
        subst hz
        intro m q hq
        by_cases c : m = s.2.next
        · subst c; obtain rfl := Option.some.inj ((update_self _ _ s.2.runs).symm.trans hq)
          exact ⟨Nat.lt_succ_self _, rfl, nofun⟩
        · have := h m q ((update_of_ne c ..).symm.trans hq)
          exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  | «open» ℓ S ds salt sum terms =>
    intro y hy
    simp only [Plan.step, Nilas.host, onRun] at hy
    split at hy
    next r e =>
      split_ifs at hy
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
      · simp only [Hop.via_bind, lift_via, Hop.via_pure, fixed_map, fixed_bind, fixed_eval g (noDraw_open ..), PMF.pure_bind, fixed_pure,
          PMF.pure_map, PMF.mem_support_pure_iff] at hy
        subst hy
        refine h.put e (fun k => ?_) _
        rcases eval_open g S ds salt sum terms r with ⟨_, q⟩ | ⟨-, -, -, -, q⟩ <;> rw [q]
        · exact k
        · exact ⟨k.1, fun o ho => by cases ho; rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  | commit ℓ => exact pass rfl (leaves_seq _ fun y => leaves_seq _ fun op => tied_onRun ℓ h (same_commit y op))
  | finish ℓ ops =>
    refine pass rfl (Leaves.bind (tied_onRun ℓ h (same_finish ops)) fun y hy => ?_)
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | reveal ℓ n salt ds sum ctx M =>
    refine pass rfl (Leaves.bind (tied_onRun ℓ h (same_reveal n salt ds sum ctx M)) fun y hy => leaves_pure ?_)
    dsimp only
    split <;> exact hy
  | answer ℓ n ops => exact pass rfl (tied_onRun ℓ h (same_answer n ops))
  | other p ctx M =>
    refine pass rfl ?_
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => h) _)) fun _ => h
    · exact h
  | corrupt p =>
    refine pass rfl ?_
    simp only [Nilas.host]
    split <;> exact h

/-! ## The points that name the runs, and their collisions -/
def isName : Point IK b → Bool | .list _ => true | .key .. => true | _ => false
def nameOf : (x : Point IK b) → x.Ans → Dig | .list _, d => d | .key .., d => d | _, _ => 0
theorem marks_name : Marks (isName (IK := IK) (b := b)) 0 0 1 := by constructor <;> intros <;> first | exact le_rfl | exact Nat.zero_le _
/-- The list of each run, and its key once opened. -/
def namesOf (G : State P I) : List (Point I.PK P.b) := (List.range G.next).flatMap fun ℓ => match G.runs ℓ with
  | none => []
  | some r => .list r.L :: (r.opened.map fun o : Opened => Point.key r.h o.S o.ds o.salt o.terms).toList
theorem length_names (G : State P I) : (namesOf G).length ≤ G.next * 2 := by
  have := List.sum_le_card_nsmul ((List.range G.next).map fun ℓ => (match G.runs ℓ with
    | none => []
    | some r => Point.list (b := P.b) r.L :: (r.opened.map fun o : Opened => Point.key r.h o.S o.ds o.salt o.terms).toList).length) 2
    fun x hx => by
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hx
      split
      · simp
      next r _ => cases r.opened <;> simp
  simpa [namesOf, List.length_flatMap] using this
/-- Each run with the hash `h` has the list `L`. -/
def Lists (G : State P I) (h : Dig) (L : Committee I.PK) : Prop := ∀ ℓ r, G.runs ℓ = some r → r.h = h → r.L = L
theorem not_twins {G : State P I} (h : Tied g G) {L : Committee I.PK}
    (ap : Apart nameOf (((.list L :: namesOf G).filter isName).map fun z => (⟨z, g z⟩ : (z : Point I.PK P.b) × z.Ans))) :
    ¬ Twins G ∧ Lists G (g (.list L)) L := by
  have mem {ℓ r} (e : G.runs ℓ = some r) {z : Point I.PK P.b} (n : isName z)
      (hz : z ∈ Point.list r.L :: (r.opened.map fun o : Opened => Point.key r.h o.S o.ds o.salt o.terms).toList) :
      (⟨z, g z⟩ : (z : Point I.PK P.b) × z.Ans) ∈ ((.list L :: namesOf G).filter isName).map fun z => ⟨z, g z⟩ :=
    List.mem_map.2 ⟨z, List.mem_filter.2 ⟨.tail _ (List.mem_flatMap.2 ⟨ℓ, List.mem_range.2 (h ℓ r e).1, by rwa [e]⟩), n⟩, rfl⟩
  refine ⟨?_, fun ℓ r e q => Point.list.inj (ap _ (mem e rfl List.mem_cons_self) ⟨.list L, _⟩
    (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨.head _, rfl⟩, rfl⟩) ((h ℓ r e).2.1.symm.trans q))⟩
  rintro ⟨ℓ, ℓ', r, r', e, e', ⟨q, ne⟩ | ⟨o, o', ho, ho', q, ne⟩⟩
  · exact ne (Point.list.inj (ap _ (mem e rfl List.mem_cons_self) _ (mem e' rfl List.mem_cons_self)
      ((h ℓ r e).2.1.symm.trans (q.trans (h ℓ' r' e').2.1))))
  · exact ne (Point.key.inj (ap _ (mem e (z := .key r.h o.S o.ds o.salt o.terms) rfl (by simp [ho])) _
      (mem e' (z := .key r'.h o'.S o'.ds o'.salt o'.terms) rfl (by simp [ho']))
      (((h ℓ r e).2.2 o ho).symm.trans (q.trans ((h ℓ' r' e').2.2 o' ho'))))).1
theorem next_step (x : Move P I) (s : Held P I) : Leaves (fun r => r.2.2.next ≤ s.2.next + 1) (Plan.step P I x s) := by
  have run {α : Type} (ℓ) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
      Leaves (fun y => y.2.next ≤ s.2.next + 1) (onRun P I ℓ s.2 f) :=
    (leaves_onRun (X := fun _ _ => True) ℓ s.2 fun _ => Hop.leaves_true _).mono fun y hy => by
      rcases hy with rfl | ⟨r, r', -, -, -, e'⟩
      · exact Nat.le_succ _
      · rw [e']; exact Nat.le_succ _
  refine Leaves.map _ (leaves_via ?_ _)
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => Nat.le_succ _) _)
  | offer p L i =>
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => le_rfl) fun _ => Nat.le_succ _
    · exact Nat.le_succ _
  | «open» ℓ S ds salt sum terms => exact run ..
  | commit ℓ => exact leaves_seq _ fun y => leaves_seq _ fun op => run ..
  | finish ℓ ops =>
    refine Leaves.bind (run ℓ _) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | reveal ℓ n salt ds sum ctx M =>
    refine Leaves.bind (run ℓ _) fun y hy => leaves_pure ?_
    dsimp only
    split <;> exact hy
  | answer ℓ n ops => exact run ..
  | other p ctx M =>
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => Nat.le_succ _) _)) fun _ => Nat.le_succ _
    · exact Nat.le_succ _
  | corrupt p =>
    simp only [Nilas.host]
    split <;> exact Nat.le_succ _
theorem calls_reads {Z : Type} {V : Z → Type} (c : Z → Bool) (l : List Z) : (reads l : Prog Z V _).Calls c l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (Nat.le_add_left 1 _), fun _ => ih.map.mono (by
      have := Bool.toNat_le (c z); simp only [List.length_cons]; omega)⟩
theorem noDraw_reads {Z : Type} {V : Z → Type} (l : List Z) : NoDraw (reads l : Prog Z V _) := by
  induction l with
  | nil => trivial
  | cons z l ih => exact fun _ => noDraw_map _ ih
theorem name_verdict (U runs) (out : Output I) (s : Held P I) : (verdict P I U runs out s).Calls isName 1 := by
  have hash := (marks_name (IK := I.PK) (b := P.b)).hash
  refine Prog.Calls.map (Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.bind (b := 0)
    ((calls_mapM (c := 0) fun _ _ => (Prog.Calls.accepts hash ..).mono (by simp)).mono (by simp)) fun _ => trivial) fun _ =>
    Prog.Calls.bind (b := 0) (calls_certVouch marks_name ..) fun _ => Prog.Calls.bind (b := 0)
      ((calls_mapM (c := 0) fun _ _ => ((Prog.Calls.recompute hash ..).mono (by simp)).map).mono (by simp)) fun _ =>
      Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) ((calls_apart marks_name ..).mono (by simp)) fun _ => trivial)
        fun _ => trivial)
/-- The verdict of `Nilas.Steps`, with no twins, and with the output's list for each run that has its hash. -/
def afterApart (U : ℕ) (y : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop) : Prop :=
  after U (Finset.range U) y ∧ ¬ Twins y.1.2.2 ∧ Lists y.1.2.2 y.2.2.1.h y.1.1.L
variable (P I) in
def verdictApart (U : ℕ) (out : Output I) (s : Held P I) : Code I.PK P.b Bool := (fun y => decide (afterApart U y)) <$> before out s
theorem noDraw_before (out : Output I) (s : Held P I) : NoDraw (before out s) := by
  have hh (y) : NoDraw (hashH (IK := I.PK) (b := P.b) y) := noDraw_call _
  exact noDraw_bind (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_certVouch _ _) fun v => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1)
      fun _ => noDraw_bind (noDraw_apart _ _ _ _) fun _ => trivial
/-- Twins cost one use of the rule on collisions. -/
theorem twins_le {n qS U w qI : ℕ} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) {v : Gains} (hv : v.Bounds Move.isOracle 𝒜) :
    (Game.on Point.law (Plan.first P I n) (Plan.step P I) (verdict P I U (Finset.range U))).chance 𝒜 ≤
      (Game.on Point.law (Plan.first P I n) (Plan.step P I) (verdictApart P I U)).chance 𝒜 +
        v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) := by
  let Γ := Game.on Point.law (Plan.first P I n) (Plan.step P I) (verdict P I U (Finset.range U))
  have form (fin : Bool → Seen (Point.Ans (IK := I.PK) (b := P.b)) → Prop) : Γ.ending isName (fun out s => .list out.L :: namesOf s.2) fin =
      Game.on Point.law (Plan.first P I n) (Plan.step P I) fun out s => verdict P I U (Finset.range U) out s >>= fun y =>
        (fun l => decide (fin y l)) <$> reads ((.list out.L :: namesOf s.2).filter isName) := by
    simp only [Game.ending, Γ, Game.on, lower, Hop.via_bind, Hop.via_map]
    rfl
  obtain ⟨-, rest⟩ := Rule.collides plays fixes splits _ _ _ _ Γ Move.isOracle isName 𝒜
  have spread : Spread Γ isName nameOf (1 / 2 ^ 512) := by
    have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
      rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, unif_apply, card_Dig,
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
    intro z z' y' hz _ _
    cases z <;> first | exact mass _ | cases hz
  refine (((rest v 1 (own P n qS w qI) (profile_routed _ n _ fun x k => weigh_side x le_rfl) hv).1 _ nameOf _
    (by positivity) spread).2 (fun out s => .list out.L :: namesOf s.2) ?_).2.trans (add_le_add ?_ le_rfl)
  · have via {γ : Type} {p : Code I.PK P.b γ} {k : ℕ} (h : p.Calls isName k) : Law.Calls (onSide isName) (lower p) k := by
      simpa [lower] using Hop.calls_via (k := 1) h.law fun x => calls_call (Sum.inr x) (by simp)
    intro i
    refine Hop.Pass.spends_up (Hop.spends_of (via (calls_first marks_name giv.1 n)) (leaves_via
      (X := fun y : ((Rho × Mat) × List I.PK) × Held P I => y.2.2.next = 0)
      (leaves_seq _ fun _ => leaves_seq _ fun _ => by exact rfl) _)) (by simp) fun y j j' e e' =>
      Hop.Pass.mine_mono (mine_of (L := Γ.ending isName (fun out s => .list out.L :: namesOf s.2) fun _ l => ¬ Apart nameOf l)
        (fun s : Held P I => s.2.next) (fun _ => True) (w₀ := cost P.T 0 0 1 + 0 * qI) (N := qS)
        (w₁ := 1 + (qS * 2 + 1)) (fun x s hx => Hop.spends_of (via (calls_step marks_name giv.1 hx s)) (leaves_via (next_step x s) _))
        (fun out s _ h => calls_add (via (name_verdict ..)) fun _ => calls_add (m := 0) (via ((calls_reads ..).mono
          ((List.length_filter_le ..).trans (Nat.succ_le_succ ((length_names _).trans (Nat.mul_le_mul_right 2 h)))))) fun _ => trivial)
        (Hop.leaves_true _) (giv.2 y.1).1.law (by simp [e])) ?_
    have : (cost P.T 0 0 1 + 0 * qI) * qS + (1 + (qS * 2 + 1)) ≤ own P n qS w qI := by
      unfold own cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI), Nat.zero_le (qS * qI)]
    omega
  · refine (congrArg (Game.chance · 𝒜) (form _)).trans_le ?_
    refine on_le _ (fun g s t => s = t ∧ Tied g s.2) (fun g F F' h => avg_le_avg fun y hy => h y.1 y.2 _ ⟨rfl, ?_⟩)
      (fun g x s t F F' e h => e.1 ▸ avg_le_avg fun y hy => h y.1 y.2 _ ⟨rfl, tied_step x e.2 y hy⟩) (fun g out s t e => ?_) 𝒜
    · obtain ⟨keys, e⟩ := leaves_fixed g (Early.first_start n) y hy
      rw [e]; exact nofun
    · obtain ⟨rfl, tied⟩ := e
      rw [verdictApart, verdict_eq, fixed_bind, fixed_map, fixed_map, fixed_eval g (noDraw_before out s), PMF.pure_map, PMF.pure_map,
        PMF.pure_bind, fixed_eval g (noDraw_map _ (noDraw_reads _)), eval_map, eval_reads, PMF.pure_apply]
      split_ifs with c
      · obtain ⟨c1, c2⟩ := @of_decide_eq_true _ (propDecidable _) c.symm
        have e : (eval g (before out s)).1 = (out, s) ∧ (eval g (before out s)).2.2.1.h = g (.list out.L) := by
          simp only [before, eval_bind, eval_pure, certVouch, Nilas.G, eval_call, and_self]
        rw [decide_eq_true (p := afterApart U _) ⟨of_decide_eq_true c1, by rw [e.1, e.2]; exact not_twins tied c2⟩, PMF.pure_apply_self]
      · exact zero_le
end Nilas.U
