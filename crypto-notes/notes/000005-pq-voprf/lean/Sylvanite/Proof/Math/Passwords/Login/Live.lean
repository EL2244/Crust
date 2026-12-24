import Sylvanite.Proof.Math.Passwords.Login.Honest
import Sylvanite.Proof.Math.Final.Strings.Basic
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Spec.Final.Correct
/-! Correctness of an honest run from the correctness game of the OPRF. -/
open ENNReal
namespace Sylvanite.Pw.Login
open Final Recover Privacy Draws
open Sylvanite.Comp hiding pure

variable {Leak α β : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

/-- Runs the program up to its blind call number `i` and returns the arguments. -/
noncomputable def upto : Hon S.CK S.St S.SK α → ℕ → List Leak → Comp Bytes H (Option (S.CK × Bytes × Bytes))
  | .pure _, _, _ => pure none
  | .sample p k, i, l => .sample p fun b => upto (k b) i l
  | .query (.oprf (.blind a t x)) _, 0, _ => pure (some (a, t, x))
  | .query (.oprf (.blind a t x)) k, i + 1, l => world S hard (.oprf (.blind a t x)) l >>= fun o => upto (k o.1) i o.2
  | .query q k, i, l => world S hard q l >>= fun o => upto (k o.1) i o.2

variable {X : S.ClientSim} {cK cL cB cE cF cV : ℕ}

theorem upto_cost (hC : S.Costs X cK cL cB cE cF cV) {c : Hon S.CK S.St S.SK α} {P n}
    (h : Sp (price cK cL cB cE cF) P c n) (i l) : SCost (fun _ => 1) (upto S hard c i l) n := by
  induction c generalizing i l n with
  | pure a => trivial
  | sample p k ih => exact fun b hb => ih b (h b hb) i l
  | query q k ih =>
    rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
    case blind => cases i; exacts [trivial, (world_sp hard hC ..).bind (fun _ e => ih _ (h.2 _ e.1) _ _) h.1]
    all_goals exact (world_sp hard hC ..).bind (fun _ e => ih _ (h.2 _ e.1) _ _) h.1

theorem generated_cost (hC : S.Costs X cK cL cB cE cF cV) (c s) : SCost (fun _ => 1) (generated S c s) (cK + cL) :=
  (SP.of_cost (hC.keyGen _)).bind fun ⟨_, o⟩ _ => by
    rcases o with _ | _
    exacts [trivial, (SP.of_cost (hC.validate ..)).bind fun _ _ => trivial]

variable (O : Bytes → Block)

theorem fit_world {q l o} (h : May O (world S hard q l) o) : Call.fit q o.1 := by
  rcases q with _ | _ | _ | _
  case rand => obtain ⟨_, h, rfl⟩ := may_map h; exact length_bytes (by simpa [May, world] using h)
  all_goals trivial

/-- A program makes at most `n` blind calls, so a bad answer is no more likely than the sum of its chances at
each of them. -/
theorem pr_blind (bad : S.CK → Bytes → Bytes → Option (Bytes × S.St) → Prop) {c : Hon S.CK S.St S.SK α} {n P}
    (hc : Sp { start := 1 } P c n) (tr l) (ht : ∀ k t x r, ⟨.oprf (.blind k t x), r⟩ ∈ tr → ¬ bad k t x r) :
    Pr (((c.sim traced tr).sim (world S hard) l).eval O) (fun o => ∃ k t x r, ⟨.oprf (.blind k t x), r⟩ ∈ o.1.2 ∧ bad k t x r) ≤
      ∑ i ∈ Finset.range n, Ex ((upto S hard c i l).eval O) fun o =>
        o.elim 0 fun a => Pr ((S.blind a.1 a.2.1 [a.2.2]).eval O) fun r => bad a.1 a.2.1 a.2.2 r.2 := by
  induction c generalizing n tr l with
  | pure a => exact (pr_eq_zero fun o ho ⟨_, _, _, _, h, b⟩ => by
      cases (PMF.mem_support_pure_iff ..).1 ho; exact ht _ _ _ _ h b).trans_le zero_le
  | sample p k ih =>
    simp only [sim_sample, eval_sample, pr_bind_ex, upto, ex_bind]
    refine (ex_mono _ fun b hb => ih b (hc b hb) tr l ht).trans_eq ?_
    simp only [Ex, Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | query q k ih =>
    have e : ((Comp.query q k).sim traced tr).sim (world S hard) l =
        world S hard q l >>= fun o => ((k o.1).sim traced (⟨q, o.1⟩ :: tr)).sim (world S hard) o.2 := by
      simp [traced]
    have sum : ∀ (p : PMF (q.Ans × List Leak)) (m) (f : ℕ → _ → ℝ≥0∞),
        Ex p (fun o => ∑ i ∈ Finset.range m, f i o) = ∑ i ∈ Finset.range m, Ex p (f i) := fun p m f => by
      simp only [Ex, Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    rw [e, eval_bind, pr_bind_ex]
    by_cases hq : ∃ a t x, q = .oprf (.blind a t x)
    · obtain ⟨a, t, x, rfl⟩ := hq
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hc.1
      rw [show n + Price.of { start := 1 } (Call.oprf (.blind a t x) : Call _ S.St S.SK) = n + 1 from rfl, Finset.sum_range_succ']
      simp only [upto, eval_bind, ex_bind, ← sum, eval_pure, pure_def, ex_pure, Option.elim_some]
      have : Pr ((S.blind a t [x]).eval O) (fun r => bad a t x r.2) =
          Pr ((world S hard (.oprf (.blind a t x)) l).eval O) fun o => bad a t x o.1 := by
        simp only [world, scheme, eval_map, Pr_map]
      rw [this, pr_eq_ex ((world S hard (.oprf (.blind a t x)) l).eval O), ← ex_add]
      refine ex_mono _ fun o ho => ?_
      split_ifs with b
      · exact (Pr_le_one ..).trans le_add_self
      · refine (ih o.1 (hc.2 _ trivial) _ _ fun _ _ _ _ h => ?_).trans le_self_add
        rcases List.mem_cons.1 h with h | h
        · cases h; exact b
        · exact ht _ _ _ _ h
    · have u : ∀ i, upto S hard (.query q k) i l = world S hard q l >>= fun o => upto S hard (k o.1) i o.2 := fun i => by
        rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
        case blind => exact absurd ⟨_, _, _, rfl⟩ hq
        all_goals rfl
      simp only [u, eval_bind, ex_bind, ← sum]
      refine ex_mono _ fun o ho => ih o.1 ((hc.2 _ (fit_world S hard O ho)).mono (fun _ h => h) (Nat.sub_le ..)) _ _
        fun _ _ _ _ h => ?_
      rcases List.mem_cons.1 h with h | h
      · exact absurd ⟨_, _, _, (Sigma.mk.inj h).1.symm⟩ hq
      · exact ht _ _ _ _ h

/-- What correctness needs of the scheme under `O`, and that `shape` describes its keys. -/
structure Solid (shape : Bytes → Option Shape) : Prop where
  keyGen : ∀ s, ∃ o, Gives O (S.keyGen s) o
  evaluate : ∀ sk t x, ∃ o, Gives O (S.evaluate sk t x) o
  made : ∀ s l sk pk, May O (S.keyGen s) (l, some (sk, pk)) → ∃ l' ck sh,
    Gives O (S.validate pk (some (S.ref sk))) (l', some ck) ∧ S.CorrectAt O sk ck ∧
    shape (S.ref sk) = some sh ∧ (S.ref sk).length < 256 ∧
    (∀ t x l req st, May O (S.blind ck t [x]) (l, some (req, st)) →
      req.length < 2 ^ 32 ∧ sh.minReq ≤ req.length ∧ req.length ≤ sh.maxReq) ∧
    ∀ t req l resp, May O (S.blindEval sk t req) (l, some resp) → resp.length = sh.resp

open Classical in
/-- The adversary of the correctness game that plays the run, with its own key as `old` or `new`, up to blind call `i`. -/
noncomputable def player (c₁ c₂ : Stretch) (c : (old new : Both S.CK S.SK) → Party S.CK S.St S.SK Prop) (first : Bool)
    (i : ℕ) (seed _pk : Bytes) : Comp Bytes H (Bytes × List Bytes) := do
  let s ← Comp.coin S.seed
  let (some old, some new) := (← generated S c₁ (if first then seed else s), ← generated S c₂ (if first then s else seed))
    | pure ([], [])
  (·.elim ([], []) fun a => (a.2.1, [a.2.2])) <$> upto S hard (c old new).run i []

theorem player_cost (hC : S.Costs X cK cL cB cE cF cV) {c₁ c₂ c n}
    (h : ∀ old new, SpP (price cK cL cB cE cF) (fun _ => True) (c old new) n) (first i seed pk) :
    (player S hard c₁ c₂ c first i seed pk).prune.QBound (2 * (cK + cL) + n) := by
  refine SP.prune (P := fun _ => True) fun s _ => (generated_cost S hC ..).bind fun a _ =>
    (generated_cost S hC ..).bind fun b _ => ?_
  rcases a with _ | a <;> rcases b with _ | b
  exacts [trivial, trivial, trivial, (upto_cost S hard hC (h a b).run i []).map fun _ _ => trivial]

theorem eval_prune (c : Comp Bytes H α) : c.prune.eval O = c.eval O := by
  have := run_prune (fun q (s : Unit) => PMF.pure (O q, s)) c ()
  rw [eval_eq_run, eval_eq_run] at this
  have := congrArg (PMF.map Prod.fst) this
  rwa [PMF.map_comp, PMF.map_comp, show Prod.fst ∘ (fun a : α => (a, ())) = _root_.id from rfl, PMF.map_id, PMF.map_id] at this

variable {S O} {shape : Bytes → Option Shape} (L : Solid S O shape)

/-- The key is one that KeyGen and Validate give from the seed `s`. It has the costs `c`, is correct, and its
requests and responses have the lengths of its shape. -/
def Made (S : Scheme Bytes H Leak) (O : Bytes → Block) (shape : Bytes → Option Shape) (c : Stretch) (s : Bytes)
    (b : Both S.CK S.SK) : Prop :=
  ∃ l pk l' sh, Gives O (S.keyGen s) (l, some (b.sk, pk)) ∧ Gives O (S.validate pk (some (S.ref b.sk))) (l', some b.pk) ∧
    b.stretch = c ∧ S.CorrectAt O b.sk b.pk ∧ shape b.kref = some sh ∧ b.kref.length < 256 ∧
    (∀ t x l req st, May O (S.blind b.pk t [x]) (l, some (req, st)) →
      req.length < 2 ^ 32 ∧ sh.minReq ≤ req.length ∧ req.length ≤ sh.maxReq) ∧
    ∀ t req l resp, May O (S.blindEval b.sk t req) (l, some resp) → resp.length = sh.resp

include L in
theorem gives_generated (c s) : ∃ o, Gives O (generated S c s) o ∧
    o.elim (∃ l, Gives O (S.keyGen s) (l, none)) (Made S O shape c s) := by
  obtain ⟨⟨l, _ | ⟨sk, pk⟩⟩, h⟩ := L.keyGen s
  · exact ⟨none, by simp only [Gives, generated, eval_bind, h, PMF.pure_bind]; rfl, l, h⟩
  · obtain ⟨l', ck, sh, h1, h2⟩ := L.made _ _ _ _ (may_of h)
    exact ⟨some ⟨S.ref sk, ck, sk, c⟩, by simp only [Gives, generated, eval_bind, h, h1, PMF.pure_bind]; rfl,
      l, pk, l', sh, h, h1, rfl, h2⟩

/-- The session on the key `b` cannot succeed. -/
def Lost (O : Bytes → Block) (b : Both S.CK S.SK) (k : S.CK) (t x : Bytes) (r : Option (Bytes × S.St)) : Prop :=
  (t.length < 1024 ∧ x.length = num(digestBytes)) ∧ b.pk = k ∧ (r = none ∨ ∃ l, Gives O (S.evaluate b.sk t x) (l, none))

open Classical in
theorem lost_le {ok : Bytes → List Bytes → Prop} (hok : ∀ t x : Bytes, t.length < 1024 → x.length = num(digestBytes) → ok t [x])
    {b : Both S.CK S.SK} {pk l} (hv : Gives O (S.validate pk (some (S.ref b.sk))) (l, some b.pk)) (k t x) :
    Pr ((S.blind k t [x]).eval O) (fun r => Lost O b k t x r.2) ≤
      Pr ((if ok t [x] then S.checked b.sk pk t [x] else pure true).eval O) (· = false) := by
  by_cases h : (t.length < 1024 ∧ x.length = num(digestBytes)) ∧ b.pk = k
  swap; · exact (pr_eq_zero fun _ _ e => h ⟨e.1, e.2.1⟩).trans_le zero_le
  obtain ⟨h, rfl⟩ := h
  rw [if_pos (hok _ _ h.1 h.2)]
  simp only [Scheme.checked, Scheme.session, Scheme.request, bind_assoc, eval_bind, hv, PMF.pure_bind, eval_map,
    PMF.bind_map, pr_bind_ex]
  rw [pr_eq_ex]
  refine ex_mono _ fun r _ => ?_
  split_ifs with e
  swap; · exact zero_le
  refine (Pr_true _).ge.trans (Pr_mono _ fun o ho _ => ?_)
  rcases r with ⟨_, _ | ⟨req, st⟩⟩
  · simpa using ho
  obtain ⟨l, e⟩ := e.2.2.resolve_left (by simp)
  obtain ⟨y, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
  rcases y with ⟨_, _, _, _ | ys⟩
  · simpa using ho
  · simp only [List.mapM_cons, List.mapM_nil, eval_bind, eval_map, e, PMF.pure_map, PMF.pure_bind, eval_pure, pure_def,
      PMF.mem_support_pure_iff] at ho
    subst ho
    rcases ys with _ | ⟨_, _⟩ <;> simp

/-- The run with its keys and calls. -/
noncomputable def shown {Q R} (lift : ∀ {γ : Type}, Comp Bytes H γ → Comp Q R γ)
    (w : ∀ q : Call S.CK S.St S.SK, List Leak → Comp Q R (q.Ans × List Leak)) (c₁ c₂ : Stretch)
    (c : (old new : Both S.CK S.SK) → Party S.CK S.St S.SK Prop) :
    Comp Q R (Option ((Both S.CK S.SK × Both S.CK S.SK) × Except Err Prop × Trace (Call.Ans (K := S.CK) (St := S.St) (SK := S.SK)))) := do
  let (s₁, s₂) := (← Comp.coin S.seed, ← Comp.coin S.seed)
  let (some old, some new) := (← lift (generated S c₁ s₁), ← lift (generated S c₂ s₂)) | pure none
  (fun o => some ((old, new), o.1)) <$> ((c old new).run.sim traced []).sim w []

def verdict (o : Option ((Both S.CK S.SK × Both S.CK S.SK) × Except Err Prop × Trace (Call.Ans (K := S.CK) (St := S.St) (SK := S.SK)))) : Prop :=
  o.elim False fun o => o.1.2.kref ≠ o.1.1.kref → o.2.1 = .ok True
/-- A key is missing or a session is lost. -/
def Missed (O : Bytes → Block) (o : Option ((Both S.CK S.SK × Both S.CK S.SK) × Except Err Prop × Trace (Call.Ans (K := S.CK) (St := S.St) (SK := S.SK)))) : Prop :=
  o.elim True fun o => ∃ b ∈ [o.1.1, o.1.2], ∃ k t x r, ⟨.oprf (.blind k t x), r⟩ ∈ o.2.2 ∧ Lost O b k t x r

theorem onFresh_eq (c₁ c₂ c) : onFresh S hard c₁ c₂ c = verdict <$> shown id (world S hard) c₁ c₂ c := by
  simp only [onFresh, shown, map_bind, id]
  congr 1; funext s₁; congr 1; funext s₂; congr 1; funext a; congr 1; funext b
  rcases a with _ | a <;> rcases b with _ | b
  iterate 3 rfl
  simp only [Functor.map_map]
  conv_lhs => rw [← traced_fst (c a b).run [], sim_map]
  simp only [Functor.map_map]; rfl

theorem shown_down (c₁ c₂ c) : (shown upH (worldD S hard) c₁ c₂ c).subst down = shown id (world S hard) c₁ c₂ c := by
  simp only [shown, subst_bind, down_up, id, subst_coin]
  congr 1; funext s₁; congr 1; funext s₂; congr 1; funext a; congr 1; funext b
  rcases a with _ | a <;> rcases b with _ | b
  iterate 3 rfl
  simp only [subst_map, sim_down]

include L in
theorem missed_le {ok : Bytes → List Bytes → Prop} (hok : ∀ t x : Bytes, t.length < 1024 → x.length = num(digestBytes) → ok t [x])
    {c₁ c₂} {c : (old new : Both S.CK S.SK) → Party S.CK S.St S.SK Prop} {n}
    (hc : ∀ old new, SpP { start := 1 } (fun _ => True) (c old new) (n + 1)) :
    Pr ((shown id (world S hard) c₁ c₂ c).eval O) (Missed O) ≤
      ∑ j : Bool × Fin (n + 1), Pr ((S.honest ok (player S hard c₁ c₂ c j.1 j.2)).eval O) (· = false) := by
  classical
  choose g₁ h₁ m₁ using gives_generated L c₁
  choose g₂ h₂ m₂ using gives_generated L c₂
  let β (b : Both S.CK S.SK) (o : Option (S.CK × Bytes × Bytes)) : ℝ≥0∞ :=
    o.elim 0 fun a => Pr ((S.blind a.1 a.2.1 [a.2.2]).eval O) fun r => Lost O b a.1 a.2.1 a.2.2 r.2
  let U (f : Bool) (i : ℕ) (s₁ s₂ : Bytes) : ℝ≥0∞ := match g₁ s₁, g₂ s₂ with
    | some a, some b => Ex ((upto S hard (c a b).run i []).eval O) (β (if f then a else b))
    | a, b => if (if f then a else b) = none then 1 else 0
  have sum : ∀ {γ} (p : PMF γ) (f : Bool × Fin (n + 1) → γ → ℝ≥0∞), Ex p (fun o => ∑ i, f i o) = ∑ i, Ex p (f i) :=
    fun p f => by simp only [Ex, Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  calc _ ≤ Ex S.seed fun s₁ => Ex S.seed fun s₂ => ∑ j : Bool × Fin (n + 1), U j.1 j.2 s₁ s₂ := ?_
    _ = ∑ j : Bool × Fin (n + 1), Ex S.seed fun s₁ => Ex S.seed fun s₂ => U j.1 j.2 s₁ s₂ :=
      (congrArg _ (funext fun _ => sum _ _)).trans (sum _ _)
    _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
  · simp only [shown, eval_bind, eval_coin, id, h₁ _, h₂ _, PMF.pure_bind, pr_bind_ex]
    refine ex_mono _ fun s₁ _ => ex_mono _ fun s₂ _ => ?_
    have one : ∀ f, U f 0 s₁ s₂ = 1 → ∀ x : ℝ≥0∞, x ≤ 1 → x ≤ ∑ j : Bool × Fin (n + 1), U j.1 j.2 s₁ s₂ := fun f e x hx =>
      hx.trans (e ▸ Finset.single_le_sum (f := fun j : Bool × Fin (n + 1) => U j.1 j.2 s₁ s₂) (fun _ _ => zero_le)
        (Finset.mem_univ (f, 0)))
    rcases e₁ : g₁ s₁ with _ | a
    · exact one true (by simp only [U, e₁]; simp) _ (Pr_le_one ..)
    rcases e₂ : g₂ s₂ with _ | b
    · exact one false (by simp [U, e₁, e₂]) _ (Pr_le_one ..)
    simp only [eval_map, Pr_map, Fintype.sum_prod_type, Fintype.sum_bool, U, e₁, e₂, if_true, Bool.false_eq_true, if_false,
      Missed, Option.elim_some, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    refine (Pr_or ..).trans (add_le_add ?_ ?_) <;> rw [Fin.sum_univ_eq_sum_range
      (fun i => Ex ((upto S hard (c a b).run i []).eval O) _)] <;> exact pr_blind S hard O _ (hc a b).run _ _ (by simp)
  · obtain ⟨f, i⟩ := j
    have key : ∀ seed, (Ex S.seed fun s => U f i (if f then seed else s) (if f then s else seed)) ≤
        Pr ((do
          let some (sk, pk) := (← S.keyGen seed).2 | pure false
          let (tag, xs) ← player S hard c₁ c₂ c f i seed pk
          if ok tag xs then S.checked sk pk tag xs else pure true : Comp Bytes H Bool).eval O) (· = false) := fun seed => by
      have m : (if f then g₁ seed else g₂ seed).elim (∃ l, Gives O (S.keyGen seed) (l, none))
          (Made S O shape (if f then c₁ else c₂) seed) := by cases f; exacts [m₂ seed, m₁ seed]
      rcases e : (if f then g₁ seed else g₂ seed) with _ | b <;> rw [e] at m
      · obtain ⟨l, h⟩ := m
        simp only [eval_bind, h, PMF.pure_bind, eval_pure, pure_def, Pr_pure, if_true]
        refine ex_le_of_le _ fun s _ => ?_
        simp only [U]
        split
        · exfalso; cases f <;> simp_all
        · split_ifs <;> simp
      · obtain ⟨l, pk, l', -, h, hv, -⟩ := m
        simp only [player, eval_bind, h, PMF.pure_bind, eval_coin, h₁ _, h₂ _, pr_bind_ex, ex_bind]
        refine ex_mono _ fun s _ => ?_
        simp only [U]
        split
        · rename_i a a' e₁ e₂
          obtain rfl : (if f then a else a') = b := by cases f <;> simp_all
          simp only [e₁, e₂, eval_map, ex_map]
          refine ex_mono _ fun o _ => ?_
          rcases o with _ | o
          exacts [zero_le, lost_le hok hv ..]
        · rw [if_neg (by cases f <;> simp_all)]; exact zero_le
    rw [Scheme.honest, eval_bind, eval_coin, pr_bind_ex]
    refine le_trans (le_of_eq ?_) (ex_mono (f := fun seed => Ex S.seed fun s =>
      U f i (if f then seed else s) (if f then s else seed)) _ fun s _ => (key s).trans_eq ?_)
    swap
    · congr 3; funext o; rcases o with ⟨_, _ | _⟩ <;> rfl
    cases f
    · simp only [Ex, ← ENNReal.tsum_mul_left, Bool.false_eq_true, if_false]
      rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
    · rfl

/-- A collision among the answers. -/
def BadT (t : Trace DR) : Prop :=
  ∃ q r q' r', ⟨.inl q, r⟩ ∈ t ∧ ⟨.inl q', r'⟩ ∈ t ∧ q ≠ q' ∧ first num(digestBytes) r = first num(digestBytes) r'

theorem always_may (O : Bytes → Block) (c : Comp Bytes H α) : Always (R := H) (fun s r => r = O s) (May O c) c := by
  induction c with
  | pure a => exact .pure _ (by simp [May])
  | query q k ih => exact .query _ _ (by rintro _ rfl; exact ih _)
  | sample p k ih => exact .sample _ _ fun b hb => (ih b).mono fun _ h => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h⟩

theorem always_eval {G : Bytes → Block → Prop} {Φ : α → Prop} {c : Comp Bytes H α} (h : Always (R := H) G Φ c)
    (hG : ∀ s, G s (O s)) {a} (ha : May O c a) : Φ a := by
  induction h with
  | pure _ h => cases may_pure ha; exact h
  | query q k _ ih => exact ih _ (hG q) ha
  | sample p k _ ih => obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b hb ha

theorem always_any {Q : Type} {R : Q → Type} {G : ∀ q, R q → Prop} {Φ : α → Prop} {c : Comp Q R α}
    (h : Always (fun _ _ => True) Φ c) : Always G Φ c := by
  induction h with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact .query _ _ fun r _ => ih r trivial
  | sample p k _ ih => exact .sample _ _ ih

def AtO (O : Bytes → Block) : ∀ q : DQ, DR q → Prop
  | .inl s, r => r = O s
  | .inr n, r => r.length = n

/-- The story succeeds on two usable keys if the OPRF works and no hashes collide. -/
def Tells {K St SK} (shape : Bytes → Option Shape) (c : (old new : Both K SK) → Party K St SK Prop) : Prop :=
  ∀ (W : Run K St SK) old new, W.shape = shape → W.keys = [old, new] → new.kref ≠ old.kref →
    (∀ b ∈ [old, new], (shape b.kref).isSome ∧ b.kref.length < 256 ∧ b.stretch.ok) → W.Inj → W.Ok (c old new) (·)

include L in
theorem verdict_of {c₁ c₂ c} (hc : Tells shape c) (h₁ : c₁.ok) (h₂ : c₂.ok) {o}
    (ho : May O (((shown upH (worldD S hard) c₁ c₂ c).sim traced []).subst down) o)
    (hb : ¬ BadT o.2) (hm : ¬ Missed O o.1) : verdict o.1 := by
  classical
  have run : ∀ {γ} {c : Comp DQ DR γ} {Φ}, Always (AtO O) Φ c → ∀ {a}, May O (c.subst down) a → Φ a := fun h _ ha =>
    always_eval (G := fun s r => r = O s) (h.subst (by
      rintro (s | n)
      · exact .ask (R := H) s
      · exact .sample _ _ fun b hb => .pure _ (length_bytes hb))) (fun _ => rfl) ha
  let G' : ∀ q : DQ, DR q → Prop := fun q r => AtO O q r ∧ ⟨q, r⟩ ∈ o.2
  have up : ∀ {γ} (c : Comp Bytes H γ), Always G' (May O c) (upH c) := fun c =>
    (always_may O c).subst fun s => (Always.ask (G := G') (.inl s)).mono fun _ h => h.1
  let G₀ : ∀ q : Call S.CK S.St S.SK, q.Ans → Prop := fun q r => (∃ l l', May O (world S hard q l) (r, l')) ∧
    ∀ s, q = .block s → ⟨.inl (domain ++ s), O (domain ++ s)⟩ ∈ o.2
  have low : ∀ q l, Always G' (fun x => G₀ q x.1) (worldD S hard q l) := by
    rintro (s | n | _ | q) l
    · refine .query (R := DR) (.inl (domain ++ s)) _ fun r h => .pure _ ?_
      obtain rfl : r = O (domain ++ s) := h.1
      exact ⟨⟨l, l, may_of rfl⟩, by rintro _ ⟨⟩; exact h.2⟩
    · refine .query (R := DR) (.inr n) _ fun r h => .pure _ ⟨⟨l, l, ?_⟩, by simp⟩
      simpa [May, world] using mem_bytes.2 h.1
    · exact .pure _ ⟨⟨l, l, may_of rfl⟩, by simp⟩
    · exact (up _).mono fun x h => ⟨⟨l, x.2, h⟩, by simp⟩
  have main : Always G' (fun x => ¬ Missed O x → verdict x) (shown upH (worldD S hard) c₁ c₂ c) := by
    refine .sample _ _ fun s₁ _ => .sample _ _ fun s₂ _ => (up _).bind fun a ha => (up _).bind fun b hb' => ?_
    rcases a with _ | old
    · exact .pure _ fun h => h trivial
    rcases b with _ | new
    · exact .pure _ fun h => h trivial
    obtain ⟨_, e, m₁⟩ := gives_generated L c₁ s₁
    cases may_eq ha e
    obtain ⟨_, e, m₂⟩ := gives_generated L c₂ s₂
    cases may_eq hb' e
    have mm : ∀ b ∈ [old, new], ∃ c s, c.ok ∧ Made S O shape c s b := by simpa using ⟨⟨_, h₁, _, m₁⟩, _, h₂, _, m₂⟩
    choose ev hev using L.evaluate
    let W : Run S.CK S.St S.SK :=
      { shape, keys := [old, new], f := fun s => O (domain ++ s), hard
        F := fun b t x => (ev b.sk t x).2.getD []
        Sess := fun st k tg x req => (∃ l, May O (S.blind k tg [x]) (l, some (req, st))) ∧
          ∀ b ∈ [old, new], b.pk = k → (ev b.sk tg x).2.isSome
        Resp := fun sk tg req resp => ∃ l, May O (S.blindEval sk tg req) (l, some resp)
        Dom := fun s => ⟨.inl (domain ++ s), O (domain ++ s)⟩ ∈ o.2 }
    by_cases hne : new.kref = old.kref
    · exact .map ((Always.triv _).mono fun _ _ _ h => absurd hne h)
    have U : ∀ b ∈ [old, new], (shape b.kref).isSome ∧ b.kref.length < 256 ∧ b.stretch.ok := fun b hb => by
      obtain ⟨c, s, hc, _, _, _, _, -, -, rfl, -, a, b, -⟩ := mm b hb
      exact ⟨by simp [a], b, hc⟩
    have I : W.Inj := fun s s' d d' h => by_contra fun ne =>
      hb ⟨_, _, _, _, d, d', fun e => ne (List.append_cancel_left e), h⟩
    refine .map ((((traced_good _ [] (by simp)).sim low []).and
      (((hc W _ _ rfl rfl hne U I).trace []).sim (fun _ _ => .triv _) [])).mono fun x ⟨h0, h1⟩ hm _ => ?_)
    have corr : ∀ b ∈ [old, new], ∀ {st tg y req}, W.Sess st b.pk tg y req → ∀ o, May O (S.blindEval b.sk tg req) o →
        ∃ resp, o.2 = some resp ∧ ∀ o', May O (S.finalize st resp) o' → o'.1.2 = some [W.F b tg y] := by
      rintro b hb st tg y req ⟨⟨l, h⟩, h'⟩
      obtain ⟨_, _, -, _, _, _, _, -, -, -, c, -⟩ := mm b hb
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h' b hb rfl)
      exact (c _ _ _ _ _ h).2 (fun x => (ev b.sk tg x).2.getD []) (by
        simp only [List.mem_singleton, forall_eq, hv, Option.getD_some]
        exact ⟨(ev b.sk tg y).1, hv ▸ hev ..⟩)
    have := h1 fun e he => ?_
    · revert this
      rcases x.1.1 with _ | p
      exacts [fun h => absurd h (by simp), fun h => by simp only [eq_true h]]
    obtain ⟨⟨l, l', hw⟩, g1⟩ := h0 e he
    rcases e with ⟨s | n | _ | (_ | _ | ⟨sk, tg, req⟩ | _ | ⟨k, tg, y⟩ | ⟨st, resp⟩), r⟩
    · cases may_eq hw rfl
      exact ⟨rfl, g1 _ rfl⟩
    · exact fit_world S hard O hw
    · cases may_pure hw; rfl
    · trivial
    · trivial
    · rintro ⟨b, hb, rfl, st, y, hse⟩
      obtain ⟨z, hz, e⟩ := may_map hw
      cases e
      obtain ⟨resp, e, -⟩ := corr b hb hse _ hz
      have hz' : May O (S.blindEval b.sk tg req) (z.1, some resp) := e ▸ hz
      refine ⟨resp, e, ⟨_, hz'⟩, fun b' hb' eb h hh => ?_⟩
      obtain ⟨_, _, -, _, _, _, _, -, -, -, -, a, -, -, len⟩ := mm b' hb'
      cases a.symm.trans hh
      exact len _ _ _ _ (eb ▸ hz')
    · trivial
    · rintro ⟨⟨b, hb, rfl⟩, hc⟩
      obtain ⟨⟨l₀, z⟩, hz, e⟩ := may_map hw
      obtain rfl : z = r := congrArg Prod.fst e
      have nl : ∀ b' ∈ [old, new], b'.pk = b.pk → ¬ (z = none ∨ ∃ l, Gives O (S.evaluate b'.sk tg y) (l, none)) :=
        fun b' hb' e h => hm ⟨b', hb', _, _, _, _, he, hc, e, h⟩
      rcases z with _ | ⟨req, st⟩
      · exact absurd (.inl rfl) (nl b hb rfl)
      have len : ∀ b' ∈ [old, new], b'.pk = b.pk → req.length < 2 ^ 32 ∧
          ∀ h ∈ shape b'.kref, h.minReq ≤ req.length ∧ req.length ≤ h.maxReq := fun b' hb' e => by
        obtain ⟨_, _, -, _, _, _, _, -, -, -, -, a, -, len, -⟩ := mm b' hb'
        have := len _ _ _ _ _ (e ▸ hz)
        exact ⟨this.1, fun h hh => by cases a.symm.trans hh; exact this.2⟩
      refine ⟨req, st, rfl, ⟨⟨_, hz⟩, fun b' hb' e => ?_⟩, (len b hb rfl).1, fun b' hb' e => (len b' hb' e).2⟩
      by_contra h
      exact nl b' hb' e (.inr ⟨(ev b'.sk tg y).1, (Option.not_isSome_iff_eq_none.1 h) ▸ hev ..⟩)
    · rintro b hb tg y req hse ⟨l₀, hr⟩
      obtain ⟨z, hz, e⟩ := may_map hw
      cases e
      obtain ⟨_, e, h⟩ := corr b hb hse _ hr
      cases e
      simp [h _ hz]
  have a := run (traced_good (G := AtO O) _ [] (by simp)) ho
  have b := run (always_any (main.trace [])) ho
  exact b (fun e he => ⟨a e he, he⟩) hm

theorem shown_sp (hC : S.Costs X cK cL cB cE cF cV) {c₁ c₂} {c : (old new : Both S.CK S.SK) → Party S.CK S.St S.SK Prop} {n}
    (h : ∀ old new, SpP (price cK cL cB cE cF) (fun _ => True) (c old new) n) :
    SP w₁ fit (fun _ => True) (shown upH (worldD S hard) c₁ c₂ c) (2 * (cK + cL) + n) := by
  refine fun _ _ _ _ => (sp_up (generated_cost S hC ..)).bind fun a _ => (sp_up (generated_cost S hC ..)).bind fun b _ => ?_
  rcases a with _ | a <;> rcases b with _ | b
  any_goals trivial
  exact (traced_sp hard hC (h a b).run).map fun _ _ => trivial

theorem sp_traced {w : DQ → ℕ} {c : Comp DQ DR α} {P n} (h : SP w fit P c n) :
    SP w fit (fun _ => True) (c.sim traced []) n :=
  (SP.sim (fun _ => True) (fun q _ _ => (SP.ask q).map (fun _ e => ⟨e, trivial⟩) le_rfl) h trivial).mono fun _ _ => trivial

theorem fresh_correct {shape c₁ c₂ c e} (L : ∀ O, Solid S O shape) (hc : Tells shape c)
    (cost : ∀ {a} old new, SpP a (fun _ => True) (c old new)
      (a.block * 530 + a.rand * 50 + a.start * 10 + a.eval * e + a.fin * 12 + a.hard * 10)) (h₁ : c₁.ok) (h₂ : c₂.ok)
    {ok : Bytes → List Bytes → Prop} (hok : ∀ t x : Bytes, t.length < 1024 → x.length = num(digestBytes) → ok t [x]) {T : ℕ} {ε}
    (hε : ∀ A, (∀ s pk, (A s pk).QBound T) → (rom Bytes H).run (Model.hon (S.honest ok A)) false ≤ ε)
    (hC : S.Costs X cK cL cB cE cF cV) (hT : 2 * (cK + cL) + 530 + 10 * cB + e * cE + 12 * cF ≤ T) :
    Pr ((rom Bytes H).run (Model.hon (onFresh S hard c₁ c₂ c))) (¬ ·) ≤
      20 * ε + T ^ 2 / 2 ^ num(digestBits) := by
  rw [mul_comm e] at hT
  let D := (shown upH (worldD S hard) c₁ c₂ c).sim traced []
  have eD : shown _root_.id (world S hard) c₁ c₂ c = Prod.fst <$> D.subst down := by
    rw [← subst_map, traced_fst, shown_down]
  have at' : ∀ {γ} (O) {τ} (e) (u : τ) (p : Comp Bytes H γ), ((rom Bytes H).at O e u).run (Model.hon p) = p.eval O :=
    fun O _ e u p => by
      rw [Model.rom_at_run]; congr 1
      induction p with
      | pure a => rfl
      | query q k ih => exact congrArg (Comp.query q) (funext ih)
      | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  have key := Model.Pointwise.rom.pr_le_sum (Finset.univ : Finset (Option (Bool × Fin 10)))
    (c := Model.hon (onFresh S hard c₁ c₂ c)) (E := (¬ ·)) (B := fun _ => Prop)
    (d := fun j => Model.hon (j.elim ((fun o => BadT o.2) <$> D.subst down) fun j =>
      (· = false) <$> S.honest ok fun s pk => (player S hard c₁ c₂ c j.1 j.2 s pk).prune))
    (F := fun _ p => p) (a := fun _ => 1) (ε := 0) fun O _ _ e u => by
    have a := fun {γ} (p : Comp Bytes H γ) => at' O e u p
    simp only [one_mul, add_zero, Fintype.sum_option, Option.elim]
    erw [a, a, Finset.sum_congr rfl fun j _ => congrArg (Pr · _) (a _)]
    simp only [eval_map, Pr_map]
    have pr : ∀ A, (S.honest ok fun s pk => Comp.prune (A s pk)).eval O = (S.honest ok A).eval O := fun A => by
      simp only [Scheme.honest, eval_bind]
      congr 1; funext s; congr 1; funext o
      rcases o with ⟨_, _ | _⟩
      exacts [rfl, by simp only [eval_bind, eval_prune]]
    simp only [pr]
    refine le_trans ?_ (add_le_add le_rfl (missed_le hard (L O) hok (n := 9) fun a b => (cost a b).mono (fun _ h => h) (by simp)))
    rw [onFresh_eq, eD]
    simp only [eval_map, Pr_map]
    refine (Pr_mono _ fun o ho h => ?_).trans (Pr_or ..)
    by_contra hn
    exact h (verdict_of hard (L O) hc h₁ h₂ ho (not_or.1 hn).1 (not_or.1 hn).2)
  have m : ∀ {γ δ} (f : γ → δ) (p : Comp Bytes H γ), (rom Bytes H).run (Model.hon (f <$> p)) =
      ((rom Bytes H).run (Model.hon p)).map f := fun f p => by rw [Model.hon_map, Model.run_map']
  simp only [one_mul, add_zero, Fintype.sum_option, Option.elim, m, Pr_map] at key
  refine key.trans ?_
  rw [add_comm]
  refine add_le_add ((Finset.sum_le_card_nsmul _ _ ε fun j _ => ?_).trans (by simp)) ?_
  · rw [Pr_eq_tsum, tsum_eq_single false (by simp +contextual), if_pos rfl]
    exact hε _ fun _ _ => (player_cost S hard hC (cost) ..).mono (by simp [price]; omega)
  have hr : (rom Bytes H).run (Model.hon (D.subst down)) = (D.run g []).map Prod.fst := by
    rw [← out_down]
    exact (PMF.pure_bind ..).trans (congrArg _ (Model.run_hon (M := rom Bytes H) _ _))
  have h := shown_sp hard hC (c₁ := c₁) (c₂ := c₂) (c := c) cost
  have hb := pr_bad (t := T) (sp_traced (h.mono (fun _ h => h) (by simp [price]; omega)))
  rw [hr, Pr_map]
  refine (Pr_mono _ fun o ho h => ?_).trans hb
  have k := run_kept (z := []) ho (traced_good _ [] (by simp))
  obtain ⟨q, r, q', r', h, h', e⟩ := h
  exact ⟨_, Log.mem_of_get (k _ h), _, Log.mem_of_get (k _ h'), e⟩

end Sylvanite.Pw.Login
