import Sylvanite.Proof.Math.Final.DefinedPop
/-! Two reductions for liveness: many runs of Blind to one, and a count of the calls of one kind. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}

namespace Scheme
variable (S : Scheme Q R Leak) (tired : Leak → Bool)

/-- Runs `B` up to its call number `i` and returns that call. -/
def stopAt : ℕ → M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) α →
    M.Prog (Option S.Blinding)
  | _, .pure _ => .pure none
  | i, .sample p k => .sample p fun b => stopAt i (k b)
  | i, .query (.inl q) k => .query q fun r => stopAt i (k r)
  | 0, .query (.inr c) _ => .pure (some c)
  | i + 1, .query (.inr c) k => hon (S.blind c.1 c.2.1 c.2.2) >>= fun r => stopAt i (k r)

/-- Blind does not give up. -/
def rested : Option S.Blinding → Comp Q R Bool
  | some c => (fun r => !(tired r.1 && r.2.isNone)) <$> S.blind c.1 c.2.1 c.2.2
  | none => pure true

variable {S tired}

theorem cost_stopAt {cB} (hB : ∀ k t xs, (S.blind k t xs).QBound cB)
    {B : M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) α} {m}
    (h : B.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => cB) m) (i) :
    (S.stopAt i B).Cost (Sum.elim M.cost fun _ => 1) m := by
  induction h generalizing i with
  | pure a n => rw [stopAt]; exact .pure ..
  | sample p k n _ ih => rw [stopAt]; exact .sample _ _ _ fun b => ih b i
  | query q k n _ ih =>
    rcases q with q | c
    · rw [stopAt]; exact .query _ _ _ fun r => ih r i
    · cases i <;> rw [stopAt]
      exacts [.pure .., (cost_hon (hB ..)).bind fun r => ih r _]

theorem ex_range {β} (p : PMF β) (n) (f : ℕ → β → ℝ≥0∞) :
    Ex p (fun b => ∑ i ∈ Finset.range n, f i b) = ∑ i ∈ Finset.range n, Ex p (f i) := by
  induction n with
  | zero => simp [ex_const]
  | succ n ih => simp only [Finset.sum_range_succ, ex_add, ih]

theorem tired_le_sum {B : M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) α} {n}
    (h : Calls B (fun _ => 1) n) (s : M.σ) :
    Pr ((serve (S.blinder tired) B false).run M.step s) (·.1.2 = true) ≤ ∑ i ∈ Finset.range n,
      Pr ((S.stopAt i B >>= fun c => hon (S.rested tired c)).run M.step s) (·.1 = false) := by
  induction B generalizing n s with
  | pure a => exact (pr_eq_zero (by simp [serve])).le.trans zero_le
  | sample p k ih =>
    simp only [stopAt, serve, sim_sample, sample_bind, run_sample, pr_bind_ex]
    rw [← ex_range]
    exact ex_mono _ fun b _ => ih b (h.of_sample b) s
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rcases q with q | c
    · have e : serve (S.blinder tired) (.query (.inl q) k) false =
          .query q fun r => serve (S.blinder tired) (k r) false := rfl
      simp only [e, stopAt, query_bind, run_query, pr_bind_ex]
      rw [← ex_range]
      exact ex_mono _ fun o _ => ih o.1 (h2 o.1) o.2
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h1; omega⟩
      have e : serve (S.blinder tired) (.query (.inr c) k) false = hon (S.blind c.1 c.2.1 c.2.2) >>=
          fun r => serve (S.blinder tired) (k r) (tired r.1 && r.2.isNone) := by
        change hon (S.blinder tired c false) >>= _ = _
        rw [blinder, hon_map, bind_map_left]; rfl
      rw [e, Finset.sum_range_succ']
      have r : S.rested tired (some c) = _ := rfl
      simp only [stopAt, bind_assoc, pure_bind']
      erw [r]
      simp only [rested, hon_map, run_map, Pr_map]
      have rb : ∀ {β} (f : _ → M.Prog β) E, Pr ((hon (S.blind c.1 c.2.1 c.2.2) >>= f).run M.step s) E =
          Ex ((hon (S.blind c.1 c.2.1 c.2.2)).run M.step s) fun o => Pr ((f o.1).run M.step o.2) E :=
        fun f E => by rw [run_bind, pr_bind_ex]
      simp only [rb]
      rw [← ex_range, pr_eq_ex (Comp.run _ (hon _) s), ← ex_add]
      refine ex_mono _ fun o _ => ?_
      cases t : (tired o.1.1 && o.1.2.isNone)
      · exact le_add_right (ih o.1 (h2 o.1) o.2)
      · exact (Pr_le_one ..).trans (le_add_left (by simp))

/-- Many runs of Blind from one. -/
theorem tiredCore_of_one {cB} (hB : ∀ k t xs, (S.blind k t xs).QBound cB) {ε : ℕ → ℝ≥0∞}
    (h : ∀ (B : M.Prog (Option S.Blinding)) q, B.Cost (Sum.elim M.cost fun _ => 1) q →
      Pr (M.run (B >>= fun c => hon (S.rested tired c))) (· = false) ≤ ε q) :
    S.TiredCore tired M fun qH n => n * ε (qH + cB * n) := fun B qH n hH hn => by
  have c : B.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => cB) (qH + cB * n) :=
    (Cost.add hH (hn.smul cB)).mono_weight (by rintro (q | q) <;> simp)
  calc _ ≤ ∑ i ∈ Finset.range n,
        Pr (M.run (S.stopAt i B >>= fun c => hon (S.rested tired c))) (· = false) := by
        simp only [run_def, pr_bind_ex, Pr_map]
        rw [← ex_range]
        exact ex_mono _ fun s _ => tired_le_sum hn s
    _ ≤ ∑ _i ∈ Finset.range n, ε (qH + cB * n) :=
        Finset.sum_le_sum fun i _ => h _ _ (cost_stopAt hB c i)
    _ = _ := by simp

variable (S) in
/-- Each call makes at most one query of weight `w`, and only calls that take a tag make one. -/
structure Once (w : Q → ℕ) : Prop where
  le : ∀ q, w q ≤ 1
  keyGen : ∀ s, (S.keyGen s).Cost w 0
  upkeep : ∀ k, (S.upkeep k).Cost w 0
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  finalize : ∀ st r, (S.finalize st r).Cost w 0
  blind : ∀ k t xs, (S.blind k t xs).Cost w 1
  blindEval : ∀ k t r, (S.blindEval k t r).Cost w 1
  evaluate : ∀ k t x, (S.evaluate k t x).Cost w 1
  verify : ∀ k t x y, (S.verify k t x y).Cost w 1

theorem Once.full {w ok} (h : S.Once w) (a : S.fresh.Admits ok)
    {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN}
    (b : SrvBound A qH qK qU qE qF qV qS qN) :
    (serve (S.fresh.full ok tired) A {}).Cost (Sum.elim M.cost w)
      (qH + (qE + 2 * qF + qV + (S.nOut + 2) * qS)) := by
  have on : ∀ {γ} (s : S.fresh.Servers) (i) (d : γ) c n, (∀ a b, (c a b).Cost w n) →
      (S.fresh.onKey s i d c).Cost w n := fun s i d c n hc => by
    unfold Scheme.onKey; split
    exacts [(hc _ _).map _, .pure ..]
  have rq : ∀ sk pk t xs, (S.fresh.request sk pk t xs).Cost w 1 := fun sk pk t xs =>
    (h.validate ..).bind0 fun | (_, none) => .pure .. | (_, some _) => (h.blind ..).map _
  have sv : ∀ q s, (S.fresh.servers q s).Cost w (q.wEval + q.wValue + q.wCheck + 2 * q.wSession) := by
    intro q s
    cases q <;> simp only [servers, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession]
    case key src =>
      refine Cost.bind0 ?_ ?_
      · rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
        · exact (Cost.coin _ _).map _
        · split_ifs
          exacts [.pure .., (Cost.coin _ 0).bind0 fun _ => (Cost.coin _ 0).bind0 fun _ => .pure ..]
      rintro ⟨_ | seed, s⟩
      exacts [.pure .., (h.keyGen _).bind0 fun _ => .pure ..]
    case corrupt => exact on _ _ _ _ _ fun _ _ => .pure ..
    case upkeep => exact on _ _ _ _ _ fun _ _ => (h.upkeep _).map _
    case eval => exact on _ _ _ _ _ fun _ _ => (h.blindEval ..).map _
    case value => exact on _ _ _ _ _ fun _ _ => (h.evaluate ..).map _
    case check => exact on _ _ _ _ _ fun _ _ => (h.verify ..).map _
    case session =>
      refine on _ _ _ _ _ fun _ _ => Cost.map ((rq ..).bind (m := 1) ?_) _
      rintro ⟨_, _ | ⟨req, st⟩⟩
      · exact .pure ..
      refine (h.blindEval ..).bind (m := 0) ?_
      rintro ⟨_, _ | r⟩
      exacts [.pure .., (h.finalize ..).bind0 fun _ => .pure ..]
    case start => exact ((on _ _ _ _ _ fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..).mono (by simp)
    case finish =>
      split
      exacts [(h.finalize ..).map _, .pure ..]
  have p : ∀ sk t xs, (S.fresh.probe sk t xs).Cost w xs.length := fun sk t xs => by
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih =>
      refine (h.evaluate ..).bind' (m := xs.length) (fun r => ?_) (by simp; omega)
      split_ifs
      exacts [.pure .., ih]
  have se : ∀ q s, (S.fresh.search ok q s).Cost w (q.wValue + S.nOut * q.wSession) := fun q s => by
    unfold search
    split
    swap; · exact .pure ..
    rename_i i t xs e
    rcases s.keys.getD i none with _ | k
    · exact .pure ..
    refine ((p ..).map _).mono ?_
    cases q <;> simp only [points, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at e <;> obtain ⟨o, rfl, rfl, rfl⟩ := e
    · simp [Srv.wValue]
    all_goals exact (a.len _ _ o).le.trans (by simp [Srv.wSession, Srv.wValue, fresh])
  refine Cost.sim ?_ (Cost.add b.hash (((b.eval.add (b.value.smul 2)).add b.check).add
    (b.session.smul (S.nOut + 2)))) _
  rintro ((e | q) | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map ((Cost.ask (w := Sum.elim M.cost w) (.inr q)).mono (by simpa using h.le q)) _
  · exact (Cost.liftR (w := Sum.elim M.cost w) ((sv q _).bind fun _ => (se q _).map _)).mono
      (by simp [add_mul]; omega)

end Scheme
end Sylvanite.Final
