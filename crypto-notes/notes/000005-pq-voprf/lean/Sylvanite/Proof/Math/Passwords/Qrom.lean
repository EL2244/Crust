import Sylvanite.Proof.Math.Passwords.QromWorld
import Sylvanite.Proof.Math.Passwords.ToolsAvg
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.LawsMore
/-! The search laws for quantum adversaries. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Quantum _root_.Sylvanite.Comp

section
variable {Q V α : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- A program of `T` quantum queries names two inputs whose answers collide under `f` with probability at most
`8 (T + 2)³ κ`, where `κ` bounds the chance of each value. -/
theorem qrom_coll {f : ∀ q, R q → Option V} {κ : ℝ≥0∞} (hκ : ∀ q v, Pr (unif R q) (f q · = some v) ≤ κ)
    {c : Quantum.Prog R M Q R α} {T : ℕ} (hT : c.Cost (weight 1 fun _ => 1) T) (u u' : α → Q)
    {β : Type} (g : ∀ a, R (u a) → R (u' a) → β) {E : β → Prop}
    (hg : ∀ a b b', E (g a b b') → u a ≠ u' a ∧ ∃ v, f _ b = some v ∧ f _ b' = some v) :
    Pr ((qrom R M).run (c >>= fun a => liftR (.query (u a) fun b => .query (u' a) fun b' => .pure (g a b b'))))
      E ≤ 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * κ := by
  refine (congrArg (Pr · _) (qrom_run _)).trans_le ((search_prog (rel := fun _ => True)
    (dep_coll (f := f) fun _ _ _ => trivial) (t := 0) (n := 2)
    (fun q _ => cap_coll (fun _ _ _ => trivial) (hκ q)) (by simpa using hT) (fun a => ?_) (by simp)
    (by simp [Quantum.Coll]) fun a L _ o ho e p hp => not_not.2 ?_).trans_eq (by rw [zero_add]; ring))
  · simpa using Cost.query (w := fun _ => 1) (u a) _ 1 fun _ => .query (u' a) _ 0 fun _ => .pure _ _
  · simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨o₁, h₁, o₂, h₂, ho⟩ := ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    obtain ⟨n, v, h, h'⟩ := hg _ _ _ e
    exact ⟨_, _, _, _, v, n, hp _ _ (ro_le _ h₂ _ _ (ro_get _ h₁)), hp _ _ (ro_get _ h₂), h, h'⟩

theorem coll_qrom {S : Type} {ι : S → Q} (hι : Function.Injective ι) {f : ∀ s, R (ι s) → V}
    {F : ∀ q, R q → Option V} (hF : ∀ s r, F (ι s) r = some (f s r)) {κ : ℝ≥0∞}
    (hκ : ∀ q v, Pr (unif R q) (F q · = some v) ≤ κ) :
    Pw.Coll (qrom R M) ι f fun T => 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * κ := fun c T h =>
  qrom_coll hκ (c := c) (h.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)) (fun s => ι s.1)
    (fun s => ι s.2) (fun s b b' => (s, f _ b, f _ b')) fun _ _ _ e =>
      ⟨hι.ne e.1, _, hF .., (hF ..).trans (congrArg some e.2.symm)⟩

/-- The program names a bad point. -/
theorem qrom_hit {bad : ∀ q, R q → Prop} {m : ℝ≥0∞} (h : ∀ q, Pr (unif R q) (bad q) ≤ m)
    {c : Quantum.Prog R M Q R α} {T : ℕ} (hT : c.Cost (weight 1 fun _ => 1) T) (u : α → Q) {β : Type}
    (g : ∀ a, R (u a) → β) {E : β → Prop} (hg : ∀ a b, E (g a b) → bad _ b) :
    Pr ((qrom R M).run (c >>= fun a => liftR (.query (u a) fun b => .pure (g a b)))) E
      ≤ 8 * ((T + 1 : ℕ) : ℝ≥0∞) ^ 2 * m := by
  refine (congrArg (Pr · _) (qrom_run _)).trans_le ?_
  refine search_prog (rel := fun _ => True) (dep_hit (bad := bad) fun _ _ _ => trivial) (t := 0)
    (fun q _ => cap_hit (h q)) (by simpa using hT) (fun a => ?_) (by simp) (by simp [Hit])
    fun a L _ o ho e p hp => not_not.2 ?_
  · simpa using Cost.query (w := fun _ => 1) (u a) _ 0 fun _ => .pure _ _
  · simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨o', h', ho⟩ := ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact ⟨_, _, hp _ _ (ro_get _ h'), hg _ _ e⟩
end

variable {O : Type} [Fintype O] [Nonempty O] {M : Reg X} {α : Type}

/-- The hash function of `ω` with the values `φ` at the points. -/
def withPoints (φ : Point → O) (ω : ∀ x, RX O x) : ∀ x, RX O x
  | .inl s => ω (.inl s)
  | .inr p => φ p

/-- The query that reads `φ` at the points. -/
def fixQuery (φ : Point → O) (q : Query (RX O) M) : Query (RX O) M where
  at' := q.at'
  σ ω := q.σ (withPoints φ ω)
  dom := q.dom
  reads _ _ w h := q.reads _ _ w fun x hx => by
    rcases x with x | p
    exacts [h _ hx, rfl]
  keeps _ := q.keeps _

def unfix : ∀ q : HSig (Effect.quantum O M), Quantum.Prog (RX O) M X (RX O) (HAns (Effect.quantum O M) q)
  | .inl (.act I, _) => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.act I))
  | .inl (.query q, φ) => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.query (fixQuery φ q)))
  | .inr s => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR (RX O)) (.inr (.inl s))

theorem hrun_eq (c : Comp (HSig (Effect.quantum O M)) (HAns (Effect.quantum O M)) α) : hrun (Effect.quantum O M) c = (qrom (RX O) M).run (c.subst unfix) := by
  rw [hrun, ← out_reindex (R := H) (R' := RX O) (ι := Sum.inl) Sum.inl_injective (fun _ b => b)
    fun _ => PMF.map_id _]
  refine (Sylvanite.out_congr_eval fun ω => ?_).trans (qrom_run _).symm
  simp only [Log.overlay_nil]
  rw [eval_subst_of ω (H := fun s => ω (.inl s)) _ fun _ => by simp]
  show _ = (Prod.fst <$> (c.subst unfix).sim (step Comp.ask) M.init).eval ω
  rw [sim_subst, eval_map, eval_map, eval_sim, eval_sim]
  congr 2; funext q t
  rcases q with ⟨I | q, φ⟩ | s
  all_goals
    first
      | refine (eval_subst_of _ (H := withPoints φ ω) _ (by rintro (x | p) <;> rfl) _).trans ?_
      | refine Eq.trans ?_ (eval_one (.inr (.inl s)) t ω).symm
  · exact (eval_act ..).trans ((eval_one (.inl (.act I)) t ω).trans (eval_act ..)).symm
  · exact (eval_query q t _).trans ((eval_one (.inl (.query (fixQuery φ q))) t ω).trans (eval_query ..)).symm
  · rfl

theorem hrun_bind {β : Type} (c : Comp (HSig (Effect.quantum O M)) (HAns (Effect.quantum O M)) α) (k : α → Comp (HSig (Effect.quantum O M)) (HAns (Effect.quantum O M)) β) :
    hrun (Effect.quantum O M) (c >>= k) = (qrom (RX O) M).run (c.subst unfix >>= fun a => (k a).subst unfix :
      Quantum.Prog (RX O) M X (RX O) β) := (hrun_eq _).trans (congrArg _ (subst_bind ..))

theorem cost_unfix {c : Comp (HSig (Effect.quantum O M)) (HAns (Effect.quantum O M)) α} {T : ℕ}
    (h : c.Cost (Sum.elim (fun e => (Effect.quantum O M).cost e.1) fun _ => 1) T) :
    (c.subst unfix).Cost (weight 1 fun _ => 1) T :=
  h.subst (by rintro (⟨I | q, L⟩ | x) <;> exact Cost.ask (R := SumR OpR (RX O)) _)

/-- Quantum adversaries. -/
noncomputable def Loss.qrom : Loss where
  keys T N lam := 4 * rt (T * (T * ((N + 1) * lam))) + (N + 1) ^ 2 * lam
  coll T := (T + 2) ^ 3 / 2 ^ num(digestBits - 3)
  search T lam := 8 * (T + 1) ^ 2 * lam
  one T lam a := 2 * a + 8 * (T * (T * lam))

theorem coll_num (T : ℕ) : 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * (1 / 2 ^ (8 * num(digestBytes))) = (T + 2) ^ 3 / 2 ^ num(digestBits - 3) := by
  rw [show (2 : ℝ≥0∞) ^ (8 * num(digestBytes)) = 8 * 2 ^ num(digestBits - 3) by rw [show 8 * num(digestBytes) = 3 + num(digestBits - 3) from rfl, pow_add]; norm_num,
    mul_one_div, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  push_cast; rfl

theorem hlaws_quantum : HLaws (Effect.quantum O M) Loss.qrom where
  coll c T h := by
    rw [hrun_bind, ← pr_true_eq]
    refine (qrom_coll (R := RX O) (f := fun | .inl _, b => some (first num(digestBytes) b) | .inr _, _ => none) ?_
      (cost_unfix h) (fun s => .inl s.1) (fun s => .inl s.2) _ fun s b b' e => ?_).trans_eq (coll_num T)
    · rintro (s | p) k
      · simpa using pr_first (n := num(digestBytes)) (by norm_num) k
      · simp [Pr]
    · have := of_decide_eq_true e
      exact ⟨by simpa using this.1, _, rfl, congrArg some this.2.symm⟩
  search good lam hg c T h := by
    rw [hrun_bind]
    refine (qrom_hit (R := RX O) (bad := fun | .inl s, b => good s b | .inr _, _ => False) ?_
      (cost_unfix h) .inl (fun s b => (s, b)) fun _ _ e => e).trans_eq (by push_cast; rfl)
    rintro (s | p)
    · exact hg s
    · simp [Pr]

theorem collB_qrom (M : Reg Bytes) : CollB (qrom H M) Loss.qrom.coll := fun c T h =>
  (coll_qrom (F := fun _ b => some (first num(digestBytes) b)) Function.injective_id (fun _ _ => rfl)
    (fun _ k => by simpa using pr_first (n := num(digestBytes)) (by norm_num) k) c T h).trans_eq (coll_num T)

theorem collP_quantum {blank : O} {bytes : O → Bytes} {κ : ℝ≥0∞}
    (hκ : ∀ k, Pr (PMF.uniformOfFintype O) (bytes · = k) ≤ κ) :
    CollP ((Effect.quantum O M).model blank) bytes fun T => 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * κ := fun c T h => by
  refine (congrArg (Pr · _) ((run_unmask _).trans (congrArg _ (subst_bind ..)))).trans_le
    (coll_qrom (R := RX O) (F := fun | .inl _, _ => none | .inr _, a => some (bytes a)) Sum.inr_injective
      (f := fun _ => bytes) (fun _ _ => rfl) ?_ _ T
      ((cost_unmask h).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)))
  rintro (s | p) k
  · simp [Pr]
  · simpa using hκ k

end Sylvanite.Pw
