import Sylvanite.Proof.Math.Quantum.Online
import Sylvanite.Proof.Math.Quantum.CalmPaid
/-! The search theorem when most answers to some reads cannot spoil a good view. Such reads cost
the geometric mean of their number and the number of other answers. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Function Sylvanite.Comp
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β E : Type}

theorem wp_of_unpaid {B X σ : Type} [Fintype B] {RX : X → Type} (h : ∀ x, σ → KProg B (RX x × σ))
    {w : ∀ x, RX x → ℕ} {c : Comp X RX α} {t n} (hc : Owed w c t fun _ => n) (ht : n < t) (f s ψ) :
    wp (c.sim h s) f ψ = 0 := by
  induction c generalizing t s ψ with
  | pure a => exact absurd hc (not_le.2 ht)
  | sample p k ih => simp only [sim, wp_sample, ih _ (hc _) ht]; simp [Ex]
  | query x k ih =>
    rw [wp_sim_query]
    exact wp_zero_of_always (.of_forall _ (fun o φ => ih _ (hc _) (by omega) _ _) _)

/-- One for a read in `soft`. -/
def wSoft (soft : Q → Bool) : CX R M β → ℕ
  | .inl (.inr (.ask q)) => if soft q then 1 else 0
  | _ => 0

/-- One for a read in `soft` with an answer in `loud`. -/
def wLoud (soft : Q → Bool) (loud : ∀ q, R q → Bool) : ∀ x : CX R M β, CR x → ℕ
  | .inl (.inr (.ask q)), r => if soft q && loud q r then 1 else 0
  | _, _ => 0

def wLoudE (soft : Q → Bool) (loud : ∀ q, R q → Bool) :
    ∀ x : CX R M β ⊕ E, SumR CR (fun _ => Unit) x → ℕ
  | .inl x, r => wLoud soft loud x r
  | .inr _, _ => 0

variable {Good : Part R → Prop} {rel : Q → Prop} {s : ℕ} {d : CX R M β → ℝ≥0∞} {μ : ℝ≥0∞}
  {soft : Q → Bool} {loud : ∀ q, R q → Bool}

theorem quiet_read {q : Q} {L} {ψ : Vec (Bas R M)} (hg : OnGood Good L ψ)
    (hq : ∀ r, loud q r = false → ∀ p, Good p → Good (update p q (some r))) :
    Always (cread q L) (fun o φ => loud q o.1 = false → badW Good o.2 φ = 0) ψ := by
  refine always_cread (fun r _ _ => badW_eq_zero hg) (fun h r e hl => badW_eq_zero fun b hb => ?_)
    fun _ r _ hl => badW_eq_zero fun b hb => by rw [view_cons]; exact hq r hl _ (hg b hb)
  have : ∃ o, ψ (b.1, update b.2 ⟨q, h⟩ o) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hb ?_
    rw [take_apply]; split_ifs
    · simp [swap, put, hn]
    · rfl
  obtain ⟨o, ho⟩ := this
  have := hq r hl _ (hg _ ho)
  rw [view_update ⟨q, h⟩ e, update_idem] at this
  rwa [view_cons]

theorem calm_amp (hD : Dep Good rel) (hd : ∀ x, wSoft soft x = 0 → Step Good rel s x (d x))
    (hs : ∀ q, soft q → Cap Good rel s q μ ∧
      ∀ r, loud q r = false → ∀ p, Good p → Good (update p q (some r)))
    {c : GameX R M β α} {T t m u n : ℕ} {Dl} (hT : c.Cost (wqX rel) T) (hc : c.CostE d Dl)
    (hm : c.Cost (wSoft soft) m) (hp : Owed (wLoud soft loud) c u fun _ => n) (ht : t + T ≤ s)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {L ψ} (h1 : Supp rel t L ψ)
    (h2 : OnGood Good L ψ) :
    rt (wp (c.sim coX L) f ψ) ≤ rt (wp (c.sim (coG Good) L) f ψ) +
      (Dl + rt ((n - u : ℕ) * (m * (2 * μ)))) * rt (nsq ψ) := by
  classical
  induction hc generalizing T t m u L ψ with
  | pure a e => exact le_self_add
  | sample p k e _ ih =>
    exact rt_Ex_le_add p fun b _ => ih b (cost_of_sample hT b) (cost_of_sample hm b) (hp b) ht h1 h2
  | query x k e e' _ he ih =>
    obtain ⟨T', rfl, k₀⟩ := cost_of_query hT
    obtain ⟨m', rfl, k₁⟩ := cost_of_query hm
    simp only [wp_sim_query]
    have sup : Supp rel s L ψ := fun b hb => (h1 b hb).trans (by omega)
    by_cases hx : wSoft soft x = 0
    · have a := rt_wp_le_mul (coG_sub (Good := Good) x L)
        (d := e + rt ((n - u : ℕ) * ((wSoft soft x + m' : ℕ) * (2 * μ))))
        ((coG_inv x h1).mono fun o φ ho =>
          (ih o.1 (k₀ _) (k₁ _) (hp _) (t := t + wqX rel x) (by omega) ho.1 ho.2).trans (by
            gcongr; refine rt_mono ?_; gcongr <;> omega))
      refine (step_dev hD (hd x hx) sup h2 _ fun o => .wp (.sim coX_sub _ _) hf).trans
        ((add_le_add_left a _).trans ?_)
      rw [add_assoc, ← add_mul]
      refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
      rw [add_right_comm, add_comm e]; gcongr
    obtain ⟨q, rfl, hq⟩ : ∃ q, x = .inl (.inr (.ask q)) ∧ soft q = true := by
      rcases x with ((_ | _) | (q | _)) | _ <;> simp [wSoft] at hx ⊢
      exact hx
    have e1 : wSoft (R := R) (M := M) (β := β) soft (.inl (.inr (.ask q))) = 1 := by simp [wSoft, hq]
    rw [e1]
    set y : ℝ≥0∞ := m' * (2 * μ)
    have key := rt_wp_le₃ (m := cread q L) (ψ := ψ)
      (f := fun o φ => wp ((k o.1).sim coX o.2) f φ)
      (g := fun o φ => wp ((k o.1).sim (coG Good) o.2) f (proj (fun b => Good (view o.2 b.2)) φ))
      (e := fun _ φ => e ^ 2 * nsq φ) (e' := fun o φ => (n - u : ℕ) * (badW Good o.2 φ + y * nsq φ))
      (((coX_supp (β := β) rel (.inl (.inr (.ask q))) h1).and (quiet_read h2 (hs q hq).2)).mono ?_)
    · refine key.trans ?_
      simp only [coG, wp_bind, wp_map, wp_apply]
      rw [add_assoc, add_mul]
      refine add_le_add le_rfl (add_le_add ?_ ?_)
      · refine (rt_mono (wp_mul_nsq_le (coX_sub (β := β) (.inl (.inr (.ask q))) L) _ _)).trans ?_
        rw [rt_sq_mul]; gcongr; exact le_add_self.trans he
      · rw [← rt_mul, wp_const_mul, wp_add, mul_assoc]
        refine rt_mono (mul_le_mul' le_rfl ?_)
        refine (add_le_add (q1_read L q (hs q hq).1 sup h2)
          (wp_mul_nsq_le (coX_sub (β := β) (.inl (.inr (.ask q))) L) _ _)).trans (le_of_eq ?_)
        simp only [y]; push_cast; ring
    rintro o φ ⟨a1, a2⟩
    by_cases hn : n < u + wLoud (M := M) (β := β) soft loud (.inl (.inr (.ask q))) o.1
    · rw [wp_of_unpaid _ (hp o.1) hn, rt_zero]; exact zero_le
    set φ' := proj (fun b => Good (view o.2 b.2)) φ
    have n1 : nsq φ' ≤ nsq φ := nsq_proj_le _ _
    have i := ih o.1 (k₀ _) (k₁ _) (hp _) (t := t + wqX (β := β) rel (.inl (.inr (.ask q))))
      (L := o.2) (ψ := φ') (by omega)
      (fun b hb => a1 b fun h => hb (by simp only [φ']; rw [proj_apply]; simp [h]))
      (fun b hb => by by_contra h; exact hb (by simp only [φ']; rw [proj_apply, if_neg h]))
    have l := (Eff.wp (Sub.sim coX_sub (k o.1) o.2) hf).lip φ'
      (proj (fun b => ¬ Good (view o.2 b.2)) φ)
    rw [proj_add_not] at l
    refine l.trans ((add_le_add i le_rfl).trans ?_)
    rw [add_mul, rt_sq_mul, ← rt_mul, add_assoc, add_assoc, add_assoc]
    gcongr
    · exact rt_mono n1
    change _ + rt (badW Good o.2 φ) ≤ _
    cases hl : loud q o.1
    · rw [a2 hl, rt_zero, add_zero, zero_add, mul_assoc]
      refine rt_mono ?_; gcongr; omega
    · simp only [wLoud, hq, hl, Bool.and_self, if_true] at hn ⊢
      rw [show n - u = 1 + (n - (u + 1)) by omega, add_comm, Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ (rt_mul_add_le ..)
      rw [one_mul, mul_assoc]; gcongr
      exact rt_mono (by gcongr)

theorem paid_guard {g : E → Part R → β} {ok : E → β → Prop} {c : GameE R M β E α} {t n}
    (h : Owed (wLoudE soft loud) c t fun _ => n) :
    Owed (wLoud soft loud) (guard g ok c) t fun _ => n := by
  induction c generalizing t with
  | pure a => exact h
  | sample p k ih => exact fun b => ih b (h b)
  | query x k ih =>
    rcases x with x | e
    · exact fun r => ih r (h r)
    intro b
    dsimp only
    split_ifs
    · exact ih () (h ())
    refine Owed.le ?_ (h ())
    rintro ((((I | _) | (_ | _)) | _) | _)
    exacts [⟨(I.born M.init).support_nonempty.some.1⟩, ⟨()⟩, inferInstance, ⟨()⟩, ⟨b⟩, ⟨()⟩]

/-- `online_law` with such reads. -/
theorem online_calm {rel' : Q → Prop} {e Dl : ℝ≥0∞} {g : E → Part R → β} {ok : E → β → Prop}
    {pre : E → Log Q R → Prop} (hg : ∀ a, Insens rel' e (g a))
    (h : ∀ a L (db : Db R M), pre a L → Good (view L db) → ok a (g a (view L db)))
    (hD : Dep Good rel) (hd : ∀ x, wSoft soft x = 0 → Step Good rel s x (d x))
    (hs : ∀ q, soft q → Cap Good rel s q μ ∧
      ∀ r, loud q r = false → ∀ p, Good p → Good (update p q (some r)))
    (hd₀ : ∀ a, d (.inr (g a)) = 0)
    {c : GameE R M β E α} {c₀ : Game R M α} (hc₀ : skip c = toX β c₀) {T' n m k : ℕ}
    (hT : c.Cost (Sum.elim (wqX rel) fun _ => 0) s) (hE : c.CostE (Sum.elim d fun _ => 0) Dl)
    (hm : c.Cost (Sum.elim (wSoft soft) fun _ => 0) m)
    (hk : Owes (wLoudE soft loud) c k)
    (hT' : c.Cost (wx rel') T') (hn : c.Cost wm n) {post} (hc : Tri pre c [] post)
    (h0 : Good fun _ => none) {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (Ex (law c₀) v) ≤
      rt (wp ((guard g ok c).sim coX []) (out fun o => o.1.elim 0 v) (start R M) +
        (Dl + rt (k * (m * (2 * μ)))) ^ 2) + T' * (8 * rt (2 * n * e)) := by
  have emp : ∀ b, start R M b ≠ 0 → b.2 = fun _ => none := fun b hb => by
    by_contra hn; exact hb (if_neg hn)
  have hg0 : OnGood Good [] (start R M) := fun b hb => by
    have : view [] b.2 = fun _ => none := by funext c; simp [view, emp b hb, Log.get]
    rwa [this]
  have a := calm_amp (t := 0) hD hd hs (cost_guard (g := g) (ok := ok) (fun _ => rfl) hT)
    (costE_guard hd₀ hE) (cost_guard (fun _ => rfl) hm) (paid_guard (hk 0)) (zero_add _).le
    (f := fun o => badW Good o.2) (fun o => Eff.proj _) (fun b hb => by simp [size, emp b hb]) hg0
  rw [wp_zero_of_always ((Always.sim (Inv := OnGood Good) (fun x L ψ _ =>
    coG_always (.of_forall _ (fun _ _ _ _ h => h) ψ)) _ hg0).mono fun o φ h => badW_eq_zero h),
    rt_zero, zero_add, nsq_start, rt_one, mul_one, zero_add, Nat.sub_zero] at a
  have := online hg h hT' hn hc (le_sq_of_rt_le a) hv
  rwa [hc₀, sim_toX, nsq_start, rt_one, mul_one, ← cval, ← law_eq_cval] at this

end Sylvanite.Quantum
