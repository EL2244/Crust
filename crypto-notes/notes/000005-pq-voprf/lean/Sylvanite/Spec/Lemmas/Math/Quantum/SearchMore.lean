import Sylvanite.Spec.Math.Quantum.Search
/-!
Defines the per-call bound `Step` and `coG`, a call followed by projection onto good views. `search_amp`: projecting
after every call loses at most `Dl * rt (nsq ψ)`.
-/
open ENNReal
namespace Sylvanite

namespace Quantum

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type}

/-- `d` bounds the amplitude that the call moves from good views with at most `s` entries in `rel`
to bad ones. -/
def Step (Good : Part R → Prop) (rel : Q → Prop) (s : ℕ) (x : XQ R M β) (d : ℝ≥0∞) : Prop :=
  1 ≤ d ∨ match x with
  | .inl (.inl (.act _)) => True
  | .inl (.inl (.query q)) => ∃ m, (∀ w c, q.at' w = some c → Cap Good rel s c m) ∧ rt (8 * m) ≤ d
  | .inl (.inr (.ask q)) => ∃ m, Cap Good rel s q m ∧ rt (2 * m) ≤ d
  | .inl (.inr (.prog q _)) => ¬ rel q
  | .inr _ => True

/-- `coX` followed by the projection on good views. -/
noncomputable def coG (Good : Part R → Prop) (x : XQ R M β) (L : Log Q R) :
    KProg (Bas R M) (XR β x × Log Q R) :=
  coX x L >>= fun o => (fun _ => o) <$> apply (proj fun b => Good (view o.2 b.2))

variable {Good : Part R → Prop} {rel : Q → Prop} {s : ℕ} {d : XQ R M β → ℝ≥0∞} {Dl : ℝ≥0∞}

theorem coG_sub (x : XQ R M β) (L) : Sub (coG Good x L) :=
  (coX_sub x L).bind fun _ => (Sub.apply fun _ => nsq_proj_le _ _).map _

theorem coG_always {x : XQ R M β} {L ψ} {P : XR β x × Log Q R → Vec (Bas R M) → Prop}
    (h : Always (coX x L) (fun o φ => ∀ φ', (∀ b, φ' b ≠ 0 → φ' b = φ b) → OnGood Good o.2 φ' →
      P o φ') ψ) : Always (coG Good x L) P ψ := by
  classical
  rw [coG, always_bind]
  refine h.mono fun o φ ho => ?_
  rw [always_map, always_apply]
  refine ho _ (fun b hb => ?_) fun b hb => ?_ <;> rw [proj_apply] at * <;> split_ifs at * <;>
    simp_all

theorem dev_coG (x : XQ R M β) (L ψ) :
    Dev (coX x L) (coG Good x L) ψ (rt (wp (coX x L) (fun o => badW Good o.2) ψ)) := by
  intro f hf
  simp only [coG, wp_bind, wp_map, wp_apply]
  refine rt_wp_le (.of_forall _ (fun o φ => ?_) _)
  conv_lhs => rw [← proj_add_not (fun b => Good (view o.2 b.2)) φ]
  exact (hf o).lip _ _

theorem step_dev (hD : Dep Good rel) {x : XQ R M β} {e : ℝ≥0∞} (hx : Step Good rel s x e) {L ψ}
    (hs : Supp rel s L ψ) (hg : OnGood Good L ψ) :
    Dev (coX x L) (coG Good x L) ψ (e * rt (nsq ψ)) := by
  rcases hx with h1 | hx
  · exact (Dev.triv (coX_sub x L) _ ψ).mono (le_mul_of_one_le_left' h1)
  refine (dev_coG x L ψ).mono ?_
  have zero : Always (coX x L) (fun o => OnGood Good o.2) ψ →
      rt (wp (coX x L) (fun o => badW Good o.2) ψ) ≤ e * rt (nsq ψ) := fun h => by
    rw [wp_zero_of_always (h.mono fun _ _ => badW_eq_zero), rt_zero]; exact zero_le
  rcases x with ((I | q) | (q | ⟨q, r⟩)) | g
  · refine zero fun j b hb => ?_
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact hg (w, b.2) (right_ne_zero_of_mul hw)
  · obtain ⟨m, h1, h2⟩ := hx
    simp only [coX, co, wp_map, wp_apply]
    exact (rt_mono (q1_query L q h1 hs hg)).trans (by rw [rt_mul]; gcongr)
  · obtain ⟨m, h1, h2⟩ := hx
    exact (rt_mono (q1_read L q h1 hs hg)).trans (by rw [rt_mul]; gcongr)
  · exact zero fun b hb => by rw [view_cons]; exact (hD q hx _ _).2 (hg b hb)
  · exact zero ((always_cmeas_part g L ψ).mono fun o φ ho b hb => ho.1 ▸ hg b (ho.2 b hb).1)

theorem coG_inv (x : XQ R M β) {t L} {ψ : Vec (Bas R M)} (h : Supp rel t L ψ) :
    Always (coG Good x L) (fun o φ => Supp rel (t + wqX rel x) o.2 φ ∧ OnGood Good o.2 φ) ψ :=
  coG_always ((coX_supp rel x h).mono fun o φ ho φ' h1 h2 =>
    ⟨fun b hb => ho b (h1 b hb ▸ hb), h2⟩)

/-- Projecting on good views after every call loses at most `Dl` in amplitude. -/
theorem search_amp (hD : Dep Good rel) (hd : ∀ x, Step Good rel s x (d x)) {c : GameX R M β α}
    {T t : ℕ} (hT : c.Cost (wqX rel) T) (hc : c.CostE d Dl) (ht : t + T ≤ s)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {L ψ} (hs : Supp rel t L ψ)
    (hg : OnGood Good L ψ) :
    rt (wp (c.sim coX L) f ψ) ≤ rt (wp (c.sim (coG Good) L) f ψ) + Dl * rt (nsq ψ) := by
  exact hybrid_costE coX_sub coG_sub (fun t L ψ => Supp rel t L ψ ∧ OnGood Good L ψ) s
    (fun t x L ψ _ h => ⟨coG_inv x h.1,
      step_dev hD (hd x) (fun b hb => (h.1 b hb).trans (by omega)) h.2⟩) hT hc hf ht ⟨hs, hg⟩

end Quantum
end Sylvanite
