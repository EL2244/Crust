import Sylvanite.Proof.Math.Quantum.OpenGood
/-! Opening inputs lazily: the theorem. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Points
open Open
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {G P α : Type} (X : Points R G P)

/-- At most `t` entries and revealed points together, and only good views. -/
def Inv (t : ℕ) (s : St R G P) (ψ : Vec (Bas R M)) : Prop :=
  ∃ a, a + s.rev.length ≤ t ∧ Supp (fun _ => True) a s.L ψ ∧ OnGood (X.Good s.rev s.op) s.L ψ

theorem coreI_supp {op : List (Q × P)} {a L} {ψ : Vec (Bas R M)} (h : Supp (fun _ => True) a L ψ)
    (x : GX R M G P) :
    Always (coreI op x L) (fun o => Supp (fun _ => True) (a + wT x) o.2) ψ := by
  have rd := fun q => co_supp (fun _ => True) (.inr (.ask q)) h
  simp only [wq, weight, if_true] at rd
  rcases x with ((I | q) | q) | _ | c | q
  · exact co_supp _ (.inl (.act I)) h
  · exact co_supp _ (.inl (.query q)) h
  · exact rd q
  · exact h
  · exact (always_map ..).2 (rd c)
  · rw [coreI, always_map, always_apply]
    exact fun b hb => (h ((q.σ _).symm b.1, b.2) hb).trans (Nat.le_add_right ..)

theorem hG_inv (t) (x : GX R M G P) (s ψ) (h : X.Inv t s ψ) :
    Always (X.hG x s) (fun o => X.Inv (t + (wT x + wN x)) o.2) ψ := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := h
  rcases cases' x with ⟨g, v, rfl⟩ | ⟨e₀, e⟩
  · show Always (X.look g v s) _ _
    rw [look, always_map]
    refine always_cmeas fun i => ⟨a, by simp [wT, wN]; omega, h2.proj _, fun b hb => ?_⟩
    rw [proj_apply] at hb
    split_ifs at hb with e
    · exact e ▸ (h3 b hb).reveal ((small_view ..).mono (h2 b hb)) g v
    · exact absurd rfl hb
  · rw [hG, e, always_map, projd, always_bind]
    refine (coreI_supp h2 x).mono fun o φ h => ?_
    rw [always_map, always_apply]
    exact ⟨a + wT x, by show a + wT x + s.rev.length ≤ _; omega, h.proj _, onGood_onG φ⟩

theorem good_close {ε : ℝ≥0∞} {h : Hd R M G P} (hh : ∀ x s, Sub (h x s)) {T n : ℕ}
    (dev : ∀ t x s ψ, t ≤ T + n → X.Inv t s ψ →
      Both (h x s) (X.hG x s) ψ (wT x * rt (8 * ((T + n : ℕ) * ε)) * rt (nsq ψ)))
    {c : GateGame R M G P α} (hT : c.Cost wT T) (hn : c.Cost wN n) {g : α → ℝ≥0∞}
    (hg : ∀ a, g a ≤ 1) :
    let s : St R G P := ⟨[], [], fun _ => false, []⟩
    let d := T * rt (8 * ((T + n : ℕ) * ε))
    rt (val h c g s (start R M)) ≤ rt (val X.hG c g s (start R M)) + d ∧
    rt (val X.hG c g s (start R M)) ≤ rt (val h c g s (start R M)) + d := by
  intro s d
  have := hybrid_budget hh X.hG_sub X.Inv (fun x => wT x + wN x) wT wT
    (rt (8 * ((T + n : ℕ) * ε))) 0 (T + n) (fun t x s ψ _ => X.hG_inv t x s ψ) (hT.add hn) hT hT
    (fun o => Eff.out (g := fun o => g o.1) (fun o => hg o.1) o) (t := 0) (s := s)
    (ψ := start R M) (by omega) ⟨0, le_rfl, supp_start, fun b hb => ?_⟩
  · simp only [mul_zero, add_zero, nsq_start, rt_one, mul_one] at this
    exact ⟨this.1 fun t x s ψ a b => (dev t x s ψ (by omega) b).1,
      this.2 fun t x s ψ a b => (dev t x s ψ (by omega) b).2⟩
  · have e : ∀ c, view ([] : Log Q R) b.2 c = none := fun c => by
      have : b.2 = fun _ => none := by_contra fun h => hb (by simp [start, h])
      simp [view, this, Log.get]
    exact ⟨fun c _ _ _ h => by simp [s, e] at h, nofun, nofun⟩

/-- **Opening lazily.** -/
theorem open_close {ε : ℝ≥0∞} (hε : ∀ c a, Pr (unif R c) (fun r => X.pt c r = a) ≤ ε)
    {c : GateGame R M G P α} {T n : ℕ} (hT : c.Cost wT T) (hn : c.Cost wN n)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    rt (X.realVal c g) ≤ rt (X.idealVal c g) + openErr T n ε ∧
    rt (X.idealVal c g) ≤ rt (X.realVal c g) + openErr T n ε := by
  have hm : ∀ {t a l : ℕ}, a + l ≤ t → t ≤ T + n → ((a + l : ℕ) : ℝ≥0∞) * ε ≤ (T + n : ℕ) * ε :=
    fun h h' => mul_le_mul_left (Nat.cast_le.2 (h.trans h')) _
  have h1 := X.frame_close hε hT hn hg [] (start R M)
  have h2 := X.good_close (ε := ε) X.hM_sub (fun t x s ψ ht ⟨a, i1, i2, i3⟩ => by
    rcases cases' x with ⟨g', v, rfl⟩ | ⟨-, e⟩
    · exact ⟨.refl _ _ _, .refl _ _ _⟩
    · rw [hM, hG, e, e]
      exact (X.both_real hε (hm i1 ht) i2 i3 x).map _) hT hn hg
  have h3 := X.good_close (ε := ε) X.hI_sub (fun t x s ψ ht ⟨a, i1, i2, i3⟩ => by
    rcases cases' x with ⟨g', v, rfl⟩ | ⟨-, e⟩
    · exact ⟨.refl _ _ _, .refl _ _ _⟩
    · rw [hI, hG, e, e]
      exact (both_ideal (fun c => (X.cap hε a c).mono (hm i1 ht)) i2 i3 x).map _) hT hn hg
  have e1 : X.realVal c g = _ := X.val_hA c ⟨[], [], fun _ => false, []⟩ (valid_start _)
  have e2 : X.idealVal c g = _ := X.val_hI c ⟨[], [], fun _ => false, []⟩ _
  have e3 : openErr T n ε = T * (8 * rt (2 * (n * ε))) + T * rt (8 * ((T + n : ℕ) * ε)) +
      T * rt (8 * ((T + n : ℕ) * ε)) := by
    simp only [openErr, Nat.cast_add, mul_assoc]; ring
  simp only [nsq_start, rt_one, mul_one] at h1
  rw [e1, e2, e3]
  constructor
  · grw [h1.1, h2.1, h3.2]; exact le_of_eq (by ring)
  · grw [h3.1, h2.2, h1.2]; exact le_of_eq (by ring)

end Sylvanite.Quantum.Points
