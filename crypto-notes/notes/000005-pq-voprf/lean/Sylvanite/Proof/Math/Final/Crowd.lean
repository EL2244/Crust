import Sylvanite.Spec.Final.Crowd
import Sylvanite.Proof.Math.Sponge.Secure
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Math.Final.Average
/-! The adversary can run the other clients. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
section
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} {S S₀ T T' : Scheme Q R Leak}

theorem among_run (c : (M.among S).Prog α) : (M.among S).run c = M.run ((M.runs S S).prog c) := by
  rw [Emul.prog, run_map', run_def, run_def, PMF.map_bind]
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun s => ?_))
  rw [run_sim, PMF.map_comp, PMF.map_comp]
  show (Comp.run _ c (({} : S.Clients), s)).map _ = _
  congr 2; funext q s
  rcases q with (e | q) | q
  · simp only [compose, Emul.onProg, Model.runs]; erw [run_map, run_ask, PMF.map_comp]; rfl
  · exact congrArg (PMF.map _) (run_hon (M := M) (S.clients ⊤ q s.1) s.2).symm
  · simp only [compose, Emul.onProg, run_map, run_hon, run_ask, PMF.map_comp]; rfl

/-- Under a fixed function, parties `T` may be exchanged for parties `T'` that they refine. -/
theorem runs_fixed {H} (ρ : T.Refines T' H) {τ} (i : PMF τ) (st) (hM : (M.re i st).Fixed H)
    (c : (M.among S).Prog α) :
    (M.re i st).run ((M.runs S T).prog c) = (M.re i st).run ((M.runs S T').prog c) := by
  simp only [Emul.prog, run_def]
  refine congrArg _ (funext fun s => ?_)
  rw [run_map, run_map, run_sim, run_sim]
  simp only [PMF.map_comp]
  refine Lift.eq_of (run_lift_zero (fun a b => ρ.Clis a.1 b.1 ∧ a.2 = b.2) ?_ c ⟨ρ.clis_init, rfl⟩)
    fun _ _ h => h.1
  rintro ((e | q) | q) ⟨a, t⟩ ⟨b, _⟩ ⟨h, rfl⟩
  · simp only [compose, Emul.onProg, Model.runs]
    erw [run_map, run_map]
    exact Lift.map_iff (Lift.map_iff
      ((Lift.of_eq rfl).mono (fun _ _ e => e ▸ ⟨rfl, h, rfl⟩) le_rfl))
  · exact Lift.map_iff ((hM.lift_hon (ρ.clients ⊤ q a b h) t).mono
      (fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) le_rfl)
  · simp only [compose, Emul.onProg, run_map, PMF.map_comp]
    exact Lift.map_iff ((Lift.of_eq rfl).mono (fun _ _ e => e ▸ ⟨rfl, h, rfl⟩) le_rfl)

theorem among_fixed {H} (hM : M.Fixed H) (ρ : S.Refines S₀ H) (ρ' : T.Refines S₀ H)
    (c : (M.among S).Prog α) : (M.among S).run c = M.run ((M.runs S T).prog c) :=
  (among_run c).trans ((runs_fixed ρ M.init M.step hM c).trans (runs_fixed ρ' M.init M.step hM c).symm)

theorem among_avg {ok} (hM : M.Pointwise ok) (ρ : ∀ H, Nonempty (T.Refines S H))
    (c : (M.among S).Prog α) : (M.among S).run c = M.run ((M.runs S T).prog c) :=
  (among_run c).trans (hM.run_eq (c := (M.runs S S).prog c) (c' := (M.runs S T).prog c)
    fun H _ _ e t => (runs_fixed (M := M) (S := S) (ρ H).some (PMF.pure t) (M.at H e t).step
      (fun _ _ => rfl) c).symm)

theorem play_of_exact {M' : Model Q R} {X : Emul M' M}
    (h : ∀ (α : Type) (c : M'.Prog α), M'.run c = M.run (X.prog c)) (S : Scheme Q R Leak) (good) :
    S.play good M' = (S.play good M).on X.adv := by
  have s : X.Sound (fun _ => 0) 0 0 := fun α c _ E => by rw [h]; simp
  have n : ∀ {a b : ℝ≥0∞}, Near 0 a b → a = b := fun h =>
    le_antisymm (by simpa using h.1) (by simpa using h.2)
  simp only [Scheme.play, Play.on, Play.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A; exact n (s.servers S good (Cost.zero _))
  · funext l A; exact n (s.clients S good (Cost.zero _))
  · funext g p A; exact n (s.pw S good (Cost.zero _))
  · funext l A; exact n (s.verif S (Cost.zero _))
  · funext l A; exact n (s.uniq S (Cost.zero _))
  · funext A; exact n (s.key S good (Cost.zero _))

theorem runs_re {τ} (i : PMF τ) (st) {G RG} (A : (M.among S₀).Adv G RG α) :
    ((M.re i st).runs S T).adv A = (M.runs S₀ T).adv A := by
  unfold Emul.adv; congr 2; funext q s; rcases q with (((e | q) | q) | q) <;> rfl

/-- A family that refines `S₀`, among clients of the same family. -/
theorem among_family {Ω τ} (μ : (Ω → ℝ≥0∞) → ℝ≥0∞) (i : PMF τ) (st : Ω → _) {H : Ω → _}
    (hM : ∀ ω, (M.re i (st ω)).Fixed (H ω)) {F : Ω → Scheme Q R Leak}
    (ρ : ∀ ω, Nonempty ((F ω).Refines S₀ (H ω))) (ρ' : ∀ H, Nonempty (T.Refines S₀ H)) (good) :
    (Play.avg μ fun ω => ((F ω).play good ((M.re i (st ω)).among (F ω))).on (M := M.among S₀) (·)) =
      (Play.avg μ fun ω => ((F ω).play good (M.re i (st ω))).on (M := M) (·)).on (M.runs S₀ T).adv := by
  have e := fun ω => play_of_exact (fun _ => among_fixed (hM ω) (ρ ω).some (ρ' _).some) (F ω) good
  simp only [e, Play.on, Play.avg, runs_re (S₀ := S₀)]

theorem crowd_cost {v : Q → ℕ} {a b f} (h₁ : ∀ pk r, (T.validate pk r).Cost v a)
    (h₂ : ∀ sh r, (T.stored sh r).Cost v a) (h₃ : ∀ k t xs, (T.blind k t xs).Cost v b)
    (h₄ : ∀ st r, (T.finalize st r).Cost v f) (lim q s) :
    (T.clients lim q s).Cost v (q.price a b f) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients, Cli.price]
  · exact (h₁ ..).bind (m := 0) fun _ => .pure ..
  · split
    exacts [.pure .., (h₂ ..).bind (m := 0) fun _ => .pure ..]
  · split
    exacts [(h₃ ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · split
    · split
      exacts [.pure .., (h₄ ..).bind (m := 0) fun _ => .pure ..]
    · exact .pure ..

theorem runs_cheap (h : ∀ q s, (T.clients ⊤ q s).QBound q.strings) : (M.runs S T).Cheap 1 := by
  rintro (e | q) s
  · exact Cost.mono (Cost.map (Cost.ask ..) _) (one_mul _).ge
  · exact (cost_hon (h q s)).mono (one_mul _).ge
end

variable {Leak : Type} {M M' : Model Bytes (Bridge.RB Bytes Block)} {X : Emul M' M} {Γ : Play M Leak}
  {I : Bool → ℕ∞ → Env M Leak Bool → ℝ≥0∞} {I' : Bool → ℕ∞ → Env M' Leak Bool → ℝ≥0∞}
  {ok : ∀ {G RG α}, M.Adv G RG α → (G → List (Cli Unit)) → Count → ℕ → Prop}
  {ok' : ∀ {G RG α}, M'.Adv G RG α → (G → List (Cli Unit)) → Count → ℕ → Prop} {c ε}
  (hI : ∀ e l A, I' e l A = I e l (X.adv A))
  (hok : ∀ {G RG α} (A : M'.Adv G RG α) cs n N, ok' A cs n N → ok (X.adv A) cs n N)

theorem Within.adv (h : X.Cheap 1) {G RG α} {A : M'.Adv G RG α} {s cs n} (w : Within A s cs n) :
    Within (X.adv A) s cs n :=
  ⟨one_mul n.hash ▸ h.hashes le_rfl w.hash, X.calls w.key, X.calls w.upkeep, X.calls w.eval,
    X.calls w.value, X.calls w.check, X.calls w.session, X.calls w.close, X.calls w.load,
    X.calls w.start, X.calls w.finish⟩

include hI hok

theorem PrivateFor.on (h : PrivateFor Γ I ok c ε) : PrivateFor (Γ.on X.adv) I' ok' c ε where
  priv A n N T a b := by
    simp only [Play.on, Emul.adv_wrap_fst (X.leftRight _)]; exact h.priv _ n N T (hok _ _ _ _ a) b
  sim l A n N T a b := hI .. ▸ h.sim l _ n N T (hok _ _ _ _ a) b
  key A n N T a b := h.key _ n N T (hok _ _ _ _ a) b

theorem VerifiableFor.on {o δ} (h : VerifiableFor Γ I ok c ε o δ) :
    VerifiableFor (Γ.on X.adv) I' ok' c ε o δ where
  verif r A n N T a b := h.verif r _ n N T (hok _ _ _ _ a) b
  uniq r A n N T a b := h.uniq r _ n N T (hok _ _ _ _ a) b
  exact r A n N T a b := hI .. ▸ h.exact r _ n N T (hok _ _ _ _ a) b
  popriv2 r A n N T a b := by
    simp only [Play.on, Emul.adv_wrap_fst (X.pairs _)]; exact h.popriv2 r _ n N T (hok _ _ _ _ a) b
  batch r m x y A n N T hx hy a b := by
    simp only [Play.on, Emul.adv_wrap_fst (X.batch _ _)]
    exact h.batch r m x y _ n N T hx hy (hok _ _ _ _ a) b
  unlink r m D len A n N T d a b := by
    refine le_of_eq_of_le (congrArg (Γ.clients r) ?_) (h.unlink r m D len _ n N T d (hok _ _ _ _ a) b)
    exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

end Sylvanite.Final
