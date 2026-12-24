import Sylvanite.Proof.Math.Uc.Forward
import Sylvanite.Proof.Math.Uc.Ideal
import Sylvanite.Proof.Math.Uc.Rename
import Sylvanite.Proof.Math.Uc.RareInv
import Sylvanite.Proof.Math.Uc.RareBad
import Sylvanite.Proof.Math.Uc.RareReused
import Sylvanite.Proof.Math.Uc.RareZero
import Sylvanite.Proof.Math.Uc.Refuse
/-! The simulation theorem from the laws and the cores. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  {U : Aux P} {bytes : O → Bytes} {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {v : Bool} {lim : ℕ∞} {α : Type}
  {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}

theorem close_of_lifts {β γ : Type} {p : PMF β} {a b : PMF γ} {bad : β → Prop} {f : β → γ}
    (h₁ : Lift (fun x y => bad x ∨ f x = y) 0 p a) (h₂ : Lift (fun y x => bad x ∨ f x = y) 0 a p)
    (h₃ : Lift (fun x y => bad x ∨ f x = y) 0 p b) (h₄ : Lift (fun y x => bad x ∨ f x = y) 0 b p) :
    Close (Pr p bad) a b := by
  have key : ∀ {a b : PMF γ}, Lift (fun y x => bad x ∨ f x = y) 0 a p →
      Lift (fun x y => bad x ∨ f x = y) 0 p b → ∀ E, Pr a E ≤ Pr b E + Pr p bad := by
    intro a b h₂ h₃ E
    have e₁ := h₂.pr_le (E := E) (E' := fun x => (E (f x) ∧ ¬ bad x) ∨ bad x) fun y x hx hy => by
      by_cases hb : bad x
      · exact .inr hb
      · exact .inl ⟨(hx.resolve_left hb) ▸ hy, hb⟩
    have e₂ := h₃.pr_le (E := fun x => E (f x) ∧ ¬ bad x) (E' := E) fun x y hx hy =>
      (hx.resolve_left hy.2) ▸ hy.1
    rw [add_zero] at e₁ e₂
    exact e₁.trans ((Pr_or _ _ _).trans (by gcongr))
  exact fun E => ⟨key h₂ h₃ E, key h₄ h₁ E⟩

include h in
theorem sim_close_ideal (Z : Env (Rom Q A) free Leak α) :
    Close (Pr (hybA U bytes v lim Z) Run.Bad) (real (S.simulated C false) lim Z)
      (ideal S (P.simulator bytes) v lim Z) := by
  obtain ⟨a₁, a₂⟩ := hybA_real (v := v) (lim := lim) h Z
  obtain ⟨r₁, r₂⟩ := hyb_rename U bytes v lim Z
  obtain ⟨b₁, b₂⟩ := hybB_ideal (v := v) (lim := lim) h Z
  have z : ∀ x : Run P α, x.1.1.2.flags.zero → x.Bad := fun x e => .inl (.inr (.inr (.inr (.inl e))))
  refine close_of_lifts (f := fun x => x.1.1.1)
    (a₁.mono (fun x y e => e.imp_left (z x)) le_rfl) (a₂.mono (fun y x e => e.imp_left (z x)) le_rfl)
    ((Lift.trans r₁ b₁).mono ?_ (add_zero _).le) ((Lift.trans b₂ r₂).mono ?_ (add_zero _).le)
  · rintro x y ⟨w, e | rfl, e'⟩
    exacts [.inl (.inr (.inr e)), e']
  · rintro y x ⟨w, e', e | rfl⟩
    exacts [.inl (.inr (.inr e)), e']

variable (U bytes v lim Z) in
/-- At most `m` responses with a deviation are accepted under honest keys, unless a flag is up. -/
def Mauls (m : ℕ) : Prop := ∀ x ∈ (hybA U bytes v lim Z).support,
  x.1.1.2.flags.odd ∨ x.1.1.2.flags.dev ∨ x.1.1.2.mauled ≤ m

include h in
omit [Fintype O] [Nonempty O] in
theorem mauls_of (hZ : Bound Z qH u qU qE qV qL qS qF) : Mauls U bytes v lim Z (if v then 0 else qF) :=
  fun x hx => by
    have := mauled_le h hZ x hx
    by_cases d : x.1.1.2.flags.dev; · exact .inr (.inl d)
    refine .inr (.inr ?_); split
    exacts [(this.2 ‹_› d).le, this.1]

include h in
theorem bad_split {m : ℕ} (hm : Mauls U bytes v lim Z m) : Pr (hybA U bytes v lim Z) Run.Bad ≤
    Pr (hybA U bytes v lim Z) (fun x => x.1.2.1.Bad) +
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.reused) +
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.zero ∧ ¬ x.1.2.1.Bad) +
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.dev ∧ ¬ x.1.1.2.flags.zero) +
    Pr (hybA U bytes v lim Z) (Run.Refused m) := by
  refine (Pr_mono _ (F := fun x => (((x.1.2.1.Bad ∨ x.1.1.2.flags.reused) ∨
    (x.1.1.2.flags.zero ∧ ¬ x.1.2.1.Bad)) ∨ (x.1.1.2.flags.dev ∧ ¬ x.1.1.2.flags.zero)) ∨
      x.Refused m)
    fun x hx hb => ?_).trans ?_
  · by_contra n
    simp only [not_or, not_and, not_not, Run.Refused] at n
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, r⟩ := n
    have z : ¬ x.1.1.2.flags.zero := fun z => a (c z)
    have d' : ¬ x.1.1.2.flags.dev := fun e => z (d e)
    have o : ¬ x.1.1.2.flags.odd := fun e => a (clash_bad h Z x hx (.inr e))
    rcases hb with (e | e | e | e | e) | e | e
    exacts [o e, b e, d' e, z e, r e o b d' z a (((hm x hx).resolve_left o).resolve_left d'), a e,
      a (clash_bad h Z x hx (.inl e))]
  · refine (Pr_or _ _ _).trans (add_le_add ?_ le_rfl)
    refine (Pr_or _ _ _).trans (add_le_add ?_ le_rfl)
    refine (Pr_or _ _ _).trans (add_le_add ?_ le_rfl)
    exact Pr_or _ _ _

include h in
/-- **Simulation**, when at most `m` altered responses are accepted. -/
theorem real_close_mauls {εS εB εZ εD ε ε'} (hs : SimFull S C εS) (hb : BindCore U εB)
    (hz : S.ZeroCore (Rom Q A) P.toLast εZ) (he : EntropyCore S C ε ε')
    (hd : v = true → DevFull S C lim εD) {m : ℕ} (hv : m = 0 ∨ S.nOut = 1)
    (hZ : Bound Z qH u qU qE qV qL qS qF) (hm : Mauls U bytes v lim Z m) :
    Close (εS (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF +
      (εB (tHyb S.nOut cBlind cFin cVal qH qV qS qF) u qU qE qL qH + qS * ((qS + qE : ℕ) * ε + ε') +
        εZ (tAll S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) 1 (S.nOut + 1) +
        (if v then εD (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF else 0) +
        (S.omuAdv (forger P bytes U.tools lim qH m Z) +
          εS (tRed S.nOut cKey cLoad cEval cVal qH u qU qE qV qS qF m) (qL + u) qS qF +
          εZ (tIn S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m) u (qS * S.nOut) +
          (qS * S.nOut * (qS * S.nOut + qH) : ℕ) / (Fintype.card O : ℝ≥0∞) +
          (tLast S.nOut qH qV qF m : ℝ≥0∞) ^ 2 / (2 * Fintype.card O))))
      (real S lim Z) (ideal S (P.simulator bytes) v lim Z) := by
  refine (real_close h hs hZ).trans ((sim_close_ideal h Z).mono ((bad_split h hm).trans ?_))
  gcongr
  · exact bad_le h hb hZ
  · exact reused_le he hZ
  · exact zero_flag_le h hz hZ
  · exact dev_le h hd hZ
  · exact refused_le h hs hz hv hZ

include h in
/-- **Simulation.** The forger is used with `m = 0` in verifiable suites and `m = qF` in plain ones. -/
theorem real_close_ideal {εS εB εZ εD ε ε'} (hs : SimFull S C εS) (hb : BindCore U εB)
    (hz : S.ZeroCore (Rom Q A) P.toLast εZ) (he : EntropyCore S C ε ε')
    (hd : v = true → DevFull S C lim εD) (hv : v = true ∨ S.nOut = 1)
    (hZ : Bound Z qH u qU qE qV qL qS qF) {m : ℕ} (hm : m = if v then 0 else qF) :
    Close (εS (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF +
      (εB (tHyb S.nOut cBlind cFin cVal qH qV qS qF) u qU qE qL qH + qS * ((qS + qE : ℕ) * ε + ε') +
        εZ (tAll S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) 1 (S.nOut + 1) +
        (if v then εD (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF else 0) +
        (S.omuAdv (forger P bytes U.tools lim qH m Z) +
          εS (tRed S.nOut cKey cLoad cEval cVal qH u qU qE qV qS qF m) (qL + u) qS qF +
          εZ (tIn S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m) u (qS * S.nOut) +
          (qS * S.nOut * (qS * S.nOut + qH) : ℕ) / (Fintype.card O : ℝ≥0∞) +
          (tLast S.nOut qH qV qF m : ℝ≥0∞) ^ 2 / (2 * Fintype.card O))))
      (real S lim Z) (ideal S (P.simulator bytes) v lim Z) :=
  real_close_mauls h hs hb hz he hd (hv.imp_left fun e => by simp [hm, e]) hZ (hm ▸ mauls_of h hZ)

end Sylvanite.Final.Uc
