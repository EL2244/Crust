import Sylvanite.Proof.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Quantum.Pointwise
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
/-! Rules for runs of the middle game under a fixed outer function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} {T : Final.Setting C (Nz C c k)}
  {α β : Type} {M : Reg Bytes} {V : Eng C c k RR M} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {blank : Digest} {H : ∀ z, RZ C c k QR RR z} {τ : Fix P}

theorem compiled_bind (p : (Wd V blank).M.Prog α) (f : α → (Wd V blank).M.Prog β) (τ) :
    compiled T V blank (p >>= f) τ = compiled T V blank p τ >>= fun o => compiled T V blank (f o.1) o.2 := by
  simp only [compiled, toProg, Comp.subst_bind, sim_bind]

namespace Runs
variable {p : (Wd V blank).M.Prog α} {Q Q' : α × Fix P → Prop}

theorem pure {a : α} (h : Q (a, τ)) : Runs T V blank H (Pure.pure a) τ Q := EndsOn.pure _ h

theorem bind {f : α → (Wd V blank).M.Prog β} {Q' : β × Fix P → Prop} (h : Runs T V blank H p τ Q)
    (hf : ∀ a τ', Q (a, τ') → Runs T V blank H (f a) τ' Q') : Runs T V blank H (p >>= f) τ Q' := by
  unfold Runs; rw [compiled_bind]; exact EndsOn.bind h fun o ho => hf o.1 o.2 ho

theorem mono (h : Runs T V blank H p τ Q) (e : ∀ o, Q o → Q' o) : Runs T V blank H p τ Q' := EndsOn.mono h e
theorem and (h : Runs T V blank H p τ Q) (h' : Runs T V blank H p τ Q') :
    Runs T V blank H p τ fun o => Q o ∧ Q' o := EndsOn.and h h'
theorem triv (p : (Wd V blank).M.Prog α) (τ) : Runs T V blank H p τ fun _ => True := EndsOn.triv _ _

theorem map {f : α → β} {Q' : β × Fix P → Prop} (h : Runs T V blank H p τ fun o => Q' (f o.1, o.2)) :
    Runs T V blank H (f <$> p) τ Q' := h.bind fun _ _ e => pure e

theorem sample {γ : Type} {d : PMF γ} {f : γ → (Wd V blank).M.Prog α}
    (h : ∀ b ∈ d.support, Runs T V blank H (f b) τ Q) : Runs T V blank H (.sample d f) τ Q :=
  EndsOn.sample _ _ h

/-- A handler that keeps an invariant and answers within `ok`. -/
theorem simOn {Y σ : Type} {RY : Y → Type} {h : ∀ y, σ → (Wd V blank).M.Prog (RY y × σ)}
    {I : σ → Fix P → Prop} {ok : ∀ y, RY y → Prop} {A : Comp Y RY α} {Q₀ : α → Prop} (hA : A.EndsOn ok Q₀)
    (hh : ∀ y s τ, I s τ → Runs T V blank H (h y s) τ fun o => ok y o.1.1 ∧ I o.1.2 o.2) {s τ} (hs : I s τ) :
    Runs T V blank H (A.sim h s) τ fun o => Q₀ o.1.1 ∧ I o.1.2 o.2 := by
  induction hA generalizing s τ with
  | pure a ha => exact pure ⟨ha, hs⟩
  | query y f _ ih => exact (hh y s τ hs).bind fun o τ' ho => ih o.1 ho.1 ho.2
  | sample d f _ ih => exact sample fun b hb => ih b hb hs

theorem sim {Y σ : Type} {RY : Y → Type} {h : ∀ y, σ → (Wd V blank).M.Prog (RY y × σ)}
    {I : σ → Fix P → Prop} (A : Comp Y RY α)
    (hh : ∀ y s τ, I s τ → Runs T V blank H (h y s) τ fun o => I o.1.2 o.2) {s τ} (hs : I s τ) :
    Runs T V blank H (A.sim h s) τ fun o => I o.1.2 o.2 :=
  (simOn (EndsOn.triv (fun _ _ => True) A) (fun y s τ e => (hh y s τ e).mono fun _ e => ⟨trivial, e⟩) hs).mono
    fun _ e => e.2

theorem read (x : Point) : Runs T V blank H (Uc.read (W := Wd V blank) x) τ fun o => o.2 = τ :=
  EndsOn.query _ _ fun _ _ => .pure _ rfl

theorem mapM {γ : Type} {f : γ → (Wd V blank).M.Prog α} (h : ∀ a, Runs T V blank H (f a) τ fun o => o.2 = τ)
    (l : List γ) : Runs T V blank H (l.mapM f) τ fun o => o.2 = τ := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind fun _ _ e => by cases e; exact ih.bind fun _ _ e => pure e

/-- Asking for an output leaves the fixed keys alone. -/
theorem out (nameOf s x) : Runs T V blank H (outd V blank nameOf s x) τ fun o => o.2 = τ := by
  simp only [outd, outWide]
  cases nameOf x with
  | none => exact pure rfl
  | some n =>
    have : (one₀ (RR := RR) T.W T.Good (.inr n) τ).EndsOn (fun _ _ => True) fun o => o.2 = τ := by
      simp only [one₀]
      split
      · exact .pure _ rfl
      · exact EndsOn.map ((EndsOn.triv _ _).mono fun _ _ => rfl)
    exact EndsOn.bind ((this.subst fun _ => .triv _ _).subst fun _ => .triv _ _) fun _ e => .pure _ e
end Runs

/-- Only the tickets differ. -/
def Paid (f g : Fn) : Prop := ∃ t, g = { f with tickets := t }

theorem Paid.refl (f : Fn) : Paid f f := ⟨_, rfl⟩
theorem Paid.trans {f g h : Fn} : Paid f g → Paid g h → Paid f h := by
  rintro ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, rfl⟩
theorem paid_spend {f g : Fn} {i t n} (h : f.spend i t n = some g) : Paid f g := by
  unfold Fn.spend at h
  split_ifs at h <;> cases h
  exacts [.refl _, ⟨_, rfl⟩]

/-- A program of the engine under the functionality. -/
noncomputable def under' (p : VProg V α) (f : Fn) : (Wd V blank).M.Prog (α × Fn) :=
  (p.subst (emitWide encD blank (Name C))).sim access f

theorem under'_bind (p : VProg V α) (g : α → VProg V β) (f) :
    under' (blank := blank) (p >>= g) f = under' p f >>= fun o => under' (g o.1) o.2 := by
  simp only [under', Comp.subst_bind, sim_bind]

theorem runs_under {p : VProg V α} {Q : α → Prop} (h : p.EndsOn (okV V H) Q) (h0 : p.Cost (wFix V) 0) (f) :
    Runs T V blank H (under' p f) τ fun o => Q o.1.1 ∧ Paid f o.1.2 ∧ o.2 = τ := by
  induction h generalizing f with
  | pure a ha => exact .pure ⟨ha, .refl _, rfl⟩
  | sample d g _ ih => exact .sample fun b hb => ih b hb (h0.of_sample b) f
  | query x g _ ih =>
    obtain ⟨e0, hk⟩ := h0.of_query
    have step : Runs T V blank H ((emitWide encD blank (Name C) x).sim access f) τ
        fun o => okV V H x o.1.1 ∧ Paid f o.1.2 ∧ o.2 = τ := by
      rcases x with (I | q) | (z | y) | (q | x) | ⟨i, t, x⟩
      · exact EndsOn.query _ _ fun _ _ => .pure _ ⟨trivial, .refl _, rfl⟩
      · exact EndsOn.query _ _ fun _ _ => .pure _ ⟨trivial, .refl _, rfl⟩
      · exact EndsOn.query _ _ fun _ e => .pure _ ⟨e, .refl _, rfl⟩
      · simp [wFix] at e0
      · exact EndsOn.query _ _ fun _ _ => .pure _ ⟨trivial, .refl _, rfl⟩
      · show Runs T V blank H (access (.inl (.inr (.inr x))) f >>= _) τ _
        simp only [access]
        split_ifs
        · exact .pure ⟨trivial, .refl _, rfl⟩
        · exact EndsOn.query _ _ fun _ _ => .pure _ ⟨trivial, .refl _, rfl⟩
      · show Runs T V blank H (access (.inr (i, t, x)) f >>= _) τ _
        simp only [access]
        split
        · next g e => exact EndsOn.query _ _ fun _ _ => .pure _ ⟨trivial, paid_spend e, rfl⟩
        · exact .pure ⟨trivial, .refl _, rfl⟩
    have e : under' (blank := blank) (query x g) f = (emitWide encD blank (Name C) x).sim access f >>=
        fun o => under' (g o.1) o.2 := sim_bind ..
    rw [e]
    refine step.bind fun o τ' ho => ?_
    obtain ⟨h1, h2, rfl⟩ := ho
    exact (ih o.1 h1 ((hk _).mono (by omega)) o.2).mono fun _ e => ⟨e.1, h2.trans e.2.1, e.2.2⟩

/-- A call of the engine. -/
theorem runs_call {x : Bytes ⊕ SimQ} {t : Low (Yd V blank)} {Q} (F : Faithful T V)
    (h : (V.call (.inl x) t.1).EndsOn (okV V H) Q) :
    Runs T V blank H ((fun o => (o.1.1, o.1.2, o.2)) <$> under' (V.call (.inl x) t.1) t.2) τ fun o =>
      Q (o.1.1, o.1.2.1) ∧ Paid t.2 o.1.2.2 ∧ o.2 = τ :=
  .map (runs_under h (F.quiet.2.2.1 _ _) _)

theorem sim_engHash (b : Bytes) (t : Low (Yd V blank)) : Uc.sim (Yd V blank).toSimulator (.inl (.inr b)) t =
    (fun o => (o.1.1, o.1.2, o.2)) <$> under' (V.call (.inl (.inl b)) t.1) t.2 := rfl
/-- Programmed entries are entries of the client proof's oracle. -/
def ClOnly (T : Final.Setting C (Nz C c k)) (L : Log Bytes (RB Bytes Block)) : Prop :=
  ∀ e ∈ L, ∃ q i, T.β.dec e.1 = some ⟨.inl (.inr (.inl q)), i⟩

theorem ClOnly.get {L} (h : ClOnly T L) {refs b} (hb : Passed T.β (Seen refs) b) : L.get b = none := by
  by_contra e
  obtain ⟨x, hx, rfl⟩ := Log.get_ne_none.1 e
  obtain ⟨q, i, e⟩ := h x hx
  rcases hb _ e with h | ⟨_, h, _⟩
  exacts [h, by cases h]

theorem onOracle_eq {L refs} (hL : ClOnly T L) {p : Comp Bytes (RB Bytes Block) α}
    (hp : p.Cost (wKept T.β (Seen refs)) 0) (t : Low (Yd V blank)) : onOracle (Yd V blank) L p t =
    (fun o => (o.1.1, o.1.2, o.2)) <$> under' (p.sim (fun b => V.call (.inl (.inl b))) t.1) t.2 := by
  induction p generalizing t with
  | pure a => rfl
  | sample d g ih => exact congrArg (Comp.sample d) (funext fun b => ih b (hp.of_sample b) t)
  | query b g ih =>
    obtain ⟨h0, hk⟩ := hp.of_query
    have hb : Passed T.β (Seen refs) b := by by_contra e; simp [wKept, e] at h0
    rw [onOracle, sim_query, hL.get hb]
    erw [sim_query, under'_bind, map_bind, Option.elim_none, sim_engHash, bind_map_left]
    exact congrArg _ (funext fun o => ih _ ((hk _).mono (by omega)) _)

variable (F : Faithful T V) {refs val : List Bytes}

/-- Any program on the engine's oracle keeps the invariant. -/
theorem runs_any {L} {p : Comp Bytes (RB Bytes Block) α} {Q} (hp : p.EndsOn (fun _ _ => True) Q)
    {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (onOracle (Yd V blank) L p t) τ fun o =>
      Q o.1.1 ∧ F.Inv H refs val o.1.2.1 ∧ Paid t.2 o.1.2.2 ∧ o.2 = τ := by
  refine Runs.simOn (I := fun (s : Low (Yd V blank)) τ' => F.Inv H refs val s.1 ∧ Paid t.2 s.2 ∧ τ' = τ) hp ?_ ⟨h, .refl _, rfl⟩
  rintro b s _ ⟨h1, h2, rfl⟩
  cases L.get b with
  | some r => exact .pure ⟨trivial, h1, h2, rfl⟩
  | none =>
    exact (runs_call F (F.call H refs val (.inl b) _ nofun h1)).mono fun o e =>
      ⟨trivial, e.1, h2.trans e.2.1, e.2.2⟩

/-- A program that reads a typed program returns one of its results. -/
theorem runs_reads {L} (hL : ClOnly T L) {p : Comp Bytes (RB Bytes Block) α} {p'} (hp : Reads T refs p p')
    {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (onOracle (Yd V blank) L p t) τ fun o => o.1.1 ∈ (p'.eval (rd H)).support ∧
      F.Inv H refs val o.1.2.1 ∧ Paid t.2 o.1.2.2 ∧ o.2 = τ := by
  refine (Runs.and ?_ (runs_any F (EndsOn.triv _ p) h)).mono fun _ e => ⟨e.1, e.2.2⟩
  rw [onOracle_eq hL hp.only]
  exact .map ((runs_under (F.prog H refs val p p' _ hp h)
    (Cost.sim (w := fun _ => 0) (fun b s => F.quiet.2.2.1 (.inl b) s) (Cost.zero _) _) _).mono fun _ e => e.1)

attribute [local instance] sumFin sumNe in
/-- An event that no run under any function meets has probability zero. -/
theorem law₁_zero {p : (Wd V blank).M.Prog α} {B : α → Prop}
    (h : ∀ H, Runs T V blank H p [] fun o => ¬ B o.1) : Pr (law₁ T V blank p) B = 0 := by
  refine le_antisymm ((@Model.Pointwise.qrom _ _ _ (fun q => sumFin q) _ _).pr_le_const fun G _ υ e u => ?_) zero_le
  rw [at_run, Privacy.Pr_map]
  refine (pr_eq_zero fun o ho => ?_).le
  refine EndsOn.run (P := fun a => ¬ B a) (EndsOn.map (h fun z => G (.inl z))) ?_ u o ho
  rintro (x | z | x) s o ho
  · trivial
  · obtain rfl : o = (G (.inl z), s) := by simpa [Model.at] using ho
    rfl
  · trivial

end Sylvanite.Final.Uc.Mix
