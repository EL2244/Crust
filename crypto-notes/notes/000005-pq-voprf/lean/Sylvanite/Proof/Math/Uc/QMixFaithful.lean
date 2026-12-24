import Sylvanite.Proof.Math.Uc.QMixFlagTools
import Sylvanite.Proof.Math.Uc.QMixOpenInv
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Uc.QMixLayerDefs
/-! The engine with a fixed side function is faithful. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF Wrap
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k)) {α : Type}
  {S : Scheme Bytes (RB Bytes Block) ℕ} (K : Kit S Digest) {M : Reg Bytes}
  (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) (blank : Digest) (τ : ∀ q, T.β.SideR q)

theorem _root_.Sylvanite.Comp.EndsOn.of_map {Q : Type} {R : Q → Type} {β ok} {p : Comp Q R α} {f : α → β} {F}
    (h : (f <$> p).EndsOn ok F) : p.EndsOn ok fun a => F (f a) := by
  induction p with
  | pure a => cases h with | pure _ h => exact .pure _ h
  | query q k ih => cases h with | query _ _ h => exact .query _ _ fun r e => ih r (h r e)
  | sample d k ih => cases h with | sample _ _ h => exact .sample _ _ fun r e => ih r (h r e)

theorem fits_some {Bq A Qt : Type} {Rt : Qt → Type} [DecidableEq Qt] [DecidableEq Bq] [Nonempty A]
    {β : Bridge Bq A Qt Rt} (L : Sides β) : ∃ τ, L.Fits τ :=
  ⟨L.overlay fun _ => Classical.arbitrary _, fun q r e => by simp [Log.overlay, e]⟩

/-- If a key that `X` gives out validates, it has the reference that `X` gave with it. -/
def RealKeys : Prop := ∀ H, ∃ I : X.σ → Prop, I X.init ∧ ∀ s, I s →
  (X.call (.inr (.key none)) s).EndsOn (under H) fun o => I o.2 ∧ ∀ g ∈ o.1.2, ∀ ck,
    some ck ∈ (((C.seeding _).wValidate T.W (cut g.1)).eval (QPrf.reading C _ H)).support → kref C ck.kid = g.2

open Classical in
noncomputable abbrev layer :=
  Phys.beside (RP := XR (RB Bytes Block) Digest) (M := (engine₀ T.β K X blank).reg) (YQ Bytes)
    (YR (RB Bytes Block) Digest) ((joint T.β).physAt τ (engine₀ T.β K X blank).reg.left askZ)

theorem eval_link (H q) : (((joint T.β).link q).subst (Local.fixR' τ)).eval H = PMF.pure ((joint T.β).Φ H τ q) := by
  classical exact (Local.eval_fixR' ..).trans ((joint T.β).link_eval ..)

theorem layer_hash (q u) : (layer T K X blank τ).step (.inr (.inl (.inl q))) u = (·, u) <$>
    (((joint T.β).link q).subst (Local.fixR' τ)).subst fun z => askE (engineAt T.β K X blank τ) (.inl z) := by
  change Comp.subst _ (_ <$> liftR (Comp.subst _ _)) = _
  erw [subst_map, liftR, subst_subst, subst_subst]
  rfl

theorem layer_on (H) {p Q} (h : EndsOn (α := α) (okO X ((joint T.β).Φ H τ)) Q p) (u) :
    (p.sim (layer T K X blank τ).step u).EndsOn (okV (engineAt T.β K X blank τ) H) fun o => Q o.1 := by
  refine (h.sim (I := fun _ => True) (fun x u _ => ?_) trivial).mono fun _ h => h.1
  rcases x with x | (q | x) | x
  case inr.inl.inl =>
    erw [layer_hash]
    refine .map (((EndsOn.eval H _).subst fun z => .query _ _ fun _ e => .pure _ e).mono fun a ha => ⟨?_, trivial⟩)
    rw [eval_link] at ha; exact (PMF.mem_support_pure_iff _ _).1 ha
  all_goals exact (EndsOn.triv _ _).mono fun _ _ => ⟨trivial, trivial⟩

theorem layer_quiet {p : Comp _ _ α} (h : p.Cost (wC X) 0) (u) :
    (p.sim (layer T K X blank τ).step u).Cost (wFix (engineAt T.β K X blank τ)) 0 := by
  refine Cost.sim (fun x u => ?_) h u
  rcases x with (I | q) | (q | x) | x
  · exact (Cost.ask _).map _
  · exact Cost.query' (n := 0) (fun _ => Cost.query' (n := 0) (fun _ => .pure ..) le_rfl) le_rfl
  · erw [layer_hash]; exact (Cost.subst (w := fun _ => 0) (fun z => Cost.ask (w := wFix (engineAt T.β K X blank τ))
      (.inr (.inl (.inl z)))) (Cost.zero _)).map _
  · rcases x with z | x
    exacts [(Cost.query _ _ 0 fun _ => .pure ..).mono (Nat.zero_le _), .query _ _ 0 fun _ => .pure ..]
  · exact (Cost.ask _).map _

theorem keyedOf_fgn {refs b} (h : fgn T.β refs b) :
    ∃ q i kid, T.β.dec b = some ⟨.inl (.inl q), i⟩ ∧ keyedOf T.β b = some ⟨q, i⟩ ∧ kidOf (.inl (.inl q) :
      (C.seeding (Nz C c k)).Q) = some kid := by
  unfold fgn at h; unfold keyedOf
  rcases e : T.β.dec b with _ | ⟨(q | q) | q, i⟩ <;> rw [e] at h
  case some.inl.inl => cases q <;> first | exact ⟨_, _, _, rfl, rfl, rfl⟩ | simp [kidOf] at h
  all_goals simp [kidOf] at h

theorem joint_fgn {refs b} (h : fgn T.β refs b) (H) :
    (joint T.β).Φ H τ (.inl b) = T.β.toLocal.Φ (rd H) τ b := by
  obtain ⟨q, i, -, e, e', -⟩ := keyedOf_fgn T h
  simp only [joint, toLocal, e, e', Option.elim]; rfl

theorem reading_outer (H) {q} (h : QPrf.passed C (Nz C c k) q) :
    QPrf.reading C _ (fun q => (joint T.β).Φ H τ (.inr q)) q = rd H q := by
  rcases q with (q | q | q) | q
  · cases q <;> first | rfl | cases h
  all_goals rfl

/-- The side function of keyed hashes, and that of `X`. -/
noncomputable def merged (τ' : ∀ q, T.β.SideR q) : ∀ q, T.β.SideR q
  | .inl q => if (kidOf q).isSome then τ (.inl q) else τ' (.inl q)
  | .inr b => τ' (.inr b)

variable {X a cs} (hX : X.Passes T.β (QPrf.passed C _) (QPrf.reading C _) a cs)

theorem opened_hash (H b) (s : OpenSt K X) (hb : Final.Passed T.β (Seen s.1) b) :
    ((engine₀ T.β K X blank).call (.inl (.inl b)) s).EndsOn (okO X ((joint T.β).Φ H τ)) fun o => o.2.1 = s.1 ∧
      ∀ τ', (hX.side o.2.2.2.1).Fits τ' → (hX.side s.2.2.1).Fits τ' ∧
        o.1 = T.β.toLocal.Φ (rd H) (merged T τ τ') b := by
  change ((openCall _ K X blank _ _ _ s).subst _).EndsOn _ _
  dsimp only [openCall]; split
  · rename_i f
    refine .query _ _ fun r e => .pure _ ⟨rfl, fun τ' h => ⟨h, e.trans ((joint_fgn T τ f H).trans ?_)⟩⟩
    obtain ⟨q, i, kid, e, -, e'⟩ := keyedOf_fgn T f
    simp only [toLocal, e, Option.elim, merged, e', Option.isSome_some, if_true]
  · rename_i f
    have hp : Final.Passed T.β (QPrf.passed C _) b := fun x e => (hb x e).resolve_right fun ⟨kid, e', n⟩ =>
      f (by simp [fgn, e, e', n])
    erw [subst_map]
    refine .map ((run_on K X blank _ ((hX.ask _ b _ hp).and (hX.call _ (.inl b) _))).mono fun o ho =>
      ⟨rfl, fun τ' h => ⟨ho.2 τ' h, (ho.1 τ' h).trans ?_⟩⟩)
    rcases e : T.β.dec b with _ | ⟨q, i⟩
    · simp only [toLocal, e, Option.elim, merged]
    · have : kidOf q = none := by
        have := hp _ e
        rcases q with (q | q) | q
        · cases q <;> first | rfl | cases this
        all_goals rfl
      simp only [toLocal, e, Option.elim, merged, this, reading_outer T τ H (hp _ e)]; rfl

theorem opened_prog (H) {p : Comp Bytes (RB Bytes Block) α} (s : OpenSt K X)
    (hp : p.Cost (wKept T.β (Seen s.1)) 0) :
    (p.sim (fun b => (engine₀ T.β K X blank).call (.inl (.inl b))) s).EndsOn (okO X ((joint T.β).Φ H τ)) fun o =>
      ∀ τ', (hX.side o.2.2.2.1).Fits τ' → (hX.side s.2.2.1).Fits τ' ∧
        o.1 ∈ (p.eval (T.β.toLocal.Φ (rd H) (merged T τ τ'))).support := by
  induction p generalizing s with
  | pure x => exact .pure _ fun _ h => ⟨h, by simp⟩
  | sample q k ih =>
    exact .sample _ _ fun b hb => (ih b s (hp.of_sample b)).mono fun o ho τ' h =>
      ⟨(ho τ' h).1, by rw [eval_sample, PMF.mem_support_bind_iff]; exact ⟨b, hb, (ho τ' h).2⟩⟩
  | query b k ih =>
    obtain ⟨h0, hk⟩ := hp.of_query
    have hb : Final.Passed T.β (Seen s.1) b := by by_contra e; simp [wKept, e] at h0
    refine (opened_hash T K blank τ hX H b s hb).bind fun o ho =>
      (ih o.1 o.2 (by rw [ho.1]; simpa using hk o.1)).mono fun o' ho' τ' h => ?_
    obtain ⟨h1, h2⟩ := ho' τ' h
    exact ⟨(ho.2 τ' h1).1, by rw [eval_query, ← (ho.2 τ' h1).2]; exact h2⟩

/-- **The engine is faithful.** -/
noncomputable def faithful (hK : RealKeys T X)
    (hp : ∀ pk r, (S.validate pk (some r)).Ends fun o => ∀ ck ∈ o.2, S.cref ck = r) :
    Faithful T (engineAt T.β K X blank τ) :=
  have keep := opened_keeps (RC := RCC C c k) K X blank (fgn T.β) fun pk => .inr (.load (cut pk))
  have grow := opened_grows (RC := RCC C c k) K X blank (fgn T.β) (fun pk => .inr (.load (cut pk))) hp
  have calm := opened_quiet (RC := RCC C c k) K X blank (fgn T.β) fun pk => .inr (.load (cut pk))
  { Pre H s := (hK fun q => (joint T.β).Φ H τ (.inr q)).choose s.1.2.2.1 ∧ s.1.2.1.val = []
    Inv _ refs val s := s.1.1 = refs ∧ s.1.2.1.val ⊆ val
    side _ := τ
    init H := ⟨(hK _).choose_spec.1, rfl⟩
    key H s h := .map ((layer_on T K X blank τ H ((opened_key K X blank _ _ _ none s.1
      ((hK _).choose_spec.2 _ h.1)).and (ends_on (grow _ _) _)) _).mono fun o ho =>
        ⟨⟨ho.1.1, ho.2.2.trans h.2⟩, fun g hg ck hv => ho.1.2 g hg ck (by
          rwa [validate_congr T fun q => reading_outer T τ H])⟩)
    names H refs s h := .pure _ ⟨rfl, h.2 ▸ fun _ => id⟩
    mono _ _ _ _ _ e h := ⟨h.1, List.Subset.trans h.2 e⟩
    wake H _ _ s h := (layer_on T K X blank τ H (ends_on (keep s.1).1 _) _).mono fun _ e =>
      ⟨e.1.trans h.1, e.2 ▸ h.2⟩
    query H _ _ q s h := (layer_on T K X blank τ H (ends_on ((keep s.1).2.1 q) _) _).mono fun _ e =>
      ⟨e.1.trans h.1, e.2 ▸ h.2⟩
    call H _ _ x s hx h := by
      rcases x with b | q
      · exact .map ((layer_on T K X blank τ H (ends_on ((keep s.1).2.2 b) _) _).mono fun _ e =>
          ⟨e.1.trans h.1, e.2 ▸ h.2⟩)
      · refine .map ((layer_on T K X blank τ H (ends_on (grow q s.1) _) _).mono fun _ e => ⟨e.1.trans h.1, ?_⟩)
        cases q
        case load => exact absurd rfl (hx _)
        all_goals exact e.2 ▸ h.2
    full H _ _ pk r s h := .map ((layer_on T K X blank τ H (ends_on (grow _ s.1) _) _).mono fun _ e =>
      ⟨e.1.trans h.1, List.Subset.trans e.2 (List.cons_subset_cons _ h.2)⟩)
    short H _ _ sh r s h := .map ((layer_on T K X blank τ H (ends_on (grow _ s.1) _) _).mono fun _ e =>
      ⟨⟨e.1.trans h.1, e.2.1 ▸ h.2⟩, fun a => h.2 (e.2.2 a)⟩)
    accepted _ _ := rfl
    quiet := ⟨fun s => layer_quiet T K X blank τ (calm.1 _) _, fun q s => layer_quiet T K X blank τ (calm.2.1 _ _) _,
      fun x s => (layer_quiet T K X blank τ (calm.2.2 _ _) _).map _, fun _ _ => .pure ..⟩
    prog H refs val β p p' s hr h := by
      have := layer_on T K X blank τ H (opened_prog T K blank τ hX H s.1 (h.1 ▸ hr.only)) s.2
      rw [sim_sim] at this
      refine EndsOn.mono (EndsOn.of_map this) fun o ho => ?_
      obtain ⟨τ', h'⟩ := fits_some (hX.side o.2.1.2.2.1)
      have := (ho τ' h').2
      rwa [hr.eval, T.β.eval_subst_read] at this
    foreign b := by
      by_cases e : ∃ refs, fgn T.β refs b
      · obtain ⟨refs, e⟩ := e
        refine ⟨((joint T.β).link (.inl b)).subst (Local.fixR' τ), fun H =>
          (eval_link T τ H _).trans (congrArg _ (joint_fgn T τ e H)), fun H refs val s h f => ?_⟩
        change _ <$> Comp.sim _ ((openCall _ K X blank _ _ _ s.1).subst _) _ = _
        dsimp only [openCall]
        rw [if_pos (h.1 ▸ f)]
        change _ <$> ((layer T K X blank τ).step (.inr (.inl (.inl (.inl b)))) s.2 >>= _) = _
        erw [layer_hash, bind_map_left, map_bind, map_def]
        rfl
      · refine ⟨(T.β.dec b).elim (pure (τ (.inr b))) fun x =>
          (fun r => (T.β.split x.1).symm (r, τ (.inl x.1)) x.2) <$> onZ (ask x.1), fun H => ?_,
          fun _ refs _ _ _ f => absurd ⟨refs, f⟩ e⟩
        rcases e : T.β.dec b with _ | ⟨(q | q | q) | q, i⟩ <;> simp only [toLocal, e, Option.elim] <;>
          rfl }

theorem pinned_lowered (ι pk r) :
    ((Sch T ι).validate pk (some r)).Ends fun o => ∀ ck ∈ o.2, (Sch T ι).cref ck = r :=
  ends_sub (.bind' _ fun o => .pure _ fun ck h => by
    have : r = kref C ck.kid := by simpa [expect] using (Option.filter_eq_some_iff.1 h).2
    exact this.symm) _

end Sylvanite.Final.Uc.Mix
