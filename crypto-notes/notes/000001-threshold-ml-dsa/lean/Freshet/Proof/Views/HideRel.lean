import Freshet.Proof.Views.HideA
/-! # Two locks: the coupling of the lock calls

`hostA` answers a lock call as the game does; the named game answers it through its tables and the lock. From related
states, and while the named game is not bad, the two give the same answer and related states, or the named game becomes
bad (`stepC`). The relation (`RelC`): the same known and free parts; the named game's table is part of the game's, and
the rest of the game's table are the true points of the names, whose values are the names' values; each name's view and
multipliers are those of its digest; and while no collision is flagged, digests and multipliers are apart. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The true point of a name, for the known and free parts. -/
def truePt (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) :
    GIn St := n.1.point n.2.1 n.2.2 (elemAt ψs φs v n.1.second α (ptOf n.1.at) n.2.2)
/-- The value of the table at the point of a kind with element `e`. -/
def lookN (T : PTab St) : (lab : LLab St) → Dig → Fin St.N → St.F → Option lab.Ans
  | .tag b j, dig, i, e => T (.g (.tag dig b i j e)) | .check, dig, i, e => T (.g (.check dig i e))
  | .key, dig, i, e => T (.g (.key dig i e)) | .pad, dig, i, e => T (.g (.pad dig i e))
/-- The element of a name, for the known and free parts. -/
def elemN (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) : St.F :=
  elemAt ψs φs v n.1.second α (ptOf n.1.at) n.2.2
/-- The points of `G` of the lock kinds. -/
def LockPt : GIn St → Prop | .tag .. => True | .check .. => True | .key .. => True | .pad .. => True | _ => False
/-- The digest `dig` is that of a block of view `v` in the table. -/
def DigView (T : PTab St) (dig : Dig) (v : ℕ) : Prop :=
  ∃ b : Bytes, T (.g (.digest b)) = some dig ∧ St.view (b.drop 64) = v
/-- A name's view and multipliers are those of its digest. -/
def NameWF (T : PTab St) (ψs : ℕ → Option (Known St)) (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) : Prop :=
  DigView T n.2.1 v ∧ (n.1.second = false → T (.g (.mult n.2.1)) = some α) ∧ (n.1.second = true → α = 0) ∧ ψs v ≠ none
/-- Digests of distinct blocks are apart, and so are multipliers of distinct digests. -/
def Apart (T : PTab St) : Prop :=
  (∀ b b' d, T (.g (.digest b)) = some d → T (.g (.digest b')) = some d → b = b') ∧
  (∀ d d' α, T (.g (.mult d)) = some α → T (.g (.mult d')) = some α → d = d') ∧
  (∀ ex es ex' es' d, T (.g (.table ex es)) = some d → T (.g (.table ex' es')) = some d → (ex, es) = (ex', es'))

/-- **The relation of the coupling.** -/
structure RelC (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) : Prop where
  known : τ.1.ψs = σA.2.1
  free : τ.2.vec = σA.2.2
  dealt : ∀ v, σA.2.1 v = none ↔ σA.2.2 v = none
  sub : ∀ z b, τ.1.T z = some b → σA.1 z = some b
  rest : ∀ z b, σA.1 z = some b → τ.1.T z = some b ∨
    ∃ n a v α, τ.1.TN n = some (a, v, α) ∧ z = .g (truePt σA.2.1 σA.2.2 n v α)
  names : ∀ n a v α, τ.1.TN n = some (a, v, α) → lookN σA.1 n.1 n.2.1 n.2.2 (elemN σA.2.1 σA.2.2 n v α) = some a
  wf : ∀ n a v α, τ.1.TN n = some (a, v, α) → NameWF σA.1 σA.2.1 n v α
  apart : ¬ τ.1.coll → Apart τ.1.T

/-- The named game is bad: a collision, or a hit of the lock. -/
def BadT (τ : NB St × Lin.LState St.F (Free St) ℕ) : Prop := τ.1.coll ∨ ∃ v, 0 < τ.2.hits v

/-- The calls of the step are well formed: its plain calls are away from the lock points, and its named calls carry the
view and multipliers of their digest. -/
def WFC (c : LC St) (σA : SA St) : Prop := match c with
  | .pt (.g w) => ¬ LockPt w
  | .named v α lab dig i => NameWF σA.1 σA.2.1 (lab, dig, i) v α
  | _ => True

/-- The named game's run of a lock call. -/
abbrev runN (c : LC St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :=
  lawWith (Lin.both (hostNB St)) (tB c) τ

section
variable {α β γ : Type}
theorem coupled_map_same {Rel : α → β → Prop} (p : PMF γ) (f : γ → α) (g : γ → β)
    (h : ∀ a ∈ p.support, Rel (f a) (g a)) : Coupled Rel 1 0 (p.map f) (p.map g) := by
  intro F F' _ hF
  simp only [mean_map, one_mul, add_zero]
  exact mean_mono _ fun a ha => hF _ _ (h a ha)
theorem coupled_pure_pure {Rel : α → β → Prop} {a : α} {b : β} (h : Rel a b) : Coupled Rel 1 0 (PMF.pure a) (PMF.pure b) :=
  Coupled.pure h
end

/-- The table `T'` holds every value that `T` holds. -/
def ExtT (T T' : PTab St) : Prop := ∀ z v, T z = some v → T' z = some v

theorem lookN_mono {T T' : PTab St} (e : ExtT T T') (lab : LLab St) (dig : Dig) (i : Fin St.N) (x : St.F)
    {a : lab.Ans} (h : lookN T lab dig i x = some a) : lookN T' lab dig i x = some a := by
  cases lab <;> exact e _ _ h

theorem digView_mono {T T' : PTab St} (e : ExtT T T') {dig : Dig} {v : ℕ} (h : DigView T dig v) : DigView T' dig v := by
  obtain ⟨b, hb, hv⟩ := h; exact ⟨b, e _ _ hb, hv⟩

theorem nameWF_mono {T T' : PTab St} (e : ExtT T T') {ψs : ℕ → Option (Known St)} {n : NameK St} {v : ℕ}
    {α : Fin 2 → St.F} (h : NameWF T ψs n v α) : NameWF T' ψs n v α :=
  ⟨digView_mono e h.1, fun hs => e _ _ (h.2.1 hs), h.2.2.1, h.2.2.2⟩

theorem extends_update {T : PTab St} {z : Point St} (hz : T z = none) (a : z.Ans) : ExtT T (update T z (some a)) := by
  intro y b hy
  by_cases e : y = z
  · subst e; rw [hz] at hy; cases hy
  · rw [update_of_ne e]; exact hy

theorem lockPt_truePt (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (n : NameK St) (v : ℕ)
    (α : Fin 2 → St.F) : LockPt (truePt ψs φs n v α) := by
  obtain ⟨lab, dig, i⟩ := n; cases lab <;> trivial

theorem apart_update {σ : NB St} (hA : Apart σ.T) {z : Point St} (hz : σ.T z = none) (a : z.Ans)
    (hn : ¬ newColl σ z a) : Apart (update σ.T z (some a)) := by
  obtain ⟨hd, hm, ht⟩ := hA
  refine ⟨fun b b' d h1 h2 => ?_, fun d d' α h1 h2 => ?_, fun ex es ex' es' d h1 h2 => ?_⟩
  · by_cases e1 : (Point.g (.digest b) : Point St) = z <;> by_cases e2 : (Point.g (.digest b') : Point St) = z
    · rw [← e1] at e2; cases e2; rfl
    · subst e1; rw [update_self] at h1; rw [update_of_ne e2] at h2
      exact absurd ⟨b', fun e => e2 (by rw [e]), by rw [h2, ← Option.some.inj h1]⟩ hn
    · subst e2; rw [update_self] at h2; rw [update_of_ne e1] at h1
      exact absurd ⟨b, fun e => e1 (by rw [e]), by rw [h1, ← Option.some.inj h2]⟩ hn
    · rw [update_of_ne e1] at h1; rw [update_of_ne e2] at h2; exact hd b b' d h1 h2
  · by_cases e1 : (Point.g (.mult d) : Point St) = z <;> by_cases e2 : (Point.g (.mult d') : Point St) = z
    · rw [← e1] at e2; cases e2; rfl
    · subst e1; rw [update_self] at h1; rw [update_of_ne e2] at h2
      exact absurd ⟨d', fun e => e2 (by rw [e]), by rw [h2, ← Option.some.inj h1]⟩ hn
    · subst e2; rw [update_self] at h2; rw [update_of_ne e1] at h1
      exact absurd ⟨d, fun e => e1 (by rw [e]), by rw [h1, ← Option.some.inj h2]⟩ hn
    · rw [update_of_ne e1] at h1; rw [update_of_ne e2] at h2; exact hm d d' α h1 h2
  · by_cases e1 : (Point.g (.table ex es) : Point St) = z <;> by_cases e2 : (Point.g (.table ex' es') : Point St) = z
    · rw [← e1] at e2; cases e2; rfl
    · subst e1; rw [update_self] at h1; rw [update_of_ne e2] at h2
      exact absurd ⟨ex', es', fun e => e2 (by simp only [Prod.mk.injEq] at e; rw [e.1, e.2]), by
        rw [h2, ← Option.some.inj h1]⟩ hn
    · subst e2; rw [update_self] at h2; rw [update_of_ne e1] at h1
      exact absurd ⟨ex, es, fun e => e1 (by simp only [Prod.mk.injEq] at e; rw [e.1, e.2]), by
        rw [h1, ← Option.some.inj h2]⟩ hn
    · rw [update_of_ne e1] at h1; rw [update_of_ne e2] at h2; exact ht ex es ex' es' d h1 h2

/-- The relation after both tables take a new value at a point away from the lock points. -/
theorem relC_update' {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {σ : NB St} {ls : Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) (σ, ls)) {z : Point St}
    (hz : σ.T z = none) (hzT : T z = none) (a : z.Ans) (c : Prop) (hc : σ.coll ∨ newColl σ z a → c) :
    RelC (update T z (some a), ψs, φs) (⟨update σ.T z (some a), σ.TN, σ.ψs, σ.marked, c⟩, ls) := by
  have hE := extends_update hzT a
  refine ⟨hR.known, hR.free, hR.dealt, fun y b hy => ?_, fun y b hy => ?_, fun n b v α hn => ?_, fun n b v α hn => ?_, ?_⟩
  · simp only at hy ⊢
    by_cases e : y = z
    · subst e; rw [update_self] at hy ⊢; exact hy
    · rw [update_of_ne e] at hy ⊢; exact hR.sub y b hy
  · simp only at hy ⊢
    by_cases e : y = z
    · subst e; rw [update_self] at hy; left; rw [update_self]; exact hy
    · rw [update_of_ne e] at hy
      rcases hR.rest y b hy with h | h
      · left; rw [update_of_ne e]; exact h
      · right; exact h
  · exact lookN_mono hE _ _ _ _ (hR.names n b v α hn)
  · exact nameWF_mono hE (hR.wf n b v α hn)
  · intro hc'
    have h2 : ¬ (σ.coll ∨ newColl σ z a) := fun h => hc' (hc h)
    simp only [not_or] at h2
    exact apart_update (hR.apart h2.1) hz a h2.2

theorem relC_update {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {σ : NB St} {ls : Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) (σ, ls)) {z : Point St}
    (hz : σ.T z = none) (hzT : T z = none) (a : z.Ans) :
    RelC (update T z (some a), ψs, φs)
      ({ σ with T := update σ.T z (some a), coll := σ.coll ∨ newColl σ z a }, ls) :=
  relC_update' hR hz hzT a _ id

theorem both_inl (hO : (c : ZB St) → NB St → PMF (ZB.Reply c × NB St)) (c : ZB St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    lawWith (Lin.both hO) (call (Sum.inl c) : ON St _) τ = (hO c τ.1).map fun r => (r.1, r.2, τ.2) := by
  rw [lawWith_call]; rfl

/-- The coupling at a call of the named table at a point that is no name's true point. -/
theorem pt_core (z : Point St) (T : PTab St) (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (σ : NB St)
    (ls : Lin.LState St.F (Free St) ℕ) (hR : RelC (T, ψs, φs) (σ, ls))
    (hnt : ∀ n a v α, σ.TN n = some (a, v, α) → z ≠ .g (truePt ψs φs n v α)) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0
      ((ro Point.law z T).map fun r => (r.1, r.2, ψs, φs))
      (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) (σ, ls)) := by
  rw [both_inl]
  simp only [hostNB]
  rcases hz : σ.T z with _ | b
  · have hzT : T z = none := by
      rcases hT : T z with _ | b
      · rfl
      · rcases hR.rest z b hT with h | ⟨n, a, v, α, hn, e⟩
        · rw [hz] at h; cases h
        · exact absurd e (hnt n a v α hn)
    rw [ro_none _ hzT, PMF.map_comp, PMF.map_comp]
    refine coupled_map_same _ _ _ fun a _ => Or.inl ⟨rfl, ?_⟩
    exact relC_update hR hz hzT a
  · have hT : T z = some b := hR.sub z b hz
    rw [ro_some _ hT, PMF.pure_map, PMF.pure_map]
    exact coupled_pure_pure (Or.inl ⟨rfl, hR⟩)

/-- **The coupling at a plain call of an oracle.** -/
theorem stepC_pt (z : Point St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ)
    (hW : WFC (.pt z) σA) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.pt z) σA) (runN (.pt z) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  obtain ⟨σ, ls⟩ := τ
  have hL : ∀ w, z = .g w → ¬ LockPt w := by
    intro w hw; subst hw; exact hW
  simp only [runN, tB, hostA]
  rw [both_inl]
  simp only [hostNB]
  rcases hz : σ.T z with _ | b
  · have hzT : T z = none := by
      rcases hT : T z with _ | b
      · rfl
      · rcases hR.rest z b hT with h | ⟨n, a, v, α, -, e⟩
        · rw [hz] at h; cases h
        · exact absurd (lockPt_truePt ψs φs n v α) (hL _ e)
    rw [ro_none _ hzT, PMF.map_comp, PMF.map_comp]
    refine coupled_map_same _ _ _ fun a _ => Or.inl ⟨rfl, ?_⟩
    exact relC_update hR hz hzT a
  · have hT : T z = some b := hR.sub z b hz
    rw [ro_some _ hT, PMF.pure_map, PMF.pure_map]
    exact coupled_pure_pure (Or.inl ⟨rfl, hR⟩)

section
variable {Q α σ : Type} {R : Q → Type}
/-- An invariant kept by each call that a program makes. -/
theorem lawWith_inv_ok {h : (x : Q) → σ → PMF (R x × σ)} (Ok : Q → Bool) (Inv : σ → Prop)
    (hh : ∀ x s, Ok x = true → Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α)
    (hp : p.Calls (fun x => !Ok x) 0) {s : σ} (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  intro r hr
  obtain ⟨m, -, hm⟩ := lawWith_inv_calls (h := h) (o := fun x => !Ok x) (α := α)
    (Inv := fun m s => m = 0 ∧ Inv s) (fun x s m hx hs y hy => by
      obtain ⟨rfl, hs⟩ := hs
      have ho : Ok x = true := by simpa using hx
      exact ⟨by simp [ho], hh x s ho hs y hy⟩) (Prog.Calls.law hp) ⟨rfl, hs⟩ r hr
  exact hm

theorem calls_forM {β : Type} {o : Q → Bool} (l : List β) (f : β → Prog Q R Unit) (hf : ∀ b ∈ l, (f b).Calls o 0) :
    (l.forM f).Calls o 0 := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons b l ih =>
    exact hz_bind (hf b (by simp)) fun _ => ih fun b' hb' => hf b' (by simp [hb'])
end

/-- The calls of the named game that leave its tables, names and the lock's vectors as they are. -/
def QuietC : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool
  | .inl .snap => true | .inl (.mark _) => true | .inr (.guess ..) => true | .inr (.span ..) => true | _ => false

/-- The named game's state as the relation reads it: tables, names, known parts, collision flag and vectors. -/
def SameCore (τ τ' : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  τ'.1.T = τ.1.T ∧ τ'.1.TN = τ.1.TN ∧ τ'.1.ψs = τ.1.ψs ∧ τ'.1.coll = τ.1.coll ∧ τ'.2.vec = τ.2.vec

theorem relC_of_same {σA : SA St} {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hR : RelC σA τ) (h : SameCore τ τ') :
    RelC σA τ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h3 ▸ hR.known, h5 ▸ hR.free, hR.dealt, h1 ▸ hR.sub, h1 ▸ h2 ▸ hR.rest, h2 ▸ hR.names, h2 ▸ hR.wf,
    h4 ▸ h1 ▸ hR.apart⟩

theorem quiet_same (c : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (hc : QuietC c = true)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (Lin.both (hostNB St) c τ).support, SameCore τ r.2 := by
  intro r hr
  rcases c with c | c <;> cases c <;> simp [QuietC] at hc
  all_goals (simp [Lin.both, hostNB, Lin.lockHost] at hr)
  all_goals (try (obtain ⟨rfl⟩ := hr))
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sameCore_trans {τ τ' τ'' : NB St × Lin.LState St.F (Free St) ℕ} (h : SameCore τ τ') (h' : SameCore τ' τ'') :
    SameCore τ τ'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩

/-- A run of quiet calls leaves what the relation reads. -/
theorem quiet_run {β : Type} (p : ON St β) (hp : p.Calls (fun c => !QuietC c) 0)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) : ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, SameCore τ r.2 :=
  lawWith_inv_ok QuietC (SameCore τ) (fun c t hc ht r hr => sameCore_trans ht (quiet_same c hc t r hr)) p hp
    ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem coupled_pure_left {α β : Type} {Rel : α → β → Prop} (a : α) (p : PMF β) (h : ∀ b ∈ p.support, Rel a b) :
    Coupled Rel 1 0 (PMF.pure a) p := by
  intro F F' _ hF
  simp only [mean_pure, one_mul, add_zero]
  calc F a = mean p (fun _ => F a) := (mean_const _ _).symm
    _ ≤ mean p F' := mean_mono _ fun b hb => hF a b (h b hb)

theorem preFullB_quiet (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) : (preFullB (St := St) v dig α).Calls (fun c => !QuietC c) 0 := by
  unfold preFullB
  refine hz_bind (hz_call (by simp [QuietC])) fun σ => ?_
  split
  · exact hz_pure _
  · refine hz_bind (calls_forM _ _ fun _ _ => hz_call (by simp [QuietC])) fun _ =>
      hz_bind (hz_call (by simp [QuietC])) fun _ => hz_bind (calls_forM _ _ fun _ _ => hz_call (by simp [QuietC]))
        fun _ => hz_call (by simp [QuietC])

/-- **The coupling at the mark before a digest is full.** -/
theorem stepC_preFull (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.preFull v dig α) σA)
      (runN (.preFull v dig α) τ) :=
  coupled_pure_left _ _ fun r hr => Or.inl ⟨rfl, relC_of_same hR (quiet_run _ (preFullB_quiet v dig α) τ r hr)⟩

theorem both_inr (c : Lin.LCall St.F (Free St) ℕ) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    lawWith (Lin.both (hostNB St)) (call (Sum.inr c) : ON St _) τ = (Lin.lockHost c τ.2).map fun r => (r.1, τ.1, r.2) := by
  rw [lawWith_call]; rfl

/-- **The coupling at a read of a row.** -/
theorem stepC_read (v : ℕ) (k : Module.Dual St.F (Free St)) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0
      (PMF.pure ((match σA.2.2 v with | some φ => k φ | none => 0), σA))
      (lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.read v k)) : ON St _) τ) := by
  rw [both_inr]
  obtain ⟨σ, ls⟩ := τ
  simp only [Lin.lockHost]
  have hv : ls.vec v = σA.2.2 v := by rw [hR.free]
  rcases h : ls.vec v with _ | x
  · rw [h] at hv; simp only [← hv, PMF.pure_map]
    exact coupled_pure_pure (Or.inl ⟨rfl, hR⟩)
  · rw [h] at hv; simp only [← hv, PMF.pure_map]
    exact coupled_pure_pure (Or.inl ⟨rfl, relC_of_same hR ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

theorem stepC_rowVal (v : ℕ) (b : Bool) (α : Fin 2 → St.F) (i : Fin St.N) (σA : SA St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.rowVal v b α i) σA)
      (runN (.rowVal v b α i) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  exact stepC_read v _ (T, ψs, φs) τ hR

theorem stepC_keyVal (v : ℕ) (α : Fin 2 → St.F) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.keyVal v α) σA)
      (runN (.keyVal v α) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  exact stepC_read v _ (T, ψs, φs) τ hR

theorem elemAt_update (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) {v w : ℕ} (h : w ≠ v) (ψ : Known St)
    (φ : Free St) (b : Bool) (α : Fin 2 → St.F) (a : St.F) (i : Fin St.N) :
    elemAt (update ψs v (some ψ)) (update φs v (some φ)) w b α a i = elemAt ψs φs w b α a i := by
  simp [elemAt, update_of_ne h]

/-- **The coupling at a deal.** -/
theorem stepC_deal (v : ℕ) (ψ : Known St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.deal v ψ) σA) (runN (.deal v ψ) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  obtain ⟨σ, ls⟩ := τ
  simp only [runN, tB]
  rw [lawWith_seq, both_inl]
  simp only [hostNB, PMF.pure_map, PMF.pure_bind]
  rw [both_inr]
  have hk : σ.ψs = ψs := hR.known
  have hf : ls.vec = φs := hR.free
  rcases h : φs v with _ | φ0
  · have hψ : ψs v = none := (hR.dealt v).2 h
    have hdk : (fun w => if w = v ∧ σ.ψs w = none then some ψ else σ.ψs w) = update ψs v (some ψ) := by
      funext w; by_cases e : w = v
      · subst e; simp [hk, hψ]
      · simp [e, hk]
    simp only [hostA, h, Lin.lockHost, hf, hdk, PMF.map_comp]
    refine coupled_map_same _ _ _ fun φ _ => Or.inl ⟨trivial, ?_⟩
    have hne : ∀ n a w α, σ.TN n = some (a, w, α) → w ≠ v := fun n a w α hn e => by
      subst e; exact (hR.wf n a w α hn).2.2.2 hψ
    refine ⟨rfl, rfl, fun w => ?_, hR.sub, fun z b hz => ?_, fun n a w α hn => ?_, fun n a w α hn => ?_, hR.apart⟩
    · by_cases e : w = v
      · subst e; simp
      · simp [update_of_ne e, hR.dealt w]
    · rcases hR.rest z b hz with h1 | ⟨n, a, w, α, hn, rfl⟩
      · exact Or.inl h1
      · refine Or.inr ⟨n, a, w, α, hn, ?_⟩
        simp only [truePt, elemAt_update ψs φs (hne n a w α hn)]
    · simp only [elemN, elemAt_update ψs φs (hne n a w α hn)]; exact hR.names n a w α hn
    · obtain ⟨h1, h2, h3, h4⟩ := hR.wf n a w α hn
      exact ⟨h1, h2, h3, by simp [update_of_ne (hne n a w α hn), h4]⟩
  · have hψ : ψs v ≠ none := fun e => by
      have e2 := (hR.dealt v).1 e; simp only at e2; rw [e2] at h; cases h
    have hdk : (fun w => if w = v ∧ σ.ψs w = none then some ψ else σ.ψs w) = σ.ψs := by
      funext w; by_cases e : w = v
      · subst e; simp [hk, hψ]
      · simp [e]
    simp only [hostA, h, Lin.lockHost, hf, hdk, PMF.pure_map]
    exact coupled_pure_pure (Or.inl ⟨trivial, hR⟩)

theorem nameCopy_eq (σ : NB St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) :
    nameCopy σ lab dig i e = lookN σ.T lab dig i e := by cases lab <;> rfl

theorem point_inj {lab lab' : LLab St} {dig dig' : Dig} {i i' : Fin St.N} {e e' : St.F}
    (h : lab.point dig i e = lab'.point dig' i' e') : lab = lab' ∧ dig = dig' ∧ i = i' ∧ e = e' := by
  cases lab <;> cases lab' <;> simp only [LLab.point, GIn.tag.injEq, GIn.check.injEq, GIn.key.injEq, GIn.pad.injEq,
    reduceCtorEq] at h <;> simp_all

theorem elem_split {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {v : ℕ} {ψ : Known St} {φ : Free St}
    (h1 : ψs v = some ψ) (h2 : φs v = some φ) (σ : NB St) (hk : σ.ψs = ψs) (lab : LLab St) (α : Fin 2 → St.F)
    (i : Fin St.N) : elemAt ψs φs v lab.second α (ptOf lab.at) i =
      knownOf σ v lab α i + zcOf lab i * lockFun lab.second α (ptOf lab.at) φ := by
  simp only [elemAt, h1, h2, knownOf, hk, elemOf, zcOf, lockFun]
  cases lab.second
  · simp only [Bool.false_eq_true, if_false, firstLock_full, map_zero, mul_zero, add_zero]
  · simp only [if_true, second_full, map_zero, mul_zero, add_zero]

/-- Under no collision, a digest has one view, and a name's multipliers are its digest's. -/
theorem nameWF_unique {T : PTab St} {ψs : ℕ → Option (Known St)} {σ : NB St} (hA : Apart σ.T) (hT : ∀ b d, T (.g (.digest b)) = some d → σ.T (.g (.digest b)) = some d)
    (hM : ∀ d α, T (.g (.mult d)) = some α → σ.T (.g (.mult d)) = some α)
    {n : NameK St} {v v' : ℕ} {α α' : Fin 2 → St.F} (h : NameWF T ψs n v α) (h' : NameWF T ψs n v' α') :
    v = v' ∧ α = α' := by
  obtain ⟨⟨b, hb, hv⟩, hα, hs, -⟩ := h
  obtain ⟨⟨b', hb', hv'⟩, hα', hs', -⟩ := h'
  have e := hA.1 b b' _ (hT b _ hb) (hT b' _ hb')
  subst e
  refine ⟨hv.symm.trans hv', ?_⟩
  cases hsec : n.1.second
  · have h1 := hM _ _ (hα hsec); have h2 := hM _ _ (hα' hsec); rw [h1] at h2; exact Option.some.inj h2
  · rw [hs hsec, hs' hsec]

theorem relC_plain {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ : NB St × Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) τ) {w : GIn St} (hw : ¬ LockPt w) {b : w.Ans}
    (h : T (.g w) = some b) : τ.1.T (.g w) = some b := by
  rcases hR.rest (.g w) b h with h1 | ⟨n, a, v, α, -, e⟩
  · exact h1
  · cases e; exact absurd (lockPt_truePt ψs φs n v α) hw

/-- A point of the table that is not in the named table is the true point of a name. -/
theorem relC_true {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ : NB St × Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) τ) {n : NameK St} (hn : τ.1.TN n = none)
    {v : ℕ} {α : Fin 2 → St.F} (hz : τ.1.T (.g (truePt ψs φs n v α)) = none) :
    T (.g (truePt ψs φs n v α)) = none := by
  rcases hT : T (.g (truePt ψs φs n v α)) with _ | b
  · rfl
  · rcases hR.rest (.g (truePt ψs φs n v α)) b hT with h1 | ⟨n', a, v', α', hn', e⟩
    · rw [hz] at h1; cases h1
    · simp only [truePt, Point.g.injEq] at e
      obtain ⟨e1, e2, e3, -⟩ := point_inj e
      have : n = n' := by obtain ⟨l, d, i⟩ := n; obtain ⟨l', d', i'⟩ := n'; simp only at e1 e2 e3; subst e1 e2 e3; rfl
      subst this; rw [hn] at hn'; cases hn'

theorem coupled_bind_right {α β γ : Type} {Rel : α → β → Prop} (p : PMF α) (q : PMF γ) (f : γ → PMF β)
    (h : ∀ r ∈ q.support, Coupled Rel 1 0 p (f r)) : Coupled Rel 1 0 p (q.bind f) := by
  intro F F' h1 hF
  simp only [one_mul, add_zero, mean_bind]
  calc mean p F = mean q (fun _ => mean p F) := (mean_const _ _).symm
    _ ≤ mean q (fun r => mean (f r) F') := mean_mono _ fun r hr => by simpa using h r hr F F' h1 hF

theorem coupled_all_bad {α β : Type} {Rel : α → β → Prop} {Bad : β → Prop} (p : PMF α) (p' : PMF β)
    (h : ∀ b ∈ p'.support, Bad b) : Coupled (fun a b => Rel a b ∨ Bad b) 1 0 p p' := by
  intro F F' h1 hF
  simp only [one_mul, add_zero]
  refine mean_le_mean_of_forall _ _ fun a _ b hb => hF a b (Or.inr (h b hb))

/-- A run of guesses: the vectors and reads stay, the hits do not fall, and a guess that hits makes a hit. -/
theorem guesses_run (v : ℕ) (k : Module.Dual St.F (Free St)) (g : St.F → St.F) (σ : NB St) :
    ∀ (l : List St.F) (ls : Lin.LState St.F (Free St) ℕ), ∀ r ∈ (lawWith (Lin.both (hostNB St))
      (l.forM fun e => (call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit)) (σ, ls)).support,
      r.2.1 = σ ∧ r.2.2.vec = ls.vec ∧ r.2.2.seen = ls.seen ∧ ((∃ e ∈ l, Lin.Hit ls v k (g e)) → 0 < r.2.2.hits v) ∧
        (0 < ls.hits v → 0 < r.2.2.hits v)
  | [], ls, r, hr => by
    change r ∈ (lawWith (Lin.both (hostNB St)) (pure () : ON St Unit) (σ, ls)).support at hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨rfl, rfl, rfl, fun ⟨e, he, _⟩ => by simp at he, id⟩
  | e :: l, ls, r, hr => by
    change r ∈ (lawWith (Lin.both (hostNB St)) ((call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit) >>= fun _ =>
      l.forM fun e => (call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit)) (σ, ls)).support at hr
    rw [lawWith_seq, lawWith_call] at hr
    simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := guesses_run v k g σ l _ r hr
    simp only at h2 h3 h4 h5
    refine ⟨h1, h2, h3, fun ⟨e', he', hh⟩ => ?_, fun hp => h5 (by simp [update_self]; omega)⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · refine h5 ?_
      simp only [update_self]
      rw [if_pos hh]; omega
    · refine h4 ⟨e', he', ?_⟩
      simpa [Lin.Hit] using hh

/-- The table with a new value at the point of a kind with element `e`. -/
def setN (T : PTab St) : (lab : LLab St) → Dig → Fin St.N → St.F → lab.Ans → PTab St
  | .tag b j, dig, i, e, a => update T (.g (.tag dig b i j e)) (some a)
  | .check, dig, i, e, a => update T (.g (.check dig i e)) (some a)
  | .key, dig, i, e, a => update T (.g (.key dig i e)) (some a)
  | .pad, dig, i, e, a => update T (.g (.pad dig i e)) (some a)

theorem setN_same (T : PTab St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (a : lab.Ans) :
    lookN (setN T lab dig i e a) lab dig i e = some a := by cases lab <;> simp [setN, lookN]
theorem setN_other (T : PTab St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (a : lab.Ans) (z : Point St)
    (hz : z ≠ .g (lab.point dig i e)) : setN T lab dig i e a z = T z := by
  cases lab <;> simp only [setN, LLab.point] at hz ⊢ <;> rw [update_of_ne hz]
theorem setN_ext (T : PTab St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (a : lab.Ans)
    (h : lookN T lab dig i e = none) : ExtT T (setN T lab dig i e a) := by
  cases lab <;> exact extends_update h a
theorem lookN_point (T : PTab St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) :
    lookN T lab dig i e = none ↔ T (.g (lab.point dig i e)) = none := by cases lab <;> rfl
theorem lookN_sub {σ : NB St} {T : PTab St} (hs : ∀ z b, σ.T z = some b → T z = some b) (lab : LLab St) (dig : Dig)
    (i : Fin St.N) (e : St.F) {a : lab.Ans} (h : lookN σ.T lab dig i e = some a) : lookN T lab dig i e = some a := by
  cases lab <;> exact hs _ _ h

/-- The relation after a new name, whose value the game's table holds at its true point, or takes there. -/
theorem relC_newName {T T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {σ : NB St}
    {ls ls' : Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) (σ, ls)) {n : NameK St} (hn : σ.TN n = none)
    {v : ℕ} {α : Fin 2 → St.F} (hW : NameWF T ψs n v α) (a : n.1.Ans) (c : Prop) (hc : σ.coll → c)
    (hls : ls'.vec = φs)
    (hT' : (T' = T ∧ lookN T n.1 n.2.1 n.2.2 (elemN ψs φs n v α) = some a) ∨
      (lookN T n.1 n.2.1 n.2.2 (elemN ψs φs n v α) = none ∧ T' = setN T n.1 n.2.1 n.2.2 (elemN ψs φs n v α) a)) :
    RelC (T', ψs, φs) ({ σ with TN := update σ.TN n (some (a, v, α)), coll := c }, ls') := by
  have hE : ExtT T T' := by
    rcases hT' with ⟨rfl, -⟩ | ⟨h0, rfl⟩
    · exact fun _ _ h => h
    · exact setN_ext T _ _ _ _ a h0
  refine ⟨hR.known, hls, hR.dealt, fun z b hz => hE _ _ (hR.sub z b hz), fun z b hz => ?_, fun m b w β hm => ?_,
    fun m b w β hm => ?_, fun hcc => hR.apart fun h => hcc (hc h)⟩
  · simp only at hz ⊢
    by_cases ez : z = .g (truePt ψs φs n v α)
    · exact Or.inr ⟨n, a, v, α, by simp, ez⟩
    · have hz' : T z = some b := by
        rcases hT' with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hz
        · rwa [setN_other] at hz; exact ez
      rcases hR.rest z b hz' with h | ⟨m, b', w, β, hm, e⟩
      · exact Or.inl h
      · refine Or.inr ⟨m, b', w, β, ?_, e⟩
        by_cases em : m = n
        · subst em; rw [hn] at hm; cases hm
        · rw [update_of_ne em]; exact hm
  · simp only at hm ⊢
    by_cases em : m = n
    · subst em; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      rcases hT' with ⟨rfl, h⟩ | ⟨-, rfl⟩
      · exact h
      · exact setN_same _ _ _ _ _ _
    · rw [update_of_ne em] at hm; exact lookN_mono hE _ _ _ _ (hR.names m b w β hm)
  · simp only at hm ⊢
    by_cases em : m = n
    · subst em; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm; exact nameWF_mono hE hW
    · rw [update_of_ne em] at hm; exact nameWF_mono hE (hR.wf m b w β hm)

/-- The coupling at the making of a new name whose copy is the named table's value at the true point. -/
theorem named_mk (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N) (T : PTab St)
    (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (σ : NB St) (ls ls' : Lin.LState St.F (Free St) ℕ)
    (hR : RelC (T, ψs, φs) (σ, ls)) (hW : NameWF T ψs (lab, dig, i) v α) (hn : σ.TN (lab, dig, i) = none)
    (hls : ls'.vec = φs) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.named v α lab dig i) (T, ψs, φs))
      (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (lab, dig, i) v α
        (lookN σ.T lab dig i (elemN ψs φs (lab, dig, i) v α)))) : ON St _) (σ, ls')) := by
  rw [both_inl]
  simp only [hostNB, hn]
  rcases hc : lookN σ.T lab dig i (elemN ψs φs (lab, dig, i) v α) with _ | b
  · have hσ0 : σ.T (.g (truePt ψs φs (lab, dig, i) v α)) = none := (lookN_point σ.T lab dig i _).1 hc
    have hT0 : lookN T lab dig i (elemN ψs φs (lab, dig, i) v α) = none :=
      (lookN_point T lab dig i _).2 (relC_true hR hn hσ0)
    have hT0' := (lookN_point T lab dig i _).1 hT0
    simp only [PMF.map_comp]
    have key : ∀ a, RelC (setN T lab dig i (elemN ψs φs (lab, dig, i) v α) a, ψs, φs)
        ({ σ with TN := update σ.TN (lab, dig, i) (some (a, v, α)), coll := σ.coll ∨ nameColl σ (lab, dig, i) a }, ls') :=
      fun a => relC_newName hR hn hW a _ (fun h => Or.inl h) hls (Or.inr ⟨hT0, rfl⟩)
    cases lab <;> simp only [hostA, LLab.point, elemN, LLab.second, LLab.at, ptOf] at hT0' key ⊢ <;>
      rw [ro_none _ hT0', PMF.map_comp] <;>
      exact coupled_map_same _ _ _ fun a _ => Or.inl ⟨rfl, key a⟩
  · have hT : lookN T lab dig i (elemN ψs φs (lab, dig, i) v α) = some b := lookN_sub hR.sub lab dig i _ hc
    have key := relC_newName hR hn hW b σ.coll id hls (Or.inl ⟨rfl, hT⟩)
    cases lab <;> simp only [hostA, lookN, elemN, LLab.second, LLab.at, ptOf] at hT key ⊢ <;> rw [ro_some _ hT] <;>
      simp only [PMF.pure_map] <;> exact coupled_pure_pure (Or.inl ⟨rfl, key⟩)

/-- The coupling at an honest call of a new name. -/
theorem named_new (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N) (T : PTab St)
    (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (σ : NB St) (ls : Lin.LState St.F (Free St) ℕ)
    (hR : RelC (T, ψs, φs) (σ, ls)) (hW : NameWF T ψs (lab, dig, i) v α) (hn : σ.TN (lab, dig, i) = none) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.named v α lab dig i) (T, ψs, φs))
      (lawWith (Lin.both (hostNB St)) (
        let k := lockFun lab.second α (ptOf lab.at)
        let kn := knownOf σ v lab α i
        if zcOf lab i = 0 then call (Sum.inl (ZB.mkName (lab, dig, i) v α (nameCopy σ lab dig i kn)))
        else do
          let det ← call (Sum.inr (Lin.LCall.span v k))
          if det then do
            let L ← call (Sum.inr (Lin.LCall.read v k))
            call (Sum.inl (ZB.mkName (lab, dig, i) v α (nameCopy σ lab dig i (kn + zcOf lab i * L))))
          else do
            let es := (univ : Finset St.F).filter fun e => (nameCopy σ lab dig i e).isSome
            es.toList.forM fun e => call (Sum.inr (Lin.LCall.guess v k ((e - kn) / zcOf lab i)))
            call (Sum.inl (ZB.mkName (lab, dig, i) v α none))) (σ, ls)) := by
  have hk : σ.ψs = ψs := hR.known
  have hf : ls.vec = φs := hR.free
  obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 hW.2.2.2
  have hφ0 : φs v ≠ none := fun e => hW.2.2.2 ((hR.dealt v).2 e)
  obtain ⟨φ, hφ⟩ := Option.ne_none_iff_exists'.1 hφ0
  have hsplit : elemN ψs φs (lab, dig, i) v α =
      knownOf σ v lab α i + zcOf lab i * lockFun lab.second α (ptOf lab.at) φ := elem_split hψ hφ σ hk lab α i
  simp only
  split_ifs with hz
  · rw [nameCopy_eq, show knownOf σ v lab α i = elemN ψs φs (lab, dig, i) v α by rw [hsplit, hz, zero_mul, add_zero]]
    exact named_mk v α lab dig i T ψs φs σ ls ls hR hW hn hf
  · rw [lawWith_seq, lawWith_call]
    simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind]
    split_ifs with hdet
    · rw [lawWith_seq, lawWith_call]
      simp only [Lin.both, Lin.lockHost, hf, hφ, PMF.pure_map, PMF.pure_bind]
      rw [nameCopy_eq, ← hsplit]
      exact named_mk v α lab dig i T ψs φs σ ls _ hR hW hn rfl
    · rw [lawWith_seq]
      refine coupled_bind_right _ _ _ fun r hr => ?_
      obtain ⟨h1, h2, h3, h4, -⟩ := guesses_run v _ _ σ _ ls r hr
      obtain ⟨u, σ', ls'⟩ := r
      simp only at h1 h2 h3 h4
      subst h1
      by_cases hc : lookN σ'.T lab dig i (elemN ψs φs (lab, dig, i) v α) = none
      · rw [← hc]
        exact named_mk v α lab dig i T ψs φs σ' ls ls' hR hW hn (h2.trans hf)
      · have hpos : 0 < ls'.hits v := h4 ⟨elemN ψs φs (lab, dig, i) v α, by
            simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, nameCopy_eq]
            exact Option.ne_none_iff_isSome.1 hc, by
            refine ⟨φ, by rw [hf, hφ], by simpa using hdet, ?_⟩
            rw [hsplit]; field_simp; ring⟩
        refine coupled_all_bad _ _ fun b hb => Or.inr ⟨v, ?_⟩
        rw [both_inl] at hb
        simp only [PMF.mem_support_map_iff] at hb
        obtain ⟨y, -, rfl⟩ := hb
        exact hpos

/-- **The coupling at an honest call of `G` at a lock point.** -/
theorem stepC_named (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N) (σA : SA St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) (hB : ¬ BadT τ) (hW : WFC (.named v α lab dig i) σA) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.named v α lab dig i) σA)
      (runN (.named v α lab dig i) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  obtain ⟨σ, ls⟩ := τ
  have hW' : NameWF T ψs (lab, dig, i) v α := hW
  have hnc : ¬ σ.coll := fun h => hB (Or.inl h)
  have hAp := hR.apart hnc
  have hdig : ∀ b d, T (.g (.digest b)) = some d → σ.T (.g (.digest b)) = some d := fun b d h =>
    relC_plain hR (w := .digest b) (by simp [LockPt]) h
  have hmul : ∀ d a, T (.g (.mult d)) = some a → σ.T (.g (.mult d)) = some a := fun d a h =>
    relC_plain hR (w := .mult d) (by simp [LockPt]) h
  simp only [runN, tB, namedB]
  rw [lawWith_seq, both_inl]
  simp only [hostNB, PMF.pure_map, PMF.pure_bind]
  rcases hn : σ.TN (lab, dig, i) with _ | ⟨a, v', α'⟩
  · exact named_new v α lab dig i T ψs φs σ ls hR hW' hn
  · obtain ⟨e1, e2⟩ := nameWF_unique hAp hdig hmul hW' (hR.wf _ _ _ _ hn)
    subst e1; subst e2
    have hl := hR.names _ _ _ _ hn
    simp only [lawWith_pure]
    cases lab <;> simp only [hostA, elemN, lookN, LLab.second, LLab.at, ptOf] at hl ⊢ <;> rw [ro_some _ hl, PMF.pure_map] <;>
      exact coupled_pure_pure (Or.inl ⟨rfl, hR⟩)

/-- The lock's hits never fall. -/
theorem hits_mono {β : Type} (p : ON St β) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, ∀ v, τ.2.hits v ≤ r.2.2.hits v := by
  refine lawWith_inv (Inv := fun t : NB St × Lin.LState St.F (Free St) ℕ => ∀ v, τ.2.hits v ≤ t.2.hits v)
    (fun c t ht r hr v => ?_) p fun v => le_rfl
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; exact ht v
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | deal w =>
      simp only [Lin.lockHost] at hy
      split at hy
      · simp at hy; rw [hy]; exact ht v
      · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨x, -, rfl⟩ := hy; exact ht v
    | read w k =>
      simp only [Lin.lockHost] at hy
      split at hy <;> (simp at hy; rw [hy]; exact ht v)
    | guess w k e =>
      simp only [Lin.lockHost, PMF.mem_support_pure_iff] at hy
      rw [hy]
      by_cases hw : v = w
      · subst hw; simp only [update_self]; exact (ht v).trans (Nat.le_add_right _ _)
      · simp only [update_of_ne hw]; exact ht v
    | span w k =>
      simp only [Lin.lockHost, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact ht v

/-- The point of a kind at another element is no true point of a name, unless it is the name's own at that element. -/
theorem not_truePt {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {σ : NB St} {lab : LLab St} {dig : Dig}
    {i : Fin St.N} {e : St.F}
    (h : ∀ a v α, σ.TN (lab, dig, i) = some (a, v, α) → e ≠ elemN ψs φs (lab, dig, i) v α) :
    ∀ n a v α, σ.TN n = some (a, v, α) → (Point.g (lab.point dig i e) : Point St) ≠ .g (truePt ψs φs n v α) := by
  intro n a v α hn e'
  simp only [truePt, Point.g.injEq] at e'
  obtain ⟨e1, e2, e3, e4⟩ := point_inj e'
  obtain ⟨l, d, j⟩ := n
  simp only at e1 e2 e3 e4
  subst e1 e2 e3
  exact h a v α hn e4

/-- **The coupling at the adversary's call at a lock point.** -/
theorem adv_named (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (ord : ON St lab.Ans) (T : PTab St)
    (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (σ : NB St) (ls : Lin.LState St.F (Free St) ℕ)
    (hR : RelC (T, ψs, φs) (σ, ls)) (hA : PMF (lab.Ans × SA St))
    (hord : ∀ ls' : Lin.LState St.F (Free St) ℕ, ls'.vec = φs →
      (∀ a v α, σ.TN (lab, dig, i) = some (a, v, α) → e ≠ elemN ψs φs (lab, dig, i) v α) →
      Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 hA (lawWith (Lin.both (hostNB St)) ord (σ, ls')))
    (htrue : ∀ a, lookN T lab dig i e = some a → hA = PMF.pure (a, (T, ψs, φs))) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 hA
      (lawWith (Lin.both (hostNB St)) (advNamed lab dig i e ord) (σ, ls)) := by
  have hf : ls.vec = φs := hR.free
  unfold advNamed
  rw [lawWith_seq, both_inl]
  simp only [hostNB, PMF.pure_map, PMF.pure_bind]
  rcases hn : σ.TN (lab, dig, i) with _ | ⟨a, v, α⟩
  · exact hord ls hf fun a v α h => by rw [hn] at h; cases h
  · have hW := hR.wf _ _ _ _ hn
    have hl := hR.names _ _ _ _ hn
    obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 hW.2.2.2
    have hφ0 : φs v ≠ none := fun e => hW.2.2.2 ((hR.dealt v).2 e)
    obtain ⟨φ, hφ⟩ := Option.ne_none_iff_exists'.1 hφ0
    have hsplit : elemN ψs φs (lab, dig, i) v α =
        knownOf σ v lab α i + zcOf lab i * lockFun lab.second α (ptOf lab.at) φ := elem_split hψ hφ σ hR.known lab α i
    have hne : ∀ e', e' ≠ elemN ψs φs (lab, dig, i) v α →
        ∀ a' v' α', σ.TN (lab, dig, i) = some (a', v', α') → e' ≠ elemN ψs φs (lab, dig, i) v' α' := by
      intro e' he' a' v' α' h'
      rw [hn] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; obtain ⟨-, rfl, rfl⟩ := h'; exact he'
    simp only
    split_ifs with hz he
    · rw [lawWith_pure, htrue a (by rw [he, show knownOf σ v lab α i = elemN ψs φs (lab, dig, i) v α by
        rw [hsplit, hz, zero_mul, add_zero]]; exact hl)]
      exact coupled_pure_pure (Or.inl ⟨rfl, hR⟩)
    · exact hord ls hf (hne e (by rw [hsplit, hz, zero_mul, add_zero]; exact he))
    · rw [lawWith_seq, lawWith_call]
      simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind]
      split_ifs with hdet
      · rw [lawWith_seq, lawWith_call]
        simp only [Lin.both, Lin.lockHost, hf, hφ, PMF.pure_map, PMF.pure_bind]
        split_ifs with he
        · rw [lawWith_pure, htrue a (by rw [he, ← hsplit]; exact hl)]
          exact coupled_pure_pure (Or.inl ⟨rfl, ⟨hR.known, rfl, hR.dealt, hR.sub, hR.rest, hR.names, hR.wf, hR.apart⟩⟩)
        · exact hord _ rfl (hne e (by rw [hsplit]; exact he))
      · rw [lawWith_seq, lawWith_call]
        simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind]
        by_cases he : e = elemN ψs φs (lab, dig, i) v α
        · have hhit : Lin.Hit ls v (lockFun lab.second α (ptOf lab.at)) ((e - knownOf σ v lab α i) / zcOf lab i) :=
            ⟨φ, by rw [hf, hφ], by simpa using hdet, by rw [he, hsplit]; field_simp; ring⟩
          refine coupled_all_bad _ _ fun b hb => Or.inr ⟨v, ?_⟩
          refine lt_of_lt_of_le ?_ (hits_mono ord _ b hb v)
          simp only [update_self, if_pos hhit]; omega
        · exact hord _ hf (hne e he)

theorem relC_ls {σA : SA St} {σ : NB St} {ls ls' : Lin.LState St.F (Free St) ℕ} (hR : RelC σA (σ, ls))
    (h : ls'.vec = σA.2.2) : RelC σA (σ, ls') :=
  ⟨hR.known, h, hR.dealt, hR.sub, hR.rest, hR.names, hR.wf, hR.apart⟩

/-- The coupling at the adversary's call at a check point. -/
theorem adv_check (dig : Dig) (i : Fin St.N) (e : St.F) (T : PTab St) (ψs : ℕ → Option (Known St))
    (φs : ℕ → Option (Free St)) (σ : NB St) (ls : Lin.LState St.F (Free St) ℕ) (hR : RelC (T, ψs, φs) (σ, ls)) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.adv (.check dig i e)) (T, ψs, φs))
      (lawWith (Lin.both (hostNB St)) (advB (.check dig i e)) (σ, ls)) := by
  have hA : ∀ ls', RelC (T, ψs, φs) (σ, ls') → Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0
      (hostA St (.adv (.check dig i e)) (T, ψs, φs))
      (lawWith (Lin.both (hostNB St)) (advNamed .check dig i e (call (Sum.inl (ZB.pt (.g (.check dig i e)))))) (σ, ls')) :=
    fun ls' hR' => adv_named .check dig i e _ T ψs φs σ ls' hR' _ (fun ls'' h hne =>
      pt_core _ T ψs φs σ ls'' (relC_ls hR' h) (not_truePt hne)) (fun a ha => by
        simp only [hostA, lookN] at ha ⊢; rw [ro_some _ ha, PMF.pure_map])
  unfold advB
  rw [lawWith_seq, both_inl]
  simp only [hostNB, PMF.pure_map, PMF.pure_bind]
  rcases hn : σ.TN (LLab.check, dig, i) with _ | x
  · rcases hv : digViewOf σ dig with _ | v
    · exact hA ls hR
    · rcases hα : σ.T (.g (.mult dig)) with _ | α
      · exact hA ls hR
      · simp only
        have hnt := not_truePt (ψs := ψs) (φs := φs) (σ := σ) (lab := .check) (dig := dig) (i := i) (e := e)
          fun a v' α' h => by rw [hn] at h; cases h
        split_ifs with hψ
        · exact pt_core _ T ψs φs σ ls hR hnt
        rw [lawWith_seq, lawWith_call]
        simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind]
        split_ifs with hdet
        · have hψ' : ψs v ≠ none := by have hk := hR.known; simp only at hk; rw [← hk]; exact hψ
          have hφ0 : φs v ≠ none := fun e0 => hψ' ((hR.dealt v).2 e0)
          obtain ⟨φ, hφ⟩ := Option.ne_none_iff_exists'.1 hφ0
          obtain ⟨ψ, hψψ⟩ := Option.ne_none_iff_exists'.1 hψ'
          have hvec : ls.vec v = some φ := by rw [hR.free]; exact hφ
          rw [lawWith_seq, lawWith_call]
          simp only [Lin.both, Lin.lockHost, hvec, PMF.pure_map, PMF.pure_bind]
          split_ifs with he
          · have hsplit := elem_split hψψ hφ σ hR.known .check α i
            have he' : e = elemN ψs φs (.check, dig, i) v α := by
              rw [he]; simp only [elemN] at hsplit ⊢; rw [hsplit]; rfl
            have hW : NameWF T ψs (.check, dig, i) v α := by
              refine ⟨?_, fun _ => hR.sub _ _ hα, fun h => by simp [LLab.second] at h, hψ'⟩
              simp only [digViewOf] at hv
              split_ifs at hv with hd
              obtain rfl := Option.some.inj hv
              exact ⟨_, hR.sub _ _ (Classical.choose_spec hd), rfl⟩
            have hA' : hostA St (.adv (.check dig i e)) (T, ψs, φs) = hostA St (.named v α .check dig i) (T, ψs, φs) := by
              rw [he']; rfl
            rw [hA', nameCopy_eq, he']
            exact named_mk v α .check dig i T ψs φs σ ls _ hR hW hn hR.free
          · exact pt_core _ T ψs φs σ _ (relC_ls hR (by simp only; exact hR.free)) hnt
        · exact pt_core _ T ψs φs σ ls hR hnt
  · exact hA ls hR

/-- **The coupling at the adversary's call of `G`.** -/
theorem stepC_adv (z : GIn St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St (.adv z) σA) (runN (.adv z) τ) := by
  obtain ⟨T, ψs, φs⟩ := σA
  obtain ⟨σ, ls⟩ := τ
  have plain : ∀ w : GIn St, ¬ LockPt w → ∀ n a v α, σ.TN n = some (a, v, α) →
      (Point.g w : Point St) ≠ .g (truePt ψs φs n v α) := fun w hw n a v α _ e => by
    simp only [Point.g.injEq] at e; subst e; exact hw (lockPt_truePt ψs φs n v α)
  cases z with
  | table ex ents => exact pt_core _ T ψs φs σ ls hR (plain (.table ex ents) (by simp [LockPt]))
  | digest b => exact pt_core _ T ψs φs σ ls hR (plain (.digest b) (by simp [LockPt]))
  | mult d => exact pt_core _ T ψs φs σ ls hR (plain (.mult d) (by simp [LockPt]))
  | salt d φq => exact pt_core _ T ψs φs σ ls hR (plain (.salt d φq) (by simp [LockPt]))
  | tag dig b i j e =>
    refine adv_named (.tag b j) dig i e _ T ψs φs σ ls hR _ (fun ls' h hne => ?_) (fun a ha => ?_)
    · exact pt_core _ T ψs φs σ ls' (relC_ls hR h) (not_truePt hne)
    · simp only [hostA, lookN] at ha ⊢; rw [ro_some _ ha, PMF.pure_map]
  | check dig i e => exact adv_check dig i e T ψs φs σ ls hR
  | key dig i e =>
    refine adv_named .key dig i e _ T ψs φs σ ls hR _ (fun ls' h hne => ?_) (fun a ha => ?_)
    · exact pt_core _ T ψs φs σ ls' (relC_ls hR h) (not_truePt hne)
    · simp only [hostA, lookN] at ha ⊢; rw [ro_some _ ha, PMF.pure_map]
  | pad dig i e =>
    refine adv_named .pad dig i e _ T ψs φs σ ls hR _ (fun ls' h hne => ?_) (fun a ha => ?_)
    · exact pt_core _ T ψs φs σ ls' (relC_ls hR h) (not_truePt hne)
    · simp only [hostA, lookN] at ha ⊢; rw [ro_some _ ha, PMF.pure_map]

/-- **The coupling at every lock call.** -/
theorem stepC (c : LC St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) (hB : ¬ BadT τ)
    (hW : WFC c σA) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St c σA) (runN c τ) := by
  cases c with
  | pt z => exact stepC_pt z σA τ hR hW
  | deal v ψ => exact stepC_deal v ψ σA τ hR
  | rowVal v b α i => exact stepC_rowVal v b α i σA τ hR
  | keyVal v α => exact stepC_keyVal v α σA τ hR
  | named v α lab dig i => exact stepC_named v α lab dig i σA τ hR hB hW
  | preFull v dig α => exact stepC_preFull v dig α σA τ hR
  | adv z => exact stepC_adv z σA τ hR

/-- A flagged collision stays flagged. -/
theorem coll_mono {β : Type} (p : ON St β) (τ : NB St × Lin.LState St.F (Free St) ℕ) (h : τ.1.coll) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, r.2.1.coll := by
  refine lawWith_inv (Inv := fun t : NB St × Lin.LState St.F (Free St) ℕ => t.1.coll) (fun c t ht r hr => ?_) p h
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | snap => simp [hostNB] at hy; rw [hy]; exact ht
    | pt z =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; rw [hy]; exact ht
      · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; exact Or.inl ht
    | mkName n v α copy =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; rw [hy]; exact ht
      · split at hy
        · simp at hy; rw [hy]; exact ht
        · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; exact Or.inl ht
    | mark ms => simp [hostNB] at hy; rw [hy]; exact ht
    | dealK v ψ => simp [hostNB] at hy; rw [hy]; exact ht
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; exact ht

theorem badT_stays (c : LC St) (τ : NB St × Lin.LState St.F (Free St) ℕ) (h : BadT τ) :
    ∀ r ∈ (runN c τ).support, BadT r.2 := by
  intro r hr
  rcases h with h | ⟨v, hv⟩
  · exact Or.inl (coll_mono _ τ h r hr)
  · exact Or.inr ⟨v, lt_of_lt_of_le hv (hits_mono _ τ r hr v)⟩

/-- **The coupling of a run of the step with lock calls**, for a run whose calls are well formed. -/
theorem coupledL {β : Type} (p : OL St β) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hwf : AllWF (hostA St) WFC p σA) (h : RelC σA τ ∨ BadT τ) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0 (lawWith (hostA St) p σA)
      (lawWith (Lin.both (hostNB St)) (p.via tB) τ) := by
  rw [lawWith_via]
  exact coupled_run_bad_wf RelC BadT WFC (fun c s t hr hb hw => stepC c s t hr hb hw)
    (fun c t hb r hr => badT_stays c t hb r hr) p hwf h
end Freshet.Views
