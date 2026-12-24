import Nunatak.Engine.Proof.Adder.Relations
import Nunatak.Proof.Adder.Fresh
import Common.Tools.Law
/-! # The honest parties as a host

The record of the first false bit changes no answer (`cutReal`), and the host that stops at the first false bit answers as
the real one until then (`cutSame`). Until the first false bit, all that the host answers and records is a function of
the run in which both signers follow the adder, whose view for the corrupt signer depends on the hidden index only
through the output (`Nunatak.Adder.hides`). -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder

section General
variable {Q σ τ α : Type} {R : Q → Type}

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    (Inv : σ → Prop) (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) :
    ∀ s, Inv s → (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p with
  | ret a => intro s _; exact PMF.pure_map _ _
  | draw l k ih => intro s hs; simp only [lawWith, PMF.map_bind, ih _ s hs]
  | ask x k ih =>
    intro s hs
    simp only [lawWith, PMF.map_bind]
    rw [bind_congr_support (h x s) fun r hr => ih r.1 r.2 (hi x s hs r hr), ← e x s hs, PMF.bind_map]
    rfl

/-- For a host without draws: a map of states that commutes with the answers on an invariant. -/
theorem lawWith_abs_pure {h : (x : Q) → σ → R x × σ} {h' : (x : Q) → τ → R x × τ} (abs : σ → τ)
    (Inv : σ → Prop) (hi : ∀ x s, Inv s → Inv (h x s).2)
    (e : ∀ x s, Inv s → (h x s).1 = (h' x (abs s)).1 ∧ abs (h x s).2 = (h' x (abs s)).2) (p : Prog Q R α) (s : σ)
    (hs : Inv s) : (lawWith (fun x s => PMF.pure (h x s)) p s).map (fun r => (r.1, abs r.2)) =
      lawWith (fun x s => PMF.pure (h' x s)) p (abs s) :=
  lawWith_abs_inv abs Inv (fun x s hs r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hi x s hs)
    (fun x s hs => by rw [PMF.pure_map, (e x s hs).1, (e x s hs).2]) p s hs
end General

section Signer
variable {ι : Type} (S : Shape)
@[simp] theorem Signer.next_loc (A : Signer ι S.n) (v : ι → Bit) : (A.next S v).loc = A.loc := by
  unfold Signer.next; split <;> rfl
@[simp] theorem Signer.next_r (A : Signer ι S.n) (v : ι → Bit) : (A.next S v).r = A.r := by
  unfold Signer.next; split <;> rfl
theorem Signer.next_p (A : Signer ι S.n) (v : ι → Bit) : (A.next S v).p = if A.p < S.n then A.p + 1 else A.p := by
  unfold Signer.next; split <;> rfl
end Signer

section Real
variable {ι : Type} [Fintype ι] (S : Shape)

theorem lawObs_map {σ σ' α O : Type} {Q : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) (st : PMF σ')
    (f : σ' → σ) (obs : σ → O) (A : Prog Q R α) :
    lawObs h (st.map f) obs A = st.bind fun s => (lawWith (fun x s => PMF.pure (h x s)) A (f s)).map
      fun r => (r.1, obs r.2) := by
  unfold lawObs; rw [PMF.bind_map]; rfl

theorem cutReal : CutReal := by
  intro S ι _ iA iB iC st α A
  have key : ∀ (c : Cut ι S.n), lawObs (cutHost S false) (PMF.pure c) (fun _ => ()) A =
      lawObs (host S) (PMF.pure (c.h, c.hon)) (fun _ => ()) A := by
    intro c
    unfold lawObs
    simp only [PMF.pure_bind]
    rw [← lawWith_abs_pure (h := cutHost S false) (h' := host S) (fun s : Cut ι S.n => (s.h, s.hon)) (fun _ => True)
      (fun _ _ _ => trivial) (fun x s _ => ?_) A c trivial, PMF.map_comp]
    · rfl
    · cases x with
      | dealt l => exact ⟨rfl, rfl⟩
      | peek => exact ⟨by simp [cutHost, host], rfl⟩
      | reply v => exact ⟨by simp [cutHost, host], rfl⟩
  have e : ∀ (f : (ι → Seed S.n) × (ι → Seed S.n) → Cut ι S.n) (g : (ι → Seed S.n) × (ι → Seed S.n) →
      (ι → Slot S.n → Bit) × Signer ι S.n), (∀ s, ((f s).h, (f s).hon) = g s) →
      lawObs (cutHost S false) (st.map f) (fun _ => ()) A = lawObs (host S) (st.map g) (fun _ => ()) A := by
    intro f g hfg
    rw [lawObs_map, lawObs_map]
    congr 1; funext s
    have := key (f s)
    unfold lawObs at this; simp only [PMF.pure_bind] at this
    rw [this, hfg]
  exact ⟨e _ _ fun _ => rfl, e _ _ fun _ => rfl⟩
end Real

section Same
variable {ι : Type} [Fintype ι] (S : Shape)

/-- Once a false bit is recorded, it stays recorded. -/
theorem cut_stays (stop : Bool) {α : Type} (A : Prog (Call S.n ι) (Ans ι) α) (s : Cut ι S.n) (hs : s.cut ≠ none) :
    ∀ r ∈ (lawWith (fun x s => PMF.pure (cutHost S stop x s)) A s).support, r.2.cut ≠ none := by
  refine lawWith_inv (Inv := fun s : Cut ι S.n => s.cut ≠ none) (fun x s hs r hr => ?_) A hs
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  cases x with
  | dealt l => exact hs
  | peek => exact hs
  | reply v =>
    show (if s.cut.isNone ∧ s.hon.p < S.n ∧ v ≠ s.dev.bits S then some s.hon.p else s.cut) ≠ none
    rw [if_neg (by simp [Option.isNone_iff_eq_none, hs])]; exact hs

theorem mean_zero_of_support {β : Type} (p : PMF β) (g : β → ENNReal) (h : ∀ b ∈ p.support, g b = 0) : mean p g = 0 := by
  rw [mean_congr p h]; simp [mean]

theorem cutSame_state {α : Type} (φ : α → ENNReal) (A : Prog (Call S.n ι) (Ans ι) α) :
    ∀ s : Cut ι S.n, s.cut = none →
      mean (lawWith (fun x s => PMF.pure (cutHost S true x s)) A s) (fun r => if r.2.cut = none then φ r.1 else 0) =
        mean (lawWith (fun x s => PMF.pure (cutHost S false x s)) A s)
          (fun r => if r.2.cut = none then φ r.1 else 0) := by
  induction A with
  | ret a => intro s _; rfl
  | draw l k ih => intro s hs; simp only [lawWith]; rw [mean_bind, mean_bind]; congr 1; funext b; exact ih b s hs
  | ask x k ih =>
    intro s hs
    simp only [lawWith, PMF.pure_bind]
    cases x with
    | dealt l => exact ih _ s hs
    | peek =>
      have : (cutHost S true .peek s).1 = (cutHost S false .peek s).1 := by simp [cutHost, hs]
      simp only [this]; exact ih _ s hs
    | reply v =>
      have hst : (cutHost S true (.reply v) s).2 = (cutHost S false (.reply v) s).2 := rfl
      by_cases hc : (cutHost S false (.reply v) s).2.cut = none
      · have e : ∀ stop, (cutHost S stop (.reply v) s).1 = if stop && (cutHost S stop (.reply v) s).2.cut.isSome then 0
            else (cutHost S stop (.reply v) s).2.hon.bits S := fun _ => rfl
        have : (cutHost S true (.reply v) s).1 = (cutHost S false (.reply v) s).1 := by
          rw [e, e, hst, hc]; rfl
        rw [this, hst]; exact ih _ _ hc
      · rw [mean_zero_of_support _ _ fun r hr => if_neg (cut_stays S true _ _ (hst ▸ hc) r hr),
          mean_zero_of_support _ _ fun r hr => if_neg (cut_stays S false _ _ hc r hr)]

theorem cutSame : CutSame := by
  intro S ι _ st α A φ hst
  show mean (lawObs (cutHost S true) st (fun s => s.cut) A) _ = mean (lawObs (cutHost S false) st (fun s => s.cut) A) _
  unfold lawObs
  rw [mean_bind, mean_bind]
  refine mean_congr st fun s hs => ?_
  rw [mean_map, mean_map]
  exact cutSame_state S φ A s (hst s hs)
end Same

section View
variable {ι : Type} [Fintype ι] (S : Shape)

theorem shares_swap (r : ℕ → Bit) (L₁ L₂ : Local S.n) : ∀ p, shares S r L₂ L₁ p = (shares S r L₁ L₂ p).swap := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [shares]
    split_ifs
    · rfl
    · rw [ih]; simp only [Prod.swap]; congr 1 <;> congr 1 <;> ring
    · rw [ih]; simp only [Prod.swap]; congr 1 <;> congr 1 <;> ring

/-- The move of each signer on the other's bit in the run in which both follow the adder gives its next share. -/
theorem move_shares (r : ℕ → Bit) (L₁ L₂ : Local S.n) {p : ℕ} (hwp : S.w ≤ p) :
    move S L₁ r p (shares S r L₁ L₂ p).1 (honest S r L₁ L₂ p).2 = (shares S r L₁ L₂ (p + 1)).1 ∧
    move S L₂ r p (shares S r L₁ L₂ p).2 (honest S r L₁ L₂ p).1 = (shares S r L₁ L₂ (p + 1)).2 := by
  simp only [honest]
  by_cases hpb : p < S.b
  · rw [shares_step S r L₁ L₂ hwp hpb]
    simp only [move, if_pos hpb, send_step S _ r _ hwp hpb]
    exact ⟨by simp, by simp [add_comm]⟩
  · rw [shares_top S r L₁ L₂ hwp (by omega)]
    simp only [move, if_neg hpb, send_top S _ r _ (show S.b ≤ p by omega)]
    exact ⟨by simp, by simp [add_comm]⟩

/-- What the cut host reads until the first false bit: the halves, the two signers' bits in the run in which both follow
the adder (0 from place `n` on), the current place and the record. -/
structure View (ι : Type) (n : ℕ) where
  h : ι → Slot n → Bit
  v₁ : ι → ℕ → Bit
  v₂ : ι → ℕ → Bit
  p : ℕ
  cut : Option ℕ

/-- The host that reads the bits of the run in which both signers follow the adder, and answers 0 after a false bit. -/
def viewHost : (x : Call S.n ι) → View ι S.n → (ι → Bit) × View ι S.n
  | .dealt l, s => (fun x => s.h x l, s)
  | .peek, s => (if s.cut.isSome then 0 else fun x => s.v₁ x s.p, s)
  | .reply v, s =>
    let s' : View ι S.n := ⟨s.h, s.v₁, s.v₂, if s.p < S.n then s.p + 1 else s.p,
      if s.cut.isNone ∧ s.p < S.n ∧ v ≠ (fun x => s.v₂ x s.p) then some s.p else s.cut⟩
    (if s'.cut.isSome then 0 else fun x => s'.v₁ x s'.p, s')

/-- The view of a state of the cut host. -/
def toView (c : Cut ι S.n) : View ι S.n :=
  ⟨c.h, fun x p => if p < S.n then (honest S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) p).1 else 0,
    fun x p => if p < S.n then (honest S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) p).2 else 0, c.hon.p, c.cut⟩

/-- The states of the cut host that a run reaches: until the first false bit both signers hold their shares of the run in
which both follow the adder. -/
def Reach (c : Cut ι S.n) : Prop :=
  c.dev.r = c.hon.r ∧ (c.cut = none → c.hon.p = c.dev.p ∧ S.w ≤ c.hon.p ∧
    ∀ x, c.hon.c x = (shares S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) c.hon.p).1 ∧
      c.dev.c x = (shares S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) c.hon.p).2)

theorem bits_reach (c : Cut ι S.n) (hc : Reach S c) (hn : c.cut = none) :
    c.hon.bits S = (fun x => if c.hon.p < S.n then (honest S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) c.hon.p).1 else 0) ∧
    c.dev.bits S = (fun x => if c.hon.p < S.n then (honest S (c.hon.r x) (c.hon.loc x) (c.dev.loc x) c.hon.p).2 else 0) := by
  obtain ⟨hr, hp, -, hs⟩ := hc.1, (hc.2 hn).1, (hc.2 hn).2.1, (hc.2 hn).2.2
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [Signer.bits, honest, (hs x).1]
  · simp only [Signer.bits, honest, ← hp, (hs x).2, hr]
end View

section ViewSteps
variable {ι : Type} [Fintype ι] (S : Shape)

theorem reach_step (stop : Bool) (x : Call S.n ι) (c : Cut ι S.n) (hc : Reach S c) : Reach S (cutHost S stop x c).2 := by
  cases x with
  | dealt l => exact hc
  | peek => exact hc
  | reply v =>
    refine ⟨by simp [cutHost, hc.1], fun hn => ?_⟩
    have hn' : (if c.cut.isNone ∧ c.hon.p < S.n ∧ v ≠ c.dev.bits S then some c.hon.p else c.cut) = none := hn
    have hc0 : c.cut = none := by
      by_contra h; rw [if_neg (by simp [Option.isNone_iff_eq_none, h])] at hn'; exact h hn'
    obtain ⟨hp, hw, hs⟩ := hc.2 hc0
    obtain ⟨b1, b2⟩ := bits_reach S c hc hc0
    by_cases hpn : c.hon.p < S.n
    · have hv : v = c.dev.bits S := by
        by_contra h; rw [if_pos ⟨by simp [hc0], hpn, h⟩] at hn'; exact Option.some_ne_none _ hn'
      have hdn : c.dev.p < S.n := hp ▸ hpn
      show (c.hon.next S v).p = (c.dev.next S (c.hon.bits S)).p ∧ S.w ≤ (c.hon.next S v).p ∧ ∀ x,
        (c.hon.next S v).c x = (shares S ((c.hon.next S v).r x) ((c.hon.next S v).loc x) ((c.dev.next S (c.hon.bits S)).loc x)
          (c.hon.next S v).p).1 ∧ (c.dev.next S (c.hon.bits S)).c x = (shares S ((c.hon.next S v).r x)
          ((c.hon.next S v).loc x) ((c.dev.next S (c.hon.bits S)).loc x) (c.hon.next S v).p).2
      simp only [Signer.next_loc, Signer.next_r]
      simp only [Signer.next, if_pos hpn, if_pos hdn]
      refine ⟨by rw [hp], by omega, fun x => ?_⟩
      rw [hv, b2, b1, ← hp, hc.1]
      simp only [if_pos hpn, (hs x).1, (hs x).2]
      exact move_shares S _ _ _ hw
    · have e1 : c.hon.next S v = c.hon := by simp [Signer.next, hpn]
      have e2 : c.dev.next S (c.hon.bits S) = c.dev := by simp [Signer.next, ← hp, hpn]
      show (c.hon.next S v).p = (c.dev.next S (c.hon.bits S)).p ∧ S.w ≤ (c.hon.next S v).p ∧ ∀ x,
        (c.hon.next S v).c x = (shares S ((c.hon.next S v).r x) ((c.hon.next S v).loc x) ((c.dev.next S (c.hon.bits S)).loc x)
          (c.hon.next S v).p).1 ∧ (c.dev.next S (c.hon.bits S)).c x = (shares S ((c.hon.next S v).r x)
          ((c.hon.next S v).loc x) ((c.dev.next S (c.hon.bits S)).loc x) (c.hon.next S v).p).2
      rw [e1, e2]; exact ⟨hp, hw, hs⟩

theorem view_step (x : Call S.n ι) (c : Cut ι S.n) (hc : Reach S c) :
    (cutHost S true x c).1 = (viewHost S x (toView S c)).1 ∧ toView S (cutHost S true x c).2 = (viewHost S x (toView S c)).2 := by
  cases x with
  | dealt l => exact ⟨rfl, rfl⟩
  | peek =>
    refine ⟨?_, rfl⟩
    by_cases hn : c.cut = none
    · simp only [cutHost, viewHost, hn, Option.isSome_none, Bool.and_false, Bool.false_eq_true, if_false, toView]
      rw [(bits_reach S c hc hn).1]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
      simp [cutHost, viewHost, toView, hk]
  | reply v =>
    have hcut : (cutHost S true (.reply v) c).2.cut = (viewHost S (.reply v) (toView S c)).2.cut := by
      show (if c.cut.isNone ∧ c.hon.p < S.n ∧ v ≠ c.dev.bits S then some c.hon.p else c.cut) =
        (if c.cut.isNone ∧ c.hon.p < S.n ∧ v ≠ (fun x => (toView S c).v₂ x c.hon.p) then some c.hon.p else c.cut)
      by_cases hn : c.cut = none
      · rw [(bits_reach S c hc hn).2]; rfl
      · rw [if_neg (by simp [Option.isNone_iff_eq_none, hn]), if_neg (by simp [Option.isNone_iff_eq_none, hn])]
    have hst : toView S (cutHost S true (.reply v) c).2 = (viewHost S (.reply v) (toView S c)).2 := by
      show toView S ⟨c.h, c.hon.next S v, c.dev.next S (c.hon.bits S), _⟩ = ⟨c.h, _, _, _, _⟩
      simp only [toView, Signer.next_loc, Signer.next_r, Signer.next_p]
      congr 1
    refine ⟨?_, hst⟩
    have e1 : (cutHost S true (.reply v) c).1 = if (cutHost S true (.reply v) c).2.cut.isSome then 0
        else (cutHost S true (.reply v) c).2.hon.bits S := rfl
    have e2 : (viewHost S (.reply v) (toView S c)).1 = if (viewHost S (.reply v) (toView S c)).2.cut.isSome then 0
        else fun x => (viewHost S (.reply v) (toView S c)).2.v₁ x (viewHost S (.reply v) (toView S c)).2.p := rfl
    rw [e1, e2, ← hst]
    by_cases hn : (cutHost S true (.reply v) c).2.cut = none
    · simp only [toView, hn, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [(bits_reach S _ (reach_step S true _ c hc) hn).1]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
      simp [toView, hk]
end ViewSteps

section Laws
theorem unif_map_apply {α γ : Type} [Fintype α] [Nonempty α] (F : α → γ) (y : γ) :
    (unif α).map F y = ((univ.filter fun a => F a = y).card : ENNReal) / Fintype.card α := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [unif, PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 3; ext a; simp [eq_comm]

/-- Coordinates with independent uniform values: if each coordinate's map gives one distribution, so does the vector. -/
theorem unif_pi_map {ι β γ : Type} [Fintype ι] [Fintype β] [Nonempty β] (f f' : ι → β → γ)
    (h : ∀ x, (unif β).map (f x) = (unif β).map (f' x)) :
    (unif (ι → β)).map (fun g x => f x (g x)) = (unif (ι → β)).map (fun g x => f' x (g x)) := by
  ext y
  rw [unif_map_apply, unif_map_apply]
  congr 2
  have hc : ∀ x, (univ.filter fun b => f x b = y x).card = (univ.filter fun b => f' x b = y x).card := by
    intro x
    have e := congrArg (fun p => p (y x)) (h x)
    simp only [unif_map_apply] at e
    have hc0 : (Fintype.card β : ENNReal) ≠ 0 := by simp
    have hct : (Fintype.card β : ENNReal) ≠ ⊤ := by simp
    have := congrArg (· * (Fintype.card β : ENNReal)) e
    simp only [ENNReal.div_mul_cancel hc0 hct] at this
    exact_mod_cast this
  have e : ∀ (F : ι → β → γ), (univ.filter fun g : ι → β => (fun x => F x (g x)) = y) =
      Fintype.piFinset fun x => univ.filter fun b => F x b = y x := by
    intro F; ext g; simp [Fintype.mem_piFinset, funext_iff]
  convert (congrArg Finset.card (e f)).trans ((Fintype.card_piFinset _).trans ((Finset.prod_congr rfl fun x _ => hc x).trans
    ((Fintype.card_piFinset _).symm.trans (congrArg Finset.card (e f')).symm))) using 2 <;> (ext g; simp)
end Laws

section Hides
variable {ι : Type} [Fintype ι] (S : Shape)

theorem cut_to_view {β : Type} (st : PMF β) (f : β → Cut ι S.n) (hf : ∀ b, Reach S (f b)) {α : Type}
    (A : Prog (Call S.n ι) (Ans ι) α) :
    lawObs (cutHost S true) (st.map f) (fun s => s.cut) A = lawObs (viewHost S) (st.map (toView S ∘ f)) (fun s => s.cut) A := by
  rw [lawObs_map, lawObs_map]
  congr 1; funext b
  rw [Function.comp_apply, ← lawWith_abs_pure (toView S) (Reach S) (fun x s hs => reach_step S true x s hs)
    (fun x s hs => view_step S x s hs) A (f b) (hf b), PMF.map_comp]
  rfl

theorem send_low (L : Local S.n) (r : ℕ → Bit) {p : ℕ} (c : Bit) (hS : S.Ok) (hp : p < S.w) : send S L r p c = 0 := by
  have := hS.2.1
  simp only [send, Local.sends, if_neg (show ¬ (S.w ≤ p ∧ p < S.b) by omega), if_neg (show ¬ S.b ≤ p by omega)]

/-- The other signer's bits in the run in which both follow the adder, read from the first signer's bits by place. -/
theorem honest_snd_sent (hS : S.Ok) (r : ℕ → Bit) (L₁ L₂ : Local S.n) {p : ℕ} (hpn : p < S.n) :
    (honest S r L₁ L₂ p).2 = sent S L₂ r (fun q => if q < S.n then (honest S r L₁ L₂ q).1 else 0) p := by
  rcases Nat.lt_or_ge p S.w with hp | hp
  · show send S L₂ r p (shares S r L₁ L₂ p).2 = send S L₂ r p (shareAt S L₂ r _ p)
    rw [send_low S L₂ r _ hS hp, send_low S L₂ r _ hS hp]
  · have := (shareAt_pair S r L₁ L₂ (fun q => if q < S.n then (honest S r L₁ L₂ q).1 else 0)
      (fun q => (honest S r L₁ L₂ q).2) p hp fun q _ hq => ⟨by simp only [if_pos (show q < S.n by omega)]; rfl, rfl⟩).2
    rw [sent, this]; rfl

theorem reach_start (loc₁ loc₂ : ι → Local S.n) (r : ι → ℕ → Bit) (h : ι → Slot S.n → Bit) :
    Reach S ⟨h, Signer.init S loc₁ r, Signer.init S loc₂ r, none⟩ :=
  ⟨rfl, fun _ => ⟨rfl, le_rfl, fun x => by
    simp only [Signer.init, shares_low S _ _ _ le_rfl]; exact ⟨rfl, rfl⟩⟩⟩

/-- What the second signer receives in one coordinate of the run in which both follow the adder: the dealer's halves and
the first signer's bits (0 from place `n` on). -/
def viewOf₂ (iB iC : ι → ℕ) (sB : ι → Seed S.n) (x : ι) (iA : ℕ) (sA : Seed S.n) : (Slot S.n → Bit) × (ℕ → Bit) :=
  (dealt S iA (iB x) sA (sB x), fun p => if p < S.n then (honest S (bit (iC x + 1)) (local₁ iA sA)
    (local₂ (iB x) (sB x) (dealt S iA (iB x) sA (sB x))) p).1 else 0)

/-- The state of the view host at the start, from what the second signer receives in each coordinate. -/
def mk₂ (iB iC : ι → ℕ) (sB : ι → Seed S.n) (t : ι → (Slot S.n → Bit) × (ℕ → Bit)) : View ι S.n :=
  ⟨fun x => (t x).1, fun x => (t x).2,
    fun x p => if p < S.n then sent S (local₂ (iB x) (sB x) (t x).1) (bit (iC x + 1)) (t x).2 p else 0, S.w, none⟩

theorem toView_start₂ (hS : S.Ok) (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) :
    toView S (cutStart₂ S iA iB iC sA sB) = mk₂ S iB iC sB fun x => viewOf₂ S iB iC sB x (iA x) (sA x) := by
  simp only [toView, mk₂, viewOf₂, cutStart₂, start₂, Signer.init]
  congr 1
  funext x p
  split_ifs with hp
  · exact honest_snd_sent S hS _ _ _ hp
  · rfl

theorem L₂Of_eq (iA iB : ℕ) (sA sB : Seed S.n) : L₂Of S iA iB sA sB = local₂ iB sB (dealt S iA iB sA sB) := by
  simp only [L₂Of, local₂]; congr 1; funext l; cases l <;> rfl

theorem viewOf₂_law (hS : S.Ok) (iA iA' iB iC : ι → ℕ) (sB : ι → Seed S.n) (x : ι)
    (hout : ∀ p, S.b ≤ p → p < S.n → bit (iA x + iB x + iC x + 1) p = bit (iA' x + iB x + iC x + 1) p) :
    (unif (Seed S.n)).map (viewOf₂ S iB iC sB x (iA x)) = (unif (Seed S.n)).map (viewOf₂ S iB iC sB x (iA' x)) := by
  have e : ∀ a : ℕ, viewOf₂ S iB iC sB x a = (fun dv : (Slot S.n → Bit) × (Fin S.n → Bit) =>
      (dv.1, fun p => if h : p < S.n then dv.2 ⟨p, h⟩ else 0)) ∘
      fun sA => ((run S a (iB x) (iC x) sA (sB x)).dealer, (run S a (iB x) (iC x) sA (sB x)).fromE₁) := by
    intro a; funext sA
    refine Prod.ext rfl (funext fun p => ?_)
    show (if p < S.n then _ else 0) = (if h : p < S.n then _ else 0)
    by_cases h : p < S.n
    · rw [if_pos h, dif_pos h]
      show _ = (run S a (iB x) (iC x) sA (sB x)).fromE₁ ⟨p, h⟩
      rw [run_fromE₁, L₂Of_eq]; rfl
    · rw [if_neg h, dif_neg h]
  rw [e, e, ← PMF.map_comp, ← PMF.map_comp, hides₂ S (iC x) hS (iA x) (iA' x) (iB x) (sB x) hout]
end Hides

section HidesMain
variable {ι : Type} [Fintype ι] (S : Shape)

/-- What the first signer receives in one coordinate of the run in which both follow the adder: the second signer's bits
(0 from place `n` on). -/
def viewOf₁ (iA iC : ι → ℕ) (sA : ι → Seed S.n) (x : ι) (iB : ℕ) (sB : Seed S.n) : ℕ → Bit := fun p =>
  if p < S.n then (honest S (bit (iC x + 1)) (local₂ iB sB (dealt S (iA x) iB (sA x) sB)) (local₁ (iA x) (sA x)) p).1
  else 0

/-- The state of the view host at the start, from what the first signer receives in each coordinate. -/
def mk₁ (iA iC : ι → ℕ) (sA : ι → Seed S.n) (t : ι → ℕ → Bit) : View ι S.n :=
  ⟨fun _ _ => 0, t, fun x p => if p < S.n then sent S (local₁ (iA x) (sA x)) (bit (iC x + 1)) (t x) p else 0, S.w, none⟩

theorem toView_start₁ (hS : S.Ok) (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) :
    toView S (cutStart₁ S iA iB iC sA sB) = mk₁ S iA iC sA fun x => viewOf₁ S iA iC sA x (iB x) (sB x) := by
  simp only [toView, mk₁, viewOf₁, cutStart₁, start₁, Signer.init]
  congr 1
  funext x p
  split_ifs with hp
  · exact honest_snd_sent S hS _ _ _ hp
  · rfl

theorem viewOf₁_law (hS : S.Ok) (iA iB iB' iC : ι → ℕ) (sA : ι → Seed S.n) (x : ι)
    (hout : ∀ p, S.b ≤ p → p < S.n → bit (iA x + iB x + iC x + 1) p = bit (iA x + iB' x + iC x + 1) p) :
    (unif (Seed S.n)).map (viewOf₁ S iA iC sA x (iB x)) = (unif (Seed S.n)).map (viewOf₁ S iA iC sA x (iB' x)) := by
  have e : ∀ b : ℕ, viewOf₁ S iA iC sA x b = (fun f : Fin S.n → Bit => fun p => if h : p < S.n then f ⟨p, h⟩ else 0) ∘
      fun sB => (run S (iA x) b (iC x) (sA x) sB).fromE₂ := by
    intro b; funext sB p
    show (if p < S.n then _ else 0) = (if h : p < S.n then _ else 0)
    by_cases h : p < S.n
    · rw [if_pos h, dif_pos h]
      show _ = (run S (iA x) b (iC x) (sA x) sB).fromE₂ ⟨p, h⟩
      rw [run_fromE₂, L₂Of_eq]
      show send S _ _ p (shares S _ _ _ p).1 = send S _ _ p (shares S _ _ _ p).2
      rw [shares_swap]; rfl
    · rw [if_neg h, dif_neg h]
  rw [e, e, ← PMF.map_comp, ← PMF.map_comp, hides₁ S (iC x) hS (iA x) (iB x) (iB' x) (sA x) hout]

theorem reach_cutStart₂ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : Reach S (cutStart₂ S iA iB iC sA sB) :=
  reach_start S _ _ _ _
theorem reach_cutStart₁ (iA iB iC : ι → ℕ) (sA sB : ι → Seed S.n) : Reach S (cutStart₁ S iA iB iC sA sB) :=
  reach_start S _ _ _ _

theorem cutHides : CutHides := by
  intro S ι _ iC α A hS
  refine ⟨fun iA iA' iB sB hout => ?_, fun iA iB iB' sA hout => ?_⟩
  · rw [cut_to_view S _ (fun sA => cutStart₂ S iA iB iC sA sB) (fun sA => reach_cutStart₂ S _ _ _ _ _) A,
      cut_to_view S _ (fun sA => cutStart₂ S iA' iB iC sA sB) (fun sA => reach_cutStart₂ S _ _ _ _ _) A]
    have e : ∀ a : ι → ℕ, (toView S ∘ fun sA => cutStart₂ S a iB iC sA sB) =
        mk₂ S iB iC sB ∘ fun sA x => viewOf₂ S iB iC sB x (a x) (sA x) :=
      fun a => funext fun sA => toView_start₂ S hS a iB iC sA sB
    rw [e, e, ← PMF.map_comp, ← PMF.map_comp, unif_pi_map _ _ fun x => viewOf₂_law S hS iA iA' iB iC sB x (hout x)]
  · rw [cut_to_view S _ (fun sB => cutStart₁ S iA iB iC sA sB) (fun sB => reach_cutStart₁ S _ _ _ _ _) A,
      cut_to_view S _ (fun sB => cutStart₁ S iA iB' iC sA sB) (fun sB => reach_cutStart₁ S _ _ _ _ _) A]
    have e : ∀ b : ι → ℕ, (toView S ∘ fun sB => cutStart₁ S iA b iC sA sB) =
        mk₁ S iA iC sA ∘ fun sB x => viewOf₁ S iA iC sA x (b x) (sB x) :=
      fun b => funext fun sB => toView_start₁ S hS iA b iC sA sB
    rw [e, e, ← PMF.map_comp, ← PMF.map_comp, unif_pi_map _ _ fun x => viewOf₁_law S hS iA iB iB' iC sA x (hout x)]
end HidesMain
end Nunatak.Engine.Adder
