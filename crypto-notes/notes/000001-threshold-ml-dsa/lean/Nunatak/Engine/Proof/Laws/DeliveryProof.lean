import Nunatak.Engine.Proof.Laws.DeliveryDefs
import Nunatak.Engine.Proof.Laws.PsiProof
import Nunatak.Engine.Proof.Laws.Count
import Nunatak.Engine.Proof.Laws.TopPart
import Nunatak.Engine.Proof.Laws.Unread
/-! # The law at delivery

At a delivered view on which the corrupt signer's relations hold, the view fixes the top parts of the fresh nonces and the
values `η` of the plan's attempts, given the low parts and the attempt pieces (the opened values are true, and the rounding
is a shift in the top part). The view does not read the other drawn values. So every signing fields that fit the view have
the same number of halves that complete them to the view, and the signing fields given the view are uniform among those
that fit it, which is the kernel. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

/-- The fixed part of signing fields. -/
def freeOf (e : ZMod (8 * q) ≃ Fin q × Fin 8) (w : Fields M) : Free := (fun k c => (e (w.nonce k c)).1, w.attempt)

namespace Setting
variable (S : Setting F M) (e : ZMod (8 * q) ≃ Fin q × Fin 8)

/-- The unread drawn values of signing fields. -/
def uOf (w : Fields M) : S.Unread := (fun kc => (e (w.nonce kc.1.1 kc.1.2)).2, fun ac => w.eta ac.1.1 ac.1.2)

/-- The drawn values from signing fields, unread values `u` and halves `hv`: the top parts of the fresh nonces and the
`η` of the plan's attempts from the fields, the others from `u`. -/
def drawnOf (w : Fields M) (u : S.Unread) (hv : (s : Side) → Halves s) : Drawn :=
  (fun kc => (if h : kc.1.val < S.rq.plan.fresh then (e (w.nonce kc.1 kc.2)).2 else u.1 ⟨kc, h⟩, hv .nonce kc.1 kc.2),
   fun ac => (if h : ac.1.val < S.rq.plan.attempts.length then w.eta ac.1 ac.2 else u.2 ⟨ac, h⟩, hv .commit ac.1 ac.2))

theorem build_drawnOf (w : Fields M) (hv : (s : Side) → Halves s) :
    build e (w.batchKey, w.attemptKey) (freeOf e w) (S.drawnOf e w (S.uOf e w) hv) = (w, hv) := by
  have h1 : S.drawnOf e w (S.uOf e w) hv = (unbuild e (w, hv)).2.2 := by
    refine Prod.ext (funext fun kc => ?_) (funext fun ac => ?_)
    · simp only [drawnOf, uOf, unbuild]; split_ifs <;> rfl
    · simp only [drawnOf, uOf, unbuild]; split_ifs <;> rfl
  rw [h1]
  exact build_unbuild e (w, hv)

theorem readOf_drawnOf (w : Fields M) (u u' : S.Unread) (hv : (s : Side) → Halves s) :
    S.readOf (S.drawnOf e w u hv) = S.readOf (S.drawnOf e w u' hv) := by
  simp only [readOf, drawnOf]
  refine Prod.ext (funext fun kc => ?_) (Prod.ext (funext fun ac => ?_) rfl)
  · simp only [dif_pos kc.2]
  · simp only [dif_pos ac.2]

theorem seeds_nonce_congr {ω ω' : Hidden M} (h : ω.1.nonce = ω'.1.nonce) (L : Piece) :
    (S.seeds ω L S.sid).nonce = (S.seeds ω' L S.sid).nonce := by
  unfold seeds
  split_ifs
  · rfl
  · rfl
  · rw [S.hidden_nonce, S.hidden_nonce, h]

theorem seeds_attempt_congr {ω ω' : Hidden M} (h : ω.1.attempt = ω'.1.attempt) (L : Piece) :
    (S.seeds ω L S.sid).attempt = (S.seeds ω' L S.sid).attempt := by
  unfold seeds
  split_ifs
  · rfl
  · rfl
  · rw [S.hidden_attempt, S.hidden_attempt, h]

theorem w1At_congr {ω ω' : Hidden M} (hn : ω.1.nonce = ω'.1.nonce) (ha : ω.1.attempt = ω'.1.attempt) (a : Fin cap) :
    S.w1At ω a = S.w1At ω' a := by
  have hp : ∀ L, noncePiece (S.seeds ω L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) =
      noncePiece (S.seeds ω' L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) := by
    intro L
    unfold seeds
    split_ifs
    · rfl
    · rfl
    · exact S.noncePiece_congr hn _
  simp only [w1At, hp, S.seeds_attempt_congr ha]

/-- The signing fields of hidden values that give a view fit it, by the opened values and the tags. -/
theorem fits_of_opened {g : Fin cap → Vec 5 (ZMod 8)} {U : Tags M} {w : Fin cap → Eta} (ω : Hidden M)
    (hg : ∀ k : Fin cap, k.val < S.rq.plan.fresh → gOf (fun L => (S.seeds ω L S.sid).nonce k) = g k)
    (hw : ∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
      S.w1At ω a + (S.seeds ω 0 S.sid).eta a + (S.seeds ω 1 S.sid).eta a = w a)
    (hU : S.tags ω = U) : S.Fits g U w ω.1 := by
  refine ⟨fun k hk => ?_, ?_, fun a ha => ?_⟩
  · refine Eq.trans (congrArg gOf (funext fun L => ?_)) (hg k hk)
    show (S.seeds (shell ω.1.nonce 0) L S.sid).nonce k = (S.seeds ω L S.sid).nonce k
    rw [S.seeds_nonce_congr (ω := shell ω.1.nonce 0) (ω' := ω) rfl]
  · exact (S.tags_congr (ω := (ω.1, 0)) (ω' := ω) rfl rfl).trans hU
  · rw [← hw a ha, S.w1At_congr (ω := shell ω.1.nonce ω.1.attempt) (ω' := ω) rfl rfl]
    rcases S.cases_i with ⟨h0, -, -⟩ | ⟨h1, -⟩
    · rw [(S.seeds_of_zero ω h0).1, (S.seeds_of_zero ω h0).2, S.hidden_eta, ownEta]
      abel
    · rw [(S.seeds_of_one ω h1).1, (S.seeds_of_one ω h1).2, S.hidden_eta, ownEta]

/-- Hidden values from parts give a view exactly when their tags are the view's and the adder's view is. -/
theorem cons_build (hB : Facts.Bridge) (hC : Facts.Causal) {t : List (Opening .commit)} {U : Tags M}
    {h : (s : Side) → Halves s} {m : List (Opening .commit)} {ω₀ : Hidden M} (h₀ : S.Cons t S.total U h m ω₀)
    (κ : Keys M) (f : Free) (r : Drawn) :
    S.Cons t S.total U h m (build e κ f r) ↔ S.tags (keyShell κ) = U ∧ S.seen e f t r = (h, S.halves ω₀ t) := by
  obtain ⟨-, -, hm⟩ := h₀
  have ht : S.tags (build e κ f r) = S.tags (keyShell κ) := S.tags_congr rfl rfl
  have hs : S.sent (build e κ f r) t S.total = S.sent ω₀ t S.total ↔ S.halves (build e κ f r) t = S.halves ω₀ t := by
    rw [sent_eq_ofFn, sent_eq_ofFn, List.ofFn_inj]; rfl
  unfold Cons seen
  rw [ht, S.viewDealt_keys e κ f r, ← hm, hs, S.halves_keys hB hC e κ f r t]
  simp only [Prod.mk.injEq]

/-- The high bits of an attempt of the plan read only the fresh nonce pieces, in a setting that a live run meets. -/
theorem w1At_fresh (hOk : S.Ok) {x x' : Fin cap → NoncePiece} (hx : ∀ k : Fin cap, k.val < S.rq.plan.fresh → x k = x' k)
    (p : Fin cap → AttemptPiece) {a : Fin cap} (ha : a.val < S.rq.plan.attempts.length) :
    S.w1At (shell x p) a = S.w1At (shell x' p) a := by
  have hj : S.rq.plan.placeOf a.val < S.rq.plan.nonces := by
    refine hOk.1.2.2.2.2.1 _ ?_
    unfold Plan.placeOf
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  have hp : ∀ L, noncePiece (S.seeds (shell x p) L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) =
      noncePiece (S.seeds (shell x' p) L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) := by
    intro L
    unfold seeds
    split_ifs
    · rfl
    · rfl
    · unfold noncePiece Plan.oldAt
      split_ifs with hf
      · simp only [hiddenSeed, if_pos rfl]
        have hc : (toCap (S.rq.plan.placeOf a.val)).val = S.rq.plan.placeOf a.val := by
          simp only [toCap]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hf hOk.1.1)
        exact hx _ (by rw [hc]; exact hf)
      · rcases hopt : S.rq.plan.old[S.rq.plan.placeOf a.val - S.rq.plan.fresh]? with _ | ⟨s', n⟩
        · exfalso
          rw [List.getElem?_eq_none_iff] at hopt
          unfold Plan.nonces at hj; omega
        · have hmem : (s', n) ∈ S.rq.plan.old := List.mem_of_getElem? hopt
          simp only [hiddenSeed, if_neg (hOk.2 _ hmem)]
  simp only [w1At, hp, S.seeds_attempt_congr (ω := shell x p) (ω' := shell x' p) rfl]

/-- **The view fixes the read drawn values** of the signing fields that fit it: the top parts of the fresh nonces and the
`η` of the plan's attempts. -/
theorem read_unique (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hOk : S.Ok)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x)
    {t : List (Opening .commit)} {U : Tags M} {h : (s : Side) → Halves s} {m : List (Opening .commit)} {ω₀ : Hidden M}
    (h₀ : S.Cons t S.total U h m ω₀) {g : Fin cap → Vec 5 (ZMod 8)} {wv : Fin cap → Eta}
    (hFits : ∀ ω, S.Cons t S.total U h m ω → S.Fits g U wv ω.1) {w : Fields M} (hw : S.Fits g U wv w) {r : Drawn}
    (hr : S.seen e (freeOf e w) t r = (h, S.halves ω₀ t)) :
    (∀ kc : NonceCoord S, (r.1 kc.1).1 = (e (w.nonce kc.1.1 kc.1.2)).2) ∧
      ∀ ac : CommitCoord S, (r.2 ac.1).1 = w.eta ac.1.1 ac.1.2 := by
  let ω' : Hidden M := build e (w.batchKey, w.attemptKey) (freeOf e w) r
  have hC' : S.Cons t S.total U h m ω' :=
    (S.cons_build e hB hC h₀ _ _ r).2 ⟨(S.tags_congr (ω := keyShell _) (ω' := (w, 0)) rfl rfl).trans hw.2.1, hr⟩
  have hF' := hFits ω' hC'
  have hlow : ∀ (k : Fin cap) (c : Fin 1280), (e (ω'.1.nonce k c)).1 = (e (w.nonce k c)).1 := fun k c => by
    show (e (e.symm ((e (w.nonce k c)).1, (r.1 (k, c)).1))).1 = _
    rw [e.apply_symm_apply]
  have htop : ∀ (k : Fin cap) (c : Fin 1280), (e (ω'.1.nonce k c)).2 = (r.1 (k, c)).1 := fun k c => by
    show (e (e.symm ((e (w.nonce k c)).1, (r.1 (k, c)).1))).2 = _
    rw [e.apply_symm_apply]
  have hn : ∀ k : Fin cap, k.val < S.rq.plan.fresh → ω'.1.nonce k = w.nonce k := fun k hk =>
    S.top_unique hSp e he (hlow k) ((hF'.1 k hk).trans (hw.1 k hk).symm)
  refine ⟨fun kc => ?_, fun ac => ?_⟩
  · obtain ⟨⟨k, c⟩, hk⟩ := kc
    rw [← htop k c, hn k hk]
  · obtain ⟨⟨a, c⟩, ha⟩ := ac
    have h1 := hF'.2.2 a ha
    have h2 := hw.2.2 a ha
    have h3 : S.w1At (shell ω'.1.nonce ω'.1.attempt) a = S.w1At (shell w.nonce w.attempt) a :=
      S.w1At_fresh hOk hn w.attempt ha
    rw [h3, ← h2] at h1
    have h4 : ω'.1.eta a = w.eta a := add_left_cancel (add_right_cancel h1)
    exact congrFun h4 c

/-- The halves of a coordinate set, as a value of each side. -/
def hvOf (r : Drawn) : (s : Side) → Halves s := fun s => match s with
  | .nonce => fun k c => (r.1 (k, c)).2
  | .commit => fun a c => (r.2 (a, c)).2

/-- **Each fitting signing fields has the same number of completions**, times the unread values: the drawn values that
give the view. -/
theorem count_eq (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hOk : S.Ok)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x)
    {t : List (Opening .commit)} {U : Tags M} {h : (s : Side) → Halves s} {m : List (Opening .commit)} {ω₀ : Hidden M}
    (h₀ : S.Cons t S.total U h m ω₀) {g : Fin cap → Vec 5 (ZMod 8)} {wv : Fin cap → Eta}
    (hFits : ∀ ω, S.Cons t S.total U h m ω → S.Fits g U wv ω.1) {w : Fields M} (hw : S.Fits g U wv w) :
    Fintype.card {hv // S.Cons t S.total U h m (w, hv)} * Fintype.card S.Unread =
      Fintype.card {r // S.seen e (freeOf e w) t r = (h, S.halves ω₀ t)} := by
  have hcons : ∀ hv, S.Cons t S.total U h m (w, hv) ↔
      S.seen e (freeOf e w) t (S.drawnOf e w (S.uOf e w) hv) = (h, S.halves ω₀ t) := by
    intro hv
    have key := S.cons_build e hB hC h₀ (w.batchKey, w.attemptKey) (freeOf e w) (S.drawnOf e w (S.uOf e w) hv)
    rw [S.build_drawnOf e w hv] at key
    rw [key]
    exact ⟨fun x => x.2, fun x => ⟨(S.tags_congr (ω := keyShell _) (ω' := (w, 0)) rfl rfl).trans hw.2.1, x⟩⟩
  have hseen : ∀ hv u, S.Cons t S.total U h m (w, hv) →
      S.seen e (freeOf e w) t (S.drawnOf e w u hv) = (h, S.halves ω₀ t) := fun hv u hc =>
    (S.seen_congr hB hC hOk e _ t (S.readOf_drawnOf e w u (S.uOf e w) hv)).trans ((hcons hv).1 hc)
  have hback : ∀ r, S.seen e (freeOf e w) t r = (h, S.halves ω₀ t) →
      S.drawnOf e w (S.unreadOf r) (hvOf r) = r ∧ S.Cons t S.total U h m (w, hvOf r) := by
    intro r hr
    obtain ⟨hα, hη⟩ := S.read_unique e hB hC hSp hOk he h₀ hFits hw hr
    have hd : S.drawnOf e w (S.unreadOf r) (hvOf r) = r := by
      refine Prod.ext (funext fun kc => ?_) (funext fun ac => ?_)
      · simp only [drawnOf, hvOf, unreadOf]
        split_ifs with hk
        · rw [← hα ⟨kc, hk⟩]
        · rfl
      · simp only [drawnOf, hvOf, unreadOf]
        split_ifs with ha
        · rw [← hη ⟨ac, ha⟩]
        · rfl
    refine ⟨hd, (hcons _).2 ?_⟩
    refine (S.seen_congr hB hC hOk e _ t (S.readOf_drawnOf e w (S.uOf e w) (S.unreadOf r) (hvOf r))).trans ?_
    exact (congrArg (S.seen e (freeOf e w) t) hd).trans hr
  rw [← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun p => ⟨S.drawnOf e w p.2 p.1.1, hseen p.1.1 p.2 p.1.2⟩
      invFun := fun r => (⟨hvOf r.1, (hback r.1 r.2).2⟩, S.unreadOf r.1)
      left_inv := fun p => ?_
      right_inv := fun r => Subtype.ext (hback r.1 r.2).1 }
  obtain ⟨⟨hv, hc⟩, u⟩ := p
  refine Prod.ext (Subtype.ext ?_) ?_
  · funext s k c
    cases s <;> rfl
  · refine Prod.ext (funext fun kc => ?_) (funext fun ac => ?_)
    · show (if hk : kc.1.1.val < S.rq.plan.fresh then _ else u.1 ⟨kc.1, hk⟩) = u.1 kc
      rw [dif_neg kc.2]
    · show (if ha : ac.1.1.val < S.rq.plan.attempts.length then _ else u.2 ⟨ac.1, ha⟩) = u.2 ac
      rw [dif_neg ac.2]

/-- Every fixed part gives the view with as many drawn values. -/
theorem card_seen_eq (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hM : Facts.Mod)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (t : List (Opening .commit))
    (y : ((s : Side) → Halves s) × (Fin S.total → Opening .commit)) (f f' : Free) :
    Fintype.card {r // S.seen e f t r = y} = Fintype.card {r // S.seen e f' t r = y} := by
  have d : (unif Drawn).map (S.seen e f t) = _ := S.data_law hB hC hSp hM e he f t
  have d' : (unif Drawn).map (S.seen e f' t) = _ := S.data_law hB hC hSp hM e he f' t
  haveI : DecidableEq (((s : Side) → Halves s) × (Fin S.total → Opening .commit)) := Classical.decEq _
  have h1 : (unif Drawn).map (S.seen e f t) y = (unif Drawn).map (S.seen e f' t) y := by rw [d, d']
  rw [unif_map_apply', unif_map_apply'] at h1
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hc : (Fintype.card Drawn : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ht : (Fintype.card Drawn : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2 := congrArg (· * (Fintype.card Drawn : ENNReal)) h1
  simp only [ENNReal.div_mul_cancel hc ht] at h2
  exact Nat.cast_injective h2
end Setting

/-- **The law at delivery** (`Delivery`), from the opened values being true, the kernel being the conditional law, and the plain
facts of the batch. -/
theorem Setting.delivery_of (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hM : Facts.Mod)
    (hOp : Setting.Opened F M) (hKG : Setting.KernelGiven F M) : Setting.Delivery F M := by
  intro S hOk t U h m ω₀ h₀ hRel hOld
  obtain ⟨e, he⟩ := hSp.2 8 (Or.inl rfl)
  have hop := hOp S hOk t U h m ω₀ h₀ hRel hOld
  refine ⟨hop, ?_⟩
  have hFits : ∀ ω, S.Cons t S.total U h m ω → S.Fits (S.gView m t) U (S.wView m t) ω.1 := fun ω hω =>
    S.fits_of_opened ω (hop ω hω).1 (hop ω hω).2 hω.1
  rw [hKG S _ U _ ⟨ω₀.1, hFits ω₀ h₀⟩]
  have h₀' : S.Cons t S.total U h m (ω₀.1, ω₀.2) := h₀
  haveI : Nonempty {hv // S.Cons t S.total U h m (ω₀.1, hv)} := ⟨⟨ω₀.2, h₀'⟩⟩
  refine given_map_fst_of_count (S.Cons t S.total U h m) (S.Fits (S.gView m t) U (S.wView m t))
    (Fintype.card {hv // S.Cons t S.total U h m (ω₀.1, hv)}) Fintype.card_ne_zero hFits (fun w hw => ?_)
    ⟨ω₀.1, hFits ω₀ h₀⟩
  rw [← Fintype.card_subtype]
  have c1 := S.count_eq e hB hC hSp hOk he h₀ hFits hw
  have c2 := S.count_eq e hB hC hSp hOk he h₀ hFits (hFits ω₀ h₀)
  rw [S.card_seen_eq e hB hC hSp hM he t _ (freeOf e w) (freeOf e ω₀.1), ← c2] at c1
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos c1
end Nunatak.Engine.Laws
