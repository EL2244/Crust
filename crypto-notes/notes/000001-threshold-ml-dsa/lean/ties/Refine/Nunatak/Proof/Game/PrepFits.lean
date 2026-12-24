import Refine.Nunatak.Proof.Game.Prep
import Refine.Nunatak.Proof.Game.Count
import Refine.Nunatak.Proof.Party.Plan
/-! # What a batch appends to the model's records -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

/-- The names of a batch's nonces in the order of its plan: the fresh ones, then the old ones. -/
def places (sid : Bytes) (plan : nunatak.engine.Plan) : List Name :=
  (List.range plan.fresh.val).map (sid, ·) ++ plan.old.val.map oldName
def PristineN (n : NRec) : Prop := (∀ i, n.live i = none) ∧ ∀ i, n.spent i = false
def PristineR (r : ARec) : Prop := (∀ i, r.message i = none) ∧ (∀ i, r.challenge i = none) ∧ r.topHeard = none ∧
  r.sent1 = none ∧ r.sent2 = none ∧ r.sent3 = none ∧ r.sent4 = none ∧ r.closed = false
/-- The records that a batch appends. -/
structure Fits (M : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (B : BatchRec) (ns : List NRec)
    (rs : List ARec) : Prop where
  batch : B.roles = roles
  nonces : ns.length = plan.fresh.val ∧ ∀ n ∈ ns, n.roles = roles ∧ PristineN n
  attempts : List.Forall₂ (fun r a => r.batch = B ∧ r.nonce = (grown M roles sid plan).nonce ((places sid plan)[a.val]!) ∧
    PristineR r) rs plan.attempts.val

variable {c : Corruption} {K : Keys}
theorem serve_askModel {σ : Type} (h : (x : world.Q ⊕ Protocol.Ask etaMac) → σ → world.Prog (Two world.R Protocol.Ask.Reply x × σ))
    (x : Protocol.Ask etaMac) (s : σ) : (askModel x).serve h s = h (.inr x) s := by
  unfold askModel; rw [serve_call]
theorem leaves_sample {α : Type} {P : α → Prop} (l : PMF α) (h : ∀ a, P a) : Leaves P (sample l : world.Prog α) := fun a => h a
/-- A loop of steps that each move an invariant one place. -/
theorem leaves_mapM_serve {σ β γ : Type}
    (h : (x : world.Q ⊕ Protocol.Ask etaMac) → σ → world.Prog (Two world.R Protocol.Ask.Reply x × σ))
    (f : γ → Below β) (I : ℕ → σ → Prop) (hf : ∀ a k s, I k s → Leaves (fun r => I (k + 1) r.2) ((f a).serve h s))
    (l : List γ) (k : ℕ) (s : σ) (hs : I k s) : Leaves (fun r => I (k + l.length) r.2) ((l.mapM f).serve h s) := by
  induction l generalizing k s with
  | nil => exact hs
  | cons a l ih =>
    rw [List.mapM_cons, serve_seq]
    refine leaves_bind (hf a k s hs) fun r hr => ?_
    rw [serve_seq]
    refine leaves_bind (ih (k + 1) r.2 hr) fun r' hr' => ?_
    simp only [List.length_cons, serve_pure] at hr' ⊢
    show I (k + (l.length + 1)) r'.2
    rwa [show k + (l.length + 1) = k + 1 + l.length by omega]
theorem model_nonce {s : MState} {b : ℕ} {B : BatchRec} (hb : s.batches[b]? = some B) (X : Piece → NoncePiece) :
    model c K (.inr (.nonce b X)) s = (fun d => (some (gOf (update X (lackedBy (c.role B.roles)) d)), { s with nonces :=
      s.nonces ++ [⟨B.roles, update X (lackedBy (c.role B.roles)) d, gOf (update X (lackedBy (c.role B.roles)) d),
        fun _ => none, fun _ => false⟩] })) <$> sample (unif NoncePiece) := by
  simp only [model, Protocol.parties, hb]; rfl
theorem leaves_nonces {base : MState} {b : ℕ} {B : BatchRec} (hb : base.batches[b]? = some B) (Xs : ℕ → Piece → NoncePiece)
    (l : List ℕ) : Leaves (fun r => ∃ ns, r.2 = app base [] ns [] ∧ ns.length = l.length ∧
      ∀ n ∈ ns, n.roles = B.roles ∧ PristineN n) ((l.mapM fun j => askModel (.nonce b (Xs j))).serve (model c K) base) := by
  have := leaves_mapM_serve (model c K) (fun j => askModel (.nonce b (Xs j)))
    (fun k s => ∃ ns, s = app base [] ns [] ∧ ns.length = k ∧ ∀ n ∈ ns, n.roles = B.roles ∧ PristineN n) ?_ l 0 base
    ⟨[], by simp, rfl, by simp⟩
  · simpa using this
  rintro j k s ⟨ns, rfl, e, w⟩
  rw [serve_askModel, model_nonce (by simpa [app] using hb)]
  refine leaves_map (leaves_sample _ fun d => ⟨ns ++ [⟨B.roles, update (Xs j) (lackedBy (c.role B.roles)) d,
    gOf (update (Xs j) (lackedBy (c.role B.roles)) d), fun _ => none, fun _ => false⟩], by simp [app], by simp [e], ?_⟩)
  simp only [List.mem_append, List.mem_singleton]
  rintro n (x | rfl)
  exacts [w n x, ⟨rfl, fun _ => rfl, fun _ => rfl⟩]

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β} (h : List.Forall₂ R a b)
    (h' : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons x _ ih => exact .cons x ih
/-- A loop of steps, each of which moves an invariant on the elements done so far. -/
theorem leaves_mapM_done {σ β γ : Type}
    (h : (x : world.Q ⊕ Protocol.Ask etaMac) → σ → world.Prog (Two world.R Protocol.Ask.Reply x × σ))
    (f : γ → Below β) (I : List γ → σ → Prop) (l : List γ)
    (hf : ∀ a ∈ l, ∀ done s, I done s → Leaves (fun r => I (done ++ [a]) r.2) ((f a).serve h s))
    (done : List γ) (s : σ) (hs : I done s) : Leaves (fun r => I (done ++ l) r.2) ((l.mapM f).serve h s) := by
  induction l generalizing done s with
  | nil => rw [List.append_nil]; exact hs
  | cons a l ih =>
    rw [List.mapM_cons, serve_seq]
    refine leaves_bind (hf a (by simp) done s hs) fun r hr => ?_
    rw [serve_seq]
    refine leaves_bind (ih (fun b hb => hf b (by simp [hb])) (done ++ [a]) r.2 hr) fun r' hr' => ?_
    show I (done ++ a :: l) r'.2
    simpa using hr'
theorem model_prepare {s : MState} {b k : ℕ} {B : BatchRec} {n : NRec} (hb : s.batches[b]? = some B) (hn : s.nonces[k]? = some n)
    (hr : B.roles = n.roles) (P eta keys tags) : Leaves (fun r => ∃ A, r.2 = app s [] [] [A] ∧ A.batch = B ∧ A.nonce = k ∧ PristineR A)
      (model c K (.inr (.prepare b k P eta keys tags)) s) := by
  simp only [model, Protocol.parties, hb, hn, if_pos hr]
  intro u₁ u₂ u₃
  exact ⟨newAttempt c K.a.2 B k n (update P (lackedBy (c.role n.roles)) u₁) (etaValues (c.role n.roles) eta u₂)
    (w1Of (x's K.a.2 n.X (fun J => maskImage K.a.2 (update P (lackedBy (c.role n.roles)) u₁ J)) fun J =>
      dither'Of (update P (lackedBy (c.role n.roles)) u₁ J)) + etaValues (c.role n.roles) eta u₂ 0 +
      etaValues (c.role n.roles) eta u₂ 1) keys u₃ tags,
    by simp [app], rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem leaves_attempts {base : MState} {b : ℕ} {B : BatchRec} (hb : base.batches[b]? = some B) (kOf : Usize → ℕ)
    (f : Usize × ℕ → Below (Option (Eta × AttemptTags etaMac)))
    (isAsk : ∀ x, ∃ P eta keys tags, f x = askModel (.prepare b (kOf x.1) P eta keys tags))
    (L : List (Usize × ℕ)) (hn : ∀ x ∈ L, ∃ n ∈ base.nonces[kOf x.1]?, B.roles = n.roles) :
    Leaves (fun r => ∃ rs, r.2 = app base [] [] rs ∧ List.Forall₂ (fun A x => A.batch = B ∧ A.nonce = kOf x.1 ∧ PristineR A) rs L)
      ((L.mapM f).serve (model c K) base) := by
  let I : List (Usize × ℕ) → MState → Prop := fun done s => ∃ rs, s = app base [] [] rs ∧
    List.Forall₂ (fun A x => A.batch = B ∧ A.nonce = kOf x.1 ∧ PristineR A) rs done
  refine leaves_mono (leaves_mapM_done (model c K) f I L ?_ [] base ⟨[], by simp, .nil⟩) fun r h => by simpa using h
  intro x hx done s ⟨rs, e₀, w⟩
  subst e₀
  obtain ⟨P, eta, keys, tags, e⟩ := isAsk x
  obtain ⟨n, hn', hr⟩ := hn x hx
  rw [e, serve_askModel]
  refine leaves_mono (model_prepare (c := c) (K := K) (by simpa [app] using hb) (by simpa [app] using hn') hr P eta keys tags)
    fun r ⟨A, h₁, h₂, h₃, h₄⟩ => ⟨rs ++ [A], by rw [h₁, app_app]; simp, forall₂_append w (.cons ⟨h₂, h₃, h₄⟩ .nil)⟩

theorem idxOf_range_map {β : Type} [BEq β] [LawfulBEq β] (sid : β) {n a : ℕ} (h : a < n) :
    ((List.range n).map (sid, ·)).idxOf (sid, a) = a := by
  have mem : (sid, a) ∈ (List.range n).map (sid, ·) := by simpa using h
  have kl := List.idxOf_lt_length_iff.2 mem
  have e := List.getElem_idxOf kl
  simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and] at e
  exact e
/-- The nonce that an attempt of the plan names exists after the fresh ones are appended, under the batch's roles. -/
theorem nonce_exists {M : Names} {roles : Roles} {sid : Bytes} {plan : nunatak.engine.Plan} {st : MState} {B : BatchRec}
    {ns : List NRec} (run : Runnable M roles sid plan) (hn : M.nonces.map (·.2) = st.nonces.map (·.roles))
    (hnd : (M.nonces.map (·.1)).Nodup) (hor : ∀ y ∈ M.nonces, y.1.1 ∈ M.batches) (hB : B.roles = roles)
    (hns : ns.length = plan.fresh.val ∧ ∀ n ∈ ns, n.roles = B.roles ∧ PristineN n) {a : Usize} (ha : a ∈ plan.attempts.val) :
    ∃ n ∈ (app st [B] ns []).nonces[(grown M roles sid plan).nonce ((places sid plan)[a.val]!)]?, B.roles = n.roles := by
  obtain ⟨-, -, -, -, lt⟩ := plan_valid run.2.2.2.1
  have la := lt a ha
  have len : st.nonces.length = M.nonces.length := by simpa using (congrArg List.length hn).symm
  have gm : (grown M roles sid plan).nonces.map (·.1) = M.nonces.map (·.1) ++ (List.range plan.fresh.val).map (sid, ·) := by
    simp [grown, List.map_map, Function.comp_def]
  by_cases hf : a.val < plan.fresh.val
  · have pl : (places sid plan)[a.val]! = (sid, a.val) := by
      have l1 : a.val < ((List.range plan.fresh.val).map (sid, ·)).length := by simpa using hf
      simp [places, List.getElem!_eq_getElem?_getD, List.getElem?_append_left l1, hf]
    have nm : (sid, a.val) ∉ M.nonces.map (·.1) := fun x => by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 x
      have := hor y hy
      rw [e] at this
      exact run.2.1 this
    have k : (grown M roles sid plan).nonce (sid, a.val) = M.nonces.length + a.val := by
      rw [Names.nonce, gm, List.idxOf_append_of_notMem nm, idxOf_range_map sid hf, List.length_map]
    obtain ⟨n, hn₁⟩ : ∃ n, ns[a.val]? = some n := ⟨_, List.getElem?_eq_getElem (hns.1 ▸ hf)⟩
    refine ⟨n, ?_, (hns.2 n (List.mem_of_getElem? hn₁)).1.symm⟩
    rw [pl, k, Option.mem_def]
    have l3 : st.nonces.length ≤ M.nonces.length + a.val := by rw [len]; omega
    simp [app, List.getElem?_append_right l3, len, hn₁]
  · obtain ⟨o, ho, pl⟩ : ∃ o ∈ plan.old.val, (places sid plan)[a.val]! = oldName o := by
      have l2 : a.val - plan.fresh.val < plan.old.val.length := by omega
      refine ⟨_, List.getElem_mem l2, ?_⟩
      have l1 : ((List.range plan.fresh.val).map (sid, ·)).length ≤ a.val := by simpa using Nat.le_of_not_lt hf
      simp [places, List.getElem!_eq_getElem?_getD, List.getElem?_append_right l1, l2]
    have mem := run.2.2.2.2.2 o ho
    have mm : oldName o ∈ M.nonces.map (·.1) := List.mem_map.2 ⟨_, mem, rfl⟩
    have kl := List.idxOf_lt_length_iff.2 mm
    have k : (grown M roles sid plan).nonce (oldName o) = (M.nonces.map (·.1)).idxOf (oldName o) := by
      rw [Names.nonce, gm, List.idxOf_append_of_mem mm]
    set k₀ := (M.nonces.map (·.1)).idxOf (oldName o)
    have lk : k₀ < M.nonces.length := by simpa using kl
    have e₁ : (M.nonces[k₀]'lk).1 = oldName o := by
      have := List.getElem_idxOf kl
      rw [List.getElem_map] at this
      exact this
    have e₂ : M.nonces[k₀]'lk = (oldName o, roles) := by
      obtain ⟨i, li, ei⟩ := List.getElem_of_mem mem
      have : i = k₀ := (List.Nodup.getElem_inj_iff hnd (hi := by simpa using li) (hj := by simpa using lk)).1 (by simp [ei, e₁])
      subst this; exact ei
    have e₃ : (st.nonces[k₀]'(len ▸ lk)).roles = roles := by
      have := congrArg (·[k₀]?) hn
      simp only [List.getElem?_map, List.getElem?_eq_getElem lk, List.getElem?_eq_getElem (len ▸ lk), Option.map_some,
        Option.some.injEq, e₂] at this
      exact this.symm
    refine ⟨st.nonces[k₀]'(len ▸ lk), ?_, by rw [hB, e₃]⟩
    rw [pl, k, Option.mem_def]
    simp [app, List.getElem?_append_left (len ▸ lk)]

theorem model_batch (st : MState) (roles keys tags) : model c K (.inr (.batch roles keys tags)) st =
    (fun d => (c.entry roles (newBatch c K.piece roles keys d tags).keyTag, app st [newBatch c K.piece roles keys d tags] [] [])) <$>
      sample (unif (Signer → BatchKey)) := by
  simp only [model, Protocol.parties, app, List.append_nil]; rfl
/-- What a batch appends to the model's records, from any state whose records the names list. -/
theorem prep_fits {M : Names} {roles : Roles} {sid : Bytes} {plan : nunatak.engine.Plan} (v : Named) {st : MState}
    (run : Runnable M roles sid plan) (hb : M.batches.length = st.batches.length)
    (hn : M.nonces.map (·.2) = st.nonces.map (·.roles)) (hnd : (M.nonces.map (·.1)).Nodup)
    (hor : ∀ y ∈ M.nonces, y.1.1 ∈ M.batches) :
    Leaves (fun r => r.1.2 = grown M roles sid plan ∧ ∃ B ns rs, r.2 = app st [B] ns rs ∧ Fits M roles sid plan B ns rs)
      ((prepare M roles sid plan v).serve (model c K) st) := by
  unfold prepare
  simp only [serve_seq, serve_askModel, model_batch]
  refine leaves_bind (P := fun r => ∃ d, r.2 = app st [newBatch c K.piece roles v.keys d v.tags] [] [])
    (leaves_map (leaves_sample (unif (Signer → BatchKey)) fun d => ⟨d, by simp [app]⟩)) fun r ⟨d, e₁⟩ => ?_
  set B := newBatch c K.piece roles v.keys d v.tags
  have hB : B.roles = roles := rfl
  have b₁ : (app st [B] [] []).batches[M.batches.length]? = some B := by simp [app, hb]
  rw [e₁]
  refine leaves_bind (leaves_nonces (c := c) (K := K) b₁ v.X _) fun r₂ ⟨ns, e₂, l₂, w₂⟩ => ?_
  rw [e₂]
  have b₂ : (app (app st [B] [] []) [] ns []).batches[M.batches.length]? = some B := by simpa [app] using b₁
  rw [List.length_range] at l₂
  refine leaves_bind (leaves_attempts (c := c) (K := K) b₂ (fun a => (grown M roles sid plan).nonce ((places sid plan)[a.val]!))
    _ (fun x => by rcases x with ⟨a, t⟩; exact ⟨_, _, _, _, rfl⟩) _ fun x hx => ?_) fun r₃ ⟨rs, e₃, w₃⟩ => ?_
  · have ha : x.1 ∈ plan.attempts.val := by
      obtain ⟨i, li, hi⟩ := List.getElem_of_mem hx
      rw [← hi, List.getElem_zipIdx]
      exact List.getElem_mem _
    have := nonce_exists (ns := ns) run hn hnd hor hB ⟨l₂, w₂⟩ ha
    simpa [app_app] using this
  · refine ⟨rfl, B, ns, rs, by rw [e₃, app_app, app_app]; simp, hB, ⟨l₂, fun n hn => ⟨(w₂ n hn).1.trans hB, (w₂ n hn).2⟩⟩, ?_⟩
    have := (List.forall₂_map_right_iff (f := Prod.fst) (R := fun (A : ARec) (a : Usize) => A.batch = B ∧
      A.nonce = (grown M roles sid plan).nonce ((places sid plan)[a.val]!) ∧ PristineR A)).2 w₃
    have z : (plan.attempts.val.zipIdx).map Prod.fst = plan.attempts.val :=
      List.ext_getElem (by simp) fun i _ _ => by simp [List.getElem_zipIdx]
    rwa [z] at this

end Refine.Nunatak.Code
