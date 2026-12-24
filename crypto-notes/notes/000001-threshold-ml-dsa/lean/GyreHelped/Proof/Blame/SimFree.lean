import GyreHelped.Proof.Blame.SimStep
/-! # Public blame, simulation: the steps that call no engine operation

Requests, bindings, starts, the coordinator's takes and round 4 read and write only what `kappa1` keeps. So each makes the
same decision and gives the same reply on every batch that `kBat` draws, and `kBat` of the updated batch is the image of
`kBat` under the same update. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section SameFacts
variable {C : Finset (Fin N)}

theorem sameB_refl (B : Batch N r) : SameB C B B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    List.forall₂_same.2 fun t _ => sameA_refl C t⟩

theorem SameA.eq {t t' : Attempt N r} (h : SameA C t t') : t' = { t with sg := t'.sg } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := h
  cases t; cases t'; simp_all

theorem SameB.eq {B B' : Batch N r} (h : SameB C B B') : B' = { B with sg := B'.sg, attempts := B'.attempts } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ := h
  cases B; cases B'; simp_all

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (a : ℕ) :
    (l[a]? = none ∧ l'[a]? = none) ∨ ∃ x y, l[a]? = some x ∧ l'[a]? = some y ∧ R x y := by
  induction h generalizing a with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons h1 _ ih =>
    cases a with
    | zero => exact Or.inr ⟨_, _, rfl, rfl, h1⟩
    | succ a => exact ih a

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {f : α → γ} {g : β → γ} (e : ∀ x y, R x y → g y = f x) : l'.map g = l.map f := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, e _ _ h1, ih]

theorem SameB.get {B B' : Batch N r} (h : SameB C B B') {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) :
    ∃ t', B'.attempts[a]? = some t' ∧ SameA C t t' := by
  rcases forall₂_get h.2.2.2.2.2.2.2.2.2.2 a with ⟨h1, -⟩ | ⟨x, y, h1, h2, h3⟩
  · rw [ha] at h1; cases h1
  · rw [ha] at h1; cases h1; exact ⟨y, h2, h3⟩

theorem SameB.get' {B B' : Batch N r} (h : SameB C B B') {a : ℕ} {t' : Attempt N r} (ha : B'.attempts[a]? = some t') :
    ∃ t, B.attempts[a]? = some t ∧ SameA C t t' := by
  rcases forall₂_get h.2.2.2.2.2.2.2.2.2.2 a with ⟨-, h1⟩ | ⟨x, y, h1, h2, h3⟩
  · rw [ha] at h1; cases h1
  · rw [ha] at h2; cases h2; exact ⟨x, h1, h3⟩

theorem SameB.get_none {B B' : Batch N r} (h : SameB C B B') {a : ℕ} (ha : B.attempts[a]? = none) :
    B'.attempts[a]? = none := by
  rcases forall₂_get h.2.2.2.2.2.2.2.2.2.2 a with ⟨-, h1⟩ | ⟨x, y, h1, -, -⟩
  · exact h1
  · rw [ha] at h1; cases h1

theorem sumTag_same {B B' : Batch N r} {t t' : Attempt N r} (h : SameB C B B') (h' : SameA C t t') (i : Fin N)
    (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) : sumTag B' t' i row c M = sumTag B t i row c M := by
  unfold sumTag
  rw [h.1, h.2.2.2.1, (h.2.2.2.2.2.2.2.2.1 i).1, (h.2.2.2.2.2.2.2.2.1 i).2, h'.2.2.1, h'.2.2.2.2.2.2.2.2.1 i]
end SameFacts

section Commute
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- Changes attempt `a` of a batch by `g`. -/
def modA (a : ℕ) (g : Attempt N r → Attempt N r) (B : Batch N r) : Batch N r :=
  { B with attempts := B.attempts.modify a g }

theorem put_eq_modA {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t)
    (g : Attempt N r → Attempt N r) : B.put a (g t) = modA a g B := by
  unfold Batch.put modA
  congr 1
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_set, List.getElem?_modify]
  by_cases e : a = k
  · subst e
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 ha
    simp [hl, he]
  · simp [e]

theorem mapM_zipIdx_modify {α : Type} (F : α × ℕ → PMF α) (g : α → α) (hF : ∀ x n, F (g x, n) = (F (x, n)).map g)
    (l : List α) (a n : ℕ) :
    ((l.modify a g).zipIdx n).mapM F = ((l.zipIdx n).mapM F).map fun l' => l'.modify a g := by
  induction l generalizing a n with
  | nil => simp only [List.modify_nil, List.zipIdx_nil, Layer.mapM_nil', PMF.pure_map]
  | cons x l ih =>
    cases a with
    | zero =>
      simp only [List.modify_zero_cons, List.zipIdx_cons, Layer.mapM_cons', hF, PMF.bind_map, PMF.map_bind,
        PMF.map_comp]
      rfl
    | succ a =>
      simp only [List.modify_succ_cons, List.zipIdx_cons, Layer.mapM_cons', ih, PMF.map_bind, PMF.map_comp]
      rfl

theorem kAtt_congr {B B' : Batch N r} (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hco : B'.co = B.co) (hpub : B'.pub = B.pub)
    (t : Attempt N r) (X : Row → Vec 6 Fq) : kAtt Γ B' t X = kAtt Γ B t X := by
  cases B; cases B'; cases hS; cases hsg; cases hco; cases hpub; rfl

theorem ktDraw_congr {B B' : Batch N r} (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hco : B'.co = B.co)
    (hpub : B'.pub = B.pub) : ktDraw Γ sh B' = ktDraw Γ sh B := by
  cases B; cases B'; cases hS; cases hsg; cases hco; cases hpub; rfl

/-- An update of a batch's fields that `kBat` does not read commutes with it. -/
theorem kBat_field (f : Batch N r → Batch N r) (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) (hS : (f B).S = B.S)
    (hsg : (f B).sg = B.sg) (hco : (f B).co = B.co) (hpub : (f B).pub = B.pub) (hatt : (f B).attempts = B.attempts)
    (hf : ∀ kt atts, ({ withKt Γ sh (f B) kt with attempts := atts } : Batch N r) =
      f { withKt Γ sh B kt with attempts := atts }) :
    kBat Γ sh (f B) Xb = (kBat Γ sh B Xb).map f := by
  unfold kBat
  rw [ktDraw_congr Γ sh hS hsg hco hpub, PMF.map_bind]
  congr 1; funext kt
  rw [PMF.map_comp]
  have hsg' : (withKt Γ sh (f B) kt).sg = (withKt Γ sh B kt).sg := by
    simp only [withKt, rhoOf, hS, hsg, hpub]
  have e : (fun p : Attempt N r × ℕ => kAtt Γ (withKt Γ sh (f B) kt) p.1 (Xb p.2)) =
      fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2) :=
    funext fun p => kAtt_congr Γ (B := withKt Γ sh B kt) (B' := withKt Γ sh (f B) kt) hS hsg' hco hpub _ _
  rw [e, show (withKt Γ sh (f B) kt).attempts = (withKt Γ sh B kt).attempts from hatt]
  congr 1; funext atts
  exact hf kt atts

/-- An update of one attempt's fields that `kAtt` does not read commutes with `kBat`. -/
theorem kBat_modA (a : ℕ) (g : Attempt N r → Attempt N r) (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq)
    (hg : ∀ (B' : Batch N r) t X, kAtt Γ B' (g t) X = (kAtt Γ B' t X).map g) :
    kBat Γ sh (modA a g B) Xb = (kBat Γ sh B Xb).map (modA a g) := by
  unfold kBat
  rw [ktDraw_congr Γ sh (B := B) (B' := modA a g B) rfl rfl rfl rfl, PMF.map_bind]
  congr 1; funext kt
  rw [PMF.map_comp]
  have e : (fun p : Attempt N r × ℕ => kAtt Γ (withKt Γ sh (modA a g B) kt) p.1 (Xb p.2)) =
      fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2) :=
    funext fun p => kAtt_congr Γ (B := withKt Γ sh B kt) (B' := withKt Γ sh (modA a g B) kt) rfl rfl rfl rfl _ _
  rw [e, show (withKt Γ sh (modA a g B) kt).attempts = (withKt Γ sh B kt).attempts.modify a g from rfl,
    mapM_zipIdx_modify _ g (fun t n => hg _ t (Xb n)), PMF.map_comp]
  rfl

/-- An update of an attempt that keeps all that `rowDraw` reads, and its coins, commutes with `kAtt`. -/
theorem kAtt_map (g : Attempt N r → Attempt N r) (B : Batch N r) (t : Attempt N r) (X : Row → Vec 6 Fq)
    (hrow : ∀ Y row, rowDraw Γ B (g t) Y row = rowDraw Γ B t Y row)
    (hw : ∀ D, withDealt Γ.C B (g t) D = g (withDealt Γ.C B t D)) :
    kAtt Γ B (g t) X = (kAtt Γ B t X).map g := by
  unfold kAtt
  simp only [hrow]
  rw [PMF.map_comp]
  congr 1; funext D
  exact hw D
end Commute

section Pure
variable (Γ : Setting N)

/-- The ask `x` on batch `b`, from the engine state `e`, gives the reply `ρ` and updates the batch by `f`, on every batch
that agrees with `B` and with every engine that accepts the opened sums. -/
def PureAt {Q₀ : Type} {R₀ : Q₀ → Type} (x : Q₀ ⊕ Ask N r) (b : ℕ) (B : Batch N r) (e : Hidden × Opened)
    (ρ : Two R₀ Ask.Reply x) (f : Batch N r → Batch N r) : Prop :=
  ∀ (up : (y : Q₀) → Prog Q₀ R₀ (R₀ y)) (E : Engine Q₀ R₀ N r (Hidden × Opened)),
    (∀ id row M, E.accepts id row M e = (e.2 id row = some M)) →
    ∀ (st : State N r) (B' : Batch N r), st[b]? = some B' → SameB Γ.C B B' →
      ∃ st', parties up Γ E x (st, e) = pure (ρ, st', e) ∧ st'[b]? = some (f B')

variable (H : Bytes → Out) (expandA : Rho → Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- **A step with one reply and one update on all batches that agree is shared at its batch**, if the update commutes with
`kBat`. -/
theorem batchOK_of_pure (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r}
    (hb : z.1[b]? = some B) (ρ : Two (W H expandA).R Ask.Reply x) (f : Batch N r → Batch N r)
    (hp : PureAt Γ x b B z.2 ρ f) (hk : kBat Γ sh (f B) (rowsOfB z b) = (kBat Γ sh B (rowsOfB z b)).map f) :
    BatchOK1 H expandA Γ sh s₁ x z b B := by
  have hbl : b < z.1.length := (List.getElem?_eq_some_iff.1 hb).1
  obtain ⟨st₁, h₁, g₁⟩ := hp (fun y => call y) (hEngine Γ Γ.a.2 sh s₁) (fun _ _ _ => rfl) z.1 B hb (sameB_refl B)
  have eH : hostH H expandA Γ sh s₁ x z = PMF.pure (ρ, st₁, z.2) :=
    (congrArg LowerBounds.Exact.law h₁).trans (LowerBounds.Exact.law_pure _)
  unfold BatchOK1
  rw [eH, PMF.pure_bind]
  have eO : ∀ B' ∈ (kBat Γ sh B (rowsOfB z b)).support,
      (hostO H expandA Γ sh s₁ x (z.1.set b B', z.2)).map (fun q => (q.1, (q.2.1[b]?.getD B', q.2.2))) =
        PMF.pure (ρ, (f B', z.2)) := fun B' hB' => by
    obtain ⟨st₂, h₂, g₂⟩ := hp (fun y => call y) (oEngine Γ Γ.a.2 sh s₁) (fun _ _ _ => rfl) (z.1.set b B') B'
      (List.getElem?_set_self hbl) (kBat_same Γ sh B' hB')
    have e : hostO H expandA Γ sh s₁ x (z.1.set b B', z.2) = PMF.pure (ρ, st₂, z.2) :=
      (congrArg LowerBounds.Exact.law h₂).trans (LowerBounds.Exact.law_pure _)
    rw [e, PMF.pure_map]
    simp only [g₂, Option.getD_some]
  rw [bind_congr_supp _ eO]
  simp only [g₁, Option.getD_some]
  rw [show rowsOfB (st₁, z.2) b = rowsOfB z b from rfl, hk, PMF.map_comp]
  rfl

theorem kBat_id (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) : kBat Γ sh (id B) Xb = (kBat Γ sh B Xb).map id :=
  (PMF.map_id _).symm
end Pure

section Asks
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

theorem set_get {st : State N r} {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (B' : Batch N r) :
    (st.set b B')[b]? = some B' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1

/-- **A request is shared at its batch.** -/
theorem batchOK_request (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B)
    (β : Binding) : BatchOK1 H expandA Γ sh s₁ (.inr (.request b β)) z b B := by
  have hiff : ∀ B', SameB Γ.C B B' → ((B'.honest ∧ B'.cert none = none ∧ (∀ β' ∈ B'.requests, β'.counter < β.counter) ∧
      ∀ a t, B'.attempts[a]? = some t → t.started.isSome → a < β.first) ↔
      (B.honest ∧ B.cert none = none ∧ (∀ β' ∈ B.requests, β'.counter < β.counter) ∧
      ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first)) := fun B' h => by
    rw [h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun g a t ha hs => ?_, fun g a t ha hs => ?_⟩
    · obtain ⟨t', ha', ht⟩ := h.get ha; exact g a t' ha' (by rw [ht.2.2.2.1]; exact hs)
    · obtain ⟨t', ha', ht⟩ := h.get' ha; exact g a t' ha' (by rw [← ht.2.2.2.1]; exact hs)
  by_cases hc : B.honest ∧ B.cert none = none ∧ (∀ β' ∈ B.requests, β'.counter < β.counter) ∧
      ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first
  · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.taken (fun B' => { B' with requests := β :: B'.requests })
      (fun up E _ st B' hst h => ⟨_, ?_, set_get hst _⟩) (kBat_field Γ sh
        (fun B' => { B' with requests := β :: B'.requests }) B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
    simp only [parties, hst]
    rw [if_pos ((hiff B' h).2 hc)]
  · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, hst]
    rw [if_neg fun g => hc ((hiff B' h).1 g)]

/-- **A binding is shared at its batch.** -/
theorem batchOK_bind (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) (j : Fin N)
    (β : Binding) : BatchOK1 H expandA Γ sh s₁ (.inr (.bind b j β)) z b B := by
  have hiff : ∀ B', SameB Γ.C B B' → ((j ∈ B'.S \ Γ.C ∧ B'.cert (some j) = none ∧ (B'.honest → β ∈ B'.requests) ∧
      (∀ β' ∈ B'.bindings j, β'.counter < β.counter) ∧ B'.top j ≤ β.first) ↔
      (j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ (B.honest → β ∈ B.requests) ∧
      (∀ β' ∈ B.bindings j, β'.counter < β.counter) ∧ B.top j ≤ β.first)) := fun B' h => by
    rw [h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  by_cases hc : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ (B.honest → β ∈ B.requests) ∧
      (∀ β' ∈ B.bindings j, β'.counter < β.counter) ∧ B.top j ≤ β.first
  · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.taken
      (fun B' => { B' with bindings := update B'.bindings j (β :: B'.bindings j) })
      (fun up E _ st B' hst h => ⟨_, ?_, set_get hst _⟩) (kBat_field Γ sh
        (fun B' => { B' with bindings := update B'.bindings j (β :: B'.bindings j) }) B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
    simp only [parties, hst]
    rw [if_pos ((hiff B' h).2 hc)]
  · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, hst]
    rw [if_neg fun g => hc ((hiff B' h).1 g)]

theorem find_at {st : State N r} {b a : ℕ} {B : Batch N r} (hb : st[b]? = some B) :
    find st b a = B.attempts[a]?.map (B, ·) := by
  unfold find; rw [hb]; rfl

/-- **A start is shared at its batch.** -/
theorem batchOK_start (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) (a : ℕ)
    (β : Binding) : BatchOK1 H expandA Γ sh s₁ (.inr (.start b a β)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
    have hiff : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' → ((B'.honest ∧ B'.cert none = none ∧ t'.started = none ∧
        B'.requests.head? = some β ∧ B'.Bound Γ β ∧ β.first ≤ a) ↔ (B.honest ∧ B.cert none = none ∧ t.started = none ∧
        B.requests.head? = some β ∧ B.Bound Γ β ∧ β.first ≤ a)) := fun B' t' h h' => by
      unfold Batch.Bound
      rw [h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h'.2.2.2.1]
    by_cases hc : B.honest ∧ B.cert none = none ∧ t.started = none ∧ B.requests.head? = some β ∧ B.Bound Γ β ∧
        β.first ≤ a
    · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.taken (modA a fun u => { u with started := some β })
        (fun up E _ st B' hst h => ?_)
        (kBat_modA Γ sh a _ B _ fun B' u X =>
          kAtt_map Γ (fun u => { u with started := some β }) B' u X (fun _ _ => rfl) fun _ => rfl)
      obtain ⟨t', ha', h'⟩ := h.get ha
      refine ⟨_, ?_, set_get hst _⟩
      simp only [parties, find_at hst, ha', Option.map_some]
      rw [if_pos ((hiff B' t' h h').2 hc), ← put_eq_modA ha']
    · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
        (kBat_id Γ sh B _)
      obtain ⟨t', ha', h'⟩ := h.get ha
      simp only [parties, find_at hst, ha', Option.map_some]
      rw [if_neg fun g => hc ((hiff B' t' h h').1 g)]
end Asks

section Checks
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

theorem rowDraw_congr (B : Batch N r) {t t' : Attempt N r} (hsg : t'.sg = t.sg) (hco : t'.co = t.co) (hpub : t'.pub = t.pub)
    (hsent : t'.sent = t.sent) (hch : ∀ j, t'.chalOf Γ j = t.chalOf Γ j) (Y : Vec 6 Fq) (row : Row) :
    rowDraw Γ B t' Y row = rowDraw Γ B t Y row := by
  have hk : ∀ j, knownDealt Γ B t' j row = knownDealt Γ B t j row := fun j => by
    simp only [knownDealt, dealtOf, hsg, hsent, hch]
  have hu : unsent Γ B t' row = unsent Γ B t row := by simp only [unsent, hsent]
  simp only [rowDraw, hk, hu, hsg, hco, hpub]

theorem chalOf_take_mask (t : Attempt N r) (i j : Fin N) (M : Vec 6 Fq) :
    (t.take i .mask M).chalOf Γ j = t.chalOf Γ j := by
  unfold Attempt.chalOf
  rw [take_took]
  simp only [reduceCtorEq, and_false, if_false]
  rfl

variable {Γ} in
theorem SameA.chalOf {t t' : Attempt N r} (h : SameA Γ.C t t') (j : Fin N) : t'.chalOf Γ j = t.chalOf Γ j := by
  rw [h.eq]; rfl
variable {Γ} in
theorem SameA.viewOf {t t' : Attempt N r} (h : SameA Γ.C t t') (j : Fin N) : t'.viewOf Γ j = t.viewOf Γ j := by
  rw [h.eq]; rfl
variable {Γ} in
theorem SameA.chal0 {t t' : Attempt N r} (h : SameA Γ.C t t') (S : Finset (Fin N)) : t'.chal0 Γ S = t.chal0 Γ S := by
  rw [h.eq]; rfl
variable {Γ} in
theorem SameA.due {t t' : Attempt N r} (h : SameA Γ.C t t') (S : Finset (Fin N)) (row : Row) :
    t'.Due Γ S row ↔ t.Due Γ S row := by
  rw [h.eq]; cases row <;> exact Iff.rfl

theorem received_same {C : Finset (Fin N)} {B B' : Batch N r} {t t' : Attempt N r} (h : SameB C B B') (h' : SameA C t t')
    (row : Row) (i : Fin N) (s : Vec 6 Fq × Tag r) : received B' t' row i s = received B t row i s := by
  rw [h.eq, h'.eq]; rfl

theorem shareTag_same {C : Finset (Fin N)} {B B' : Batch N r} {t t' : Attempt N r} (h : SameB C B B') (h' : SameA C t t')
    (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) (tags : Fin N → Tag r) :
    shareTag B' t' j row c M tags = shareTag B t j row c M tags := by
  rw [h.eq, h'.eq]; rfl

/-- **Round 4 is shared at its batch.** -/
theorem batchOK_fourth (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) (a : ℕ)
    (i : Fin N) (s₄ : Vec 6 Fq × Tag r) : BatchOK1 H expandA Γ sh s₁ (.inr (.fourth b a i s₄)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
    by_cases hact : ∃ β m₀ v s', t.under i = some β ∧ t.sent i .mask = some m₀ ∧ t.viewOf Γ i = some v ∧
        received B t .mask i s₄ = some s' ∧ B.cert (some i) = none ∧ t.took i .mask = none
    · obtain ⟨β, m₀, v, s', hu, hm, hv, hr, hc⟩ := hact
      have same : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' → t'.under i = some β ∧ t'.sent i .mask = some m₀ ∧
          t'.viewOf Γ i = some v ∧ received B' t' .mask i s₄ = some s' ∧
          (B'.cert (some i) = none ∧ t'.took i .mask = none) := fun B' t' h h' =>
        ⟨by rw [h'.2.2.2.2.1]; exact hu, by rw [h'.2.2.2.2.2.1]; exact hm, by rw [h'.viewOf]; exact hv,
          by rw [received_same h h']; exact hr, by rw [h.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.1]; exact hc⟩
      by_cases hp : s'.2 = sumTag B t i .mask 0 s'.1 ∧ z.2.2 (b, a) .mask = some s'.1
      · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb (Step.outputs (Γ.sign β.msg (t.chalOf Γ i) v s'.1))
          (modA a fun u => u.take i .mask s'.1) (fun up E hE st B' hst h => ?_)
          (kBat_modA Γ sh a _ B _ fun B' u X => kAtt_map Γ (fun u => u.take i .mask s'.1) B' u X
            (rowDraw_congr Γ B' rfl rfl rfl rfl fun j => chalOf_take_mask Γ u i j s'.1) fun _ => rfl)
        obtain ⟨t', ha', h'⟩ := h.get ha
        obtain ⟨hu', hm', hv', hr', hc'⟩ := same B' t' h h'
        refine ⟨_, ?_, set_get hst _⟩
        simp only [parties, find_at hst, ha', Option.map_some, hu', hm', hv', hr']
        rw [if_pos hc', if_pos ⟨by rw [sumTag_same h h']; exact hp.1, by rw [hE]; exact hp.2⟩, h'.chalOf,
          ← put_eq_modA ha']
      · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb
          (Step.opens (B.sg i).key (B.sg i).keyPads (B.attempts.map fun t => (t.sg i).pads))
          (fun B' => { B' with cert := update B'.cert (some i) (some (.sum b a .mask 0 i s'.1 s'.2)) })
          (fun up E hE st B' hst h => ?_)
          (kBat_field Γ sh (fun B' => { B' with cert := update B'.cert (some i) (some (.sum b a .mask 0 i s'.1 s'.2)) })
            B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
        obtain ⟨t', ha', h'⟩ := h.get ha
        obtain ⟨hu', hm', hv', hr', hc'⟩ := same B' t' h h'
        refine ⟨_, ?_, set_get hst _⟩
        simp only [parties, find_at hst, ha', Option.map_some, hu', hm', hv', hr']
        rw [if_pos hc', if_neg fun g => hp ⟨by rw [← sumTag_same h h']; exact g.1, by rw [← hE]; exact g.2⟩]
        simp only [drop]
        rw [(h.2.2.2.2.2.2.2.2.1 i).1, (h.2.2.2.2.2.2.2.2.1 i).2,
          forall₂_map_eq h.2.2.2.2.2.2.2.2.2.2 (f := fun t => (t.sg i).pads) (g := fun t => (t.sg i).pads)
            fun x y hxy => hxy.2.2.2.2.2.2.2.2.1 i]
    · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
        (kBat_id Γ sh B _)
      obtain ⟨t', ha', h'⟩ := h.get ha
      simp only [parties, find_at hst, ha', Option.map_some]
      split
      · rename_i β m₀ v s' hu hm hv hr
        rw [if_neg fun g => hact ⟨β, m₀, v, s', by rw [← h'.2.2.2.2.1]; exact hu, by rw [← h'.2.2.2.2.2.1]; exact hm,
          by rw [← h'.viewOf]; exact hv, by rw [← received_same h h']; exact hr,
          by rw [← h.2.2.2.2.2.2.2.1, ← h'.2.2.2.2.2.2.1]; exact g⟩]
      · rfl

/-- **The coordinator's take is shared at its batch.** -/
theorem batchOK_deliver (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) (a : ℕ)
    (row : Row) (j : Fin N) (m : Msg N r) : BatchOK1 H expandA Γ sh s₁ (.inr (.deliver b a row j m)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
    have hscr : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' →
        (if j ∈ Γ.C then some m else if rowChal row (t'.chalOf Γ j) = rowChal row (t'.chal0 Γ B'.S) then t'.sent j row
          else none) =
        (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
          else none) := fun B' t' h h' => by
      rw [h.eq, h'.eq]; rfl
    have hiff : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' →
        ((B'.honest = true ∧ B'.cert none = none ∧ j ∈ B'.S ∧ t'.Due Γ B'.S row ∧ t'.got j row = none) ↔
        (B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none)) := fun B' t' h h' => by
      rw [h'.due, h.1, h.2.1, h.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.2.1]
    have hch : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' → t'.chal0 Γ B'.S = t.chal0 Γ B.S := fun B' t' h h' => by
      rw [h'.chal0, h.1]
    cases hm' : (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S)
        then t.sent j row else none) with
    | none =>
      refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
        (kBat_id Γ sh B _)
      obtain ⟨t', ha', h'⟩ := h.get ha
      simp only [parties, find_at hst, ha', Option.map_some]
      rw [(hscr B' t' h h').trans hm']
    | some m' =>
      by_cases hc : B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none
      · by_cases hp : m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1
        · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.taken
            (modA a fun u => { u with got := update u.got j (update (u.got j) row (some m')) })
            (fun up E hE st B' hst h => ?_)
            (kBat_modA Γ sh a _ B _ fun B' u X => kAtt_map Γ
              (fun u => { u with got := update u.got j (update (u.got j) row (some m')) }) B' u X
              (fun _ _ => rfl) fun _ => rfl)
          obtain ⟨t', ha', h'⟩ := h.get ha
          refine ⟨_, ?_, set_get hst _⟩
          simp only [parties, find_at hst, ha', Option.map_some]
          rw [(hscr B' t' h h').trans hm']
          simp only []
          rw [if_pos ((hiff B' t' h h').2 hc), if_pos (by rw [shareTag_same h h', hch B' t' h h']; exact hp),
            ← put_eq_modA ha']
        · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb (Step.opens0 B.co (B.attempts.map (·.co)))
            (fun B' => { B' with cert := update B'.cert none (some (.share b a row (rowChal row (t.chal0 Γ B.S)) j m')) })
            (fun up E hE st B' hst h => ?_)
            (kBat_field Γ sh
              (fun B' => { B' with cert := update B'.cert none (some (.share b a row (rowChal row (t.chal0 Γ B.S)) j m')) })
              B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
          obtain ⟨t', ha', h'⟩ := h.get ha
          refine ⟨_, ?_, set_get hst _⟩
          simp only [parties, find_at hst, ha', Option.map_some]
          rw [(hscr B' t' h h').trans hm']
          simp only []
          rw [if_pos ((hiff B' t' h h').2 hc), if_neg (by rw [shareTag_same h h', hch B' t' h h']; exact hp),
            hch B' t' h h', forall₂_map_eq h.2.2.2.2.2.2.2.2.2.2 (f := (·.co)) (g := (·.co)) fun x y hxy => hxy.2.1]
          exact congrArg (fun c => (pure (Step.opens0 c (B.attempts.map (·.co)), _, z.2) : Prog _ _ _)) h.2.2.1
      · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
          (kBat_id Γ sh B _)
        obtain ⟨t', ha', h'⟩ := h.get ha
        simp only [parties, find_at hst, ha', Option.map_some]
        rw [(hscr B' t' h h').trans hm']
        simp only []
        rw [if_neg fun g => hc ((hiff B' t' h h').1 g)]
end Checks

end GyreHelped.Blame
