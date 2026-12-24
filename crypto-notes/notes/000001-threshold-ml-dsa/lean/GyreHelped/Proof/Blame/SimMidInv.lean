import GyreHelped.Proof.Blame.SimMidFill
/-! # Public blame, simulation: the invariant of the joint engine's run

Each prepared attempt has its own wrapped nonce. Until the last honest message of round 1 the attempt is pending and its
nonce unspent; from then until the last honest message of round 2 the wrapped attempt stands, unopened, on the message that
the attempt's signers bound, with the rows that it drew. Each message in the wrapped log was bound. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Defs
variable (Γ : Setting N) (s : Pair)

/-- Some batch has every honest signer's signature on a binding of the message. -/
def Bnd (st : State N r) (m : Bytes) : Prop := ∃ B ∈ st, ∃ β : Binding, β.msg = m ∧ B.Bound Γ β

/-- The joint engine's state for attempt `id` after `D`: pending while `P₁`, started on a message of `ok` while `P₂`. -/
def EngOK (id : ℕ × ℕ) (d : Vec 6 Fq) (P₁ P₂ : Prop) (ok : Bytes → Prop) (z : JState) : Prop :=
  ∃ rec, z.2.2.nonces[z.2.1.nonceOf id]? = some rec ∧ rec.k = d ∧
    (P₁ → (id, d) ∈ z.1.1 ∧ rec.spent = false ∧ z.2.1.opened id .digits = none) ∧
    (P₂ → id ∉ z.1.1.map Prod.fst ∧ rec.spent = false ∧ rec.last = some (z.2.1.attemptOf id) ∧
      ∃ xi u e m, ok m ∧ z.1.2 id = drawnRows Γ.a.2 d xi u e ∧
        z.2.2.attempts[z.2.1.attemptOf id]? = some ⟨z.2.1.nonceOf id, m, (tryOut Γ.H Γ.a.2 s d (Γ.mu m) e xi u).1.1,
          (tryOut Γ.H Γ.a.2 s d (Γ.mu m) e xi u).1.2, (tryOut Γ.H Γ.a.2 s d (Γ.mu m) e xi u).2, false⟩ ∧
        z.2.1.opened id .digits = some (drawnRows Γ.a.2 d xi u e .digits))

/-- What the run keeps true of one attempt. -/
structure AttJ (b a : ℕ) (B : Batch N r) (t : Attempt N r) (z : JState) : Prop where
  bound : AttBound Γ B a t
  under : ∀ j, (t.under j).isSome → j ∈ B.S \ Γ.C
  sentD : ∀ j, (t.sent j .digits).isSome ↔ (t.under j).isSome
  sentN : ∀ j, (t.sent j .nonce).isSome → (t.took j .digits).isSome
  eng : EngOK Γ s (b, a) t.d (∃ j ∈ B.S \ Γ.C, t.sent j .digits = none)
    ((∀ j ∈ B.S \ Γ.C, (t.sent j .digits).isSome) ∧ ∃ j ∈ B.S \ Γ.C, t.sent j .nonce = none)
    (fun m => ∀ j β, t.under j = some β → β.msg = m) z

/-- What the run keeps true. -/
structure JInv (st : State N r) (z : JState) : Prop where
  order : ∀ (b : ℕ) (B : Batch N r), st[b]? = some B → ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter
  att : ∀ b a B t, find st b a = some (B, t) → AttJ Γ s b a B t z
  nodup : (z.1.1.map Prod.fst).Nodup
  pend : ∀ p ∈ z.1.1, (find st p.1.1 p.1.2).isSome
  fresh : ∀ b a, find st b a = none → z.2.1.opened (b, a) .digits = none
  nonces : z.2.1.nonces = z.2.2.nonces.length
  attempts : z.2.1.attempts = z.2.2.attempts.length
  inj : ∀ b a b' a', (find st b a).isSome → (find st b' a').isSome → z.2.1.nonceOf (b, a) = z.2.1.nonceOf (b', a') →
    (b, a) = (b', a')
  logged : ∀ m ∈ z.2.2.log.map Prod.fst, Bnd Γ st m
  recs : ∀ x ∈ z.2.2.attempts, Bnd Γ st x.msg

/-- A call for attempt `id` leaves the engine's state of every other attempt as it was. -/
structure EFrame (id : ℕ × ℕ) (z z' : JState) : Prop where
  nonceOf : z'.2.1.nonceOf = z.2.1.nonceOf
  other : ∀ id' d P₁ P₂ ok, id' ≠ id → z.2.1.nonceOf id' ≠ z.2.1.nonceOf id → EngOK Γ s id' d P₁ P₂ ok z →
    EngOK Γ s id' d P₁ P₂ ok z'
  nodup : (z.1.1.map Prod.fst).Nodup → (z'.1.1.map Prod.fst).Nodup
  pend : ∀ p ∈ z'.1.1, p ∈ z.1.1
  opened : ∀ id', id' ≠ id → z'.2.1.opened id' = z.2.1.opened id'
  nonces : z.2.1.nonces = z.2.2.nonces.length → z'.2.1.nonces = z'.2.2.nonces.length
  attempts : z.2.1.attempts = z.2.2.attempts.length → z'.2.1.attempts = z'.2.2.attempts.length
end Defs

section Keep
variable {Γ : Setting N} {s : Pair} {st : State N r} {z z' : JState}

theorem EngOK.mono {id : ℕ × ℕ} {d : Vec 6 Fq} {P₁ P₂ P₁' P₂' : Prop} {ok ok' : Bytes → Prop}
    (h : EngOK Γ s id d P₁ P₂ ok z) (h₁ : P₁' → P₁) (h₂ : P₂' → P₂) (h₃ : P₂' → ∀ m, ok m → ok' m) :
    EngOK Γ s id d P₁' P₂' ok' z := by
  obtain ⟨rec, h1, h2, h3, h4⟩ := h
  refine ⟨rec, h1, h2, fun p => h3 (h₁ p), fun p => ?_⟩
  obtain ⟨k1, k2, k3, xi, u, e, m, k4, k5⟩ := h4 (h₂ p)
  exact ⟨k1, k2, k3, xi, u, e, m, h₃ p m k4, k5⟩

theorem EFrame.refl (id : ℕ × ℕ) (z : JState) : EFrame Γ s id z z :=
  ⟨rfl, fun _ _ _ _ _ _ _ h => h, fun h => h, fun _ h => h, fun _ _ => rfl, fun h => h, fun h => h⟩

theorem find_set_self {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (B' : Batch N r) (a : ℕ) :
    find (st.set b B') b a = B'.attempts[a]?.map (B', ·) := by
  simp [find, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1]

theorem find_set_ne {b b' : ℕ} (e : b' ≠ b) (B' : Batch N r) (a : ℕ) : find (st.set b B') b' a = find st b' a := by
  simp [find, List.getElem?_set_ne (Ne.symm e)]

theorem find_set_isSome {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hl : B'.attempts.length = B.attempts.length)
    (b' a : ℕ) : (find (st.set b B') b' a).isSome = (find st b' a).isSome := by
  by_cases e : b' = b
  · subst e
    rw [find_set_self hb]
    simp only [find, hb, Option.bind_some, Option.isSome_map]
    by_cases ha : a < B.attempts.length
    · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (hl ▸ ha)]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [find_set_ne e]

theorem Bnd.set {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hS : B'.S = B.S)
    (hg : ∀ j β, β ∈ B.bindings j → β ∈ B'.bindings j) {m : Bytes} (h : Bnd Γ st m) : Bnd Γ (st.set b B') m := by
  obtain ⟨B₀, hB₀, β, hm, hβ⟩ := h
  obtain ⟨b₀, hb₀⟩ := List.mem_iff_getElem?.1 hB₀
  by_cases e : b₀ = b
  · subst e
    rw [hb] at hb₀; cases hb₀
    exact ⟨B', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1), β, hm,
      fun j hj => hg j β (hβ j (hS ▸ hj))⟩
  · exact ⟨B₀, List.mem_of_getElem? (i := b₀) (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hb₀), β, hm, hβ⟩

theorem AttJ.congr {b a : ℕ} {B B' : Batch N r} {t : Attempt N r} (h : AttJ Γ s b a B t z) (hS : B'.S = B.S)
    (hbd : AttBound Γ B' a t) : AttJ Γ s b a B' t z :=
  ⟨hbd, hS ▸ h.under, h.sentD, h.sentN, hS ▸ h.eng⟩

/-- A batch updated in place, with its attempts kept in number, after a call for one of its attempts. -/
theorem JInv.set (h : JInv Γ s st z) {b a₀ : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hS : B'.S = B.S)
    (hg : ∀ j β, β ∈ B.bindings j → β ∈ B'.bindings j) (hl : B'.attempts.length = B.attempts.length)
    (hord : ∀ i, (B'.bindings i).Pairwise fun x y => y.counter < x.counter)
    (hE : EFrame Γ s (b, a₀) z z') (hex : z' = z ∨ (find st b a₀).isSome)
    (hatt : ∀ a t', B'.attempts[a]? = some t' → AttJ Γ s b a B' t' z')
    (hlog : ∀ m ∈ z'.2.2.log.map Prod.fst, Bnd Γ st m) (hrec : ∀ x ∈ z'.2.2.attempts, Bnd Γ st x.msg) :
    JInv Γ s (st.set b B') z' where
  order := fun b' B'' hb' => by
    by_cases e : b' = b
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1] at hb'; cases hb'; exact hord
    · rw [List.getElem?_set_ne (Ne.symm e)] at hb'; exact h.order b' B'' hb'
  att := fun b' a B'' t hf => by
    by_cases e : b' = b
    · subst e
      rw [find_set_self hb, Option.map_eq_some_iff] at hf
      obtain ⟨t', ht', e⟩ := hf; cases e
      exact hatt a t ht'
    · rw [find_set_ne e] at hf
      have hA := h.att b' a B'' t hf
      rcases hex with rfl | hex
      · exact hA
      refine ⟨hA.bound, hA.under, hA.sentD, hA.sentN, hE.other _ _ _ _ _ (fun e' => e (Prod.mk.inj e').1) (fun e' => ?_) hA.eng⟩
      exact e (Prod.mk.inj (h.inj _ _ _ _ (by simp [hf]) hex e')).1
  nodup := hE.nodup h.nodup
  pend := fun p hp => by rw [find_set_isSome hb hl]; exact h.pend p (hE.pend p hp)
  fresh := fun b' a hf => by
    have hf' : find st b' a = none := by
      have := find_set_isSome hb hl b' a; rw [hf] at this; simpa using this.symm
    rcases hex with rfl | hex
    · exact h.fresh b' a hf'
    · rw [hE.opened _ fun e => by cases e; simp [hf'] at hex]; exact h.fresh b' a hf'
  nonces := hE.nonces h.nonces
  attempts := hE.attempts h.attempts
  inj := fun _ _ _ _ h1 h2 e => by
    rw [find_set_isSome hb hl] at h1 h2; rw [hE.nonceOf] at e; exact h.inj _ _ _ _ h1 h2 e
  logged := fun m hm => (hlog m hm).set hb hS hg
  recs := fun x hx => (hrec x hx).set hb hS hg

/-- One attempt updated in place. -/
theorem JInv.put (h : JInv Γ s st z) {b a : ℕ} {B B' : Batch N r} {t t' : Attempt N r} (hf : find st b a = some (B, t))
    (hS : B'.S = B.S) (hbind : B'.bindings = B.bindings) (htop : ∀ i, B.top i ≤ B'.top i)
    (hatt : B'.attempts = B.attempts.set a t') (hA : AttJ Γ s b a B' t' z') (hE : EFrame Γ s (b, a) z z')
    (hlog : ∀ m ∈ z'.2.2.log.map Prod.fst, Bnd Γ st m) (hrec : ∀ x ∈ z'.2.2.attempts, Bnd Γ st x.msg) :
    JInv Γ s (st.set b B') z' := by
  obtain ⟨hb, ha⟩ := find_some hf
  refine h.set hb hS (fun j β hβ => hbind ▸ hβ) (by rw [hatt, List.length_set]) (hbind ▸ h.order b B hb) hE
    (Or.inr (by simp [hf])) (fun a' t'' ha' => ?_) hlog hrec
  rw [hatt] at ha'
  by_cases e : a' = a
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at ha'; cases ha'; exact hA
  · rw [List.getElem?_set_ne (Ne.symm e)] at ha'
    have hf' := find_of hb ha'
    have hA' := h.att b a' B t'' hf'
    refine AttJ.congr ⟨hA'.bound, hA'.under, hA'.sentD, hA'.sentN, hE.other _ _ _ _ _ (fun e' => e (Prod.mk.inj e').2)
      (fun e' => e (Prod.mk.inj (h.inj _ _ _ _ (by simp [hf']) (by simp [hf]) e')).2) hA'.eng⟩ hS
      (hA'.bound.mono hS hbind htop)

/-- An attempt updated in place where neither its bindings nor its first two rows nor the engine change. -/
theorem JInv.quiet (h : JInv Γ s st z) {b a : ℕ} {B : Batch N r} {t t' : Attempt N r} (hf : find st b a = some (B, t))
    (hd : t'.d = t.d) (hu : t'.under = t.under) (h1 : ∀ j, t'.sent j .digits = t.sent j .digits)
    (h2 : ∀ j, t'.sent j .nonce = t.sent j .nonce) (h3 : ∀ j, t'.took j .digits = t.took j .digits) :
    JInv Γ s (st.set b (B.put a t')) z := by
  have hA := h.att b a B t hf
  refine h.put hf rfl rfl (fun _ => le_rfl) rfl ⟨fun i β hi => hA.bound i β (hu ▸ hi), hu ▸ hA.under, fun j => ?_,
    fun j => ?_, ?_⟩ (.refl _ _) h.logged h.recs
  · rw [h1, hu]; exact hA.sentD j
  · rw [h2, h3]; exact hA.sentN j
  · simp only [hd, hu, h1, h2]; exact hA.eng

/-- A batch updated in place where neither its attempts, bindings and marks nor the engine change. -/
theorem JInv.same (h : JInv Γ s st z) {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hS : B'.S = B.S)
    (hbind : B'.bindings = B.bindings) (htop : B'.top = B.top) (hatt : B'.attempts = B.attempts) :
    JInv Γ s (st.set b B') z :=
  h.set (a₀ := 0) hb hS (fun _ _ hβ => hbind ▸ hβ) (by rw [hatt]) (hbind ▸ h.order b B hb) (.refl _ _) (Or.inl rfl)
    (fun a t ha => by
      have hA := h.att b a B t (find_of hb (hatt ▸ ha))
      exact hA.congr hS (hA.bound.mono hS hbind fun i => by rw [htop])) h.logged h.recs

theorem JInv.bind (h : JInv Γ s st z) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (j : Fin N) (β : Binding)
    (hc : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (htop : B.top j ≤ β.first) :
    JInv Γ s (st.set b { B with bindings := update B.bindings j (β :: B.bindings j) }) z := by
  have grow : ∀ k β₀, β₀ ∈ B.bindings k → β₀ ∈ update B.bindings j (β :: B.bindings j) k := fun k β₀ hk => by
    by_cases e : k = j
    · subst e; simp [hk]
    · simp [update_of_ne e, hk]
  refine h.set (a₀ := 0) hb rfl grow rfl (fun i => ?_) (.refl _ _) (Or.inl rfl) (fun a t ha => ?_) h.logged h.recs
  · by_cases e : i = j
    · subst e; simp only [update_self]; exact List.Pairwise.cons (fun y hy => hc y hy) (h.order b B hb i)
    · simp only [update_of_ne e]; exact h.order b B hb i
  · have hA := h.att b a B t (find_of hb ha)
    refine hA.congr rfl fun i β₀ hu => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hA.bound i β₀ hu
    refine ⟨grow i _ h1, h2, h3, fun k hk => grow k _ (h4 k hk), fun β' hβ' hlt => ?_⟩
    by_cases e : i = j
    · subst e
      simp only [update_self, List.mem_cons] at hβ'
      rcases hβ' with rfl | hβ'
      · omega
      · exact h5 β' hβ' hlt
    · simp only [update_of_ne e] at hβ'; exact h5 β' hβ' hlt

theorem find_append_new {B : Batch N r} (hB : B.attempts = []) (b a : ℕ) : find (st ++ [B]) b a = find st b a := by
  unfold find
  by_cases hb : b < st.length
  · rw [List.getElem?_append_left hb]
  · rw [List.getElem?_eq_none (l := st) (by omega), List.getElem?_append_right (by omega)]
    cases e : [B][b - st.length]? with
    | none => rfl
    | some B' =>
      have : B' = B := by simpa using List.mem_of_getElem? e
      subst this; simp [hB]

theorem JInv.batch (h : JInv Γ s st z) {B : Batch N r} (hB : B.attempts = []) (hbind : B.bindings = fun _ => []) :
    JInv Γ s (st ++ [B]) z where
  order := fun b B' hb => by
    rcases List.mem_append.1 (List.mem_of_getElem? hb) with hm | hm
    · obtain ⟨b', hb'⟩ := List.mem_iff_getElem?.1 hm; exact h.order b' B' hb'
    · rw [List.mem_singleton] at hm; subst hm; simp [hbind]
  att := fun b a B' t hf => h.att b a B' t (by rwa [find_append_new hB] at hf)
  nodup := h.nodup
  pend := fun p hp => by rw [find_append_new hB]; exact h.pend p hp
  fresh := fun b a hf => h.fresh b a (by rwa [find_append_new hB] at hf)
  nonces := h.nonces
  attempts := h.attempts
  inj := fun _ _ _ _ h1 h2 => h.inj _ _ _ _ (by rwa [find_append_new hB] at h1) (by rwa [find_append_new hB] at h2)
  logged := fun m hm => let ⟨B', h1, h2⟩ := h.logged m hm; ⟨B', List.mem_append_left _ h1, h2⟩
  recs := fun x hx => let ⟨B', h1, h2⟩ := h.recs x hx; ⟨B', List.mem_append_left _ h1, h2⟩
end Keep

section Calls
variable {Γ : Setting N} {s : Pair} {st : State N r} {z : JState}

theorem JInv.prepare (h : JInv Γ s st z) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) {t : Attempt N r}
    (hu : t.under = fun _ => none) (hs : t.sent = fun _ _ => none) :
    JInv Γ s (st.set b { B with attempts := B.attempts ++ [t] })
      ((((b, B.attempts.length), t.d) :: z.1.1, z.1.2), kPrep z.2.1 (b, B.attempts.length), wPrep z.2.2 t.d) := by
  have hnone : find st b B.attempts.length = none := by simp [find, hb]
  have hold : ∀ b' a B' t', find (st.set b { B with attempts := B.attempts ++ [t] }) b' a = some (B', t') →
      (b', a) = (b, B.attempts.length) ∧ t' = t ∧ B'.S = B.S ∨
      (b', a) ≠ (b, B.attempts.length) ∧ ∃ B₀, find st b' a = some (B₀, t') ∧ B'.S = B₀.S ∧ B'.bindings = B₀.bindings ∧
        B'.top = B₀.top := fun b' a B' t' hf => by
    by_cases e : b' = b
    · subst e
      rw [find_set_self hb, Option.map_eq_some_iff] at hf
      obtain ⟨t'', ht, e⟩ := hf; cases e
      by_cases ha : a < B.attempts.length
      · rw [List.getElem?_append_left ha] at ht
        exact Or.inr ⟨fun e => by cases e; omega, B, find_of hb ht, rfl, rfl, rfl⟩
      · rw [List.getElem?_append_right (by omega)] at ht
        have h1 := List.mem_of_getElem? ht
        have h2 := (List.getElem?_eq_some_iff.1 ht).1
        simp only [List.length_singleton] at h2
        rw [List.mem_singleton] at h1
        exact Or.inl ⟨by rw [show a = B.attempts.length by omega], h1, rfl⟩
    · rw [find_set_ne e] at hf
      exact Or.inr ⟨fun e' => e (Prod.mk.inj e').1, B', hf, rfl, rfl, rfl⟩
  have hsome : ∀ b' a, (find st b' a).isSome → (find (st.set b { B with attempts := B.attempts ++ [t] }) b' a).isSome :=
    fun b' a hf => by
      by_cases e : b' = b
      · subst e
        obtain ⟨⟨B₀, t₀⟩, hf⟩ := Option.isSome_iff_exists.1 hf
        obtain ⟨hb₀, ha₀⟩ := find_some hf
        rw [hb] at hb₀; cases hb₀
        rw [find_set_self hb, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha₀).1, ha₀]; rfl
      · rwa [find_set_ne e]
  have hnew : (find (st.set b { B with attempts := B.attempts ++ [t] }) b B.attempts.length).isSome := by
    rw [find_set_self hb]; simp
  have hlt : ∀ b' a, (find st b' a).isSome → z.2.1.nonceOf (b', a) < z.2.2.nonces.length := fun b' a hf => by
    obtain ⟨⟨B₀, t₀⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨rec, hrec, -⟩ := (h.att b' a B₀ t₀ hf).eng
    exact (List.getElem?_eq_some_iff.1 hrec).1
  have hcase : ∀ b' a, (find (st.set b { B with attempts := B.attempts ++ [t] }) b' a).isSome →
      (b', a) = (b, B.attempts.length) ∨ (b', a) ≠ (b, B.attempts.length) ∧ (find st b' a).isSome := fun b' a hf => by
    obtain ⟨⟨B', t'⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    rcases hold b' a B' t' hf with h1 | ⟨h1, B₀, h2, -⟩
    · exact Or.inl h1.1
    · exact Or.inr ⟨h1, by simp [h2]⟩
  refine ⟨fun b' B' hb' => ?_, fun b' a B' t' hf => ?_, ?_, fun p hp => ?_, fun b' a hf => ?_, ?_, h.attempts,
    fun b₁ a₁ b₂ a₂ h1 h2 e => ?_, fun m hm => (h.logged m hm).set hb (by rfl) (by exact fun _ _ h => h),
    fun x hx => (h.recs x hx).set hb (by rfl) (by exact fun _ _ h => h)⟩
  · by_cases e : b' = b
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1] at hb'; cases hb'; exact h.order b' B hb
    · rw [List.getElem?_set_ne (Ne.symm e)] at hb'; exact h.order b' B' hb'
  · rcases hold b' a B' t' hf with ⟨e, rfl, hS⟩ | ⟨e, B₀, hf₀, hS, hbind, htop⟩
    · refine ⟨fun i β hi => by simp [hu] at hi, fun j hj => by simp [hu] at hj, fun j => by simp [hu, hs],
        fun j hj => by simp [hs] at hj, ⟨t'.d, (), false, none⟩, ?_, rfl, fun _ => ⟨?_, rfl, ?_⟩, fun ⟨h1, j, hj, _⟩ => ?_⟩
      · simp only [e, kPrep, wPrep, update_self, h.nonces, List.getElem?_concat_length]
      · rw [e]; exact List.mem_cons_self
      · rw [e]; exact h.fresh _ _ hnone
      · have := h1 j hj; simp [hs] at this
    · have hA := h.att b' a B₀ t' hf₀
      refine AttJ.congr ⟨hA.bound, hA.under, hA.sentD, hA.sentN, ?_⟩ hS (hA.bound.mono hS hbind fun i => by rw [htop])
      obtain ⟨rec, h1, h2, h3, h4⟩ := hA.eng
      have hn : (kPrep z.2.1 (b, B.attempts.length)).nonceOf (b', a) = z.2.1.nonceOf (b', a) := update_of_ne e _ _
      refine ⟨rec, ?_, h2, fun p => ⟨List.mem_cons_of_mem _ (h3 p).1, (h3 p).2⟩, fun p => ?_⟩
      · show (z.2.2.nonces ++ _)[(kPrep z.2.1 (b, B.attempts.length)).nonceOf (b', a)]? = _
        rw [hn, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1]
      · obtain ⟨k1, k2, k3, xi, u, e', m, k4, k5, k6, k7⟩ := h4 p
        refine ⟨?_, k2, k3, xi, u, e', m, k4, k5, ?_, k7⟩
        · simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, k1⟩
        · rw [hn]; exact k6
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := h.pend p hp; rw [e, hnone] at this; simp at this
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact hnew
    · exact hsome _ _ (h.pend p hp)
  · refine h.fresh b' a ?_
    cases e : find st b' a with
    | none => rfl
    | some p => have := hsome b' a (by simp [e]); simp [hf] at this
  · simp [kPrep, wPrep, h.nonces]
  · simp only [kPrep] at e
    rcases hcase _ _ h1 with e1 | ⟨n1, f1⟩ <;> rcases hcase _ _ h2 with e2 | ⟨n2, f2⟩
    · rw [e1, e2]
    · rw [e1, update_self, update_of_ne n2, h.nonces] at e; have := hlt _ _ f2; omega
    · rw [e2, update_self, update_of_ne n1, h.nonces] at e; have := hlt _ _ f1; omega
    · rw [update_of_ne n1, update_of_ne n2] at e; exact h.inj _ _ _ _ f1 f2 e

theorem oneBinding_bound {B : Batch N r} {a : ℕ} {t : Attempt N r}
    (hord : ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter) (hbd : AttBound Γ B a t)
    (hu : ∀ j, (t.under j).isSome → j ∈ B.S \ Γ.C) {i j : Fin N} {β β' : Binding} (hi : t.under i = some β)
    (hj : t.under j = some β') : β = β' := by
  obtain ⟨hβ, hf, -, hb, hnew⟩ := hbd i β hi
  obtain ⟨hβ', hf', -, hb', hnew'⟩ := hbd j β' hj
  have h1 : β' ∈ B.bindings i := hb' i (hu i (by simp [hi]))
  have h2 : β ∈ B.bindings j := hb j (hu j (by simp [hj]))
  by_contra hne
  rcases lt_trichotomy β.counter β'.counter with h | h | h
  · exact absurd (hnew β' h1 h) (not_lt.2 hf')
  · rcases pairwise_ne (hord i) hβ h1 hne with h' | h' <;> omega
  · exact absurd (hnew' β h2 h) (not_lt.2 hf)

theorem wMu_eq (ht : Γ.t = image Γ.a.2 s) (m : Bytes) : wMu Γ.H Γ.a s m = Γ.mu m := by
  unfold wMu Setting.mu; rw [ht]; rfl

/-- The joint state after the wrapped attempt of `id` starts on nonce record `rec` with the draws `e, ξ, u`. -/
def zStart (Γ : Setting N) (s : Pair) (z : JState) (id : ℕ × ℕ) (d : Vec 6 Fq) (rec : prep.NonceRec) (msg : Bytes)
    (e : Pair) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) : JState :=
  ((z.1.1.filter fun p => p.1 ≠ id, update z.1.2 id (drawnRows Γ.a.2 rec.k xi u e)),
    kStart z.2.1 id d (tryOut Γ.H Γ.a.2 s rec.k (wMu Γ.H Γ.a s msg) e xi u).1.1.1,
    wStart z.2.2 (z.2.1.nonceOf id) rec msg (tryOut Γ.H Γ.a.2 s rec.k (wMu Γ.H Γ.a s msg) e xi u))

theorem eframe_start (id : ℕ × ℕ) (d : Vec 6 Fq) (rec : prep.NonceRec) (msg : Bytes) (e : Pair) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) : EFrame Γ s id z (zStart Γ s z id d rec msg e xi u) where
  nonceOf := rfl
  other := fun id' d' P₁ P₂ ok hid hn ⟨rec', h1, h2, h3, h4⟩ => by
    have ho : (zStart Γ s z id d rec msg e xi u).2.1.opened id' = z.2.1.opened id' := update_of_ne hid _ _
    have ha : (zStart Γ s z id d rec msg e xi u).2.1.attemptOf id' = z.2.1.attemptOf id' := update_of_ne hid _ _
    refine ⟨rec', ?_, h2, fun p => ⟨List.mem_filter.2 ⟨(h3 p).1, by simpa using hid⟩, (h3 p).2.1, ho ▸ (h3 p).2.2⟩,
      fun p => ?_⟩
    · show (z.2.2.nonces.set _ _)[z.2.1.nonceOf id']? = _
      rw [List.getElem?_set_ne (Ne.symm hn), h1]
    · obtain ⟨k1, k2, k3, xi', u', e', m, k4, k5, k6, k7⟩ := h4 p
      refine ⟨fun hm => k1 ?_, k2, ha ▸ k3, xi', u', e', m, k4, (update_of_ne hid _ _).trans k5, ?_, ho ▸ k7⟩
      · obtain ⟨p', hp', e''⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨p', (List.mem_filter.1 hp').1, e''⟩
      · rw [ha]
        show (z.2.2.attempts ++ _)[z.2.1.attemptOf id']? = _
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k6).1, k6]; rfl
  nodup := fun h => h.sublist (List.filter_sublist.map _)
  pend := fun _ hp => (List.mem_filter.1 hp).1
  opened := fun _ hid => update_of_ne hid _ _
  nonces := fun h => by simpa [zStart, kStart, wStart] using h
  attempts := fun h => by simpa [zStart, kStart, wStart] using h

theorem JInv.first (ht : Γ.t = image Γ.a.2 s) (h : JInv Γ s st z) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find st b a = some (B, t)) {j : Fin N} {β : Binding} (hhead : (B.bindings j).head? = some β)
    (hj : j ∈ B.S \ Γ.C) (hu : t.under j = none) (hfi : β.first ≤ a) (hbd : B.Bound Γ β) (m : Msg N r) {z' : JState}
    (hz : ¬ IsLast Γ B t j .digits ∧ z' = z ∨ IsLast Γ B t j .digits ∧ ∃ rec e xi u,
      z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ z' = zStart Γ s z (b, a) t.d rec β.msg e xi u) :
    JInv Γ s (st.set b { B.put a { t.send j .digits m with under := update t.under j (some β) }
      with top := update B.top j (max (B.top j) (a + 1)) }) z' := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := h.att b a B t hf
  have hsj : t.sent j .digits = none := by
    cases e : t.sent j .digits with
    | none => rfl
    | some _ => have := (hA.sentD j).1 (by simp [e]); simp [hu] at this
  have htop : ∀ i, B.top i ≤ update B.top j (max (B.top j) (a + 1)) i := fun i => by
    by_cases e : i = j
    · subst e; simp
    · simp [update_of_ne e]
  have hbound : AttBound Γ { B.put a { t.send j .digits m with under := update t.under j (some β) }
      with top := update B.top j (max (B.top j) (a + 1)) } a
      { t.send j .digits m with under := update t.under j (some β) } := fun i β₀ hi => by
    by_cases e : i = j
    · subst e
      simp only [update_self, Option.some.injEq] at hi; subst hi
      refine ⟨List.mem_of_mem_head? hhead, hfi, by simp, hbd, fun β' hβ' hlt => ?_⟩
      exact absurd (head_max (h.order b B hb i) hhead hβ') (not_le.2 hlt)
    · simp only [update_of_ne e] at hi
      exact (hA.bound i β₀ hi).imp id fun h' => h'.imp id fun h'' => ⟨h''.1.trans (htop i), h''.2⟩
  have hunder : ∀ i, (update t.under j (some β) i).isSome → i ∈ B.S \ Γ.C := fun i hi => by
    by_cases e : i = j
    · subst e; exact hj
    · rw [update_of_ne e] at hi; exact hA.under i hi
  have hsent : ∀ i row, (t.send j .digits m).sent i row = if i = j ∧ row = .digits then some m else t.sent i row :=
    send_sent t j .digits m
  have hBnd : Bnd Γ st β.msg := ⟨B, List.mem_of_getElem? hb, β, rfl, hbd⟩
  have base : ∀ z'', EngOK Γ s (b, a) t.d (∃ i ∈ B.S \ Γ.C, (t.send j .digits m).sent i .digits = none)
      ((∀ i ∈ B.S \ Γ.C, ((t.send j .digits m).sent i .digits).isSome) ∧
        ∃ i ∈ B.S \ Γ.C, (t.send j .digits m).sent i .nonce = none)
      (fun m' => ∀ i β', update t.under j (some β) i = some β' → β'.msg = m') z'' →
      AttJ Γ s b a { B.put a { t.send j .digits m with under := update t.under j (some β) }
        with top := update B.top j (max (B.top j) (a + 1)) } { t.send j .digits m with under := update t.under j (some β) }
        z'' := fun z'' he => by
    refine ⟨hbound, hunder, fun i => ?_, fun i hi => ?_, he⟩
    · show ((t.send j .digits m).sent i .digits).isSome ↔ (update t.under j (some β) i).isSome
      rw [hsent]
      by_cases e : i = j
      · subst e; simp
      · simp only [e, false_and, if_false, update_of_ne e]; exact hA.sentD i
    · have : ((t.send j .digits m).sent i .nonce).isSome := hi
      rw [hsent] at this
      exact hA.sentN i (by simpa using this)
  rcases hz with ⟨hl, rfl⟩ | ⟨hl, rec, e, xi, u, hrec, rfl⟩
  · refine h.put hf rfl rfl htop rfl (base _ (hA.eng.mono (fun _ => ⟨j, hj, hsj⟩) (fun p => absurd (fun i hi => ?_) hl)
      fun p => absurd (fun i hi => ?_) hl)) (.refl _ _) h.logged h.recs <;>
    · have hi' := mem_sdiff.1 hi
      have := p.1 i (mem_sdiff.2 ⟨mem_of_mem_erase hi'.1, hi'.2⟩)
      rw [hsent] at this
      simpa [ne_of_mem_erase hi'.1] using this
  · obtain ⟨rec', h1, h2, h3, -⟩ := hA.eng
    rw [hrec] at h1; cases h1
    obtain ⟨-, hsp, -⟩ := h3 ⟨j, hj, hsj⟩
    have hlt := (List.getElem?_eq_some_iff.1 hrec).1
    refine h.put hf rfl rfl htop rfl (base _ ⟨{ rec with last := some z.2.2.attempts.length }, ?_, h2, fun ⟨i, hi, hn⟩ => ?_,
      fun _ => ⟨by simp [zStart], hsp, ?_, xi, u, e, β.msg, fun i β' hi => ?_, ?_, ?_, ?_⟩⟩) (eframe_start ..)
      (fun m' hm' => ?_) (fun x hx => ?_)
    · show (z.2.2.nonces.set _ _)[z.2.1.nonceOf (b, a)]? = _
      rw [List.getElem?_set_self hlt]
    · rw [hsent] at hn
      by_cases e : i = j
      · simp [e] at hn
      · have := hl i (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)
        simp only [e, false_and, if_false] at hn
        simp [hn] at this
    · simp only [zStart, kStart, update_self, h.attempts]
    · rw [oneBinding_bound (by exact h.order b B hb) hbound hunder hi (update_self ..)]
    · simp only [zStart, update_self, h2]
    · simp only [zStart, kStart, wStart, update_self, h.attempts, List.getElem?_concat_length, h2, wMu_eq ht]
    · simp only [zStart, kStart, update_self, h2, tryOut_view]; rfl
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hBnd
      · exact h.logged m' hm'
    · rcases List.mem_append.1 hx with hx | hx
      · exact h.recs x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hBnd
end Calls

section Second
variable {Γ : Setting N} {s : Pair} {st : State N r} {z : JState}

/-- The joint state after the wrapped attempt `x` of `id` is opened. -/
def zReveal (Γ : Setting N) (z : JState) (id : ℕ × ℕ) (c : Fin 256 → ℤ) (x : prep.AttemptRec) (rec : prep.NonceRec) :
    JState :=
  (z.1,
    { z.2.1 with opened := update z.2.1.opened id fun
        | .digits => z.2.1.opened id .digits
        | .nonce => some (toRow x.view.2.1)
        | .rounding => some (x.view.2.2 - 2 • Γ.a.2.app x.view.2.1 + 16 • scale c Γ.t)
        | .mask => x.rel.map fun m => toRow (modq m) },
    { z.2.2 with
      nonces := z.2.2.nonces.set x.nonce { rec with spent := true },
      log := (if x.rel.isSome then [(x.msg, x.sig)] else []) ++ z.2.2.log,
      stopped := z.2.2.stopped || x.stops })

theorem eframe_reveal (id : ℕ × ℕ) (c : Fin 256 → ℤ) {x : prep.AttemptRec} (hx : x.nonce = z.2.1.nonceOf id)
    (rec : prep.NonceRec) : EFrame Γ s id z (zReveal Γ z id c x rec) where
  nonceOf := rfl
  other := fun id' d' P₁ P₂ ok hid hn ⟨rec', h1, h2, h3, h4⟩ => by
    have ho : (zReveal Γ z id c x rec).2.1.opened id' = z.2.1.opened id' := update_of_ne hid _ _
    refine ⟨rec', ?_, h2, fun p => ⟨(h3 p).1, (h3 p).2.1, ho ▸ (h3 p).2.2⟩, fun p => ?_⟩
    · show (z.2.2.nonces.set _ _)[z.2.1.nonceOf id']? = _
      rw [hx, List.getElem?_set_ne (Ne.symm hn), h1]
    · obtain ⟨k1, k2, k3, xi', u', e', m, k4, k5, k6, k7⟩ := h4 p
      exact ⟨k1, k2, k3, xi', u', e', m, k4, k5, k6, ho ▸ k7⟩
  nodup := fun h => h
  pend := fun _ hp => hp
  opened := fun _ hid => update_of_ne hid _ _
  nonces := fun h => by simpa [zReveal] using h
  attempts := fun h => h

/-- Once a signer has accepted the opened digits, the wrapped attempt stands on its message, under its challenge. -/
theorem JInv.ready (h : JInv Γ s st z) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    {i : Fin N} {β : Binding} (hu : t.under i = some β) (htk : t.took i .digits = none) {M : Vec 6 Fq}
    (hM : z.2.1.opened (b, a) .digits = some M) :
    (b, a) ∉ z.1.1.map Prod.fst ∧
      ∃ rec xi u e m, z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ rec.spent = false ∧
        rec.last = some (z.2.1.attemptOf (b, a)) ∧ z.1.2 (b, a) = drawnRows Γ.a.2 t.d xi u e ∧
        z.2.2.attempts[z.2.1.attemptOf (b, a)]? = some ⟨z.2.1.nonceOf (b, a), m,
          (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.1, (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.2,
          (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).2, false⟩ ∧
        z.2.1.opened (b, a) .digits = some (drawnRows Γ.a.2 t.d xi u e .digits) ∧
        (t.take i .digits M).chalOf Γ i =
          Gyre.Online.cOf Γ.H (Γ.mu m) (rounded t.d (scaled Γ.a.2 xi (image Γ.a.2 e) u) u) := by
  have hA := h.att b a B t hf
  obtain ⟨rec, h1, -, h3, h4⟩ := hA.eng
  have hall : ∀ j ∈ B.S \ Γ.C, (t.sent j .digits).isSome := fun j hj => by
    cases e : t.sent j .digits with
    | none => have := (h3 ⟨j, hj, e⟩).2.2; rw [hM] at this; cases this
    | some _ => rfl
  have hsi : t.sent i .nonce = none := by
    cases e : t.sent i .nonce with
    | none => rfl
    | some _ => have := hA.sentN i (by simp [e]); simp [htk] at this
  obtain ⟨k1, k2, k3, xi, u, e, m, k4, k5, k6, k7⟩ := h4 ⟨hall, i, hA.under i (by simp [hu]), hsi⟩
  refine ⟨k1, rec, xi, u, e, m, h1, k2, k3, k5, k6, k7, ?_⟩
  rw [hM, Option.some.injEq] at k7
  have ht : (t.take i .digits M).took i .digits = some M := by simp [take_took]
  show Γ.chal t.d (t.under i) ((t.take i .digits M).took i .digits) = _
  rw [ht, hu, k7, ← k4 i β hu]
  simp only [Setting.chal, drawnRows, Layer.highOf_digits]
  rfl

theorem JInv.second (h : JInv Γ s st z) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    {i : Fin N} {M : Vec 6 Fq} (hM : z.2.1.opened (b, a) .digits = some M) (m₂ m₃ : Msg N r) {z' : JState}
    (hz : z' = z ∨ IsLast Γ B (t.take i .digits M) i .nonce ∧ ∃ c x rec,
      z.2.2.attempts[z.2.1.attemptOf (b, a)]? = some x ∧ x.nonce = z.2.1.nonceOf (b, a) ∧
      z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ z' = zReveal Γ z (b, a) c x rec) :
    JInv Γ s (st.set b (B.put a (((t.take i .digits M).send i .nonce m₂).send i .rounding m₃))) z' := by
  have hA := h.att b a B t hf
  have hD : ∀ j, (((t.take i .digits M).send i .nonce m₂).send i .rounding m₃).sent j .digits = t.sent j .digits :=
    fun j => by simp only [send_sent, reduceCtorEq, and_false, if_false]; rfl
  have hN : ∀ j, (((t.take i .digits M).send i .nonce m₂).send i .rounding m₃).sent j .nonce =
      if j = i then some m₂ else t.sent j .nonce := fun j => by
    simp only [send_sent, reduceCtorEq, and_false, if_false, and_true]; rfl
  have base : ∀ z'', EngOK Γ s (b, a) t.d (∃ j ∈ B.S \ Γ.C, t.sent j .digits = none)
      ((∀ j ∈ B.S \ Γ.C, (t.sent j .digits).isSome) ∧ ∃ j ∈ B.S \ Γ.C, (if j = i then some m₂ else t.sent j .nonce) = none)
      (fun m => ∀ j β, t.under j = some β → β.msg = m) z'' →
      AttJ Γ s b a (B.put a (((t.take i .digits M).send i .nonce m₂).send i .rounding m₃))
        (((t.take i .digits M).send i .nonce m₂).send i .rounding m₃) z'' := fun z'' he => by
    refine ⟨hA.bound, hA.under, fun j => by rw [hD]; exact hA.sentD j, fun j hj => ?_, by simp only [hD, hN]; exact he⟩
    rw [hN] at hj
    show ((t.take i .digits M).took j .digits).isSome
    rw [take_took]
    by_cases e : j = i
    · simp [e]
    · simp only [e, if_false, false_and] at hj ⊢; exact hA.sentN j hj
  rcases hz with rfl | ⟨hl, c, x, rec, hx, hxn, hrec, rfl⟩
  · refine h.put hf rfl rfl (fun _ => le_rfl) rfl (base _ (hA.eng.mono id (fun ⟨p, j, hj, hn⟩ => ⟨p, j, hj, ?_⟩)
      fun _ _ h => h)) (.refl _ _) h.logged h.recs
    split at hn
    · cases hn
    · exact hn
  · obtain ⟨rec', h1, h2, h3, -⟩ := hA.eng
    rw [hrec] at h1; cases h1
    refine h.put hf rfl rfl (fun _ => le_rfl) rfl (base _ ⟨{ rec with spent := true }, ?_, h2, fun p => ?_,
      fun ⟨_, j, hj, hn⟩ => ?_⟩) (eframe_reveal _ _ hxn _) (fun m hm => ?_) h.recs
    · show (z.2.2.nonces.set _ _)[z.2.1.nonceOf (b, a)]? = _
      rw [hxn, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hrec).1]
    · have := (h3 p).2.2; rw [hM] at this; cases this
    · split at hn
      · cases hn
      · rename_i e
        have : (t.sent j .nonce).isSome := hl j (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 hj).1⟩, (mem_sdiff.1 hj).2⟩)
        simp [hn] at this
    · simp only [zReveal, List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · split at hm
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
          subst hm; exact h.recs x (List.mem_of_getElem? hx)
        · simp at hm
      · exact h.logged m hm
end Second

section Steps
variable {Γ : Setting N} {s : Pair} (expandA : Rho → Mat) (held : Fin N → Vec 5 Fq)

theorem leaves_fmap {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) {p : Prog Q R α}
    (hp : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem leaves_sendWith {σ : Type} {P : σ → Prop} {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row}
    {c : Fin 256 → ℤ} {opens : Plain (Vec 6 Fq × σ)} {z : σ} (h₁ : IsLast Γ B t j row → Leaves (fun v => P v.2) opens)
    (h₂ : ¬ IsLast Γ B t j row → P z) : Leaves (fun v => P v.2) (sendWith Γ B t j row c opens z) := by
  unfold sendWith
  split
  · exact leaves_fmap _ (h₁ ‹_›)
  · exact leaves_map_all _ _ fun _ => h₂ ‹_›

theorem send_late {row : Row} (hrow : row = .rounding ∨ row = .mask) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r)
    (j : Fin N) (msg : Bytes) (c : Fin 256 → ℤ) (z : JState) :
    Leaves (fun v => v.2 = z) ((jEngine Γ.H expandA Γ.a s Γ held).send id B t j row msg c z) := by
  refine leaves_sendWith (P := (· = z)) (fun _ => ?_) fun _ => rfl
  rcases hrow with rfl | rfl <;> exact rfl

/-- **Each step of the joint run keeps the invariant.** -/
theorem parties_jinv (ht : Γ.t = image Γ.a.2 s) {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Plain (R₀ y))
    (x : Q₀ ⊕ Ask N r) (st : State N r) (z : JState) (h : JInv Γ s st z) :
    Leaves (fun v => JInv Γ s v.2.1 v.2.2) (parties up Γ (jEngine Γ.H expandA Γ.a s Γ held) x (st, z)) := by
  rcases x with y | x
  · exact leaves_map_all _ _ fun _ => h
  cases x with
  | batch S honest sg co =>
    simp only [parties]
    split
    · exact h
    · exact leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
        fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => h.batch rfl rfl
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
          fun co₀ _ => leaves_bind' (P := fun v => v.2 = ((((b, B.attempts.length), d) :: z.1.1, z.1.2),
            kPrep z.2.1 (b, B.attempts.length), wPrep z.2.2 d)) (leaves_map_all _ _ fun _ => rfl) fun v hv => ?_
        show JInv Γ s _ v.2
        rw [hv]
        exact h.prepare hb rfl rfl
      · exact h
    · exact h
  | request b β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact h.same hb rfl rfl rfl rfl
      · exact h
    · exact h
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · rename_i hc; exact h.bind hb j β hc.2.2.2.1 hc.2.2.2.2
      · exact h
    · exact h
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · exact h.quiet hf rfl rfl (fun _ => rfl) (fun _ => rfl) fun _ => rfl
      · exact h
    · exact h
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β hβ
        split
        · rename_i hc
          have hA := h.att b a B t hf
          have hsj : t.sent j .digits = none := by
            cases e : t.sent j .digits with
            | none => rfl
            | some _ => have := (hA.sentD j).1 (by simp [e]); simp [hc.2.2.1] at this
          obtain ⟨rec, h1, -, h3, -⟩ := hA.eng
          have hsp := (h3 ⟨j, hc.1, hsj⟩).2.1
          refine leaves_bind' (P := fun v => ¬ IsLast Γ B t j .digits ∧ v.2 = z ∨ IsLast Γ B t j .digits ∧ ∃ rec e xi u,
            z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ v.2 = zStart Γ s z (b, a) t.d rec β.msg e xi u)
            (leaves_sendWith (P := fun z' => ¬ IsLast Γ B t j .digits ∧ z' = z ∨ IsLast Γ B t j .digits ∧ ∃ rec e xi u,
              z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ z' = zStart Γ s z (b, a) t.d rec β.msg e xi u)
              (fun hl => ?_) fun hl => Or.inl ⟨hl, rfl⟩)
            fun v hv => h.first ht hf hβ hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 v.1 hv
          simp only [jOpens, if_true, jStart, h1, hsp, Bool.false_eq_true, if_false]
          exact fun e xi u => Or.inr ⟨hl, rec, e, xi, u, rfl, rfl⟩
        · exact h
      · exact h
    · exact h
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β s' hu _
        split
        · rename_i hc
          split
          · rename_i hp
            have hM : z.2.1.opened (b, a) .digits = some s'.1 := hp.2
            obtain ⟨-, rec, xi, u, e, m, k1, k2, k3, -, k5, -⟩ := h.ready hf hu hc.2 hM
            refine leaves_bind' (P := fun v => v.2 = z ∨ IsLast Γ B (t.take i .digits s'.1) i .nonce ∧ ∃ c x rec,
                z.2.2.attempts[z.2.1.attemptOf (b, a)]? = some x ∧ x.nonce = z.2.1.nonceOf (b, a) ∧
                z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ v.2 = zReveal Γ z (b, a) c x rec)
              (leaves_sendWith (P := fun z' => z' = z ∨ IsLast Γ B (t.take i .digits s'.1) i .nonce ∧ ∃ c x rec,
                z.2.2.attempts[z.2.1.attemptOf (b, a)]? = some x ∧ x.nonce = z.2.1.nonceOf (b, a) ∧
                z.2.2.nonces[z.2.1.nonceOf (b, a)]? = some rec ∧ z' = zReveal Γ z (b, a) c x rec)
                (fun hl => ?_) fun _ => Or.inl rfl) fun v hv => ?_
            · rw [jOpens, if_neg (by decide), law_reveal expandA s Γ _ _ _ _ z.2 k5 k1 k2 k3]
              exact Or.inr ⟨hl, _, _, rec, k5, rfl, k1, rfl⟩
            · refine leaves_bind' (send_late expandA held (Or.inl rfl) _ _ _ _ _ _ v.2) fun w hw => ?_
              show JInv Γ s _ w.2
              rw [hw]
              exact h.second hf hM v.1 w.1 hv
          · exact h.same (find_some hf).1 rfl rfl rfl rfl
        · exact h
      · exact h
    · exact h
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · split
        · split
          · split
            · refine leaves_bind' (send_late expandA held (Or.inr rfl) _ _ _ _ _ _ z) fun w hw => ?_
              show JInv Γ s _ w.2
              rw [hw]
              exact h.quiet hf rfl rfl (fun _ => by simp only [send_sent, reduceCtorEq, and_false, if_false]; rfl)
                (fun _ => by simp only [send_sent, reduceCtorEq, and_false, if_false]; rfl)
                fun _ => by simp only [send_took, take_took, reduceCtorEq, and_false, if_false]
            · exact h.quiet hf rfl rfl (fun _ => rfl) (fun _ => rfl)
                fun _ => by simp only [take_took, reduceCtorEq, and_false, if_false]
          · exact h.same (find_some hf).1 rfl rfl rfl rfl
        · exact h
      · exact h
    · exact h
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · split
        · split
          · exact h.quiet hf rfl rfl (fun _ => rfl) (fun _ => rfl)
              fun _ => by simp only [take_took, reduceCtorEq, and_false, if_false]
          · exact h.same (find_some hf).1 rfl rfl rfl rfl
        · exact h
      · exact h
    · exact h
  | deliver b a row j m =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · split
        · split
          · exact h.quiet hf rfl rfl (fun _ => rfl) (fun _ => rfl) fun _ => rfl
          · exact h.same (find_some hf).1 rfl rfl rfl rfl
        · exact h
      · exact h
    · exact h

theorem jinv_start (Γ : Setting N) (s : Pair) :
    JInv Γ s ([] : State N r) (([], 0), ⟨0, 0, 0, 0, fun _ _ => none⟩, Wrapped.Prep.State.empty) :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ _ h => by simp [find] at h, List.nodup_nil, fun _ h => by simp at h,
    fun _ _ _ => rfl, rfl, rfl, fun _ _ _ _ h => by simp [find] at h, fun _ h => by simp [Wrapped.Prep.State.empty] at h,
    fun _ h => by simp [Wrapped.Prep.State.empty] at h⟩

/-- **On the invariant's states, `hEngine`'s calls commute with drawing the pending rows.** -/
theorem callsOK_fill (ht : Γ.t = image Γ.a.2 s) {st : State N r} {z : JState} (h : JInv Γ s st z) :
    CallsOK Γ (hEngine Γ Γ.a.2 held (modq s.1)) (jEngine Γ.H expandA Γ.a s Γ held) (kappa2 Γ.a.2) st z where
  load := fun _ _ _ => rfl
  accepts := fun id row M e he => by
    rw [kappa2, PMF.mem_support_map_iff] at he
    obtain ⟨Y, -, rfl⟩ := he
    exact Iff.rfl
  prepare := fun _ _ _ _ _ _ => kcall_prepare ..
  first := fun b a B t j β hf hj hu => kcall_digits expandA s Γ held _ _ B t j β 0 z fun _ => by
    have hA := h.att b a B t hf
    have hsj : t.sent j .digits = none := by
      cases e : t.sent j .digits with
      | none => rfl
      | some _ => have := (hA.sentD j).1 (by simp [e]); simp [hu] at this
    obtain ⟨rec, h1, h2, h3, -⟩ := hA.eng
    exact ⟨h.nodup, (h3 ⟨j, hj, hsj⟩).1, rec, h1, h2, (h3 ⟨j, hj, hsj⟩).2.1⟩
  second := fun b a B t i β M hf hu htk hM =>
    kcall_nonce expandA s Γ held ht _ B _ i β.msg _ z fun _ => h.ready hf hu htk hM
  rounding := fun _ _ _ _ _ _ _ => kcall_late expandA s Γ held _ (Or.inl rfl) ..
  mask := fun _ _ _ _ _ _ => kcall_late expandA s Γ held _ (Or.inr rfl) ..
end Steps

end GyreHelped.Blame
