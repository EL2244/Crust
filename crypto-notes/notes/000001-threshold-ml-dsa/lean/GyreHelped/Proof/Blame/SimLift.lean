import GyreHelped.Proof.Blame.SimStep
/-! # Public blame, simulation: from one batch to the whole state

Every ask but a new batch and a call to the world acts on one batch: the parties read the state at that batch alone and
write it there alone (`parties_local`). The kernel `kappa1` draws the batches independently, so the shared step of such an
ask follows from the shared step at its batch (`stepOK_of_batch`, `stepOK_of_at`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {N r : ℕ}

/-- The batch on which an ask acts, for the asks that act on one batch. -/
def askAt : Ask N r → Option ℕ
  | .batch .. => none
  | .prepare b .. | .request b .. | .bind b .. | .start b .. | .first b .. | .second b .. | .third b .. | .fourth b ..
  | .deliver b .. => some b

/-- A result of a step at batch `b`, moved into the state `st`. -/
def graft {β σ : Type} (st : State N r) (b : ℕ) (B : Batch N r) (v : β × (State N r × σ)) : β × (State N r × σ) :=
  (v.1, (st.set b (v.2.1[b]?.getD B), v.2.2))

section Local
variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
  (E : Engine Q R N r σ)

theorem map_bind_prog {α β γ : Type} (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) :
    f <$> (p >>= g) = p >>= fun a => f <$> g a := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

theorem graft_same {β : Type} {st st' : State N r} {b : ℕ} {B : Batch N r} (h : st[b]? = some B) (h' : st'[b]? = some B)
    (y : β) (e : σ) : (pure (y, (st', e)) : Prog Q R _) = graft st' b B <$> pure (y, (st, e)) := by
  have e1 : st'.set b B = st' := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h'
    exact List.set_getElem_self hl
  rw [map_pure']; simp only [graft, h, Option.getD_some, e1]

theorem graft_set {β : Type} {st st' : State N r} {b : ℕ} {B : Batch N r} (h : st[b]? = some B) (y : β) (B₂ : Batch N r)
    (e : σ) : (pure (y, (st'.set b B₂, e)) : Prog Q R _) = graft st' b B <$> pure (y, (st.set b B₂, e)) := by
  rw [map_pure']; simp only [graft, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, Option.getD_some]

/-- **A step at batch `b` reads and writes the state at `b` alone.** -/
theorem parties_local {x : Ask N r} {b : ℕ} (hx : askAt x = some b) {st st' : State N r} {B : Batch N r}
    (h : st[b]? = some B) (h' : st'[b]? = some B) (e : σ) :
    parties up Γ E (.inr x) (st', e) = graft st' b B <$> parties up Γ E (.inr x) (st, e) := by
  have hf : ∀ a, find st' b a = find st b a := fun a => by unfold find; rw [h, h']
  have s := fun {β : Type} (y : β) (e : σ) => graft_same (Q := Q) (R := R) h h' y e
  have w := fun {β : Type} (y : β) (B₂ : Batch N r) (e : σ) => graft_set (Q := Q) (R := R) (st' := st') h y B₂ e
  cases x with
  | batch => cases hx
  | prepare b' d sg co =>
    cases hx
    simp only [parties, h, h']
    split
    · simp only [map_bind_prog]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun pe => ?_)))
      exact w _ _ _
    · exact s _ _
  | request b' β =>
    cases hx
    simp only [parties, h, h']
    split
    · exact w _ _ _
    · exact s _ _
  | bind b' j β =>
    cases hx
    simp only [parties, h, h']
    split
    · exact w _ _ _
    · exact s _ _
  | start b' a β =>
    cases hx
    simp only [parties, hf]
    split
    · split
      · exact w _ _ _
      · exact s _ _
    · exact s _ _
  | first b' a j =>
    cases hx
    simp only [parties, hf]
    split
    · split
      · split
        · rw [map_bind_prog]; exact congrArg _ (funext fun _ => w _ _ _)
        · exact s _ _
      · exact s _ _
    · exact s _ _
  | second b' a i s₁ =>
    cases hx
    simp only [parties, hf, drop]
    split
    · split
      · split
        · split
          · rw [map_bind_prog]
            refine congrArg _ (funext fun _ => ?_)
            rw [map_bind_prog]; exact congrArg _ (funext fun _ => w _ _ _)
          · exact w _ _ _
        · exact s _ _
      · exact s _ _
    · exact s _ _
  | third b' a i s₂ s₃ =>
    cases hx
    simp only [parties, hf, drop]
    split
    · split
      · split
        · split
          · split
            · rw [map_bind_prog]; exact congrArg _ (funext fun _ => w _ _ _)
            · exact w _ _ _
          · exact w _ _ _
        · exact s _ _
      · exact s _ _
    · exact s _ _
  | fourth b' a i s₄ =>
    cases hx
    simp only [parties, hf, drop]
    split
    · split
      · split
        · split
          · exact w _ _ _
          · exact w _ _ _
        · exact s _ _
      · exact s _ _
    · exact s _ _
  | deliver b' a row j m =>
    cases hx
    simp only [parties, hf]
    split
    · split
      · split
        · split
          · exact w _ _ _
          · exact w _ _ _
        · exact s _ _
      · exact s _ _
    · exact s _ _
end Local

section Frame
variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
  (E : Engine Q R N r σ)

theorem leaves_map_of {α β : Type} {P : β → Prop} (f : α → β) (p : Prog Q R α) (h : ∀ a, P (f a)) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih

/-- A step at batch `b` keeps the number of batches and every other batch. -/
theorem parties_others {x : Ask N r} {b : ℕ} (hx : askAt x = some b) {st : State N r} {B : Batch N r}
    (h : st[b]? = some B) (e : σ) :
    Leaves (fun v => v.2.1.length = st.length ∧ ∀ b', b' ≠ b → v.2.1[b']? = st[b']?)
      (parties up Γ E (.inr x) (st, e)) := by
  rw [parties_local up Γ E hx h h e]
  exact leaves_map_of _ _ fun v => ⟨List.length_set .., fun b' hb' => List.getElem?_set_ne (Ne.symm hb')⟩

/-- A relation on the engine's state that its operations at batch `b` keep is kept by every step at `b`. -/
theorem parties_engine {x : Ask N r} {b : ℕ} (hx : askAt x = some b) (P : σ → σ → Prop) (hr : ∀ e, P e e)
    (ht : ∀ e₁ e₂ e₃, P e₁ e₂ → P e₂ e₃ → P e₁ e₃)
    (hp : ∀ a B d sg co e, Leaves (fun v => P e v.2) (E.prepare (b, a) B d sg co e))
    (hs : ∀ a B t j row msg c e, Leaves (fun v => P e v.2) (E.send (b, a) B t j row msg c e)) (st : State N r) (e : σ) :
    Leaves (fun v => P e v.2.2) (parties up Γ E (.inr x) (st, e)) := by
  cases x with
  | batch => cases hx
  | prepare b' d sg co =>
    cases hx
    simp only [parties]
    split
    · split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        exact leaves_bind' (hp _ _ _ _ _ _) fun v hv => hv
      · exact hr e
    · exact hr e
  | request b' β => simp only [parties]; split; (split <;> exact hr e); exact hr e
  | bind b' j β => simp only [parties]; split; (split <;> exact hr e); exact hr e
  | start b' a β => simp only [parties]; split; (split <;> exact hr e); exact hr e
  | first b' a j =>
    cases hx
    simp only [parties]
    split
    · split
      · split
        · exact leaves_bind' (hs _ _ _ _ _ _ _ _) fun v hv => hv
        · exact hr e
      · exact hr e
    · exact hr e
  | second b' a i s₁ =>
    cases hx
    simp only [parties]
    split
    · split
      · split
        · split
          · refine leaves_bind' (hs _ _ _ _ _ _ _ _) fun v hv => ?_
            exact leaves_bind' (hs _ _ _ _ _ _ _ _) fun v' hv' => ht _ _ _ hv hv'
          · exact hr e
        · exact hr e
      · exact hr e
    · exact hr e
  | third b' a i s₂ s₃ =>
    cases hx
    simp only [parties]
    split
    · split
      · split
        · split
          · split
            · exact leaves_bind' (hs _ _ _ _ _ _ _ _) fun v hv => hv
            · exact hr e
          · exact hr e
        · exact hr e
      · exact hr e
    · exact hr e
  | fourth b' a i s₄ =>
    simp only [parties]
    split
    · split
      · split
        · split <;> exact hr e
        · exact hr e
      · exact hr e
    · exact hr e
  | deliver b' a row j m =>
    simp only [parties]
    split
    · split
      · split
        · split <;> exact hr e
        · exact hr e
      · exact hr e
    · exact hr e
end Frame

section Rows
variable {Q : Type} {R : Q → Type} (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- The rows of the batches other than `b` are the same. -/
def RowsBut (b : ℕ) (e e' : Hidden × Opened) : Prop := ∀ b', b' ≠ b → ∀ a, e'.1 (b', a) = e.1 (b', a)

theorem true_prepare_rows (b a : ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (X : Hidden) : Leaves (fun v => ∀ b', b' ≠ b → ∀ a', v.2 (b', a') = X (b', a'))
      ((trueEngine (Q := Q) (R := R) A sh).prepare (b, a) B d sg co X) := by
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  intro b' hb' a'
  exact update_of_ne (fun h => hb' (congrArg Prod.fst h)) _ _

theorem h_prepare_rows (b a : ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (e : Hidden × Opened) :
    Leaves (fun v => RowsBut b e v.2) ((hEngine (Q := Q) (R := R) Γ A sh s₁).prepare (b, a) B d sg co e) := by
  refine leaves_bind' (true_prepare_rows A sh b a B d sg co e.1) fun v hv => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
  exact hv

theorem h_send_rows (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (e : Hidden × Opened) :
    Leaves (fun v => v.2.1 = e.1) ((hEngine (Q := Q) (R := R) Γ A sh s₁).send id B t j row msg c e) := by
  simp only [hEngine]
  split
  · exact rfl
  · exact leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => rfl
end Rows

section Lift
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- The other batches' draws, split at batch `b`. -/
theorem restK_eq (b : ℕ) (z : State N r × (Hidden × Opened)) {B : Batch N r} (hb : z.1[b]? = some B) :
    restK Γ sh b z = ((z.1.zipIdx.take b).mapM fun p => kBat Γ sh p.1 fun a => z.2.1 (p.2, a)).bind fun xs =>
      ((z.1.zipIdx.drop (b + 1)).mapM fun p => kBat Γ sh p.1 fun a => z.2.1 (p.2, a)).map fun ys => xs ++ B :: ys := by
  have hbl : b < z.1.zipIdx.length := by simpa using (List.getElem?_eq_some_iff.1 hb).1
  have hB : z.1.zipIdx[b] = (B, b) := by
    rw [zipIdx_getElem]; simp only [zero_add, Prod.mk.injEq, and_true]
    exact (List.getElem?_eq_some_iff.1 hb).2
  have ht : ∀ p ∈ z.1.zipIdx.take b, p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_take, zipIdx_getElem]; simp only [zero_add]
    simp only [List.length_take] at hk; omega
  have hd : ∀ p ∈ z.1.zipIdx.drop (b + 1), p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_drop, zipIdx_getElem]; simp only [zero_add]; omega
  unfold restK
  rw [Layer.mapM_pick _ _ b hbl, hB]
  simp only [if_true, PMF.pure_bind]
  rw [mapM_congr' (l := z.1.zipIdx.take b) fun p hp => if_neg (ht p hp),
    mapM_congr' (l := z.1.zipIdx.drop (b + 1)) fun p hp => if_neg (hd p hp)]

theorem restK_length (b : ℕ) (z : State N r × (Hidden × Opened)) :
    ∀ S ∈ (restK Γ sh b z).support, S.length = z.1.length := fun S hS => by
  rw [mapM_length S hS, List.length_zipIdx]

/-- The other batches' draws read neither batch `b` nor its rows. -/
theorem restK_congr (b : ℕ) (z z' : State N r × (Hidden × Opened))
    (hs : ∀ b', b' ≠ b → z'.1[b']? = z.1[b']?) (hX : ∀ b', b' ≠ b → ∀ a, z'.2.1 (b', a) = z.2.1 (b', a)) {B : Batch N r}
    (hb : z.1[b]? = some B) {B' : Batch N r} (hb' : z'.1[b]? = some B') :
    restK Γ sh b z' = (restK Γ sh b z).map fun S => S.set b B' := by
  have hz : ∀ k, k ≠ b → z'.1.zipIdx[k]? = z.1.zipIdx[k]? := fun k hk => by
    rw [List.getElem?_zipIdx, List.getElem?_zipIdx, hs k hk]
  have e1 : z'.1.zipIdx.take b = z.1.zipIdx.take b := List.ext_getElem? fun k => by
    rw [List.getElem?_take, List.getElem?_take]
    split
    · exact hz k (by omega)
    · rfl
  have e2 : z'.1.zipIdx.drop (b + 1) = z.1.zipIdx.drop (b + 1) := List.ext_getElem? fun k => by
    rw [List.getElem?_drop, List.getElem?_drop]; exact hz _ (by omega)
  have ht : ∀ p ∈ z.1.zipIdx.take b, p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_take, zipIdx_getElem]; simp only [zero_add]
    simp only [List.length_take] at hk; omega
  have hd : ∀ p ∈ z.1.zipIdx.drop (b + 1), p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_drop, zipIdx_getElem]; simp only [zero_add]; omega
  have hk : ∀ p : Batch N r × ℕ, p.2 ≠ b →
      (kBat Γ sh p.1 fun a => z'.2.1 (p.2, a)) = kBat Γ sh p.1 fun a => z.2.1 (p.2, a) := fun p hp => by
    rw [funext (hX p.2 hp)]
  rw [restK_eq Γ sh b z' hb', restK_eq Γ sh b z hb, e1, e2, mapM_congr' fun p hp => hk p (ht p hp),
    mapM_congr' (l := z.1.zipIdx.drop (b + 1)) fun p hp => hk p (hd p hp), PMF.map_bind]
  refine bind_congr_supp _ fun xs hxs => ?_
  have hl : xs.length = b := by
    rw [mapM_length xs hxs, List.length_take]; simpa using (List.getElem?_eq_some_iff.1 hb).1.le
  rw [PMF.map_comp]
  congr 1; funext ys
  simp only [Function.comp]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero]

/-- **A step that acts on batch `b` alone is shared if it is shared at that batch.** -/
theorem stepOK_of_batch (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r}
    (hb : z.1[b]? = some B)
    (hloc : ∀ (S : State N r) (B' : Batch N r), S.length = z.1.length →
      hostO H expandA Γ sh s₁ x (S.set b B', z.2) = (hostO H expandA Γ sh s₁ x (z.1.set b B', z.2)).map
        fun q => (q.1, (S.set b (q.2.1[b]?.getD B'), q.2.2)))
    (hlocH : ∀ q ∈ (hostH H expandA Γ sh s₁ x z).support, q.2.1.length = z.1.length ∧
      (∀ b', b' ≠ b → q.2.1[b']? = z.1[b']?) ∧ ∀ b', b' ≠ b → ∀ a, q.2.2.1 (b', a) = z.2.1 (b', a))
    (hbat : BatchOK1 H expandA Γ sh s₁ x z b B) :
    StepOK1 H expandA Γ sh s₁ x z := by
  let G : Two (W H expandA).R Ask.Reply x × (Batch N r × (Hidden × Opened)) →
      PMF (Two (W H expandA).R Ask.Reply x × (State N r × (Hidden × Opened))) :=
    fun y => (restK Γ sh b z).map fun S => (y.1, (S.set b y.2.1, y.2.2))
  have key := congrArg (fun p => PMF.bind p G) hbat
  simp only [PMF.bind_bind, PMF.bind_map] at key
  unfold StepOK1
  rw [kappa1_pick Γ sh z hb, PMF.bind_bind]
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg _ (funext fun B' => ?_)
    rw [PMF.bind_map]
    refine (bind_congr_supp _ fun S hS => hloc S B' (restK_length Γ sh b z S hS)).trans ?_
    exact PMF.bind_comm _ _ _
  · refine bind_congr_supp _ fun v hv => ?_
    obtain ⟨hl, hs, hX⟩ := hlocH v hv
    have hbl : b < v.2.1.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 hb).1
    have hb' : v.2.1[b]? = some v.2.1[b] := List.getElem?_eq_getElem hbl
    rw [kappa1_pick Γ sh v.2 hb', restK_congr Γ sh b z v.2 hs hX hb hb', PMF.map_bind, hb', Option.getD_some]
    refine congrArg _ (funext fun B'' => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun S => ?_)
    simp only [Function.comp, List.set_set]
end Lift

section None
variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)

/-- The answer to an ask on a batch that does not exist. -/
def noReply : (x : Ask N r) → x.Reply
  | .batch .. | .prepare .. => none
  | .request .. | .bind .. | .start .. | .first .. | .second .. | .third .. | .fourth .. | .deliver .. => .nothing

/-- An ask on a batch that does not exist does nothing. -/
theorem parties_none (E : Engine Q R N r σ) {x : Ask N r} {b : ℕ} (hx : askAt x = some b) {st : State N r}
    (h : st[b]? = none) (e : σ) : parties up Γ E (.inr x) (st, e) = pure (noReply x, (st, e)) := by
  have hf : ∀ a, find st b a = none := fun a => by unfold find; rw [h]; rfl
  cases x <;> cases hx <;> simp only [parties, h, hf] <;> rfl
end None

section Hosts
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- `hloc` of `stepOK_of_batch`, for every ask at batch `b`. -/
theorem hostO_local {x : Ask N r} {b : ℕ} (hx : askAt x = some b) (z : State N r × (Hidden × Opened)) {B : Batch N r}
    (hb : z.1[b]? = some B) (S : State N r) (B' : Batch N r) (hl : S.length = z.1.length) :
    hostO H expandA Γ sh s₁ (.inr x) (S.set b B', z.2) = (hostO H expandA Γ sh s₁ (.inr x) (z.1.set b B', z.2)).map
      fun q => (q.1, (S.set b (q.2.1[b]?.getD B'), q.2.2)) := by
  have hbl : b < z.1.length := (List.getElem?_eq_some_iff.1 hb).1
  have e := parties_local (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ (oEngine Γ Γ.a.2 sh s₁) hx
    (st := z.1.set b B') (st' := S.set b B') (B := B') (List.getElem?_set_self hbl)
    (List.getElem?_set_self (hl ▸ hbl)) z.2
  refine (congrArg LowerBounds.Exact.law e).trans ((LowerBounds.Exact.law_map _ _).trans ?_)
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  simp only [graft, List.set_set]

/-- `hlocH` of `stepOK_of_batch`, for every ask at batch `b`. -/
theorem hostH_local {x : Ask N r} {b : ℕ} (hx : askAt x = some b) (z : State N r × (Hidden × Opened)) {B : Batch N r}
    (hb : z.1[b]? = some B) : ∀ q ∈ (hostH H expandA Γ sh s₁ (.inr x) z).support, q.2.1.length = z.1.length ∧
      (∀ b', b' ≠ b → q.2.1[b']? = z.1[b']?) ∧ ∀ b', b' ≠ b → ∀ a, q.2.2.1 (b', a) = z.2.1 (b', a) := fun v hv => by
  have h1 := leaves_law' (parties_others (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ
    (hEngine Γ Γ.a.2 sh s₁) hx hb z.2) v hv
  have h2 := leaves_law' (parties_engine (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ
    (hEngine Γ Γ.a.2 sh s₁) hx (RowsBut b) (fun _ _ _ _ => rfl)
    (fun _ _ _ h h' b' hb' a => (h' b' hb' a).trans (h b' hb' a)) (h_prepare_rows Γ Γ.a.2 sh s₁ b)
    (fun a B t j row msg c e => leaves_mono'' (h_send_rows Γ Γ.a.2 sh s₁ (b, a) B t j row msg c e)
      fun v h _ _ _ => by rw [h]) z.1 z.2) v hv
  exact ⟨h1.1, h1.2, h2⟩

theorem kappa1_mem {z w : State N r × (Hidden × Opened)} (hw : w ∈ (kappa1 Γ sh z).support) :
    w.1.length = z.1.length ∧ w.2 = z.2 := by
  unfold kappa1 at hw
  rw [PMF.support_map] at hw
  obtain ⟨st, hst, rfl⟩ := hw
  exact ⟨by rw [mapM_length st hst, List.length_zipIdx], rfl⟩

/-- **The shared step of an ask at batch `b`** follows from the shared step at that batch, if it exists. -/
theorem stepOK_of_at {x : Ask N r} {b : ℕ} (hx : askAt x = some b) (z : State N r × (Hidden × Opened))
    (hbat : ∀ B, z.1[b]? = some B → BatchOK1 H expandA Γ sh s₁ (.inr x) z b B) :
    StepOK1 H expandA Γ sh s₁ (.inr x) z := by
  cases hb : z.1[b]? with
  | some B =>
    exact stepOK_of_batch H expandA Γ sh s₁ _ z hb (hostO_local H expandA Γ sh s₁ hx z hb)
      (hostH_local H expandA Γ sh s₁ hx z hb) (hbat B hb)
  | none =>
    have eH : hostH H expandA Γ sh s₁ (.inr x) z = PMF.pure (noReply x, z) :=
      (congrArg LowerBounds.Exact.law (parties_none (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ
        (hEngine Γ Γ.a.2 sh s₁) hx hb z.2)).trans (LowerBounds.Exact.law_pure _)
    unfold StepOK1
    rw [eH, PMF.pure_bind]
    refine bind_congr_supp _ fun w hw => ?_
    have hw' : w.1[b]? = none := by
      rw [List.getElem?_eq_none_iff, (kappa1_mem Γ sh hw).1]; exact List.getElem?_eq_none_iff.1 hb
    exact (congrArg LowerBounds.Exact.law (parties_none (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ
      (oEngine Γ Γ.a.2 sh s₁) hx hw' w.2)).trans (LowerBounds.Exact.law_pure _)

/-- The plain world answers no call, so its calls share their step. -/
theorem stepOK_inl (y : (W H expandA).Q) (z : State N r × (Hidden × Opened)) :
    StepOK1 H expandA Γ sh s₁ (.inl y) z := Empty.elim y
end Hosts

end GyreHelped.Blame
