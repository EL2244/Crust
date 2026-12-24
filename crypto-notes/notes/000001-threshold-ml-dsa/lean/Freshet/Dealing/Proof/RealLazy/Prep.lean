import Freshet.Dealing.Proof.RealLazy.PrepKeep
/-! # The draws before a step leave drawn what it reads (`PrepStep`) -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type} {A : Mat} {W : Fin G.U → Party G → Rec G} {T : Tb G}
/-- From related tables and a state that meets `P`, each run of `m` keeps the relation, advances the state, and ends with
`Q`. -/
def Keep (A : Mat) (W : Fin G.U → Party G → Rec G) (T : Tb G) (P : LState G → Prop) (m : LM G α)
    (Q : α → LState G → Prop) : Prop :=
  ∀ t : ET G, RelE A W T t → P t.1 → ∀ r ∈ (run m t).support, RelE A W T r.2 ∧ Adv t.1 r.2.1 ∧ Q r.1 r.2.1
/-- A property that later draws keep. -/
def Lasts (P : LState G → Prop) : Prop := ∀ st st', Adv st st' → P st → P st'
variable {P P' : LState G → Prop}
theorem Lasts.and (h : Lasts P) (h' : Lasts P') : Lasts fun st => P st ∧ P' st :=
  fun st st' a e => ⟨h st st' a e.1, h' st st' a e.2⟩
theorem Lasts.all {ι : Sort _} {P : ι → LState G → Prop} (h : ∀ i, Lasts (P i)) : Lasts fun st => ∀ i, P i st :=
  fun st st' a e i => h i st st' a (e i)
theorem lasts_true : Lasts fun _ : LState G => True := fun _ _ _ _ => trivial
theorem lasts_adv (st0 : LState G) : Lasts (Adv st0) := fun _ _ a e => e.trans a
theorem lasts_lotIn (κ e) : Lasts fun st : LState G => LotIn st κ e :=
  fun _ _ a h hs => a.lots _ _ _ (h (a.sent ▸ hs))
theorem lasts_masterIn (κ i) : Lasts fun st : LState G => MasterIn st κ i :=
  fun _ _ a h hs => a.masters _ _ (h (a.sent ▸ hs))
theorem lasts_rowIn (κ i) : Lasts fun st : LState G => st.sent κ i ≠ none → st.rows κ i ≠ none :=
  fun _ _ a h hs => a.rows _ _ (h (a.sent ▸ hs))
/-- A property that holds if a property of the preparation's state does. -/
theorem Lasts.of_s (h : Lasts P) (c : State G → Prop) : Lasts fun st => c st.s → P st :=
  fun st st' a e hc => h st st' a (e (a.s ▸ hc))

theorem Keep.pure {a : α} {Q : α → LState G → Prop} (h : ∀ t : ET G, RelE A W T t → P t.1 → Q a t.1) :
    Keep A W T P (pure a) Q := fun t ht hp r hr => by
  rw [mem_run_pure.1 hr]; exact ⟨ht, Adv.refl _, h t ht hp⟩
theorem Keep.mono {m : LM G α} {Q Q' : α → LState G → Prop} (h : Keep A W T P m Q) (hP : ∀ st, P' st → P st)
    (hL : Lasts P') (hQ : ∀ a st, P' st → Q a st → Q' a st) : Keep A W T P' m Q' := fun t ht hp r hr =>
  have e := h t ht (hP _ hp) r hr
  ⟨e.1, e.2.1, hQ _ _ (hL _ _ e.2.1 hp) e.2.2⟩
theorem Keep.bind {m : LM G α} {f : α → LM G β} {Q : α → LState G → Prop} {Q' : β → LState G → Prop}
    (h : Keep A W T P m Q) (hL : Lasts P) (h' : ∀ a, Keep A W T (fun st => P st ∧ Q a st) (f a) Q') :
    Keep A W T P (m >>= f) Q' := fun t ht hp r hr => by
  obtain ⟨x, hx, hr'⟩ := mem_run_bind.1 hr
  have e := h t ht hp x hx
  have e' := h' x.1 x.2 e.1 ⟨hL _ _ e.2.1 hp, e.2.2⟩ r hr'
  exact ⟨e'.1, e.2.1.trans e'.2.1, e'.2.2⟩
theorem Keep.get_bind {f : LState G → LM G β} {Q : β → LState G → Prop}
    (h : ∀ st0, P st0 → Keep A W T (Adv st0) (f st0) Q) : Keep A W T P (get >>= f) Q := fun t ht hp r hr =>
  h t.1 hp t ht (Adv.refl _) r (by rwa [run_get_bind] at hr)
theorem Keep.forM {ι : Type} {f : ι → LM G Unit} {Q : ι → LState G → Prop} (hL : Lasts P) (hQ : ∀ i, Lasts (Q i))
    (h : ∀ i, Keep A W T P (f i) fun _ => Q i) (L : List ι) : Keep A W T P (L.forM f) fun _ st => ∀ i ∈ L, Q i st := by
  induction L with
  | nil => exact Keep.pure fun _ _ _ i hi => by cases hi
  | cons b L ih =>
    rw [forM_cons']
    refine (h b).bind hL fun _ => ih.mono (fun _ e => e.1) (hL.and (hQ b)) fun _ st e e' i hi => ?_
    rcases List.mem_cons.1 hi with rfl | hi'
    · exact e.2
    · exact e' i hi'
theorem Keep.foldlM {ι : Type} {f : α → ι → LM G α} {g : α → ι → α} (hL : Lasts P)
    (h : ∀ a i, Keep A W T P (f a i) fun v _ => v = g a i) (L : List ι) (a : α) :
    Keep A W T P (L.foldlM f a) fun v _ => v = L.foldl g a := by
  induction L generalizing a with
  | nil => exact Keep.pure fun _ _ _ => rfl
  | cons b L ih =>
    rw [List.foldlM_cons]
    exact (h a b).bind hL fun v t ht hp r hr => by
      obtain ⟨hp, rfl⟩ := hp
      exact ih (g a b) t ht hp r hr

/-! ## The draws -/
theorem RelE.unsent {t : ET G} (h : RelE A W T t) {κ i} (hi : i ∈ G.C) : t.1.sent κ i = none := by
  rcases e : t.1.sent κ i with _ | snt
  · rfl
  · exact ((h.dealt κ i snt e).1 hi).elim
theorem keep_ensureLot (κ i a) : Keep A W T P (ensureLot κ A i a) fun _ st => LotIn st κ (i, a) := fun _ ht _ _ hr =>
  have e := relX_ensureLot ht.relX hr
  ⟨e.1.relE fun _ => id, e.2, fun hs => ensureLot_in hr (e.2.sent ▸ hs)⟩
theorem keep_ensureSession (hG : G.Valid) (κ : Fin G.U) :
    Keep A W T P (ensureSession κ) fun _ st => (heldDeal st.s κ).isSome → RowsIn st κ := by
  refine Keep.get_bind fun st0 _ => ?_
  split_ifs with h
  · refine (Keep.forM (P := Adv st0) (lasts_adv st0) (lasts_rowIn κ) (fun i => ?_) _).mono (fun _ e => e) (lasts_adv st0)
      fun _ st _ e _ i => e i (List.mem_finRange i)
    split_ifs with hi
    · exact Keep.pure fun t ht _ hs => (hs (ht.unsent hi)).elim
    · exact fun t ht _ r hr => have e := relE_ensureRows hG ht hr; ⟨e.1, e.2.1, fun hs => e.2.2 (e.2.1.sent ▸ hs)⟩
  · exact Keep.pure fun t _ e h' => (h (e.s ▸ h')).elim
theorem keep_ensurePlaces (hL : Lasts P) (κ : Fin G.U) (a : Rho × Mat) {W T} (π : Plan G) (w) :
    Keep a.2 W T P (ensurePlaces κ a π w) fun _ st => ∀ i, LotIn st κ (π.place w i) := by
  refine (Keep.forM hL (fun i => lasts_lotIn κ (π.place w i)) (fun i => ?_) _).mono (fun _ e => e) hL
    fun _ st _ e i => e i (List.mem_finRange i)
  dsimp only
  split_ifs with hi
  · exact Keep.pure fun t ht _ hs => (hs (ht.unsent hi)).elim
  · exact keep_ensureLot κ _ _
theorem keep_ensureWhole (hL : Lasts P) (κ : Fin G.U) (a : Rho × Mat) {W T} (π : Plan G) (w) :
    Keep a.2 W T P (ensureWhole κ a π w) fun _ st => ∀ i, LotIn st κ (π.place w i) := by
  unfold ensureWhole
  cases firstHonest π w with
  | none => exact keep_ensurePlaces hL κ a π w
  | some i0 => exact (keep_ensureLot κ _ _).bind hL fun _ => keep_ensurePlaces (hL.and (lasts_lotIn κ _)) κ a π w
/-- The lots at the places of the keys, and of the nonces within the supply, of the held plan are drawn. -/
def KeysIn (st : LState G) (κ : Fin G.U) : Prop :=
  ∀ π, heldPlan st.s κ = some π → ∀ k i, LotIn st κ (π.place (.inl k) i)
def NoncesIn (st : LState G) (κ : Fin G.U) : Prop :=
  ∀ π, heldPlan st.s κ = some π → ∀ n : Fin G.V, n.val < π.size → ∀ i, LotIn st κ (π.place (.inr n) i)
theorem lasts_keysIn (κ) : Lasts fun st : LState G => KeysIn st κ :=
  Lasts.all fun π => (Lasts.all fun _ => Lasts.all fun _ => lasts_lotIn κ _).of_s fun s => heldPlan s κ = some π
theorem lasts_noncesIn (κ) : Lasts fun st : LState G => NoncesIn st κ :=
  Lasts.all fun π => (Lasts.all fun _ => Lasts.all fun _ => Lasts.all fun _ => lasts_lotIn κ _).of_s
    fun s => heldPlan s κ = some π
theorem lasts_session (κ) : Lasts fun st : LState G => (heldDeal st.s κ).isSome → RowsIn st κ :=
  (Lasts.all fun i => lasts_rowIn κ i).of_s fun s => (heldDeal s κ).isSome
theorem keep_ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) {W T} :
    Keep a.2 W T P (ensureKeysAll κ a) fun _ st => KeysIn st κ := by
  refine Keep.get_bind fun st0 _ => ?_
  cases h : heldPlan st0.s κ with
  | none => exact Keep.pure fun t _ e π hπ => by rw [e.s, h] at hπ; cases hπ
  | some π =>
    refine (Keep.forM (lasts_adv st0) (fun k => Lasts.all fun i => lasts_lotIn κ (π.place (.inl k) i))
      (fun k => keep_ensureWhole (lasts_adv st0) κ a π _) _).mono (fun _ e => e) (lasts_adv st0)
      fun _ st e e' π' hπ k => ?_
    rw [e.s, h] at hπ; cases hπ
    exact e' k (List.mem_finRange k)
theorem keep_ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) {W T} :
    Keep a.2 W T P (ensureNoncesAll κ a) fun _ st => NoncesIn st κ := by
  refine Keep.get_bind fun st0 _ => ?_
  cases h : heldPlan st0.s κ with
  | none => exact Keep.pure fun t _ e π hπ => by rw [e.s, h] at hπ; cases hπ
  | some π =>
    refine (Keep.forM (Q := fun _ _ => True) (lasts_adv st0) (fun _ => lasts_true) (fun v => ?_) _).bind (lasts_adv st0)
      fun _ => ?_
    · split_ifs
      · cases firstHonest π (.inr v) with
        | none => exact Keep.pure fun _ _ _ => trivial
        | some i0 => exact (keep_ensureLot κ _ _).mono (fun _ e => e) (lasts_adv st0) fun _ _ _ _ => trivial
      · exact Keep.pure fun _ _ _ => trivial
    · refine (Keep.forM (Q := fun (n : Fin G.V) st => n.val < π.size → ∀ i, LotIn st κ (π.place (.inr n) i))
        (lasts_adv st0) (fun n => Lasts.all fun _ => Lasts.all fun i => lasts_lotIn κ _) (fun n => ?_) _).mono
        (fun _ e => e.1) ((lasts_adv st0).and fun _ _ _ _ _ _ => trivial) fun _ st e e' π' hπ n => ?_
      · split_ifs with hn
        · exact (keep_ensurePlaces (lasts_adv st0) κ a π _).mono (fun _ e => e) (lasts_adv st0) fun _ _ _ e _ => e
        · exact Keep.pure fun _ _ _ h' => (hn h').elim
      · rw [e.1.s, h] at hπ; cases hπ
        exact e' n (List.mem_finRange n)

/-! ## The held deal and plan -/
theorem heldPlan_eq (hG : G.Valid) {s : State G} {κ l π} (hl : l ∉ G.C) (h : s.HoldsPlan κ l π) : heldPlan s κ = some π := by
  have e : ∃ π : Plan G, ∃ l, l ∉ G.C ∧ s.HoldsPlan κ l π := ⟨π, l, hl, h⟩
  unfold heldPlan
  rw [dif_pos e]
  obtain ⟨l', -, h'⟩ := Classical.choose_spec e
  rw [(agree G hG s κ l' l).2 _ _ h' h]
theorem heldDeal_isSome {s : State G} {κ l d} (hl : l ∉ G.C) (h : s.HoldsDeal κ l d) : (heldDeal s κ).isSome := by
  unfold heldDeal
  rw [dif_pos ⟨d, l, hl, h⟩]; rfl

theorem keep_prep (hG : G.Valid) (a : Rho × Mat) {W T} (κ : Fin G.U) {l : Party G} (hl : l ∉ G.C) (x : Ask G) :
    Keep a.2 W T (fun _ => True) (prep κ a l x) fun _ st => Ready st κ l x := by
  have s1 : Keep a.2 W T (fun _ => True) (ensureSession κ) _ := keep_ensureSession hG κ
  have L1 := (lasts_true (G := G)).and (lasts_session κ)
  have L2 := L1.and (lasts_keysIn κ)
  have rows : Keep a.2 W T (fun _ => True) (ensureSession κ) fun _ st => ∀ d, st.s.HoldsDeal κ l d → RowsIn st κ :=
    s1.mono (fun _ e => e) lasts_true fun _ _ _ e _ hd => e (heldDeal_isSome hl hd)
  cases x with
  | openKeys =>
    exact s1.bind lasts_true fun _ => (keep_ensureKeysAll κ a).mono (fun _ e => e) L1
      fun _ _ _ e π hπ => e π (heldPlan_eq hG hl hπ)
  | key => exact s1.bind lasts_true fun _ => (keep_ensureKeysAll κ a).mono (fun _ e => e) L1 fun _ _ _ _ => trivial
  | openMasters =>
    refine s1.bind lasts_true fun _ => (keep_ensureKeysAll κ a).bind L1 fun _ => (keep_ensureNoncesAll κ a).bind L2
      fun _ => Keep.get_bind fun st0 _ => ?_
    cases h : (st0.s.proc κ l).plan with
    | none => exact Keep.pure fun t _ e π hπ => by have := hπ.1; rw [e.s, h] at this; cases this
    | some π =>
      dsimp only
      split_ifs with hπ
      · refine (Keep.forM (Q := fun i st => i ∈ π.deal.counted → MasterIn st κ i) (lasts_adv st0)
          (fun i => Lasts.all fun _ => lasts_masterIn κ i) (fun i => ?_) _).mono (fun _ e => e) (lasts_adv st0)
          fun _ st e e' π' hπ' i hi => ?_
        · split_ifs with hi
          · exact fun t ht _ r hr =>
              have e := relE_ensureMaster (π.deal.kept l 0).pos ht hr
              ⟨e.1, e.2.1, fun _ hs => e.2.2 (e.2.1.sent ▸ hs)⟩
          · exact Keep.pure fun t ht _ hc hs => (hs (ht.unsent (by tauto))).elim
        · have := hπ'.1; rw [e.s, h] at this; cases this
          exact e' i (List.mem_finRange i) hi
      · refine Keep.pure fun t _ e π' hπ' => ?_
        have := hπ'.1; rw [e.s, h] at this; cases this
        exact (hπ (e.s ▸ hπ')).elim
  | table =>
    exact s1.bind lasts_true fun _ => (keep_ensureKeysAll κ a).bind L1 fun _ =>
      (keep_ensureNoncesAll κ a).mono (fun _ e => e) L2 fun _ _ _ _ => trivial
  | finalize =>
    exact s1.bind lasts_true fun _ => (keep_ensureKeysAll κ a).bind L1 fun _ =>
      (keep_ensureNoncesAll κ a).mono (fun _ e => e) L2 fun _ _ e e' =>
        ⟨fun _ hd => e.1.2 (heldDeal_isSome hl hd), fun π hπ =>
          ⟨e.2 π (heldPlan_eq hG hl hπ) _, e' π (heldPlan_eq hG hl hπ)⟩⟩
  | columns => exact rows
  | decode => exact rows
  | notarize => exact rows
  | _ => exact Keep.pure fun _ _ _ => trivial

/-- **The draws before a step** keep the relation of the tables and leave drawn what the step reads. -/
theorem prepStep (hG : G.Valid) : PrepStep G := fun a _ _ t κ _ x h hl r hr =>
  have e := keep_prep hG a κ hl x t h trivial r hr
  Or.inr ⟨e.1, e.2.1.s, e.2.1.sent, e.2.2⟩
end Freshet.Dealing.RealLazy
