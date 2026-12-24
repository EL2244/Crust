import MoulinTables.Proof.Two.Wire.Locks.Late.Left
import Common.Tools.Ring

/-! # The common board keeps the rules of the small hosts -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Late
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {B : Board R} {S : Side R} {J : Job R} {j : p.Party} {v : View p}
  {ρ : Record p}

theorem Obeys.bind {T : α → Record p → Prop} {U : β → Record p → Prop} {x : Core R α} {f : α → Core R β} (h : Obeys T x ρ)
    (h' : ∀ a ρ, T a ρ → Obeys U (f a) ρ) : Obeys U (x >>= f) ρ := by
  induction x generalizing ρ with
  | ret a => exact h' a ρ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => cases z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Obeys.map {T : α → Record p → Prop} {U : β → Record p → Prop} {x : Core R α} {f : α → β} (h : Obeys T x ρ) (h' : ∀ a ρ, T a ρ → U (f a) ρ) :
    Obeys U (f <$> x) ρ := h.bind (f := fun a => pure (f a)) h'
theorem obeys_pure {T : α → Record p → Prop} {a : α} (h : T a ρ) : Obeys T (pure a : Core R α) ρ := h
theorem obeys_up {I : α → Prop} {x : Code R α} (h : Reads (¬ Ours ·) x) (l : Leaves I x) : Obeys (fun a ρ' => I a ∧ ρ' = ρ) (up x) ρ := by
  induction x with
  | ret a => exact ⟨l, rfl⟩
  | draw _ k ih => exact fun b => ih b (h b) (l b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem obeys_cell {c : Slot R} (h : ¬ Ours c) : Obeys (fun _ ρ' => ρ' = ρ) (up (cell c)) ρ := ⟨h, fun _ => rfl⟩
theorem obeys_small {t : Tiny p} (h : ρ.Allows t) : Obeys (fun _ ρ' => ρ' = ρ.note t) (small (R := R) t) ρ := ⟨h, fun _ => rfl⟩
theorem obeys_sends {n : ℕ} (y : Fin n → Pos p) (inj : Injective y) (P : Fin n → Prop) (r : Fin n → V5) (c : Fin n → Prop)
    (h : ∀ i, P i → ρ.Allows (.send (y i) (r i) (c i))) :
    Obeys (fun _ ρ' => ρ'.locked = ρ.locked ∧ ρ'.pointed = ρ.pointed ∧ ρ'.passed = ρ.passed ∧ (∀ i, P i → ρ'.sent (y i) = some (r i, c i)) ∧
      ∀ z, (∀ i, P i → y i ≠ z) → ρ'.sent z = ρ.sent z) (each n fun i => if P i then small (R := R) (.send (y i) (r i) (c i)) else pure 0) ρ := by
  induction n generalizing ρ with
  | zero => exact ⟨rfl, rfl, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    rw [each_succ]
    have one : Obeys (fun _ ρ' => ρ'.locked = ρ.locked ∧ ρ'.pointed = ρ.pointed ∧ ρ'.passed = ρ.passed ∧ (P 0 → ρ'.sent (y 0) = some (r 0, c 0)) ∧
        ∀ z, (P 0 → y 0 ≠ z) → ρ'.sent z = ρ.sent z) (if P 0 then small (R := R) (.send (y 0) (r 0) (c 0)) else pure 0) ρ := by
      split_ifs with e
      · exact ⟨h 0 e, fun _ => ⟨rfl, rfl, rfl, fun _ => update_self .., fun z hz => update_of_ne (hz e).symm _ _⟩⟩
      · exact ⟨rfl, rfl, rfl, (absurd · e), fun _ _ => rfl⟩
    have ne (i : Fin n) : y 0 ≠ y i.succ := fun e => Fin.succ_ne_zero i (inj e).symm
    refine one.bind fun _ ρ₁ ⟨a₁, a₂, a₃, a₄, a₅⟩ => (ih (fun i => y i.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) (fun i => P i.succ)
      (fun i => r i.succ) (fun i => c i.succ) fun i e => ?_).bind fun _ ρ₂ ⟨b₁, b₂, b₃, b₄, b₅⟩ => ?_
    · have := h _ e
      exact ⟨(a₅ _ fun _ => ne i).trans this.1, a₁ ▸ this.2.1, a₂ ▸ this.2.2⟩
    · refine ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, fun i e => ?_, fun z hz => (b₅ z fun i => hz i.succ).trans (a₅ z (hz 0))⟩
      cases i using Fin.cases with
      | zero => exact (b₅ _ fun i _ => (ne i).symm).trans (a₄ e)
      | succ i => exact b₄ i e
theorem obeys_passes (L : List (Pos p × V5)) (h : ∀ y ∈ L, ρ.Allows (.pass y.1 y.2)) :
    Obeys (fun _ ρ' => ρ'.sent = ρ.sent ∧ ρ'.locked = ρ.locked ∧ ρ'.pointed = ρ.pointed ∧ ρ.passed ⊆ ρ'.passed ∧ ∀ y ∈ L, y.1 ∈ ρ'.passed)
      (L.forM fun y => (fun _ => ()) <$> small (R := R) (.pass y.1 y.2)) ρ := by
  induction L generalizing ρ with
  | nil => exact ⟨rfl, rfl, rfl, le_rfl, nofun⟩
  | cons y L ih =>
    refine ⟨h y List.mem_cons_self, fun _ => ?_⟩
    have := (ih (ρ := ρ.note (.pass y.1 y.2)) fun z hz => h z (List.mem_cons_of_mem _ hz)).map (f := id)
      (U := fun _ ρ' => ρ'.sent = ρ.sent ∧ ρ'.locked = ρ.locked ∧ ρ'.pointed = ρ.pointed ∧ ρ.passed ⊆ ρ'.passed ∧ ∀ z ∈ y :: L, z.1 ∈ ρ'.passed)
      fun _ ρ' ⟨a, b, c, d, e⟩ => ⟨a, b, c, (Set.subset_insert _ _).trans d, List.forall_mem_cons.2 ⟨d (Set.mem_insert _ _), e⟩⟩
    rwa [id_map] at this

theorem mem_passes {σ : Setting R} {M : Notes R} {l : Label p} {y : Pos p × V5} : y ∈ passesOf C' σ M l ↔ l = .step y.1.1 ∧
    y.1.2.2 ∈ y.1.1.list.signers \ C' ∧ ∃ x z, M.answers y.1.1 y.1.2.1 = some (x, some z) ∧ y.2 = σ.response C' y.1.1 { μ := fun _ => z } y.1.2.1 y.1.2.2 := by
  obtain ⟨⟨w, i, k⟩, r⟩ := y
  cases l with
  | commit | list => simp [passesOf]
  | step v =>
    simp only [passesOf, passList, List.mem_flatMap, List.mem_finRange, true_and, Label.step.injEq]
    constructor
    · rintro ⟨n, hn⟩
      rcases e : M.answers v n with _ | ⟨x, _ | z⟩ <;> simp only [e, Option.bind_none, Option.bind_some, Option.elim_none, Option.elim_some, List.not_mem_nil] at hn
      obtain ⟨g, hg, q⟩ := List.mem_map.1 hn
      cases q; exact ⟨rfl, mem_toList.1 hg, x, z, e, rfl⟩
    · rintro ⟨rfl, hk, x, z, e, rfl⟩
      exact ⟨i, by rw [e]; exact List.mem_map.2 ⟨k, mem_toList.2 hk, rfl⟩⟩
theorem response_pass {i : ℕ} {z : V5} (h : J.answer v i = some z) (k : p.Party) :
    J.setting.response C' v { μ := fun _ => z } i k = J.setting.response C' v J.values i k := by
  unfold Job.answer at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  funext t
  simp only [Setting.response, response]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun n _ => ?_)
  have e (x : V5) : (fun l => R.ptsQ.fill (R.lanes.x s) C' (x l) (J.setting.key.s₁ s · l) k) =
      R.ptsQ.phi (R.lanes.x s) C' (R.ptsQ.x k) • x + fun l => R.ptsQ.fill (R.lanes.x s) C' 0 (J.setting.key.s₁ s · l) k := by
    funext l; simp only [Points.fill, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e J.values.s₁, scale_add, scale_smul]
  simp only [Points.fill, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
/-- A pass at the last message. -/
theorem pass_iff {l : Label p} {y : Pos p × V5} : y ∈ passesOf C' J.setting (opening C J B.toNotes j l) l ↔ l = .step y.1.1 ∧
    y.1.2.2 ∈ y.1.1.list.signers \ C' ∧ J.Opens C B.toNotes j y.1.1 y.1.2.1 ∧ J.Passes y.1.1 y.1.2.1 ∧
      y.2 = J.setting.response C' y.1.1 J.values y.1.2.1 y.1.2.2 := by
  rw [mem_passes]
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  rw [opening_answers, if_pos e]
  constructor
  · rintro ⟨x, z, a, b⟩
    split_ifs at a with o
    have := (Prod.mk.inj (Option.some.inj a)).2
    exact ⟨o, answer_isSome.1 (by rw [this]; rfl), b.trans (response_pass this _)⟩
  · rintro ⟨o, a, b⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (answer_isSome.2 a)
    exact ⟨_, z, by rw [if_pos o, hz], b.trans (response_pass hz _).symm⟩

variable (C C') in
structure Link (B : Board R) (S : Side R) (ρ : Record p) : Prop where
  inv : Inv C B S
  sent : ∀ v i j r c, ρ.sent (v, i, j) = some (r, c) → j ∈ B.who (.step v) ∧ Released v i ∧
    (∀ J, B.jobs (.step v) = some J → r = J.setting.response C' v J.values i j) ∧
    (¬ c → tieKey R C' (attemptAt v i) j true ∈ S.opened ∧ ¬ ∃ J, Answered C B v J i)
  all : ∀ v (i : Fin 16) j, j ∉ C' → j ∈ B.who (.step v) → Released v i → ρ.sent (v, i, j) ≠ none
  locked : ∀ v i j, (v, i, j) ∈ ρ.locked → tieKey R C' (attemptAt v i) j true ∈ S.opened
  pointed : ∀ v i j, (v, i, j) ∈ ρ.pointed → chainKeys R C' v i j ⊆ S.opened
  passed : ∀ v J (i : Fin 16) j, Answered C B v J i → J.Passes v i → j ∈ v.list.signers \ C' → (v, i, j) ∈ ρ.passed
theorem Link.log (h : Link C C' B S ρ) (l) : Link C C' B { S with log := l } ρ := { h with inv := h.inv.side rfl rfl }
theorem Link.both (h : Link C C' B S ρ) {i : Fin 16} {r c} (e : ρ.sent (v, i, j) = some (r, c)) (hj : j ∉ C') (o : chainKeys R C' v i j ⊆ S.opened)
    (o' : tieKey R C' (attemptAt v i) j true ∈ S.opened) : (∃ J, Answered C B v J i) ∧ (v, i, j) ∈ ρ.passed := by
  obtain ⟨w, rel, -⟩ := h.sent _ _ _ _ _ e
  obtain ⟨J, a, -⟩ := h.inv.at w
  obtain ⟨x, y⟩ := h.inv.both_open a rel o o'
  exact ⟨⟨J, x⟩, h.passed _ J _ _ x y (mem_sdiff.2 ⟨(mem_sdiff.1 (a.facts h.inv).2.1).1, hj⟩)⟩
theorem obeys_hash (h : Link C C' B S ρ) (z : Hash R) : Obeys (fun r ρ' => Link C C' B r.2 ρ') (hashT C C' ω z S) ρ := by
  have plain {γ : Type} (f : z.Val → γ) {U : γ → Record p → Prop} (e : ∀ a, U (f a) ρ) : Obeys U (f <$> up (cell (.plain z))) ρ :=
    (obeys_cell id).map fun a _ q => q ▸ e a
  unfold hashT
  by_cases c : (spotOf z).Mine R C' ∧ Shaped z
  swap
  · rw [if_neg c]; exact plain _ fun _ => h
  rw [if_pos c]
  cases e : (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
  | some g => exact plain _ fun _ => h.log _
  | none =>
    have o (g) (m : g ∈ guesses C' z) : g.1 ∈ S.opened := by simpa using List.find?_eq_none.1 e g m
    dsimp only
    split_ifs
    swap
    · exact plain _ fun _ => h
    refine Obeys.map (T := fun _ ρ' => Link C C' B S ρ') (Obeys.map (T := fun _ ρ' => Link C C' B S ρ') ?_ fun _ _ => id) fun _ _ => id
    cases z with
    | body v i j k =>
      have o' : chainKeys R C' v i j ⊆ S.opened := fun x hx => let ⟨g, m, q⟩ := (guesses_keys c.2 x).2 hx; q ▸ o g m
      refine (obeys_cell id).bind fun _ _ q => q ▸ (obeys_small (t := .point (v, i, j)) fun r d s => ?_).bind fun _ _ q => q ▸ obeys_pure ?_
      · refine ⟨by_contra fun n => ((h.sent _ _ _ _ _ s).2.2.2 n).2 (h.both s c.1 o' ((h.sent _ _ _ _ _ s).2.2.2 n).1).1, ?_⟩
        exact or_iff_not_imp_right.2 fun n => (h.both s c.1 o' (h.locked _ _ _ (not_not.1 n))).2
      · exact { h with pointed := fun _ _ _ m => m.elim (fun q => by cases q; exact o') (h.pointed _ _ _) }
    | lock v i j k =>
      have o' : tieKey R C' (attemptAt v i) j true ∈ S.opened := tieGuess_key (C' := C') true k ▸ o _ (List.mem_singleton_self _)
      exact ⟨fun r s => or_iff_not_imp_right.2 fun n => (h.both s c.1 (h.pointed _ _ _ (not_not.1 n)) o').2,
        fun _ => { h with locked := fun _ _ _ m => m.elim (fun q => by cases q; exact o') (h.locked _ _ _) }⟩
    | _ => exact ⟨id, fun _ => h⟩
theorem away_terms (v : View p) (j : p.Party) : Reads (¬ Ours ·) (readTerms (R := R) v j) :=
  reads_each fun i => by split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
/-- The record after the dress of a message. -/
def Dressed (C' : Finset p.Party) (J : Job R) (S : Side R) (j : p.Party) (l : Label p) (ρ ρ' : Record p) : Prop :=
  ρ'.locked = ρ.locked ∧ ρ'.pointed = ρ.pointed ∧ ρ'.passed = ρ.passed ∧ (∀ v (i : Fin 16), l = .step v → j ∉ C' → Released v i →
    ρ'.sent (v, i, j) = some (J.setting.response C' v J.values i j, tieKey R C' (attemptAt v i) j true ∉ S.opened)) ∧
  ∀ v (i : Fin 16) k, ¬ (l = .step v ∧ j ∉ C' ∧ Released v i ∧ k = j) → ρ'.sent (v, i, k) = ρ.sent (v, i, k)
theorem obeys_dress (h : Link C C' B S ρ) {l : Label p} (a : B.Allows C (.send j l J)) (m) :
    Obeys (fun _ ρ' => Dressed C' J S j l ρ ρ') (dressT C C' ω J (S.naming J l) j l m) ρ := by
  by_cases c : ∀ v, l = .step v → j ∈ C'
  · rw [dressT_plain _ _ _ _ _ c]
    exact (obeys_up (away_dress _ _ _ _ _ c) (leaves_any _)).map fun _ _ q => q.2 ▸ ⟨rfl, rfl, rfl, fun v _ e n => absurd (c v e) n, fun _ _ _ _ => rfl⟩
  obtain ⟨v, rfl, hj⟩ : ∃ v, l = .step v ∧ j ∉ C' := by simpa using c
  simp only [dressT, if_neg hj, (naming_facts h.inv a).1]
  refine (obeys_up (away_terms v j) (leaves_any _)).bind fun τ _ q => ?_
  rw [q.2]
  refine (obeys_sends (fun i => (v, i, j)) (fun _ _ e => by cases e; rfl) _ _ _ fun i r => ⟨?_, fun n m => n (h.locked _ _ _ m), fun n m => ?_⟩).bind
    fun _ _ ⟨a₁, a₂, a₃, a₄, a₅⟩ => ⟨a₁, a₂, a₃, fun _ i e _ r => by cases e; exact a₄ i r, fun w i k n => a₅ _ fun _ r e => n (by cases e; exact ⟨rfl, hj, r, rfl⟩)⟩
  · rcases e : ρ.sent (v, i, j) with _ | ⟨r, c⟩
    exacts [rfl, absurd (h.sent _ _ _ _ _ e).1 a.2.1]
  · exact not_complete a (h.inv.formed a).2.1 (h.inv.both_open (.inr a) r (h.pointed _ _ _ m) (not_not.1 n)).1.1
theorem obeys_send (hC : C ⊆ C') (h : Link C C' B S ρ) {l : Label p} (a : B.Allows C (.send j l J)) :
    Obeys (fun r ρ' => Link C C' r.2.1 r.2.2 ρ') (sendT C C' ω j l J B S) ρ := by
  refine fun u => (obeys_dress h a _).bind fun out ρ₁ ⟨d₁, d₂, d₃, d₄, d₅⟩ => ?_
  refine (obeys_up (away_unlocks _ _ l _) (leaves_via (unlocks_leave early h.inv a _ 0) _)).bind fun M _ ⟨⟨hM, _⟩, q⟩ => ?_
  subst q
  have shut {v} {i : Fin 16} (e : l = .step v) (o : J.Opens C B.toNotes j v i) (k) : tieKey R C' (attemptAt v i) k true ∉ S.opened :=
    h.inv.shut_before (e ▸ a) o (x := 0) (tie_shown.2 ⟨rfl, rfl⟩)
  refine (obeys_passes _ ?_).bind fun _ ρ₂ ⟨e₁, e₂, e₃, e₄, e₅⟩ => obeys_pure ?_
  · rintro ⟨⟨v, i, k⟩, r⟩ m
    obtain ⟨rfl, hk, o, -, e⟩ := pass_iff.1 m
    dsimp only at hk o e ⊢
    subst e
    refine ⟨?_, fun n => shut rfl o k (h.locked _ _ _ (d₁ ▸ n))⟩
    by_cases e : k = j
    · subst e; rw [d₄ v i rfl (mem_sdiff.1 hk).2 o.1, eq_true (shut rfl o k)]
    · have w : k ∈ B.who (.step v) := o.2.1 (mem_erase.2 ⟨e, mem_sdiff.2 ⟨(mem_sdiff.1 hk).1, fun x => (mem_sdiff.1 hk).2 (hC x)⟩⟩)
      rw [d₅ _ _ _ fun x => e x.2.2.2]
      obtain ⟨⟨r, c⟩, s⟩ := Option.ne_none_iff_exists'.1 (h.all v i k (mem_sdiff.1 hk).2 w o.1)
      obtain ⟨-, -, x₁, x₂⟩ := h.sent _ _ _ _ _ s
      have job : B.jobs (.step v) = some J := (h.inv.same_job a w).elim (·.2) fun b => absurd w b.2.1
      rw [s, x₁ J job, eq_true (by_contra fun n => shut rfl o k (x₂ n).1 : c)]
  · obtain ⟨c₁, -⟩ := h.inv.closing a hM
    have mono : S.opened ⊆ ((S.naming J l).closing C J M l).opened := c₁ ▸ Set.subset_union_left
    have who (k l') : k ∈ (B.note C M j l J).who l' ↔ k ∈ B.who l' ∨ (l' = l ∧ k = j) := by
      rw [show (B.note C M j l J).who = M.who by cases l <;> rfl, hM.who]
      by_cases e : l' = l
      · subst e; simp [or_comm]
      · simp [e]
    have jobs : (B.note C M j l J).jobs = update B.jobs l (some J) := by cases l <;> rfl
    have ans {v I} {i : Fin 16} (x : Answered C (B.note C M j l J) v I i) : Answered C B v I i ∨ l = .step v ∧ I = J ∧ J.Opens C B.toNotes j v i :=
      ((complete_iff a hM.who v I).1 x.1).elim (fun y => .inl ⟨y, x.2⟩) fun y => .inr ⟨y.1, y.2.1, x.2.1, y.2.2, y.2.1 ▸ x.2.2⟩
    refine ⟨h.inv.send a hM, fun v i k r c s => ?_, fun v i k hk w r => ?_, fun v i k m => mono (h.locked _ _ _ (d₁ ▸ e₂ ▸ m)),
      fun v i k m => (h.pointed _ _ _ (d₂ ▸ e₃ ▸ m)).trans mono, fun v I i k x y hk => ?_⟩
    · rw [e₁] at s
      by_cases n : l = .step v ∧ j ∉ C' ∧ Released v i ∧ k = j
      · obtain ⟨rfl, hj, rel, rfl⟩ := n
        rw [d₄ v i rfl hj rel] at s
        cases s
        refine ⟨(who _ _).2 (.inr ⟨rfl, rfl⟩), rel, fun I e => ?_, fun n => ⟨mono (not_not.1 n), fun ⟨I, x⟩ => (ans x).elim (fun y => ?_) fun y => ?_⟩⟩
        · rw [jobs, update_self] at e; cases e; rfl
        · exact not_complete a (h.inv.formed a).2.1 y.1
        · exact n (shut rfl y.2.2 _)
      · rw [d₅ _ _ _ n] at s
        obtain ⟨w, rel, x₁, x₂⟩ := h.sent _ _ _ _ _ s
        refine ⟨(who _ _).2 (.inl w), rel, fun I e => x₁ I ?_, fun n => ⟨mono (x₂ n).1, fun ⟨I, x⟩ => (ans x).elim (fun y => (x₂ n).2 ⟨I, y⟩) fun y => ?_⟩⟩
        · rw [jobs] at e
          by_cases q : Label.step v = l
          · subst q; rw [update_self] at e; cases e
            exact (h.inv.same_job a w).elim (·.2) fun b => absurd w b.2.1
          · rwa [update_of_ne q] at e
        · exact shut y.1 y.2.2 _ (x₂ n).1
    · rw [e₁]
      by_cases n : l = .step v ∧ j ∉ C' ∧ Released v i ∧ k = j
      · obtain ⟨rfl, hj, rel, rfl⟩ := n
        rw [d₄ v i rfl hj rel]; nofun
      · rw [d₅ _ _ _ n]
        exact h.all v i k hk (((who _ _).1 w).resolve_right fun y => n ⟨y.1.symm, y.2 ▸ hk, r, y.2⟩) r
    · rcases ans x with x | ⟨rfl, rfl, o⟩
      · exact e₄ (d₃ ▸ h.passed _ _ _ _ x y hk)
      · exact e₅ ((v, i, k), I.setting.response C' v I.values i k) (pass_iff.2 ⟨rfl, hk, o, y, rfl⟩)
theorem obeys_core (hC : C ⊆ C') (h : Link C C' B S ρ) (x : Post R) : Obeys (fun r ρ' => Link C C' r.2.1 r.2.2 ρ') (core C C' ω x (B, S)) ρ := by
  unfold core
  split_ifs with c
  swap
  · exact { h with inv := h.inv.breaks }
  cases x with
  | hash z =>
    dsimp only
    cases (if IsLock z then none else B.set z) with
    | none => exact (obeys_hash h z).map fun _ _ => id
    | some y => exact h
  | send j l J => exact obeys_send hC h c.1
  | «show» j a k =>
    dsimp only
    rw [full_show c]
    by_cases e : j ∈ C'
    · rw [if_pos e]; exact h
    · rw [if_neg e]
      show Link _ _ B (testC C C' ω a j k S).2 _
      unfold testC; split_ifs <;> first | exact h | exact h.log _
theorem obeys_run (hC : C ⊆ C') (D : Env R) (h : Link C C' B S ρ) : Obeys (fun _ _ => True) (D.serve (core C C' ω) (B, S)) ρ := by
  induction D generalizing B S ρ with
  | ret => trivial
  | draw l k ih => exact fun b => ih b h
  | ask x k ih => exact (obeys_core hC h x).bind fun r _ e => ih r.1 e
theorem middle_le (hC : C ⊆ C') : (rigOf C C' ω (left false)).Le C' ω (rigOf C C' ω (right false)) := fun D => by
  have o : Obeys (fun _ _ => True) (D.serve (core C C' ω) ({}, {})) {} := obeys_run hC D ⟨Inv.start, nofun, nofun, nofun, nofun, fun _ _ _ _ x => nomatch x.1.1⟩
  have e (h : Small R) (F : Prop × Board R × Side R → ENNReal) : mean ((rigOf C C' ω h).law D) (fun r => F (r.1, r.2.1.1)) =
      mean (lawWith (ro Slot.law) ((D.serve (core C C' ω) ({}, {})).serve (atop h) fun _ => none) fun _ => none) fun r => F r.1.1 := by
    rw [serve_serve_pair, lawWith_map, mean_map, mean_lawWith_serve]; rfl
  exact ⟨(e _ fun r => ind (r.1 ∨ r.2.1.broken)).le.trans ((tiny _ o (fun r => ind (r.1 ∨ r.2.1.broken)) fun _ => ind_le_one _).trans (e _ fun r => ind (r.1 ∨ r.2.1.broken)).ge),
    (e _ fun r => ind (Bad C' ω r.2.2.log)).le.trans ((tiny _ o (fun r => ind (Bad C' ω r.2.2.log)) fun _ => ind_le_one _).trans
      (e _ fun r => ind (Bad C' ω r.2.2.log)).ge)⟩

end MoulinTables.Two.Wire.Locks.Late
