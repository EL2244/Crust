import Nunatak.Engine.Keygen.Proof.Coupling.Fix
/-! # A step of an honest party in both games -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}
  {x : ℕ → Ctx G} {N : Party → ModPair} {T T' U U' : Table G κ Yb} {i : Party} {k : ℕ} {r r' : Run G κ Yb}

theorem Core.inbox_early (C : Core F c expandA (x k) k N T T' r r') (hi : i ≠ c) (h : (r.party i).stage ≤ 2)
    (bad : Option (Msg G κ)) (honest : Bool) : inboxOf c r' i bad honest = inboxOf c r i bad honest := by
  funext j
  simp only [inboxOf, C.early i h, h, true_or, C.sent₀ i hi _ (show (r.party i).stage - 1 < 2 by omega)]
theorem Core.expects (C : Core F c expandA (x k) k N T T' r r') (hi : i ≠ c) (h : 3 ≤ (r.party i).stage)
    (bad : Option (Msg G κ)) (honest : Bool) (js : List Party) :
    A.Expects (r'.party i) (inboxOf c r' i bad honest) js ↔ A.Expects (r.party i) (inboxOf c r i bad honest) js := by
  unfold A.Expects; rw [C.good.me, C.good'.me]
  refine forall_congr' fun j => imp_congr_right fun _ => iff_congr ?_ Iff.rfl
  by_cases e : j = third i c
  swap
  · rw [inboxOf_other _ _ _ e, inboxOf_other _ _ _ e]
  subst e
  have hs := C.sent i hi ((r.party i).stage - 1) (by omega)
  simp only [inboxOf, if_neg (third_ne hi).2.1, if_true, C.stage, (C.keyed i h).1]
  rcases e : r.sent ((r.party i).stage - 1) (third i c) i with _ | m
  · rw [e] at hs; generalize r'.sent _ (third i c) i = o at hs; cases hs; simp
  have l := C.good.sent_lt _ _ i (by rw [e]; simp)
  rw [(C.keyed _ (by omega)).1]
  rw [e] at hs; generalize r'.sent _ (third i c) i = o at hs; cases hs
  split_ifs <;> simp
/-- A party that passes the check of its input took a message of the round before from each honest sender. -/
theorem Good.of_expects (g : Good c T k r) (hi : i ≠ c) (h : 3 ≤ (r.party i).stage) {bad : Option (Msg G κ)} {honest : Bool}
    {js : List Party} (e : A.Expects (r.party i) (inboxOf c r i bad honest) js) (hj : third i c ∈ js) :
    (r.party i).stage ≤ (r.party (third i c)).stage ∧ (r.party i).sid = (r.party (third i c)).sid := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((e _ (by rw [g.me]; exact (third_ne hi).1)).2 hj)
  obtain ⟨e1, e2⟩ := inboxOf_third hi hm
  have := g.sent_lt _ _ i (by rw [e1]; simp)
  exact ⟨by omega, e2.resolve_left (by omega)⟩
theorem OutRel.shown {E : Env G} {ρ : ℕ} {out out' : Outbox G κ} (hi : i ≠ c) (h : OutRel F c expandA x E N T i ρ out out') :
    showAll c out = showAll c out' := by
  funext j
  unfold showAll
  by_cases e : j = third i c
  · subst e; have := h.honest
    generalize out (third i c) = o at *; generalize out' (third i c) = o' at *
    cases this with
    | none => rfl
    | some m =>
      obtain ⟨hd, b, b', rfl, rfl, hb⟩ := m
      simp only [Option.map_some, Keygen.shown, if_neg (third_ne hi).2.1, hb.shared.1]
  · rw [h.other j e]

variable (F c expandA x) in
/-- The results of a step that did not stop, in both games. -/
structure StepRel (k : ℕ) (N : Party → ModPair) (U U' : Table G κ Yb) (i : Party) (s : ℕ)
    (o o' : Outbox G κ × PState G κ) : Prop where
  shown : showAll c o.1 = showAll c o'.1
  early : s ≤ 1 → o.1 = o'.1 ∧ o'.2 = o.2
  keyed : s = 2 → o'.2.sid = o.2.sid ∧ o'.2.keys = o.2.keys
  sent : 2 ≤ s → Option.Rel (fun m m' => ∃ v v' a, Drawn U U' k o.2.sid v v' a ∧
    MsgRel F c expandA (x k) U k o.2.sid v v' a N s i (third i c) m m') (o.1 (third i c)) (o'.1 (third i c))
  kept : s = 9 → ∀ v v' a, Drawn U U' k o.2.sid v v' a → o.2.kept = some (idealOf c expandA a N i)

variable [Fintype Yb] [Nonempty Yb] (hE : 2 ^ 16 < Fintype.card G.E)
include hE

theorem until_shared (R : TabRel F c x T T') {z : Pt G κ} (hz : z.Shared) : Until table table (DeadT F c x)
    (fun o o' => o.1 = o'.1 ∧ TabRel F c x o.2 o'.2) (at' z) T (at' z) T' := by
  refine Until.call ?_
  have e := R.same z hz
  rcases h : T z with _ | w
  · rw [table, seen_none _ _ h, seen_none _ _ (e.symm.trans h)]
    refine Joint.of_map _ _ _ fun w hw => Or.inr ⟨rfl, R.shared hz w fun s y a ha => ?_⟩
    by_cases hy : Pt.pub (.chain s y) = z
    · subst hy; rw [update_self] at ha; cases ha; exact chain_not_node hE hw
    · rw [update_of_ne hy] at ha; exact R.node _ _ _ ha
  · rw [table, seen_some _ _ h, seen_some _ _ (e.symm.trans h)]
    exact Joint.pure (Or.inr ⟨rfl, R⟩)
theorem until_derive (R : TabRel F c x T T') (p : Party) (ss : Str32) (s : Str64) : Until table table (DeadT F c x)
    (fun o o' => o.1 = o'.1 ∧ TabRel F c x o.2 o'.2) (derive F c k p ss s) T (derive F c k p ss s) T' := by
  unfold derive; split_ifs
  · exact until_shared hE R (z := .pair k s) trivial
  · exact Until.pure ⟨rfl, R⟩

theorem until_readRec (R : TabRel F c x T T') (s : Str64) : Until table table (DeadT F c x)
    (fun o o' => TabRel F c x o.2 o'.2 ∧ ∃ a, Drawn o.2 o'.2 k s o.1 o'.1 a) (readRec false k s) T (readRec true k s) T' := by
  unfold Until readRec at'
  simp only [Bool.false_eq_true, if_false, if_true, lawWith_call_seq, lawWith_pure]
  rcases R.recs k s with f | ⟨v, v', a, d, -⟩
  · rw [table, seen_none _ _ f.left, seen_none _ _ f.right, PMF.bind_map, PMF.bind_map]
    have e : ((unif (Plain G)).bind fun v' => (seen Pt.law Pt.view (.keys k s) (update T' (.vals k s) (some v'))).bind fun r =>
        (seen Pt.law Pt.view (.key k s) r.2).bind fun r' => PMF.pure (v', r'.2)) =
        ((unif (Plain G)).bind fun v' => keyLaw.map (v', ·)).bind fun b =>
          (seen Pt.law Pt.view (.keys k s) (update T' (.vals k s) (some b.1))).bind fun r =>
            PMF.pure (b.1, update r.2 (.key k s) (some b.2)) := by
      rw [PMF.bind_bind]
      refine congrArg _ (funext fun v' => ?_)
      rw [PMF.bind_map]
      refine Eq.trans (bind_congr_support _ fun r hr => ?_) (PMF.bind_comm _ keyLaw fun (r : Unit × Table G κ Yb) a =>
        PMF.pure (v', update r.2 (.key k s) (some a)))
      obtain ⟨w, rfl, -⟩ := mem_seen _ _ hr
      rw [seen_none _ _ (by simpa using f.key), PMF.bind_map]; rfl
    refine Eq.mpr (congrArg (Joint _ _) e) (Joint.bind (recordsMatch hE F c (x k)) fun v b m => ?_)
    refine Joint.bind (Joint.indep (Rel := fun o o' => o ∈ _ ∧ o' ∈ _) _ _ fun _ h _ h' => ⟨h, h'⟩) fun o o' ⟨h, h'⟩ => ?_
    obtain ⟨w, rfl, -⟩ := mem_seen _ _ h
    obtain ⟨w', rfl, -⟩ := mem_seen _ _ h'
    refine Joint.pure (Or.inr ⟨?_, b.2, by simp [Pt.view], by simp, by simp⟩)
    have := ((R.draw f m).mark_left (z := .keys k s) trivial w).mark_right (z := .keys k s) trivial w'
    rwa [update_comm (a := Pt.key k s) (by simp)] at this
  · rw [table, seen_some _ _ d.left, seen_some _ _ d.right, PMF.pure_bind, PMF.pure_bind]
    refine Joint.bind (Joint.indep (Rel := fun o o' => o ∈ _ ∧ o' ∈ _) _ _ fun _ h _ h' => ⟨h, h'⟩) fun o o' ⟨h, h'⟩ => ?_
    have d' := d.mono (seen_extends _ _ h) (seen_extends _ _ h')
    obtain ⟨w, rfl, -⟩ := mem_seen _ _ h
    obtain ⟨w', rfl, -⟩ := mem_seen _ _ h'
    rw [seen_some _ _ d'.key, PMF.pure_bind]
    exact Joint.pure (Or.inr ⟨(R.mark_left (z := .keys k s) trivial w).mark_right (z := .keys k s) trivial w', a, d'⟩)

omit hE in
theorem stepRel_of_out {st : PState G κ} {v v' : Plain G} {a : Rho × Pair} {s : ℕ} (hi : i ≠ c) (h2 : 2 ≤ s)
    {o o' : Outbox G κ × PState G κ} (d : Drawn U U' k st.sid v v' a) (hs : o.2.sid = st.sid)
    (hk : s = 2 → o'.2.sid = o.2.sid ∧ o'.2.keys = o.2.keys) (h : OutRel F c expandA x (envAt F k st v v' a) N U i s o.1 o'.1)
    (h9 : s = 9 → o.2.kept = some (idealOf c expandA a N i)) : StepRel F c expandA x k N U U' i s o o' :=
  ⟨h.shown hi, by omega, hk, fun _ => hs ▸ optRel_mono h.honest fun _ _ m => ⟨v, v', a, d, m⟩, fun e w w' b d' => by
    rw [hs] at d'; obtain ⟨-, -, rfl⟩ := d.unique d'; exact h9 e⟩

theorem until_step₂ (R : TabRel F c x T T') (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r) (hi : i ≠ c)
    (h2 : (r.party i).stage = 2) (ib : Outbox G κ) : Until table table (DeadT F c x)
    (fun o o' => ¬ Fits c (x k) (r.after i 2 o.1) ∨
      (TabRel F c x o.2 o'.2 ∧ Option.Rel (StepRel F c expandA x k N o.2 o'.2 i 2) o.1 o'.1))
    (step₂ F c false k r i ib) T (step₂ F c true k r' i ib) T' := by
  have D := deadT_sticky (κ := κ) F c x
  unfold step₂; dsimp only
  rw [C.early i h2.le, C.coins, C.key]
  split
  · exact Until.pure (Or.inr ⟨R, .none⟩)
  rename_i ss _
  refine (until_shared hE R (z := .pub _) trivial).bind D fun ⟨sid, T₁⟩ ⟨_, T₁'⟩ _ ⟨e, R₁⟩ => ?_
  cases e
  refine (until_derive hE R₁ ..).bind D fun ⟨k₁, T₂⟩ ⟨_, T₂'⟩ _ ⟨e, R₂⟩ => ?_
  cases e
  refine (until_derive hE R₂ ..).bind D fun ⟨k₂, T₃⟩ ⟨_, T₃'⟩ _ ⟨e, R₃⟩ => ?_
  cases e
  dsimp only
  set st := keyed (r.party i) ib sid k₁ k₂
  by_cases hf : (x k).formed i = some (st.sid, st.keys)
  swap
  · refine Joint.indep _ _ fun o ho _ _ => Or.inr (Or.inl fun f' => hf ?_)
    have : ∃ a, o.1 = some a ∧ a.2 = st := by
      refine lawWith_leaves (P := fun o : Option (Outbox G κ × PState G κ) => ∃ a, o = some a ∧ a.2 = st) ?_ _ o ho
      split_ifs with h
      · exact ⟨_, rfl, rfl⟩
      · exact leaves_bind (leaves_true _) fun v _ => leaves_via (Sure.deal (st := st) _ h) _
    obtain ⟨⟨out, _⟩, e, rfl⟩ := this
    have := f'.formed i hi
    rw [e, after_party, if_pos rfl] at this
    exact this le_rfl
  split_ifs with hr
  · exact Until.pure (Or.inr ⟨R₃, .some ⟨rfl, by omega, fun _ => ⟨rfl, rfl⟩, fun _ => .none, by omega⟩⟩)
  refine (until_readRec hE R₃ sid).bind D fun ⟨v, T₄⟩ ⟨v', T₄'⟩ _ ⟨R₄, a, d⟩ => ?_
  have hg : ∀ ρ j, st.got ρ j = none := fun ρ j => by
    by_contra h; have := C.good.got_lt i ρ j h; omega
  have t : Twin F c expandA x (envAt F k st v v' a) N T₄ i st (valsAt F c st v) st (valsAt F c st v') :=
    ⟨⟨(C.good.roles i).trans f.roles, rfl⟩, ⟨(C.good.roles i).trans f.roles, rfl⟩, C.good.me i, C.good.me i,
      fun p hp => vals_of_formed hi hf v hp, fun p hp => vals_of_formed hi hf v' hp, fun _ => rfl,
      fun ρ => by rw [hg]; exact .none, fun ρ h => absurd (hg _ _) h⟩
  refine ((JO.deal hE (T₀ := T₄) (side_of_formed hi hf) t fun e => hr ?_).out ⟨R₄, d⟩).mono_support
    fun o ho o' ho' _ ⟨j, h⟩ => Or.inr ⟨j.1, ?_⟩
  · rw [C.good.role, f.roles]; exact (Equiv.symm_apply_eq _).2 e.symm
  obtain ⟨a₁, e₁, s₁⟩ := lawWith_leaves (leaves_via (Sure.deal (st := st) _ hr) _) _ o ho
  obtain ⟨a₂, e₂, s₂⟩ := lawWith_leaves (leaves_via (Sure.deal (st := st) _ hr) _) _ o' ho'
  rw [e₁, e₂] at h ⊢
  cases h with
  | some h => exact .some (stepRel_of_out hi le_rfl j.2 (by rw [s₁]) (fun _ => by rw [s₁, s₂]; exact ⟨rfl, rfl⟩) h (by omega))

/-- The dealer of a run with a corrupt second signer stopped, or stops at this step of party `i`, in round 5. -/
def Stuck (c : Party) (r : Run G κ Yb) (i : Option Party) : Prop :=
  c = r.roles 2 ∧ (r.party (r.roles 0)).stage = 5 ∧
    ((r.party (r.roles 0)).stopped ∨ (i = some (r.roles 0) ∧ (r.party (r.roles 1)).stage ≤ 4))

theorem until_code {ext : Over} (R : TabRel F c x T T') (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r)
    (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage) (hst : ¬ (r.party i).done) (bad : Option (Msg G κ)) (honest : Bool)
    {v v' : Plain G} {a : Rho × Pair} (d : Drawn T T' k (r.party i).sid v v' a)
    (hx : 5 ≤ (r.party i).stage → ∃ ir, Set c expandA k T T' r ext ir v v' a N ∧ (Named F c r r' v v' N ∨ Stuck c r (some i)))
    (hh : r.Passed c → HoldsIn F c T k r) : Until table table (DeadT F c x)
    (fun o o' => ¬ Fits c (x k) (r.after i (r.party i).stage o.1) ∨
      (TabRel F c x o.2 o'.2 ∧ Option.Rel (StepRel F c expandA x k N o.2 o'.2 i (r.party i).stage) o.1 o'.1))
    (runCode F c k (r.party i) (A.step (r.party i) (valsAt F c (r.party i) v) (fun _ => none) expandA (inboxOf c r i bad honest))) T
    (runCode F c k (r'.party i) (A.step (r'.party i) (valsAt F c (r'.party i) v') ext expandA (inboxOf c r' i bad honest))) T' := by
  have hk := C.keyed i h3
  have e' : ∀ p : AProg G (Outbox G κ × PState G κ), runCode F c k (r'.party i) p = runCode F c k (r.party i) p := fun p => by
    unfold runCode known; rw [hk.1, hk.2]
  rw [e']
  have S : Side F c x (envAt F k (r.party i) v v' a) i := side_of_formed hi (f.formed i hi h3)
  have t := C.twin f hi h3 d
  have ib := fun ρ (h : (r.party i).stage = ρ + 1) => C.inRel f hi h (by omega) d bad honest
  have m := (R.at d).1
  have rl : ∀ {b : Role}, i = (x k).roles b → r.roles.symm i = b := fun e => by rw [e, f.roles]; simp
  have sh₃ : 4 ≤ (r.party i).stage → Shaped (x k) i (r.party i) 3 := fun h => ⟨fun _ e => C.good.second i (rl e) h, by omega⟩
  have sh₄ : 5 ≤ (r.party i).stage → Shaped (x k) i (r.party i) 4 := fun h => ⟨by omega, fun _ e => C.good.first i (rl e) h⟩
  have late : 6 ≤ (r.party i).stage → ((r.party (r.roles 0)).stage = 5 → c ≠ r.roles 2) →
      Late F c expandA x (envAt F k (r.party i) v v' a) N i ext (r.party i) (valsAt F c (r.party i) v) (r'.party i)
        (valsAt F c (r'.party i) v') := fun h6 h => by
    obtain ⟨ir, s, n⟩ := hx (by omega)
    exact C.late f s (n.resolve_right fun ⟨a, b, _⟩ => h b a) m hi h6 hh
  have fx : 5 ≤ (r.party i).stage → Fixed c (envAt F k (r.party i) v v' a) ext := fun h => by
    obtain ⟨ir, s, -⟩ := hx h; exact s.fixed _
  have past : 8 ≤ (r.party i).stage → (r.party (r.roles 0)).stage = 5 → c ≠ r.roles 2 := fun h8 h5 hc => by
    have hD : i ≠ r.roles 0 := fun e => by rw [← e] at h5; omega
    have e : i = r.roles 1 := by
      rcases role_cases (r.roles.symm i) with e | e | e <;> rw [Equiv.symm_apply_eq] at e
      exacts [absurd e hD, e, absurd (e.trans hc.symm) hi]
    subst e
    have h3 : third (r.roles 1) c = r.roles 0 := ((cases₁ hi).resolve_left fun h => by simp [hc] at h).2
    have := C.good.got_some (r.roles 1) 6 (by omega) (r.roles 0) (by simp [sendersAt, C.good.role, C.good.roles])
    have := (C.good.linked_of_got hi (h3 ▸ this)).2.1
    rw [h3] at this; omega
  suffices h : JE F c x (envAt F k (r.party i) v v' a) T
      (A.step (r.party i) (valsAt F c (r.party i) v) (fun _ => none) expandA (inboxOf c r i bad honest))
      (A.step (r'.party i) (valsAt F c (r'.party i) v') ext expandA (inboxOf c r' i bad honest))
      (fun o => c = (x k).roles 0 ∧ i = (x k).roles 2 ∧ ∃ w, A.dealtTwoAtE₂ o.2 = some w ∧ (x k).dealt ≠ some w)
      fun o o' V => OutRel F c expandA x (envAt F k (r.party i) v v' a) N V i (r.party i).stage o.1 o'.1 ∧
        ((r.party i).stage = 9 → o.2.kept = some (idealOf c expandA a N i)) by
    refine (h.out ⟨R, d⟩).mono_support fun o ho o' _ _ h => ?_
    rcases h with ⟨⟨out, st⟩, e, hc, h2, w, hw, hne⟩ | ⟨j, h⟩
    · refine Or.inl fun f' => hne (f'.dealt (by rw [f'.roles]; exact hc) w ?_)
      rw [f'.roles, ← h2, e, after_party, if_pos rfl]; exact hw
    refine Or.inr ⟨j.1, ?_⟩
    have n := lawWith_leaves (leaves_via (ends_step ..) _) _ o ho
    obtain ⟨o, U⟩ := o; obtain ⟨o', U'⟩ := o'
    cases h with
    | none => exact .none
    | some h => exact .some (stepRel_of_out hi (by omega) j.2 ((n _ rfl).sid h3).1 (by omega) h.1 h.2)
  have weak : ∀ {n : ℕ} {p p' : AProg G (Outbox G κ × PState G κ)} {Esc}, n ≠ 9 → JO F c x (envAt F k (r.party i) v v' a) T p p'
      (fun o o' V => OutRel F c expandA x (envAt F k (r.party i) v v' a) N V i n o.1 o'.1) →
      JE F c x (envAt F k (r.party i) v v' a) T p p' Esc fun o o' V =>
        OutRel F c expandA x (envAt F k (r.party i) v v' a) N V i n o.1 o'.1 ∧ (n = 9 → o.2.kept = some (idealOf c expandA a N i)) :=
    fun hn h => JE.of (h.mono fun _ _ _ _ h => ⟨h, fun e => absurd e hn⟩)
  unfold A.step; rw [C.stage]
  have h10 : (r.party i).stage < 10 := by by_contra h; exact hst (Or.inr (by omega))
  generalize hs : (r.party i).stage = n at *
  interval_cases n
  · exact (JE.round₃ hE S t (ib 2 rfl)).mono fun _ _ _ h => ⟨h, by omega⟩
  · exact weak (by omega) (JO.round₄ hE S t (ib 3 rfl) (sh₃ le_rfl))
  · exact weak (by omega) (JO.round₅ hE S t (fx le_rfl) (ib 4 rfl) (sh₄ le_rfl))
  · refine weak (by omega) (JO.round₆ hE S t (fx (by omega)) (ib 5 rfl) (Extends.refl _) fun e => late le_rfl fun h5 => ?_)
    rw [f.roles] at h5; rw [show (x k).roles 0 = i from e.symm, hs] at h5; omega
  · refine weak (by omega) (JO.round₇ hE S t (fx (by omega)) (ib 6 rfl) (Extends.refl _) fun hD he => late (by omega) fun h5 hc => ?_)
    have hD' : r.roles 0 = third i c := by
      rw [f.roles]; exact eq_third hi (Ne.symm hD) (by rw [hc, f.roles]; simp)
    have := (C.good.of_expects hi (by omega) he (by rw [← hD', f.roles]; exact List.mem_singleton_self _)).1
    rw [← hD'] at this; omega
  · exact weak (by omega) (JO.round₈ hE S t (fx (by omega)) (ib 7 rfl) (Extends.refl _) (late (by omega) (past le_rfl)))
  · exact JE.of ((JO.last hE S t (fx (by omega)) (ib 8 rfl) (Extends.refl _) (late (by omega) (past (by omega)))).mono
      fun _ _ _ _ h => ⟨h.1, fun _ => h.2⟩)

theorem until_pStep {ext : Over} (R : TabRel F c x T T') (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r)
    (hi : i ≠ c) (hst : ¬ (r.party i).done) (bad : Option (Msg G κ)) (honest : Bool)
    (hx : 5 ≤ (r.party i).stage → ∃ ir v v' a, Set c expandA k T T' r ext ir v v' a N ∧
      (Named F c r r' v v' N ∨ Stuck c r (some i)))
    (hh : r.Passed c → HoldsIn F c T k r) : Until table table (DeadT F c x)
    (fun o o' => ¬ Fits c (x k) (r.after i (r.party i).stage o.1) ∨
      (TabRel F c x o.2 o'.2 ∧ Option.Rel (StepRel F c expandA x k N o.2 o'.2 i (r.party i).stage) o.1 o'.1))
    (pStep F c expandA false k r i (fun _ => none) (inboxOf c r i bad honest)) T
    (pStep F c expandA true k r' i ext (inboxOf c r' i bad honest)) T' := by
  have same : ∀ o : Option (Outbox G κ × PState G κ), (r.party i).stage ≤ 1 →
      Option.Rel (StepRel F c expandA x k N T T' i (r.party i).stage) o o := fun o h => by
    cases o; exacts [.none, .some ⟨rfl, fun _ => ⟨rfl, rfl⟩, by omega, by omega, by omega⟩]
  unfold pStep; dsimp only
  rw [C.stage]
  by_cases h0 : (r.party i).stage = 0
  · rw [if_pos h0, if_pos h0, C.early i (by omega), C.coins, C.key]
    exact Until.pure (Or.inr ⟨R, same _ (by omega)⟩)
  by_cases h1 : (r.party i).stage = 1
  · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, C.inbox_early hi (by omega), C.early i (by omega), C.coins, C.key]
    exact Until.pure (Or.inr ⟨R, same _ (by omega)⟩)
  by_cases h2 : (r.party i).stage = 2
  · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, if_pos h2, if_pos h2, C.inbox_early hi h2.le, h2]
    exact until_step₂ hE R C f hi h2 _
  have h3 : 3 ≤ (r.party i).stage := by omega
  rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, if_neg h2, if_neg h2, C.good.role, C.good'.role, C.good.roles,
    C.good'.roles, C.roles, C.expects hi h3]
  split_ifs with hg
  · exact Until.pure (Or.inr ⟨R, .none⟩)
  have hd : T (.vals k (r.party i).sid) ≠ none := by
    by_cases e : r.roles.symm i ≠ 2 ∨ 4 ≤ (r.party i).stage
    · exact C.good.drawn i h3 e
    have e2 : r.roles.symm i = 2 := by by_contra h; exact e (Or.inl h)
    have he := not_not.1 fun h => hg ⟨by omega, e2, h⟩
    rw [Equiv.symm_apply_eq] at e2
    have hm : third i c = r.roles 0 ∨ third i c = r.roles 1 := by
      subst e2; rcases cases₂ hi with h | h; exacts [Or.inr h.2, Or.inl h.2]
    obtain ⟨l, s⟩ := C.good.of_expects hi h3 he (by simpa using hm)
    rw [s]; exact C.good.drawn _ (by omega) (Or.inl (by rcases hm with h | h <;> simp [h]))
  obtain ⟨v, v', a, d⟩ := R.drawn hd
  refine Until.of_law (until_code (ext := ext) hE R C f hi h3 hst bad honest d (fun h5 => ?_) hh) ?_ ?_
  · obtain ⟨ir, w, w', b, s, n⟩ := hx h5
    obtain ⟨rfl, rfl, rfl⟩ := d.unique ((s.formed i hi).2 ▸ s.drawn)
    exact ⟨ir, s, n⟩
  · rw [at', lawWith_call_seq, table, seen_some _ _ d.left, PMF.pure_bind]; rfl
  · rw [at', lawWith_call_seq, table, (C.keyed i h3).1, seen_some _ _ d.right, PMF.pure_bind]; rfl

end Nunatak.Engine.Keygen.Couple
