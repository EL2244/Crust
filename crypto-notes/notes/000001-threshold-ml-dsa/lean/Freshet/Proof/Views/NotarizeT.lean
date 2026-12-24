import Freshet.Proof.Views.Split
/-! # Two locks: notarize votes in the target's views

The game's step is shared. After it, a vote that does not make its digest full changes nothing more on either side. A
vote that makes it full has the game read `G` at the salt point and `H` at the salted message, and the reduction ask the
core to bind the view's slot, whose salt it writes at the salt point (`obl_notarize_target`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The reduction's tail after a notarize vote. -/
def postN (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (r : (Move.notarize (St := St) i v M).Reply × (State St × Extra St)) :
    Prog (Call St) Call.Reply ((Move.notarize (St := St) i v M).Reply × (State St × Extra St)) :=
  match r.1, r.2.1.v1 i v, r.2.1.locks v, r.2.1.keys (v / St.L), r.2.1.tabs i (v / St.L) with
  | some _, some (_, dig, _), some P, some k, some (_, ent) =>
    match entAt ent v with
    | some (n, w1) =>
      if (notarizers r.2.1 v dig).card = St.D then do
        let α ← tabG (.mult dig)
        let φ := keyPoly (firstLock P α)
        if v / St.L = κ then do
          let rep ← call (Call.core (Core.Move.bind n (St.body M) w1))
          match rep with
          | some salt => do
            call (Call.write (.salt dig φ) salt)
            pure r
          | none => pure r
        else do
          let salt ← tabG (.salt dig φ)
          let mu ← digest coreH (PK.of a k.t) (Core.formatted salt (St.body M))
          let _ ← challengeOf coreH mu w1
          pure r
      else pure r
    | none => pure r
  | _, _, _, _, _ => pure r

theorem redStep_notarize (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (sR : State St) (e : Extra St) :
    redStep St a κ (.notarize i v M) (sR, e) = lift (step St a (.notarize i v M) sR) e >>= postN a κ i v M := rfl

theorem redStep_notarize_split (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (e : Extra St) :
    redStep St a κ (.notarize i v M) (eraseK κ s, e) =
      (step St a (.notarize i v M) s).via ofPoint >>= fun r => postN a κ i v M (r.1, (eraseK κ r.2, e)) := by
  rw [redStep_notarize, lift, step_erase a κ (.notarize i v M) trivial s, via_map, map_eq_bind_pure_comp,
    map_eq_bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  simp only [Function.comp_def, LawfulMonad.pure_bind]

theorem step_notarize_calls0 (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (T : PTab St) :
    (step St a (.notarize i v M) s).Calls (protCall {z | TargetPending St κ s T z}) 0 := by
  simp only [step, hashG]
  repeat (first
    | exact calls0_pure _ | exact calls0_sample _
    | exact calls0_call (protCall_h _) | exact calls0_call (protCall_g_nonpad fun _ _ _ => by simp)
    | refine calls0_bind ?_ fun _ => ?_ | refine calls0_each fun _ => ?_ | refine calls0_map ?_
    | refine calls0_ite ?_ ?_ | split)

/-- The outcomes of the game's step on a notarize vote: refused, or recorded on a new digest with a new check. -/
theorem step_notarize_leaves (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) :
    Leaves (fun r => (r.1 = none ∧ r.2 = s) ∨ (r.1.isSome ∧ ∃ dig chk, r.2 = addV1 i v (M, dig, chk) s ∧ s.v1 i v = none ∧
      i ∉ St.C ∧ (s.locks v).isSome ∧ ∃ tab ent, s.tabs i (v / St.L) = some (tab, ent) ∧ (entAt ent v).isSome))
      (step St a (.notarize i v M) s) := by
  simp only [step]
  split
  · rename_i P tab ent hl ht
    split_ifs with hc
    · refine leaves_bind_all _ fun dig => leaves_bind_all _ fun α => leaves_bind_all _ fun tags =>
        leaves_bind_all _ fun chk => leaves_pure (Or.inr ⟨rfl, dig, chk, rfl, hc.2.2.1, hc.1, by simp [hl], tab, ent, ht,
          hc.2.2.2⟩)
    · exact leaves_pure (Or.inl ⟨rfl, rfl⟩)
  · exact leaves_pure (Or.inl ⟨rfl, rfl⟩)

theorem lawWith_pure_table {β : Type} (b : β) (T : PTab St) {r : β × PTab St}
    (h : r ∈ (lawWith (ro Point.law) (pure b : O St β) T).support) : r = (b, T) := by
  simpa using h

/-- The notes agree when the target's key, nonces and finalize votes agree, and so do the bindings and pads of its views. -/
theorem parts_of_eqs (a : Rho × Mat) (κ : ℕ) (b : Pair) {s s' : State St} {T T' : PTab St}
    (hk : s'.keys κ = s.keys κ) (hn : s'.nonces κ = s.nonces κ) (h3 : ∀ i w, w / St.L = κ → s'.v3 i w = s.v3 i w)
    (hbd : ∀ w, w / St.L = κ → bindingOf a s' T' w = bindingOf a s T w)
    (hpd : ∀ i w, w / St.L = κ → padOf s' T' i w = padOf s T i w ∧ padPoint s' T' i w = padPoint s T i w) :
    extraOf St a κ b s' T' = extraOf St a κ b s T ∧ coreOf St a κ b s' T' = coreOf St a κ b s T ∧
      ∀ z, TargetPending St κ s' T' z ↔ TargetPending St κ s T z := by
  have hop : ∀ w, w / St.L = κ → ∀ M, (Opened s' w M ↔ Opened s w M) := fun w hw M =>
    opened_congr (fun i => h3 i w hw) M
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp only [extraOf, hk, hn]
    congr 1
    · funext w; split_ifs with hw
      · rw [hbd w hw]; simp only [hop w hw]
      · rfl
    · funext i w; split_ifs with hw
      · rw [h3 i w hw.1, hbd w hw.1, (hpd i w hw.1).1]; simp only [hop w hw.1]
      · rfl
  · have hs : ∀ n, slotView a κ s' T' n = slotView a κ s T n := fun n => by
      have e : (fun p : ℕ × Core.Binding => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧
          bindingOf a s' T' p.1 = some (m, p.2)) =
          (fun p => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s T p.1 = some (m, p.2)) := by
        funext p; apply propext; constructor
        · rintro ⟨hw, m, hm, hbm⟩; exact ⟨hw, m, hm, (hbd p.1 hw) ▸ hbm⟩
        · rintro ⟨hw, m, hm, hbm⟩; exact ⟨hw, m, hm, (hbd p.1 hw).symm ▸ hbm⟩
      simp only [slotView, e]
    have ho : ∀ n, (∃ p, slotView a κ s T n = some p ∧ Opened s' p.1 (St.block (p.1 / St.L) p.2.msg)) ↔
        (∃ p, slotView a κ s T n = some p ∧ Opened s p.1 (St.block (p.1 / St.L) p.2.msg)) := fun n => by
      constructor
      · rintro ⟨p, hp, h⟩; exact ⟨p, hp, (hop p.1 (slotView_view hp) _).1 h⟩
      · rintro ⟨p, hp, h⟩; exact ⟨p, hp, (hop p.1 (slotView_view hp) _).2 h⟩
    simp only [coreOf, hk, hn, hs, ho]
  · simp only [TargetPending]
    constructor
    · rintro ⟨i, w, M, hw, hi, hv3, ho', hpp⟩
      exact ⟨i, w, M, hw, hi, (h3 i w hw) ▸ hv3, fun h => ho' ((hop w hw M).2 h), (hpd i w hw).2 ▸ hpp⟩
    · rintro ⟨i, w, M, hw, hi, hv3, ho', hpp⟩
      exact ⟨i, w, M, hw, hi, (h3 i w hw).symm ▸ hv3, fun h => ho' ((hop w hw M).1 h), (hpd i w hw).2.symm ▸ hpp⟩

theorem consistent_addV1 {s : State St} {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256}
    (hc : Consistent s) (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hnew : ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L)) :
    Consistent (addV1 i v (M, dig, chk) s) := by
  intro w j j' M1 M2 d c1 c2 hj hj' h1 h2
  show M1 = M2 ∧ s.tabs j (w / St.L) = s.tabs j' (w / St.L)
  by_cases hw : w = v
  · subst hw
    rw [v1_addV1] at h1 h2
    by_cases e1 : j = i <;> by_cases e2 : j' = i
    · subst e1; subst e2; rw [if_pos rfl] at h1 h2; rw [h1] at h2; injection h2 with h; injection h with h; exact ⟨h, rfl⟩
    · subst e1; rw [if_pos rfl] at h1; rw [if_neg e2] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, -⟩ := h1
      obtain ⟨e, et⟩ := hnew j' M2 c2 hj' h2
      exact ⟨e.symm, et.symm⟩
    · subst e2; rw [if_pos rfl] at h2; rw [if_neg e1] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, -⟩ := h2
      exact hnew j M1 c1 hj h1
    · rw [if_neg e1] at h1; rw [if_neg e2] at h2; exact hc w j j' M1 M2 d c1 c2 hj hj' h1 h2
  · rw [v1_addV1_ne i _ s hw] at h1 h2; exact hc w j j' M1 M2 d c1 c2 hj hj' h1 h2

theorem runC_pure (a : Rho × Mat) {α : Type} (x : α) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    runC a (pure x : Prog (Call St) Call.Reply α) TG cs TH = PMF.pure ((x, TG), cs, TH) := by
  simp [runC, serve_pure, lawWith_pure, PMF.pure_map]

theorem padOf_addV1 (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St) (T : PTab St)
    (j : Fin St.N) (w : ℕ) : padOf (addV1 i v rec s) T j w = padOf s T j w ∧ padPoint (addV1 i v rec s) T j w = padPoint s T j w :=
  ⟨rfl, rfl⟩

theorem postN_none (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (r : State St × Extra St) :
    postN a κ i v M (none, r) = pure (none, r) := by
  simp only [postN]

theorem postN_notfull (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (vote : Vote1 St) (s1 : State St)
    (e : Extra St) {dig : Dig} {chk : Fin 32 → Fin 256} (h1 : s1.v1 i v = some (M, dig, chk))
    (hf : (notarizers s1 v dig).card ≠ St.D) :
    postN a κ i v M (some vote, (eraseK κ s1, e)) = pure (some vote, (eraseK κ s1, e)) := by
  have hn : notarizers (eraseK κ s1) v dig = notarizers s1 v dig := rfl
  unfold postN
  simp only [eraseK_v1, eraseK_locks, eraseK_tabs, h1]
  rcases s1.locks v with _ | P <;> rcases (eraseK κ s1).keys (v / St.L) with _ | k <;>
    rcases s1.tabs i (v / St.L) with _ | ⟨tab, ent⟩ <;> simp only
  rcases entAt ent v with _ | ⟨n, w1⟩ <;> simp only
  rw [hn, if_neg hf]

theorem extra_notfull (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (vote : Vote1 St) (s1 : State St)
    {dig : Dig} {chk : Fin 32 → Fin 256} (h1 : s1.v1 i v = some (M, dig, chk)) (hf : (notarizers s1 v dig).card ≠ St.D) :
    extra a (.notarize i v M) (some vote, s1) = pure () := by
  simp only [extra, h1, hf, if_false]

/-- The notes after a vote that changes nothing of the target's bindings: read off the reduction's state. -/
theorem absR_tail (a : Rho × Mat) (κ : ℕ) (b : Pair) {s s1 : State St} {T T1 : PTab St}
    (hp : extraOf St a κ b s1 T1 = extraOf St a κ b s T ∧ coreOf St a κ b s1 T1 = coreOf St a κ b s T ∧
      ∀ z, TargetPending St κ s1 T1 z ↔ TargetPending St κ s T z) :
    absR St a κ b (s1, T1, False) = ((((eraseK κ s1, extraOf St a κ b s T),
      (splitOut {z | TargetPending St κ s T z} T1).1), coreOf St a κ b s T), (splitOut {z | TargetPending St κ s T z} T1).2) := by
  obtain ⟨he, hc, hpd⟩ := hp
  have hg : gtabOf St κ s1 T1 = (splitOut {z | TargetPending St κ s T z} T1).1 := by
    funext z; simp only [gtabOf, splitOut]
    by_cases hz : TargetPending St κ s T z <;> simp [hz, hpd z]
  simp only [absR, he, hc, hg]
  rfl

end Freshet.Views
