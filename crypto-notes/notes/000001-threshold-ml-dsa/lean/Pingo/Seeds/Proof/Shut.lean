import Pingo.Seeds.Proof.Answer

/-! # A false check releases nothing

Under a view with `Δ ≠ 0` the simulator draws no key of an honest keeper, so it never reads the sum of the values. -/
noncomputable section
namespace Pingo.Seeds.Proof.Answer
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Answer

variable {V F Γ α : Type} {T f : ℕ} [Field F] [Fintype F] [AddCommGroup Γ] {π : Places T F}

omit [AddCommGroup Γ] in
lemma names_inv {J : Lock.Book (V × Fin T) T F → Prop} {v : V} {s : View π f Γ}
    (h : ∀ i b, J b → ∀ u ∈ (Lock.simulate (.name (v, i) (s.scene i)) b).support, J u.2) (l : List (Fin T)) :
    ∀ b, J b → ∀ u ∈ (lawWith Lock.simulate (names v s l) b).support, J u.2 := by
  induction l with
  | nil => intro b hb u hu; rwa [(PMF.mem_support_pure_iff _ _).1 hu]
  | cons i l ih =>
    intro b hb u hu
    obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    exact ih _ (h i b hb w hw) u hu

lemma parts_inv {J : Lock.Book (V × Fin T) T F → Prop} {v : V} {j : Fin T}
    (h : ∀ i b, J b → ∀ u ∈ (Lock.simulate (π := π) (f := f) (.part (v, i) j) b).support, J u.2) (l : List (Fin T)) :
    ∀ b, J b → ∀ u ∈ (lawWith Lock.simulate (parts π f v j l) b).support, J u.2 := by
  induction l with
  | nil => intro b hb u hu; rwa [(PMF.mem_support_pure_iff _ _).1 hu]
  | cons i l ih =>
    intro b hb u hu
    obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    rw [law_bind] at hu
    obtain ⟨z, hz, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    rw [(PMF.mem_support_pure_iff _ _).1 hu]
    exact ih _ (h i b hb w hw) z hz

/-- Under the view `v` no named check passes, and keys are in the book for the places in `C` only. -/
def Dark (C : Finset (Fin T)) (v : V) (b : Lock.Book (V × Fin T) T F) : Prop :=
  ∀ i, (∀ p, b.scene (v, i) = some p → ¬ p.passes) ∧ (i ∉ C → b.keys (v, i) = none)

/-- Nothing is in the book under the view `v`. -/
def Blank (v : V) (b : Lock.Book (V × Fin T) T F) : Prop := ∀ i, b.scene (v, i) = none ∧ b.keys (v, i) = none

/-- Two books agree on scenes and keys under the view `v`. -/
def Agree (v : V) (b b' : Lock.Book (V × Fin T) T F) : Prop :=
  ∀ i, b'.scene (v, i) = b.scene (v, i) ∧ b'.keys (v, i) = b.keys (v, i)

omit [AddCommGroup Γ] in
lemma names_other {v v' : V} (e : v' ≠ v) (s : View π f Γ) (l : List (Fin T)) (b : Lock.Book (V × Fin T) T F) :
    ∀ u ∈ (lawWith Lock.simulate (names v s l) b).support, Agree v' b u.2 :=
  names_inv (J := Agree v' b) (fun i b' h u hu => by
    rw [Lock.simulate, PMF.mem_support_pure_iff] at hu
    rw [hu]
    by_cases c : b'.scene (v, i) = none
    · simpa [c, Agree, e] using h
    · rwa [if_neg c]) l b fun _ => ⟨rfl, rfl⟩

omit [AddCommGroup Γ] in
lemma names_dark {v : V} {s : View π f Γ} (hs : s.delta ≠ 0) (l : List (Fin T)) :
    ∀ b, Dark s.crew.corrupt v b → ∀ u ∈ (lawWith Lock.simulate (names v s l) b).support, Dark s.crew.corrupt v u.2 :=
  names_inv (fun i b h u hu => by
    rw [Lock.simulate, PMF.mem_support_pure_iff] at hu
    rw [hu]
    by_cases c : b.scene (v, i) = none
    swap
    · rwa [if_neg c]
    rw [if_pos c]
    intro i'
    by_cases q : i' = i
    · subst q
      refine ⟨fun p e => ?_, fun k => by simp [View.scene, k]⟩
      simp only [update_self, Option.some.injEq] at e
      exact e ▸ hs
    · simpa [q] using h i') l

lemma part_keeps {w : V × Fin T} {j : Fin T} {b : Lock.Book (V × Fin T) T F} :
    ∀ u ∈ (Lock.simulate (π := π) (f := f) (.part w j) b).support, u.2.scene = b.scene ∧
      ∀ w', u.2.keys w' = b.keys w' ∨ w' = w ∧ ∃ p, b.scene w = some p ∧ p.passes := by
  intro u hu
  cases hp : b.scene w with
  | none =>
    simp only [Lock.simulate, hp, Option.elim_none, PMF.mem_support_pure_iff] at hu
    exact hu ▸ ⟨rfl, fun _ => .inl rfl⟩
  | some p =>
    simp only [Lock.simulate, hp, Option.elim_some] at hu
    split_ifs at hu with c₁ c₂ c₃
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      refine ⟨rfl, fun w' => ?_⟩
      by_cases q : w' = w
      · exact .inr ⟨q, p, rfl, c₃⟩
      · exact .inl (keyed_keys.trans (if_neg q))
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact ⟨rfl, fun _ => .inl rfl⟩
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact ⟨rfl, fun _ => .inl rfl⟩
    · exact (PMF.mem_support_pure_iff _ _).1 hu ▸ ⟨rfl, fun _ => .inl rfl⟩

lemma parts_dark {C : Finset (Fin T)} {v v' : V} {j : Fin T} (l : List (Fin T)) :
    ∀ b, Dark C v' b → ∀ u ∈ (lawWith Lock.simulate (parts π f v j l) b).support, Dark C v' u.2 :=
  parts_inv (fun i b h u hu i' => by
    obtain ⟨a, c⟩ := part_keeps u hu
    refine ⟨a ▸ (h i').1, fun k => ?_⟩
    rcases c (v', i') with c | ⟨e, p, c, d⟩
    · exact c.trans ((h i').2 k)
    · exact absurd d ((h i').1 p (e ▸ c))) l

lemma parts_blank {v v' : V} {j : Fin T} (l : List (Fin T)) :
    ∀ b, Blank v' b → ∀ u ∈ (lawWith Lock.simulate (parts π f v j l) b).support, Blank v' u.2 :=
  parts_inv (fun i b h u hu i' => by
    obtain ⟨a, c⟩ := part_keeps u hu
    refine ⟨a ▸ (h i').1, ?_⟩
    rcases c (v', i') with c | ⟨e, p, c, -⟩
    · exact c.trans (h i').2
    · exact absurd ((e ▸ (h i').1).symm.trans c) (by simp)) l

/-- The record of failing views after a call. -/
def after (z : V → Option Prop) : Call V π f Γ → V → Option Prop
  | .name v s => if z v = none then update z v (some (s.delta ≠ 0)) else z
  | _ => z

/-- The book with the values under failing views set to zero. -/
def quiet (z : V → Option Prop) (b : Book V T F Γ) : Book V T F Γ :=
  { b with locks := { b.locks with values := fun v => if z v = some True then 0 else b.locks.values v } }

structure Muted (z : V → Option Prop) (b : Book V T F Γ) : Prop where
  named : ∀ v, z v = none ↔ b.locks.crew v = none
  blank : ∀ v, z v = none → b.locks.values v = 0 ∧ Blank v b.keys
  dark : ∀ v c, z v = some True → b.locks.crew v = some c → Dark c.corrupt v b.keys

variable [Fintype Γ] {z : V → Option Prop} {b : Book V T F Γ}

omit [Fintype F] in
lemma respond_values (b : Responses.Book V T Γ) (v : V) (j : Fin T) (y : Γ) :
    ∀ u ∈ (Responses.simulate (.respond v j y) b).support, ∀ v' ≠ v, u.2.values v' = b.values v' := by
  intro u hu v' e
  cases hc : b.crew v with
  | none =>
    simp only [Responses.simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
    rw [hu]
  | some c =>
    simp only [Responses.simulate, hc, Option.elim_some] at hu
    split_ifs at hu
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact update_of_ne e _ _
    · rw [(PMF.mem_support_pure_iff _ _).1 hu]

omit [Fintype F] in
lemma lock_values (b : Responses.Book V T Γ) (v : V) (i : Fin T) :
    ∀ u ∈ (Responses.simulate (.lock v i) b).support, u.2.values = b.values := by
  intro u hu
  cases hc : b.crew v with
  | none =>
    simp only [Responses.simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
    rw [hu]
  | some c =>
    by_cases k : i ∈ c.locked ∧ c.honest ⊆ b.sent v
    · simp only [Responses.simulate, hc, Option.elim_some, if_pos k] at hu
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      rfl
    · simp only [Responses.simulate, hc, Option.elim_some, if_neg k] at hu
      rw [(PMF.mem_support_pure_iff _ _).1 hu]

lemma Muted.step (h : Muted z b) (G : Table V T F Γ) (x : Call V π f Γ) :
    ∀ u ∈ (simulate G x b).support, Muted (after z x) u.2 := by
  intro u hu
  cases x with
  | name v s =>
    by_cases hv : b.locks.crew v = none
    swap
    · simp only [simulate, if_neg hv, PMF.mem_support_pure_iff] at hu
      simpa only [hu, after, if_neg (mt (h.named v).1 hv)] using h
    have hz := (h.named v).2 hv
    simp only [simulate, if_pos hv, Responses.simulate, PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    simp only [after, if_pos hz]
    refine ⟨fun v' => ?_, fun v' e => ?_, fun v' c e e' => ?_⟩
    · by_cases q : v' = v <;> simp [q, h.named]
    · have q : v' ≠ v := by
        rintro rfl
        simp at e
      rw [update_of_ne q] at e
      exact ⟨(h.blank v' e).1, fun i => ⟨(names_other q s _ _ p hp i).1.trans ((h.blank v' e).2 i).1,
        (names_other q s _ _ p hp i).2.trans ((h.blank v' e).2 i).2⟩⟩
    · by_cases q : v' = v
      · subst q
        simp only [update_self, Option.some.injEq, eq_iff_iff, iff_true] at e e'
        subst e'
        exact names_dark e _ _ (fun i => ⟨by simp [((h.blank v' hz).2 i).1], fun _ => ((h.blank v' hz).2 i).2⟩) p hp
      · simp only [update_of_ne q] at e e'
        intro i
        rw [(names_other q s _ _ p hp i).1, (names_other q s _ _ p hp i).2]
        exact h.dark v' c e e' i
  | answer v j y =>
    cases hc : b.locks.crew v with
    | none =>
      simp only [simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
      exact hu ▸ h
    | some c =>
      simp only [simulate, hc, Option.elim_some] at hu
      split_ifs at hu
      swap
      · exact (PMF.mem_support_pure_iff _ _).1 hu ▸ h
      obtain ⟨p, hp, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      have e := respond_crew _ v j y q hq
      refine ⟨fun v' => e ▸ h.named v', fun v' k => ⟨(respond_values _ v j y q hq v' ?_).trans (h.blank v' k).1,
        parts_blank _ _ (h.blank v' k).2 p hp⟩, fun v' c' k k' => parts_dark _ _ (h.dark v' c' k (e ▸ k')) p hp⟩
      rintro rfl
      exact Option.some_ne_none _ (hc.symm.trans ((h.named _).1 k))
  | lock v i x =>
    cases hc : b.locks.crew v with
    | none =>
      simp only [simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
      exact hu ▸ h
    | some c =>
      simp only [simulate, hc, Option.elim_some] at hu
      split_ifs at hu
      swap
      · exact (PMF.mem_support_pure_iff _ _).1 hu ▸ h
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      have e := lock_crew _ v i q hq
      exact ⟨fun v' => e ▸ h.named v', fun v' k => ⟨(congrFun (lock_values _ v i q hq) v').trans (h.blank v' k).1,
        (h.blank v' k).2⟩, fun v' c' k k' => h.dark v' c' k (e ▸ k')⟩

lemma Muted.commutes (h : Muted z b) (G : Table V T F Γ) (x : Call V π f Γ) :
    (simulate G x b).map (fun q => (q.1, after z x, quiet (after z x) q.2)) = under (simulate G) mute x (z, quiet z b) := by
  cases x with
  | name v s =>
    by_cases hv : b.locks.crew v = none
    · have hz := (h.named v).2 hv
      have e : (fun v' => if update z v (some (s.delta ≠ 0)) v' = some True then 0 else b.locks.values v') =
          fun v' => if z v' = some True then 0 else b.locks.values v' := funext fun v' => by
        by_cases q : v' = v <;> simp [q, (h.blank v hz).1]
      simp only [under, mute, lawWith, simulate, quiet, after, if_pos hv, if_pos hz, Responses.simulate, PMF.pure_map,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind, e]
    · simp only [under, mute, lawWith, simulate, quiet, after, if_neg hv, if_neg (mt (h.named v).1 hv), PMF.pure_map,
        PMF.pure_bind]
  | answer v j y =>
    rw [show after z (.answer v j y : Call V π f Γ) = z from rfl]
    cases hc : b.locks.crew v with
    | none => simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_none, PMF.pure_map, PMF.pure_bind]
    | some c =>
      by_cases ha : j ∉ c.corrupt ∧ j ∉ b.sent v
      swap
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_neg ha, PMF.pure_map, PMF.pure_bind]
      have e : (fun v' => if z v' = some True then 0 else update b.locks.values v (b.locks.values v + y) v') =
          update (fun v' => if z v' = some True then 0 else b.locks.values v') v
            ((if z v = some True then 0 else b.locks.values v) + if z v = some True then 0 else y) := funext fun v' => by
        by_cases q : v' = v
        · by_cases k : z v = some True <;> simp [q, k]
        · simp [q]
      by_cases k : j ∈ c.honest ∧ j ∉ b.locks.sent v
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_pos ha, Responses.simulate, if_pos k,
          PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, e]
        rfl
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_pos ha, Responses.simulate, if_neg k,
          PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  | lock v i x =>
    rw [show after z (.lock v i x : Call V π f Γ) = z from rfl]
    cases hc : b.locks.crew v with
    | none => simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_none, PMF.pure_map, PMF.pure_bind]
    | some c =>
      by_cases ha : i ∈ c.locked ∧ b.keys.keys (v, i) = some x
      swap
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_neg ha, PMF.pure_map, PMF.pure_bind]
      have hz : z v ≠ some True := fun k => by simpa [ha.2] using (h.dark v c k hc i).2 (mem_sdiff.1 ha.1).2
      by_cases k : i ∈ c.locked ∧ c.honest ⊆ b.locks.sent v
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_pos ha, Responses.simulate, if_pos k,
          PMF.pure_map, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, Responses.Book.last, if_neg hz]
        rfl
      · simp only [under, mute, lawWith, simulate, quiet, hc, Option.elim_some, if_pos ha, Responses.simulate, if_neg k,
          PMF.pure_map, PMF.pure_bind]

lemma simulated_mute (table : PMF (Table V T F Γ)) (A : Prog (Call V π f Γ) Call.Reply α) :
    (simulated π f table).law A = (simulated π f table).law (Prod.fst <$> A.serve mute fun _ => none) := by
  refine (PMF.bind_map _ _ _).trans (Eq.trans (congrArg _ (funext fun G => ?_)) (PMF.bind_map _ _ _).symm)
  refine (law_tape' simulate G _ _).trans (Eq.trans ?_ ((law_tape' simulate G _ _).trans (law_served _ _ _ _ _)).symm)
  let h : (x : Call V π f Γ) → (V → Option Prop) × Book V T F Γ → PMF (x.Reply × (V → Option Prop) × Book V T F Γ) :=
    fun x u => (simulate G x u.2).map fun q => (q.1, after u.1 x, q.2)
  refine (law_abs (h := h) (Inv := fun _ => True) Prod.snd (fun _ _ _ _ _ => trivial)
    (fun x u _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) A (s := (fun _ => none, _)) trivial).symm.trans ?_
  refine (law_abs (h := h) (Inv := fun u => Muted u.1 u.2) (fun u => (u.1, quiet u.1 u.2)) (fun x u m r hr => ?_)
    (fun x u m => (PMF.map_comp _ _ _).trans (m.commutes G x)) A
    ⟨fun _ => by simp, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ _ e => by simp at e⟩).trans ?_
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact m.step G x q hq
  · simp only [quiet, reduceCtorEq, if_false]

omit [Fintype F] [Fintype Γ] in
lemma mute_calls {o : Call V π f Γ → Bool} (ho : ∀ v j y y', o (.answer v j y) = o (.answer v j y')) (x : Call V π f Γ)
    (z : V → Option Prop) : Law.Calls o (mute x z) ((o x).toNat * 1) := by
  cases x with
  | answer v j y => exact ⟨by rw [ho _ _ _ y, mul_one], fun _ => trivial⟩
  | _ => exact ⟨(mul_one _).ge, fun _ => trivial⟩

theorem shut : Shut := by
  intro V F Γ B α T f _ _ _ _ _ _ _ π fe table δ γ A n m hT hδ hγ hn hm
  have a := apartNear V F Γ B α T f π fe table δ γ A n m hT hδ hγ hn hm
  have b := apartNear V F Γ B α T f π fe table δ γ (Prod.fst <$> A.serve mute fun _ => none) _ _ hT hδ hγ
    (Law.calls_map.2 (calls_serve (mute_calls fun _ _ _ _ => rfl) hn _))
    (Law.calls_map.2 (calls_serve (mute_calls fun _ _ _ _ => rfl) hm _))
  rw [← simulated_mute, statDist_comm, mul_one, mul_one] at b
  exact (statDist_triangle _ _ _).trans (by linarith)

end Pingo.Seeds.Proof.Answer
