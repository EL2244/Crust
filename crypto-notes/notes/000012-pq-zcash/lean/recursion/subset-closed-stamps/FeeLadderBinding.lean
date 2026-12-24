/-! Fee ladder binding. -/
namespace Ladder
variable {C D : Type}

/-- lad j w = input of the ladder hash at level j on w; eff k c = input of the hash of cap level k and contents c -/
inductive Inp (C D : Type) where
  | lad (j : Nat) (w : D) | eff (k : Nat) (c : C)
  deriving DecidableEq

variable (H : Inp C D → D)

/-- down j w = w_0 recomputed from w = w_j -/
def down : Nat → D → D
  | 0, w => w
  | j+1, w => down j (H (.lad j w))

/-- inputs hashed by down -/
def ins : Nat → D → List (Inp C D)
  | 0, _ => []
  | j+1, w => .lad j w :: ins j (H (.lad j w))

/-- rung j d w: the value at level j obtained from w at level j+d -/
def rung (j : Nat) : Nat → D → D
  | 0, w => w
  | d+1, w => rung j d (H (.lad (j+d) w))

def Collision (S : Inp C D → Prop) : Prop := ∃ a b, S a ∧ S b ∧ a ≠ b ∧ H a = H b
def InjOn (S : Inp C D → Prop) : Prop := ∀ a b, S a → S b → H a = H b → a = b

theorem coll_or_inj (S : Inp C D → Prop) : Collision H S ∨ InjOn H S := by
  by_cases h : Collision H S
  · exact .inl h
  · refine .inr fun a b sa sb e => Classical.byContradiction fun ne => h ⟨a, b, sa, sb, ne, e⟩

variable {H} {S : Inp C D → Prop}

theorem down_inj (inj : InjOn H S) : ∀ j w w', (∀ i ∈ ins H j w, S i) → (∀ i ∈ ins H j w', S i) →
    down H j w = down H j w' → w = w' := by
  intro j
  induction j with
  | zero => intro w w' _ _ e; exact e
  | succ j ih =>
    intro w w' s s' e
    have := ih _ _ (fun i hi => s i (List.mem_cons_of_mem _ hi))
      (fun i hi => s' i (List.mem_cons_of_mem _ hi)) e
    have q := inj _ _ (s _ (List.mem_cons_self ..)) (s' _ (List.mem_cons_self ..)) this
    injection q

theorem down_rung (j : Nat) : ∀ d w, down H (j+d) w = down H j (rung H j d w) := by
  intro d
  induction d with
  | zero => intro w; rfl
  | succ d ih => intro w; exact ih _

theorem ins_rung (j : Nat) : ∀ d w i, i ∈ ins H j (rung H j d w) → i ∈ ins H (j+d) w := by
  intro d
  induction d with
  | zero => intro w i h; exact h
  | succ d ih => intro w i h; exact List.mem_cons_of_mem _ (ih _ i h)

theorem rung_succ (j : Nat) : ∀ d w, ∃ u, rung H j (d+1) w = H (.lad j u) ∧
    Inp.lad j u ∈ ins H (j+(d+1)) w := by
  intro d
  induction d with
  | zero => intro w; exact ⟨w, rfl, List.mem_cons_self ..⟩
  | succ d ih =>
    intro w
    obtain ⟨u, e, m⟩ := ih (H (.lad (j+(d+1)) w))
    exact ⟨u, e, List.mem_cons_of_mem _ m⟩

theorem cap_inj (inj : InjOn H S) (k k' j : Nat) (c : C) (w : D) (sE : S (.eff k' c))
    (s1 : ∀ i ∈ ins H k (H (.eff k' c)), S i) (s2 : ∀ i ∈ ins H j w, S i)
    (e : down H j w = down H k (H (.eff k' c))) :
    j ≤ k ∧ w = rung H j (k - j) (H (.eff k' c)) := by
  by_cases h : j ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨h, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rw [down_rung] at e
    exact down_inj inj j _ _ s2 (fun i hi => s1 i (ins_rung j d _ i hi)) e
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, j = k + (d+1) := ⟨j - k - 1, by omega⟩
    rw [down_rung] at e
    have q := down_inj inj k _ _ (fun i hi => s2 i (ins_rung k _ _ i hi)) s1 e
    obtain ⟨u, eu, m⟩ := rung_succ (H := H) k d w
    rw [eu] at q
    cases inj _ _ (s2 _ m) sE q

/-- An accepted (j, w) with the same w_0 has j ≤ k and w is the honest rung, or collision. -/
theorem cap (H : Inp C D → D) (k j : Nat) (c : C) (w : D)
    (e : down H j w = down H k (H (.eff k c))) :
    Collision H (fun i => i ∈ Inp.eff k c :: (ins H k (H (.eff k c)) ++ ins H j w)) ∨
    (j ≤ k ∧ w = rung H j (k - j) (H (.eff k c))) := by
  refine (coll_or_inj H _).imp id fun inj => cap_inj inj k k j c w (List.mem_cons_self ..)
    (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) e

/-- w_0 binds the cap level k and the contents c, or a collision. -/
theorem unique (H : Inp C D → D) (k k' : Nat) (c c' : C)
    (e : down H k' (H (.eff k' c')) = down H k (H (.eff k c))) :
    Collision H (fun i => i ∈ Inp.eff k c :: Inp.eff k' c' ::
      (ins H k (H (.eff k c)) ++ ins H k' (H (.eff k' c')))) ∨ (k = k' ∧ c = c') := by
  refine (coll_or_inj H _).imp id fun inj => ?_
  have a := cap_inj inj k k k' c _ (by simp) (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) e
  have b := cap_inj inj k' k' k c' _ (by simp) (fun i hi => by simp [hi])
    (fun i hi => by simp [hi]) e.symm
  have hk : k = k' := Nat.le_antisymm b.1 a.1
  subst hk
  have q := a.2
  rw [Nat.sub_self] at q
  have q2 := inj _ _ (by simp) (by simp) q
  injection q2 with _ q3
  exact ⟨rfl, q3.symm⟩

/-- If the change v covers the fee at the cap, it covers the fee at any accepted level, or a collision. -/
theorem funded (H : Inp C D → D) (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b) (k j v : Nat) (c : C) (w : D)
    (e : down H j w = down H k (H (.eff k c))) (hv : f k ≤ v) :
    Collision H (fun i => i ∈ Inp.eff k c :: (ins H k (H (.eff k c)) ++ ins H j w)) ∨ f j ≤ v :=
  (cap H k j c w e).imp id fun h => Nat.le_trans (mono _ _ h.1) hv

#print axioms cap
#print axioms unique
#print axioms funded
end Ladder
