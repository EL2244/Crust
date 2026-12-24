import LowerBounds.Aggregate.Salt.Proof
/-! # A tree that meets the premises, and a control

Each node draws a salt `ρ`, hashes it to a challenge `y` and answers with a secret value `a(ρ, y)`, which the verifier can
check. The simulator knows one pair `(y, a(ρ, y))` for each salt of its node and programs it. The root object lists all
salts and answers. This tree is flat and its verifier calls every point; `Chain.lean` has nested nodes with a perfect
simulator. -/
noncomputable section
namespace LowerBounds.Aggregate.Salt.Witness
open Classical Function Finset LowerBounds.Oracle
variable (n : ℕ) (R Y Z : Type)

/-- Calls the oracle at each listed point and checks the answer. -/
def checkAll {X : Type} (ok : X → Y → Prop) : List X → Alg X Y Bool
  | [] => .ret true
  | x :: l => .ask () x fun y => if ok x y then checkAll ok l else .ret false

theorem check_run {X : Type} (ok : X → Y → Prop) (G : X → Y) (l : List X) :
    ((checkAll Y ok l).run G = true → (∀ x ∈ l, ok x (G x)) ∧ asked G (checkAll Y ok l) = l) ∧
    ((∀ x ∈ l, ok x (G x)) → (checkAll Y ok l).run G = true) ∧ (asked G (checkAll Y ok l)).length ≤ l.length := by
  induction l with
  | nil => simp [checkAll, Tree.run, asked, Tree.tr]
  | cons x l ih =>
    by_cases h : ok x (G x)
    · simp only [checkAll, Tree.run, asked, Tree.tr, if_pos h, List.map_cons, List.forall_mem_cons, List.length_cons] at ih ⊢
      exact ⟨fun e => ⟨⟨h, (ih.1 e).1⟩, by rw [(ih.1 e).2]⟩, fun e => ih.2.1 e.2, Nat.succ_le_succ ih.2.2⟩
    · simp [checkAll, Tree.run, asked, Tree.tr, h]

variable [Fintype R] [Fintype Y] [Fintype Z] [Nonempty R] [Nonempty Y] [Nonempty Z]

def tree : Merge (Fin n × R) Y (Fin n → R × Z) n where
  Ω := (Fin n × R × Y → Z) × (Fin n × R → Y)
  V := (Fin n × R × Y → Z) × (Fin n × R → Y)
  R := R
  T := R
  Obj := Fin n × R × Z
  shown u ω := (fun p => if p.1 = u then ω.1 (u, p.2.1, ω.2 (u, p.2.1)) else ω.1 p, ω.2)
  obj u ω G r := (u, r u, ω.1 (u, r u, G (u, r u)))
  root ω G r u := (r u, ω.1 (u, r u, G (u, r u)))
  above u v G r o w := if w = u then o.2 else (r w, v.1 (w, r w, G (w, r w)))
  points o _ := {(o.1, o.2.1)}
  sim u v _ τ := ((u, τ, v.1 (u, τ, v.2 (u, τ))), [((u, τ), v.2 (u, τ))])
  ver ω a := checkAll Y (fun x y => (a x.1).2 = ω.1 (x.1, x.2, y)) (List.ofFn fun u => (u, (a u).1))
  root_eq u ω G r := by funext w; by_cases h : w = u <;> simp [h]
  order u v h ω G r ρ := by simp [update_of_ne h.ne]

abbrev Cs := ((Fin n × R × Y → Z) × (Fin n × R → Y)) × (Fin n × R → Y) × (Fin n → R) × R

omit [Fintype R] in
theorem forge_le {_ : Fintype (Cs n R Y Z)} (u : Fin n) : (Pr fun z : Cs n R Y Z =>
    z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) = z.1.1 (u, z.2.2.2, z.2.1 (u, z.2.2.2))) ≤
      1 / Fintype.card Y + 1 / Fintype.card Z := by
  let lG : Lens (Cs n R Y Z) Y :=
    ⟨fun z => z.2.1 (u, z.2.2.2), fun z y => (z.1, update z.2.1 (u, z.2.2.2) y, z.2.2), by simp, by simp, by simp⟩
  let lA : Lens (Cs n R Y Z) Z := ⟨fun z => z.1.1 (u, z.2.2.2, z.2.1 (u, z.2.2.2)),
    fun z c => ((update z.1.1 (u, z.2.2.2, z.2.1 (u, z.2.2.2)) c, z.1.2), z.2), by simp, by simp, by simp⟩
  have h1 : (Pr fun z : Cs n R Y Z => z.2.1 (u, z.2.2.2) = z.1.2 (u, z.2.2.2)) ≤ 1 / Fintype.card Y :=
    lG.Pr_le fun z => Pr_le_inv fun a b ha hb => by simp [lG] at ha hb; rw [ha, hb]
  have h2 : (Pr fun z : Cs n R Y Z => z.2.1 (u, z.2.2.2) ≠ z.1.2 (u, z.2.2.2) ∧
      z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) = z.1.1 (u, z.2.2.2, z.2.1 (u, z.2.2.2))) ≤ 1 / Fintype.card Z :=
    lA.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [lA, update_self] at ha hb
      have ne : (u, z.2.2.2, z.1.2 (u, z.2.2.2)) ≠ (u, z.2.2.2, z.2.1 (u, z.2.2.2)) := by simpa using ha.1.symm
      rw [update_of_ne ne] at ha hb
      rw [← ha.2, ← hb.2]
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun e => ⟨e, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))

theorem sure {Ω : Type} {_ : Fintype Ω} [Nonempty Ω] {E : Ω → Prop} (h : ∀ z, E z) : 1 - 0 ≤ Pr E := by
  rw [Pr_congr (F := fun _ => True) fun z => iff_true_intro (h z), Pr_true, sub_zero]

theorem mono {Ω : Type} {_ : Fintype Ω} {E F : Ω → Prop} (h : ∀ z, E z → F z) : Pr E ≤ Pr F := Pr_mono h
theorem one {Ω : Type} {_ : Fintype Ω} {E : Ω → Prop} : Pr E ≤ 1 := Pr_le_one _

theorem never {Ω : Type} {_ : Fintype Ω} {E F : Ω → Prop} (h : ∀ z, ¬ E z) : Pr E ≤ Pr F + 0 := by
  rw [add_zero]; exact Pr_mono fun z hz => (h z hz).elim

theorem nowhere {Ω : Type} {_ : Fintype Ω} {E : Ω → Prop} (h : ∀ z, ¬ E z) : Pr E ≤ 0 :=
  (Pr_mono (F := fun _ => False) h).trans Pr_false.le

omit [Nonempty R] in
theorem salt_le (u : Fin n) (r : Fin n → R) (x : Fin n × R) :
    (Pr fun ρ => x ∈ ({(u, update r u ρ u)} : Finset (Fin n × R))) ≤ 1 / Fintype.card R :=
  Pr_le_inv fun a b ha hb => by
    simp only [update_self, mem_singleton] at ha hb; exact congrArg Prod.snd (ha.symm.trans hb)

/-- The premises hold with no error in completeness or simulation. -/
theorem premises : (tree n R Y Z).Premises n 0 (1 / Fintype.card Y + 1 / Fintype.card Z) 0 (1 / Fintype.card R) 0 where
  calls ω a G := (check_run Y _ G _).2.2.trans (by simp)
  complete := sure fun z => (check_run Y _ z.2.1 _).2.1 fun x hx => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx; rfl
  unforged u := by
    refine le_trans (mono fun z hz => ?_) (forge_le n R Y Z u)
    have := ((check_run Y _ z.2.1 _).1 hz).1 (u, ((tree n R Y Z).forged u z u).1) (List.mem_ofFn.2 ⟨u, rfl⟩)
    simpa [tree, Merge.forged, Merge.simulated] using this
  own u z p hp := by
    obtain rfl := List.mem_singleton.1 hp; exact mem_singleton_self _
  simulates u := never fun z hz =>
    hz.2 (u, z.2.2.1 u) (((check_run Y _ z.2.1 _).1 hz.1).2.symm ▸ List.mem_ofFn.2 ⟨u, rfl⟩) (mem_singleton_self _)
  salted := nowhere fun z e => e fun u r x => salt_le n R u r x

/-- A tree whose verifier accepts an empty root object. -/
def empty : Merge (Fin n × R) Y Unit n :=
  { tree n R Y Z with
    root := fun _ _ _ => (), above := fun _ _ _ _ _ => (), ver := fun _ _ => .ret true, root_eq := fun _ _ _ _ => rfl }

/-- **Control.** With unforgeability dropped (`ε = 1`) all other premises hold, and the bound for `ε = 0` fails. -/
theorem control (hn : 0 < n) : (empty n R Y Z).Premises 0 0 1 0 (1 / Fintype.card R) 0 ∧
    ¬ (1 - 0 - 0 - n * (0 + 0) / ((0 : ℕ) + 1) : ℝ) ≤
      Fintype.card Unit * (n.choose 0 * ((0 : ℕ) * (1 / Fintype.card R)) ^ (n - 0)) := by
  refine ⟨⟨fun _ _ _ => le_rfl, sure fun _ => rfl, fun _ => one, fun u z p hp => ?_, fun u => ?_,
    nowhere fun z e => e fun u r x => salt_le n R u r x⟩, by simp [hn.ne']⟩
  · obtain rfl := List.mem_singleton.1 hp; exact mem_singleton_self _
  · rw [add_zero]; exact mono fun z _ => ⟨rfl, fun x hx => (List.not_mem_nil hx).elim⟩
end LowerBounds.Aggregate.Salt.Witness
