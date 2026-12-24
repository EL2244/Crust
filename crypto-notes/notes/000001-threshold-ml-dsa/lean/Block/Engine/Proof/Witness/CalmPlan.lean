import Block.Engine.Proof.Witness.Plan
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Fq)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {β : Type}

def Clear (L : Layout G) (t : Task G) (f : Form) : Prop := ∀ p c, L.Shown t p c → f.1 (.inr (p, c)) = 0
def Depth : Rounds G β → ℕ → Prop
  | .done _, _ => True
  | .step _ _ _ k, n => 0 < n ∧ ∀ h, Depth (k h) (n - 1)
theorem depth_of_runs {F : Rounds G (Option β)} : ∀ {n}, Runs F n → Depth F n := by
  induction F with
  | done b => exact fun _ => trivial
  | step a b v k ih => exact fun h => ⟨h.1, fun x => ih x (h.2 x)⟩
theorem Depth.mono {F : Rounds G β} : ∀ {n m}, Depth F n → n ≤ m → Depth F m := by
  induction F with
  | done b => exact fun _ _ => trivial
  | step a b v k ih => exact fun h e => ⟨h.1.trans_le e, fun x => ih x (h.2 x) (Nat.sub_le_sub_right e 1)⟩
theorem all_of_within {ok : Form → Prop} {F : Rounds G β} : ∀ {n}, F.Within ok n → All ok F := by
  induction F with
  | done b => exact fun _ => trivial
  | step a b v k ih => exact fun h => ⟨h.2.1, fun x => ih x (h.2.2 x)⟩
variable (val : Var → Fq) (g : Coin) (y : Party G → Fin 6 → Fq)
def next (toss say : Bool) (v : List Form) (h : Heard G) : Heard G :=
  ⟨if toss then g else h.g, if say then y else h.y, v.map (fun f => f.on val + f.2)⟩
theorem truly_step (toss say : Bool) (v : List Form) (k : Heard G → Rounds G β) (h : Heard G) :
    truly val g y (.step toss say v k) h = let h' := next val g y toss say v h
      let r := truly val g y (k h') h'; (r.1, r.2.1, v.zip h'.v ++ r.2.2) := rfl
def Tossed : Rounds G β → Heard G → Prop
  | .done _, _ => True
  | .step toss say v k, h => (say = true → h.g = g) ∧ Tossed (k (next val g y toss say v h)) (next val g y toss say v h)
theorem tossed_of_lists {F : Rounds G (Option β)} : ∀ {say} (h : Heard G), F.Lists say → (say = true → h.g = g) →
    Tossed val g y F h := by
  induction F with
  | done b => exact fun _ _ _ => trivial
  | step a b v k ih =>
    rintro say h ⟨-, rfl, hL⟩ e
    exact ⟨e, ih _ _ (hL _) (by simp)⟩
theorem truly_ran (F : Rounds G β) : ∀ h : Heard G,
    F.Ran h (truly val g y F h).2.2 (truly val g y F h).1 (truly val g y F h).2.1 := by
  induction F with
  | done b => exact fun h => ⟨rfl, rfl, rfl⟩
  | step toss say v k ih =>
    intro h
    have e := truly_step val g y toss say v k h
    refine ⟨g, y, v.map (fun f => f.on val + f.2), (truly val g y (k (next val g y toss say v h)) (next val g y toss say v h)).2.2,
      (List.length_map _).ge, congrArg (·.2.2) e, ?_⟩
    rw [show (truly val g y (.step toss say v k) h).1 = _ from congrArg (·.1) e,
      show (truly val g y (.step toss say v k) h).2.1 = _ from congrArg (·.2.1) e]
    exact ih _ _
theorem truly_true (F : Rounds G β) : ∀ h : Heard G, ∀ x ∈ (truly val g y F h).2.2, x.2 = x.1.on val + x.1.2 := by
  induction F with
  | done b => exact fun h x hx => nomatch hx
  | step toss say v k ih =>
    intro h x hx
    rw [truly_step] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hv : i < v.length := by simp at hi; omega
      simp [next, List.getElem_append_left, hv]
    · exact ih _ _ x hx
theorem truly_all {ok : Form → Prop} (F : Rounds G β) : All ok F → ∀ h : Heard G, ∀ x ∈ (truly val g y F h).2.2, ok x.1 := by
  induction F with
  | done b => exact fun _ h x hx => nomatch hx
  | step toss say v k ih =>
    intro hF h x hx
    rw [truly_step] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hF.1 _ (List.of_mem_zip hx).1
    · exact ih _ (hF.2 _) _ x hx
end MoulinBlock.Engine.Witness.Calm
