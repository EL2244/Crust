import Aggregate.Descent.Main
/-! A small tree on tuples, in which honest nodes lose and a false inner digest wins, and a small game against the
challenger, which a player wins under its salt while a printed output rarely does. -/
noncomputable section
namespace Aggregate.Descent.Witness
open Classical Common Parts Proof

/-! ## Tuples -/
/-- Two blocks of one signer each, one coefficient, and digests that are their own phases. An inner statement is a phase. -/
abbrev Dig := Unit → ZMod 101
/-- The tuple of one signer with a given phase. -/
abbrev single (i : Bool) (v : ZMod 101) : Written Bool Dig := ⟨{i}, 1, 1, fun _ => v⟩
@[inherit_doc Dig] abbrev parts : Parts Bool := ⟨Unit, Bool, ZMod 101, Unit, Unit, Dig, single, 4, 4, fun _ => True, fun _ => True⟩
@[inherit_doc Dig] abbrev tree : Shape := parts.shape Unit 101 fun _ => True
/-- The trapdoor is planted at the signer `true`, with step 10 and no noise. The good digit is 1. -/
abbrev planted : parts.Run Unit 101 := ⟨(), ⟨0, 0, 0, 0, some true, fun X => X () = 1, 10, 4, 4⟩, .id _, Set.univ, True⟩
/-- The statement of a wrap. -/
abbrev wrapped (t : Written Bool Dig) : parts.Middle :=
  ⟨1, (), fun b => bif b then ⟨∅, 0, 0, 0⟩ else t, ()⟩
/-- The crossed join of two honest wraps. Each of its tuples is a sum with the empty tuple. -/
abbrev crossed : parts.Node := .join ⟨2, (), fun b => bif b then single false 0 else single true 10, ()⟩
  (wrapped (single true 10), (), ()) (wrapped (single false 0), (), ()) true

/-- The crossed join meets its relation and is tied, and none of its children is bad. A wrap over the phase 20 wins at
depth 0, and so does a wrap that reads the honest phase 10 in the other block. -/
def Small : Prop := (tree.rel crossed ∧ tree.tied planted crossed ∧ ∀ y ∈ tree.kids crossed, tree.bad planted y = false) ∧
  Win tree 0 ⟨planted, .wrap (wrapped (single true 20)) true 20, .inner true 20⟩ ∧
  Win tree 0 ⟨planted, .wrap (wrapped (single false 10)) false 10, .inner false 10⟩
theorem small : Small := by
  have d₁ : Decodable planted.trapdoor (⟨{true}, 1, 1, fun _ => 10⟩ : Tuple Bool Unit 101) :=
    ⟨rfl, by decide, by decide, fun _ => 1, 0, fun _ => rfl, fun h => absurd rfl (h true (by simp)), fun _ => by simp⟩
  have d₂ : Decodable planted.trapdoor (⟨{false}, 1, 1, fun _ => 0⟩ : Tuple Bool Unit 101) :=
    ⟨rfl, by decide, by decide, 0, 0, by simp, fun _ => rfl, fun _ => by simp⟩
  have d₀ := (join Bool Unit 101 planted.trapdoor).1
  refine ⟨⟨⟨⟨by simp, fun r => ?_⟩, trivial⟩, ⟨trivial, rfl, Set.subset_univ _, rfl, rfl⟩, fun (y : parts.Obj) hy => ?_⟩,
    ⟨⟨⟨rfl, rfl, rfl⟩, trivial⟩, ⟨trivial, rfl, Set.subset_univ _, rfl, rfl⟩, trivial, List.mem_singleton_self _, le_rfl,
      decide_eq_true ?_⟩, ⟨⟨rfl, rfl, rfl⟩, trivial⟩, ⟨trivial, rfl, Set.subset_univ _, rfl, rfl⟩, trivial,
      List.mem_singleton_self _, le_rfl, decide_eq_true ?_⟩
  · cases r <;> simp
  · have hy : @Membership.mem parts.Obj (List parts.Obj) _ (both _ ++ both _) y := hy
    simp only [both, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [decide_eq_false (not_not.2 d₁), decide_eq_false (not_not.2 d₀), decide_eq_false (not_not.2 d₂),
      decide_eq_false (not_not.2 d₀)]
  · rintro ⟨-, -, -, X, ν, hg, -, hr⟩
    obtain ⟨l, u, hp⟩ := hr ()
    have hX : X () = 1 := hg ⟨true, by simp, rfl⟩
    have hν : ν () = 0 := by simp at l u; omega
    rw [hX, hν] at hp
    exact absurd hp (by decide)
  · rintro ⟨-, -, -, X, ν, -, hz, hr⟩
    obtain ⟨l, u, hp⟩ := hr ()
    have hν : ν () = 0 := by simp at l u; omega
    rw [hz (by simp), hν] at hp
    exact absurd hp (by decide)

/-! ## Salts -/
/-- A form with one list and sixteen salts. -/
abbrev salted : Form ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure none, fun _ _ _ => pure False⟩ (noDigest Unit) :=
  ⟨Unit, Unit, Unit, Fin 16, ⟨Empty, Unit, Unit, Unit, fun _ _ => True, fun _ _ => pure True, fun _ _ _ => ()⟩,
    fun _ => False, fun _ _ _ => True, fun _ _ _ => (), fun _ => [], fun _ _ => (), fun _ _ => ∅, fun _ _ _ => (),
    fun _ _ _ => ()⟩
/-- A node is a salt, which is tied if the challenger gave it. Its one child does not decode. -/
abbrev underSalt : Shape := ⟨List (Unit × Fin 16), Unit, Fin 16, fun _ => 0, fun _ => [()], fun _ => True,
  fun r w => ((), w) ∈ r, fun _ => True, fun _ => True, fun _ _ => true, fun _ _ => False⟩
/-- The player asks for one salt, and hands over `f` of it. -/
abbrev asks (f : Fin 16 → Fin 16) : salted.Player (Move underSalt Unit) :=
  ⟨Unit, pure ((), ()), fun _ _ _ _ => (fun s => ((), f s, ())) <$> call ()⟩
/-- The player that uses its salt wins. The player that prints a salt wins once in sixteen runs at most. -/
def Salts : Prop := pr (law (fun h _ => h.lists) (asks id)) (Win underSalt 0) = 1 ∧
  pr (law (fun h _ => h.lists) (asks fun _ => 0)) (Win underSalt 0) ≤ 1 / 16
theorem salts : Salts := by
  constructor
  · rw [law, pr_map, pr_law]
    simp [challenge, out, Win, ind, ENNReal.tsum_mul_right, PMF.tsum_coe]
  · have := printed (F := salted) (S := underSalt) (fun h (_ : Unit) => h.lists) id {0} (asks fun _ => 0) 1 0
      (fun _ _ _ h => ⟨(), h⟩) fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
    refine le_trans (le_of_eq ?_) (this.trans (by simp))
    simp only [law, pr_map, pr_law]
    simp [challenge, out]
end Aggregate.Descent.Witness
