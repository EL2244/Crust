import SeedEngine.Witness.GameSmall
import SeedEngine.Proof.Honest
/-! # An honest batch under a strict profile

Three of four holders add private values at a sum place. Each sends the cell of its padded term, and the reply has four bits.
The profile refuses a string of 16 or more, each reply outside round 1, and a request with another than the fixed salt at the holder that is no target. A
plan fits this profile, and the batch passes. -/
noncomputable section
namespace SeedEngine.Witness.Strict
open Common Finset Function Classical Setting Small
open scoped ENNReal

/-- The cell of a residue, for cells of 1023 residues. -/
def cell (d : Z) : Z := (d.val / 1023 : ℕ)

/-- The program with one sum place, at which each preparer adds its private value. Holder 3 is no target. -/
@[reducible] def cutting : G.Program := prog {0, 1, 2} (.sum {0, 1, 2} (fun _ o _ _ => o.priv) [] cell true) none fun _ => none

/-- The strict profile. -/
@[reducible] def strict : G.Profile :=
  { profile fun _ => cutting with
    parse x := if x.salt 3 = default then some ⟨cutting, x.salt, fun _ _ => x.source⟩ else none
    read P r e := if r = 1 ∧ ZMod.val (n := q) e < 16 then (profile fun _ => cutting).read P r e else none }

/-- The plan: the coordinator returns the top four of thirteen bits of the sum of the cells. -/
def plan (known : G.Table) (x : Fin 4 → Z) : G.Plan where
  prog := cutting
  known := known
  lasting _ l := l.elim
  priv := x
  salt _ := default
  name ν := ⟨false, ν, default, default, false⟩
  source _ _ := (default, false)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := (((∑ j, ZMod.val (n := q) (m j)) / 2 ^ 9 % 16 : ℕ) : Z)
  write _ m := m (.prog ())
  lead := 0

theorem row_eq (c o W v l) : cutting.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Program.Linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : cutting.Shape strict where
  preparers := ⟨Subset.refl _, three⟩
  places p := by simp [Program.Fitted, Program.span]
  depth := le_rfl
  claims c := c.elim
  outputs _ := nofun
  link h := absurd h Finset.not_nonempty_empty
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inl (by simp [Program.entries, row_eq])

theorem good : cutting.Good (matching cutting) strict := by
  have no : ¬ cutting.Matched () := id
  have sealed : cutting.Sealed := fun _ => trivial
  have same : ∀ h h', (matching cutting).Alike h h' → h = h' := fun h h' k => by
    rw [matching, if_neg no] at k
    exact hand_ext (known_ext k.1 k.2.1) k.2.2.1 k.2.2.2
  refine ⟨shape, fun c W v _ b _ l _ => by simp [row_eq, Row.value], fun _ _ _ c => c.elim, fun t => ?_,
    fun _ _ _ _ _ _ _ _ k => absurd k no, ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_,
    fun k => absurd sealed k, fun k => absurd k Finset.not_nonempty_empty⟩
  · rw [matching, if_neg no]
    exact ⟨fun b k _ => by simpa [pick] using k, fun m => ⟨t G.plus, by simp [pick], fun p k => absurd k no⟩⟩
  · obtain rfl := same _ _ k
    exact ⟨fun x x' e e' p ⟨S, φ, k⟩ => (by cases k), fun e e' p S term ws cut k => by simp [Program.summed, Program.linear],
      by simp, by simp, by simp⟩
  · obtain rfl := same _ _ k
    simp

theorem strict_ok : strict.Ok matching where
  good x y e := by
    dsimp only at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
      (card_le_one.2 fun a ha => ?_))⟩
    obtain ⟨_, _, k, -⟩ := (mem_filter.1 ha).2
    cases k
  two := show 2 ≤ 5 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

theorem plan_fits (known x) : (plan known x).Fits strict where
  parse ν k := if_pos (k 3 fun h => absurd h.1 (show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide))
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m lo hi := fun ⟨k, t, a, ⟨d, _, f⟩, e⟩ => by
    obtain rfl : r = 1 := le_antisymm (hi.trans_eq (by simp [Program.last, Program.closing, Program.span, Program.height, plan])) lo
    have small : ZMod.val (n := q) (m (.prog ())) < 16 := by
      rw [e () rfl, show (plan known x).prog.inView a () = a () from rfl, (f () le_rfl).2]
      exact (ZMod.val_natCast _ _).trans_lt ((Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (by decide)))
    refine (if_pos ⟨rfl, small⟩).trans (congrArg some (funext fun y => ?_))
    cases y with
    | prog p => rfl
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | level c i _ => exact i.elim0
    | bundle b => exact b.elim
    | coin b =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg Finset.not_nonempty_empty))).symm
    | opened c s =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg fun f => f rfl))).symm

/-- **A strict profile has a plan.** It meets all premises of the theorem, refuses each string of 16 or more, each reply outside round 1 and each request
with another salt at holder 3, and the honest targets always pass. -/
theorem passes (known hid : G.Table) (x : Fin 4 → Z) :
    G.Ok ∧ strict.Ok matching ∧ (plan known x).Fits strict ∧ (∀ P r (e : Z), r ≠ 1 ∨ 16 ≤ e.val → strict.read P r e = none) ∧
    (∀ n : Name, n.salt 3 ≠ default → strict.parse n = none) ∧
    ∀ r ∈ (lawWith (real strict).answer ((plan known x).run strict) (Real.first hid, fun _ => none)).support,
      (r.1.2.2 1).isSome ∧ (r.1.2.2 2).isSome := by
  refine ⟨ok, strict_ok, plan_fits known x, fun P r e k => if_neg fun c => k.elim (· c.1) (·.not_gt c.2), fun n k => if_neg k, fun r hr => ?_⟩
  have := Proof.Honest.passes G ok _ _ (plan known x) good (plan_fits known x) hid
  rw [show (plan known x).prog.nodeChance = 0 by simp [Program.nodeChance, plan], nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  obtain ⟨-, -, g, y, -, out⟩ := (not_not.1 (this r hr)).resolve_right (by
    rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, Finset.not_nonempty_empty k])
  exact ⟨by rw [out 1 ⟨show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide, by decide⟩]; rfl,
    by rw [out 2 ⟨show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide, by decide⟩]; rfl⟩

end SeedEngine.Witness.Strict
