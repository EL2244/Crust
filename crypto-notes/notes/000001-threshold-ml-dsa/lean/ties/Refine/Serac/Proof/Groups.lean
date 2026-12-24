import Refine.Serac.Statement.Groups
import Refine.Serac.Proof.Bounded
/-! # The groups of the code in the model -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Finset
open serac.profile (Profile)
open Refine.NunatakCores (block chain groups lines)
open _root_.MoulinCores (Engine Place)
open Terms Terms.Proof
variable {p : Profile}

theorem lines_mem (hp : Row p) : (T p ≤ 5 → T p = f p + 1 ∨ lines p.cores = 1) ∧ 0 < lines p.cores ∧
    (5 < T p → T p ≠ f p + 1 ∧ (T p, lines p.cores) ∈ [(7, 2), (9, 3), (17, 5)]) :=
  (by decide : ∀ l ∈ allRows, ∀ y ∈ (table l[0]! l[1]! l[2]!).map (·.2), (l[0]! ≤ 5 → l[0]! = l[2]! + 1 ∨ y.1 = 1) ∧ 0 < y.1 ∧
    (5 < l[0]! → l[0]! ≠ l[2]! + 1 ∧ (l[0]!, y.1) ∈ [(7, 2), (9, 3), (17, 5)])) _ hp.mem _ (chain_table hp)
theorem groups_pos (hp : Row p) : 0 < groups p.cores (block p.cores) := by
  obtain ⟨-, -, lo, -⟩ := hp.cores.block_eq
  have := (lines_mem hp).2.1
  exact Nat.div_pos (by omega) this
/-- The number of the group of a place. -/
def groupOf (p : Profile) (i : Place) : ℕ := groups p.cores (block p.cores) * (i.val / block p.cores) + i.val % block p.cores % groups p.cores (block p.cores)
theorem groupOf_eq (hp : Row p) (i j : Place) : groupOf p i = groupOf p j ↔ SameGroup p i j := by
  have g := groups_pos hp
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [groupOf, groupOf, h.1, h.2]⟩
  · have := congrArg (· / groups p.cores (block p.cores)) h
    simpa only [groupOf, Nat.mul_add_div g, Nat.div_eq_of_lt (Nat.mod_lt _ g), add_zero] using this
  · have := congrArg (· % groups p.cores (block p.cores)) h
    simpa only [groupOf, Nat.mul_add_mod, Nat.mod_mod] using this
theorem groupOf_lt (hp : Row p) (i : Place) : groupOf p i < groups p.cores (block p.cores) * stages p := by
  have e := hp.cores.block_eq.1
  have : i.val / block p.cores < stages p := Nat.div_lt_of_lt_mul (i.2.trans_eq (e.symm.trans (Nat.mul_comm _ _)))
  have a := Nat.mul_le_mul_left (groups p.cores (block p.cores)) (Nat.succ_le_of_lt this)
  have b := Nat.mod_lt (i.val % block p.cores) (groups_pos hp)
  rw [Nat.mul_succ] at a
  unfold groupOf; omega
theorem sameBlock_of (hp : Row p) (ht : T p ≤ 5) {i j : Place} (h : SameGroup p i j) : SameBlock p i j := by
  refine ⟨h.1, fun S => ?_⟩
  rcases (lines_mem hp).1 ht with k | k
  · have a := (blockAt_mem hp S i.val).1
    have b := (blockAt_mem hp S j.val).1
    rw [blocks, if_pos (hp.first_iff.2 k), List.mem_singleton] at a b
    rw [a, b]
  · have := h.2
    simp only [groups, k, Nat.add_sub_cancel, Nat.div_one, Nat.mod_mod] at this
    rw [blockAt, blockAt, this]
/-- The blocks of the code, as classes of places. -/
def blockSetoid (p : Profile) : Setoid Place :=
  ⟨SameBlock p, fun _ => ⟨rfl, fun _ => rfl⟩, fun h => ⟨h.1.symm, fun S => (h.2 S).symm⟩, fun h h' => ⟨h.1.trans h'.1, fun S => (h.2 S).trans (h'.2 S)⟩⟩

theorem asCoded_holds : AsCoded := fun p x hp hx ht => by
  obtain ⟨e, π, cuts, ok, serves, m, dev⟩ := instances_holds p x hp hx
  let e' : Engine := { e with
    groups := groups p.cores (block p.cores) * stages p
    seat := ⟨fun i => (⟨groupOf p i, groupOf_lt hp i⟩, (e.seat i).2), fun i j h => by
      have g := (groupOf_eq hp i j).1 (congrArg (·.1.val) h)
      have l : (e.seat i).2.val = (e.seat j).2.val := congrArg (·.2.val) h
      rw [cuts.line, cuts.line] at l
      refine Fin.ext ?_
      rw [← Nat.div_add_mod i.val (block p.cores), ← Nat.div_add_mod j.val (block p.cores), g.1,
        ← Nat.div_add_mod (i.val % _) (groups p.cores (block p.cores)), ← Nat.div_add_mod (j.val % _) (groups p.cores (block p.cores)), l, g.2]⟩ }
  letI : Fintype (Quotient (blockSetoid p)) := Fintype.ofFinite _
  let φ := Fintype.equivFin (Quotient (blockSetoid p))
  let rep (b : Fin (Fintype.card (Quotient (blockSetoid p)))) : Place := (φ.symm b).out
  have near (i : Place) : SameBlock p (rep (φ ⟦i⟧)) i := by
    simp only [rep, Equiv.symm_apply_apply]; exact Quotient.mk_out (s := blockSetoid p) i
  let π' : Model := { e.onto π with
    slots := _, slot := fun i => φ ⟦i⟧, stage := fun b => π.stage (π.slot (rep b)), openers := fun c b => π.openers c (π.slot (rep b)) }
  have crew (c) (S) (h : Crew p (π := e.onto π) c S) (i : Place) (j) : j ∈ π'.openers c (π'.slot i) ↔ (blockAt p S i.val).2.2.testBit j.val :=
    (h.2.2 _ j).trans (by rw [(near i).2 S])
  have fits : π'.Ok := ⟨m.ok.scale, m.ok.sizes, m.ok.widths, fun b => m.ok.stages _, fun c b => m.ok.openers c _, fun c j hj => by
    obtain ⟨S, h⟩ := m.crews.1 c
    exact (m.ok.places c j hj).trans_eq (congrArg card (filter_congr fun i _ => (h.2.2 i j).trans (crew c S h i j).symm)), m.ok.range⟩
  have ok' : e'.Ok π'.r π'.r₂ := ⟨ok.sizes, ok.rank, ok.short⟩
  have same (i j : Place) : π'.slot i = π'.slot j ↔ SameBlock p i j := φ.injective.eq_iff.trans Quotient.eq
  have seats (i j : Place) : (e'.seat i).1 = (e'.seat j).1 ↔ SameGroup p i j := Fin.ext_iff.trans (groupOf_eq hp i j)
  have serves' : e'.Serves π' := ⟨serves.1, serves.2.1, fun i j h => (same i j).2 (sameBlock_of hp ht ((seats i j).1 h))⟩
  refine ⟨e', π', ⟨cuts.chain, cuts.sizes, cuts.line⟩, ok', serves', ⟨(MoulinCores.Main.engineFits _ π' ok' serves').1 fits, m.sizes,
    fun i => ⟨(m.places _).1.trans (near i).1, (m.places i).2⟩, fun c => (m.crews.1 c).imp fun S h => ⟨h.1, h.2.1, crew c S h⟩,
    fun S hS => (m.crews.2 S hS).imp fun c h => ⟨h.1, h.2.1, crew c S h⟩⟩, dev, seats, same, fun b => ⟨rep b, ?_⟩⟩
  show φ ⟦(φ.symm b).out⟧ = b
  rw [Quotient.out_eq, Equiv.apply_symm_apply]

/-- With the first t holders as signers, holder 0 opens place 0 and not the next place of its group. -/
theorem crossing : ∀ y ∈ [(7, 2), (9, 3), (17, 5)], ∀ s ∈ [1, 2, 3], let t := y.1; let n := 1536 / s; let g := (n + y.2 - 1) / y.2
    let at' (l : ℕ) : Part := (((List.range t).map fun b => (b * n / t, (b + 1) * n / t - b * n / t, openers (2 ^ t - 1) t b)).find? fun x => l % n < x.1 + x.2.1).getD default
    g < n ∧ (members (2 ^ t - 1)).card = t ∧ (at' 0).2.2.testBit 0 = true ∧ (at' g).2.2.testBit 0 = false := by decide +kernel
theorem crossed_holds : Crossed := fun p hp ht => by
  obtain ⟨second, mem⟩ := (lines_mem hp).2.2 ht
  have z := hp.sizes
  obtain ⟨-, -, -, hi, -⟩ := hp.cores.block_eq
  obtain ⟨lt, card, zero, next⟩ := crossing _ mem _ hp.stages_mem
  change groups p.cores (block p.cores) < block p.cores at lt
  have two := Nat.pow_le_pow_right two_pos z.2.2.2.2.1
  have pos := Nat.two_pow_pos (T p)
  have chosen : Chosen p (2 ^ T p - 1) := ⟨card, by omega⟩
  let i : Place := ⟨0, by omega⟩
  let j : Place := ⟨groups p.cores (block p.cores), by omega⟩
  have same : SameGroup p i j :=
    ⟨by simp only [i, j, Nat.zero_div, Nat.div_eq_of_lt lt], by simp only [i, j, Nat.zero_mod, Nat.mod_eq_of_lt lt, Nat.mod_self]⟩
  have ne (a : (blockAt p (2 ^ T p - 1) j.val).2.2.testBit 0 ↔ (blockAt p (2 ^ T p - 1) i.val).2.2.testBit 0) : False := by
    rw [blockAt, blockAt, blocks, if_neg fun k => second (hp.first_iff.1 k)] at a
    exact Bool.false_ne_true (next.symm.trans (a.2 zero))
  refine ⟨⟨_, i, j, chosen, same, fun h => ne (by rw [h])⟩, fun π m e he s => ?_⟩
  obtain ⟨c, hc⟩ := m.crews.2 _ chosen
  have a := hc.2.2 i ⟨0, by have := m.sizes.1; omega⟩
  rw [s.2.2 i j (he i j same), hc.2.2] at a
  exact ne a

end Refine.Serac.Proof
