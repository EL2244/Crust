import Refine.MoulinMajorityFull.Proof.Values
import Refine.MoulinMajorityFull.Proof.RelayWords
import Refine.MoulinMajorityFull.Stock.Statement.Plain
/-! # A move to a committee passes, and one shared host key stops it -/
open Common Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Witness
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full moulin_majority_full.signer Classical

/-- Three committees of 3 of 3 have the form that the code reads. The test before a resharing passes from old to new. The third one
differs from new in its last host key alone, which is the first host key of old, and the test refuses it. No claim says that ML-KEM
takes these host keys. -/
def Apart : Prop := ∃ old new shared : values.Committee, (∀ c ∈ [old, new, shared], CommitteeFits (bytes c.val) ∧
    committeeThreshold (bytes c.val) = 3 ∧ committeeSize (bytes c.val) = 3) ∧
  (bytes shared.val).take 3139 = (bytes new.val).take 3139 ∧ (bytes shared.val).drop 4707 = (bytes new.val).drop 4707 ∧
  hostAt (bytes shared.val) 2 = hostAt (bytes old.val) 0 ∧
  values.Committee.may_reshare_to old new = ok (.Ok ()) ∧ values.Committee.may_reshare_to old shared = ok (.Err .BadResharing)
/-- From the start of a play at the seeds s, two moves of the game register the committees old and new. -/
def Registers (k : Kit Stock.twin) (P : Program Stock.twin) (g : Tables) (old new : Bytes) : Prop := ∃ s, ∀ N u,
  let r := World.move k N P g u (.committee 0 old) { pk := fun j => (k.K.gen (s j)).1, seeds := s }
  r.1 = true ∧ (World.move k N P g u (.committee 1 new) r.2).1 = true
/-- In the game on code at two committees of 3 of 3, under the stand-in for ML-KEM. If each party has its own host, two committees
register and the relay's test on a move between them passes. If two hosts serve both committees, two committees register that meet
the tests on order and title, and the relay's test passes on no two registered committees. -/
def Registered : Prop := ∀ (P : Program Stock.twin) (g : Tables),
  (∃ old new, Registers ⟨TopWitness.kem2, id, 2 ^ 20⟩ P g old new ∧ Moves (⟨TopWitness.kem2, id, 2 ^ 20⟩ : Kit Stock.twin) old new 1) ∧
  (∃ old new, Registers Stock.twinKit P g old new ∧ orderNo (Words.labelOf old) < orderNo (Words.labelOf new) ∧
    Words.titleOf old = Words.titleOf new) ∧
  ∀ (w w' : World P g) (a b : Bytes) n, w'.pk = w.pk → w.Fits Stock.twinKit 0 a → w'.Fits Stock.twinKit 1 b →
    ¬ Moves Stock.twinKit a b n ∧ ¬ Moves Stock.twinKit b a n

def cohort (a b c o : Fin 256) : Bytes :=
  [3, 3, 97] ++ .replicate 1568 a ++ .replicate 1568 b ++ .replicate 1568 c ++ o :: .replicate 95 0
def held (a b c o : Fin 256) : values.Committee := .from (unbytes (cohort a b c o)) (by
  have := Code.usize_big
  simp only [unbytes, cohort, List.length_map, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega)
theorem held_val (a b c o) : bytes (held a b c o).val = cohort a b c o := by rw [held, alloc.vec.Vec.from_val, bytes_unbytes]

set_option maxRecDepth 100000 in
theorem apart : Apart := by
  have fits (a b c o) (h : CommitteeFits (cohort a b c o)) : CommitteeFits (bytes (held a b c o).val) := held_val .. ▸ h
  have f1 := fits 1 2 3 0 (by constructor <;> decide +kernel)
  have f2 := fits 4 5 6 1 (by constructor <;> decide +kernel)
  have f3 := fits 4 5 1 1 (by constructor <;> decide +kernel)
  obtain ⟨_, e2, rfl⟩ := spec_imp_exists (may_reshare_to_spec f1 f2)
  obtain ⟨_, e3, rfl⟩ := spec_imp_exists (may_reshare_to_spec f1 f3)
  refine ⟨held 1 2 3 0, held 4 5 6 1, held 4 5 1 1, by
    simp only [List.forall_mem_cons]; exact ⟨⟨f1, by rw [held_val]; exact ⟨rfl, rfl⟩⟩, ⟨f2, by rw [held_val]; exact ⟨rfl, rfl⟩⟩,
      ⟨f3, by rw [held_val]; exact ⟨rfl, rfl⟩⟩, nofun⟩, ?_, ?_, ?_,
    e2.trans (congrArg _ (if_pos ?_)), e3.trans (congrArg _ (if_neg fun m => m.2.2.2 2 ?_ 0 ?_ ?_))⟩
  all_goals simp only [held_val, Words.mayReshare, Words.labelOf, Words.titleOf]
  all_goals decide +kernel

theorem memG {G : Setup} (ρ : ℕ) (j : Party G) : j ∈ G.members ρ ↔ G.committee j = ρ := by
  unfold Setup.members; simp
theorem mem (ρ : ℕ) (j : Fin 6) : (j : Party Stock.twin) ∈ Stock.twin.members ρ ↔ j.val / 3 = ρ := memG (G := Stock.twin) ρ j
theorem memF (ρ : ℕ) (j : Fin 6) : j ∈ (Finset.univ.filter fun j : Fin 6 => j.val / 3 = ρ) ↔ j.val / 3 = ρ := by simp
theorem card (ρ : ℕ) (h : ρ < 2) : (Stock.twin.members ρ).card = 3 := by
  have : Stock.twin.members ρ = (Finset.univ.filter fun j : Fin 6 => j.val / 3 = ρ : Finset (Fin 6)) :=
    Finset.ext fun j => (mem ρ j).trans (memF ρ j).symm
  rw [this]; interval_cases ρ <;> rfl
theorem cor (j : Fin 6) : (j : Party Stock.twin) ∈ Stock.twin.corrupt ↔ (j = 0 ∨ j = 3) := by
  show j ∈ ({0, 3} : Finset (Fin 6)) ↔ _; simp

/-- Two committees of 3 of 3, each party its own host. -/
def twinOwn : Kit Stock.twin := ⟨TopWitness.kem2, id, 2 ^ 20⟩
def seedOf (j : Fin 6) : Dig := fun _ => .ofNat 256 (j.val + 1)
def pkOf (j : Fin 6) : Bytes := (TopWitness.kem2.gen (seedOf j)).1
def oldB : Bytes := [3, 3, 97] ++ .replicate 1568 7 ++ pkOf 1 ++ pkOf 2 ++ 0 :: .replicate 95 0
def newB : Bytes := [3, 3, 97] ++ .replicate 1568 8 ++ pkOf 4 ++ pkOf 5 ++ 1 :: .replicate 95 0
theorem places (d : Bytes) (ρ : ℕ) (h : ∀ j : Fin 6, j.val / 3 = ρ → if j = 0 ∨ j = 3 then
      ∀ i : Fin 6, hostAt d (j.val % 3 + 1 - 1) ≠ pkOf i else hostAt d (j.val % 3 + 1 - 1) = pkOf j) :
    ∀ j ∈ Stock.twin.members ρ, if j ∈ Stock.twin.corrupt then ∀ i, (d.drop (3 + 1568 * (Stock.twin.point j - 1))).take 1568 ≠ pkOf (twinOwn.host i)
      else (d.drop (3 + 1568 * (Stock.twin.point j - 1))).take 1568 = pkOf (twinOwn.host j) := by
  intro j hj
  have x := h j ((mem ρ j).1 hj)
  by_cases c : j ∈ Stock.twin.corrupt
  · rw [if_pos c]; rw [if_pos ((cor j).1 c)] at x; exact x
  · rw [if_neg c]; rw [if_neg (mt (cor j).2 c)] at x; exact x
set_option maxRecDepth 100000 in
theorem moves_met (P : Program Stock.twin) (g : Tables) :
    (({ pk := pkOf, seeds := seedOf } : World P g).Fits twinOwn 0 oldB) ∧
    (({ pk := pkOf, seeds := seedOf, committees := [(0, oldB)] } : World P g).Fits twinOwn 1 newB) ∧
    Moves twinOwn oldB newB 1 ∧ Words.mayReshare oldB newB := by
  refine ⟨?_, ?_, ⟨⟨?_, fun _ _ => trivial⟩, ?_⟩, ?_⟩
  · unfold World.Fits; rw [card 0 (by decide)]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, nofun, places oldB 0 (by decide +kernel)⟩
  · unfold World.Fits; rw [card 1 (by decide)]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x hx => ?_, places newB 1 (by decide +kernel)⟩
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨by decide, by decide +kernel⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · simp only [Words.mayReshare, Words.labelOf, Words.titleOf]; decide +kernel

theorem twin_never_moves {P : Program Stock.twin} {g : Tables} (w w' : World P g) (hpk : w'.pk = w.pk) (a b : Bytes)
    (ha : w.Fits Stock.twinKit 0 a) (hb : w'.Fits Stock.twinKit 1 b) (n : ℕ) :
    ¬ Moves Stock.twinKit a b n ∧ ¬ Moves Stock.twinKit b a n ∧ ¬ Words.mayReshare a b ∧ ¬ Words.mayReshare b a := by
  have size {d : Bytes} {x z : Fin 256} (h : d.take 3 = [x, 3, z]) : committeeSize d = 3 := by
    match d, h with
    | _ :: y :: _ :: _, h =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      rfl
  have sa : committeeSize a = 3 := size (by have := ha.1; rw [card 0 (by decide)] at this; exact this)
  have sb : committeeSize b = 3 := size (by have := hb.1; rw [card 1 (by decide)] at this; exact this)
  have x := ha.2.2.2.2 (1 : Fin 6) ((mem 0 1).2 rfl)
  have y := hb.2.2.2.2 (5 : Fin 6) ((mem 1 5).2 rfl)
  have x' := (if_neg (mt (cor 1).1 (by decide))).mp x
  have y' := (if_neg (mt (cor 5).1 (by decide))).mp y
  rw [hpk] at y'
  have e : hostAt a 1 = hostAt b 2 := x'.trans y'.symm
  exact ⟨fun m => m.2.2.2.2.1 2 (by omega) 1 (by omega) e, fun m => m.2.2.2.2.1 1 (by omega) 2 (by omega) e.symm,
    fun m => m.2.2.2 2 (by omega) 1 (by omega) e, fun m => m.2.2.2 1 (by omega) 2 (by omega) e.symm⟩
def aB : Bytes := [3, 3, 97] ++ .replicate 1568 7 ++ pkOf 1 ++ pkOf 2 ++ 0 :: .replicate 95 0
def bB : Bytes := [3, 3, 97] ++ .replicate 1568 8 ++ pkOf 2 ++ pkOf 1 ++ 1 :: .replicate 95 0
def hs : Fin 6 → Fin 6 := ![0, 1, 2, 3, 2, 1]
theorem placesT (d : Bytes) (ρ : ℕ) (h : ∀ j : Fin 6, j.val / 3 = ρ → if j = 0 ∨ j = 3 then
      ∀ i : Fin 6, hostAt d (j.val % 3 + 1 - 1) ≠ pkOf (hs i) else hostAt d (j.val % 3 + 1 - 1) = pkOf (hs j)) :
    ∀ j ∈ Stock.twin.members ρ, if j ∈ Stock.twin.corrupt then ∀ i, (d.drop (3 + 1568 * (Stock.twin.point j - 1))).take 1568 ≠ pkOf (Stock.twinKit.host i)
      else (d.drop (3 + 1568 * (Stock.twin.point j - 1))).take 1568 = pkOf (Stock.twinKit.host j) := by
  intro j hj
  have x := h j ((mem ρ j).1 hj)
  by_cases c : j ∈ Stock.twin.corrupt
  · rw [if_pos c]; rw [if_pos ((cor j).1 c)] at x; exact x
  · rw [if_neg c]; rw [if_neg (mt (cor j).2 c)] at x; exact x
theorem registers {k P g old new} (a : ({ pk := fun j => (k.K.gen (seedOf j)).1, seeds := seedOf } : World P g).Fits k 0 old)
    (b : ({ pk := fun j => (k.K.gen (seedOf j)).1, seeds := seedOf, committees := [(0, old)] } : World P g).Fits k 1 new) :
    Registers k P g old new := ⟨seedOf, fun N u => by
  intro r
  have e : r = (true, { pk := fun j => (k.K.gen (seedOf j)).1, seeds := seedOf, committees := [(0, old)] }) := if_pos a
  rw [e]
  exact ⟨rfl, congrArg Prod.fst (if_pos b)⟩⟩
set_option maxRecDepth 100000 in
theorem shared_met (P : Program Stock.twin) (g : Tables) : Registers Stock.twinKit P g aB bB := by
  refine registers ?_ ?_
  · unfold World.Fits; rw [card 0 (by decide)]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, nofun, placesT aB 0 (by decide +kernel)⟩
  · unfold World.Fits; rw [card 1 (by decide)]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x hx => ?_, placesT bB 1 (by decide +kernel)⟩
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨by decide, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem registered : Registered := fun P g => ⟨⟨oldB, newB, registers (k := twinOwn) (moves_met P g).1 (moves_met P g).2.1, (moves_met P g).2.2.1⟩,
  ⟨aB, bB, shared_met P g, by simp only [Words.labelOf, Words.titleOf]; decide +kernel⟩,
  fun w w' a b n e ha hb => let t := twin_never_moves w w' e a b ha hb n; ⟨t.1, t.2.1⟩⟩
end Refine.MoulinMajorityFull.Witness
