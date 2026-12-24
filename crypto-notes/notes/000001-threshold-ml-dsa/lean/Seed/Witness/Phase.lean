import Seed.Witness.PhaseVoid
import Seed.Proof.Hankel
import Seed.Statement.Keys
/-! # A small keys phase that meets the premises, and two runs of it

Four parties over Z_3329, f = 1 and T = 3, with Hankel checks of 36 rows. Two values are squared, one is a digit, and
the list that opens holds the first squared value less the tail. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Phase
open Classical Finset Common Seed.Phase Seed.Phase.Game Seed.Phase.Core Seed.Keys

/-- A decoder that picks a polynomial on which 2f + 1 senders lie. -/
def pick {F M : Type} [Field F] [AddCommGroup M] [Module F M] (f : ℕ) (y : F → Option M) : Option (F → M) :=
  if h : ∃ W, Low f W ∧ ∃ J : Finset F, #J = 2 * f + 1 ∧ ∀ i ∈ J, y i = some (W i) then some h.choose else none
section Pick
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M] (f : ℕ)
theorem pick_sound : Sound (F := F) (M := M) f (pick f) := fun y W h => by
  unfold pick at h
  split_ifs at h with c
  cases h
  exact c.choose_spec
theorem pick_finds : Finds (F := F) (M := M) f (pick f) := fun W J hW hJ => by
  obtain ⟨J', h1, h2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hJ)
  rw [pick, dif_pos ⟨W, hW, J', h2, fun i hi => if_pos (h1 hi)⟩]
  rfl
theorem pick_none : pick (F := F) (M := M) f (fun _ => none) = none := dif_neg fun ⟨_, _, J, h1, h2⟩ => by
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #J by omega)
  cases h2 i hi
end Pick

def four : Finset Zp := {1, 2, 3, 4}
theorem card_four : #four = 4 := by decide
theorem in_four : 1 ∈ four ∧ 2 ∈ four ∧ 3 ∈ four ∧ 4 ∈ four ∧ 0 ∉ four := by decide
theorem mem_four {j : Zp} : j ∈ four ↔ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp [four]
theorem apart : (1 : Zp) ≠ 2 ∧ (1 : Zp) ≠ 3 ∧ (1 : Zp) ≠ 4 ∧ (2 : Zp) ≠ 3 ∧ (2 : Zp) ≠ 4 ∧ (3 : Zp) ≠ 4 := by decide
theorem slots : ∀ l l' : Fin 2, (l.val : Zp) = l'.val → l = l' := by decide
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
abbrev kinds : Kinds := { Bs := Unit, Sd := Unit, Cn := Bool, EK := Bool, DK := Unit, Ct := Bool }
abbrev Sl := Fin 2 × Unit → Zp
abbrev Toy := Game Zp kinds Bool (Fin 38 → Zp) Unit (Fin 3) (Fin 3) Unit Unit (Sl × (Unit → Zp) × Sl) 36 1
def opens : ((Fin 3 → Zp) × (Unit → Zp)) →ₗ[Zp] Sl where
  toFun t s := if s.1 = 0 then t.1 0 - t.2 () else 0
  map_add' a b := funext fun s => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c a := funext fun s => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
/-- first names the parties off the join list, limit bounds the exposures, and timely says whether the log has
deadlines. -/
def toy (first : Finset Zp) (limit : ℕ) (timely : Bool := true) : Toy where
  base :=
    { committee := four, T := 3, timely := timely, name := Prod.mk, run := Prod.mk, part := id
      junk := fun r i _ => (r, i, fun _ => none, 0), junky := (· = none), blank := ()
      id := fun r i d => (r, i, d), counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk
      root := fun a b c => (a, b, c), kem := ⟨fun _ => (false, ()), fun _ c => (c, c), fun _ c => c⟩
      check := fun _ _ g => hankel 36 g
      streamed := fun M d i => if h : d ≤ #(M.erase i) then (exists_subset_card_eq h).choose else ∅
      place := fun _ v => (v, 0), mask := fun _ s => (s.1.castSucc, 0)
      square := fun s => some (if s.1 = 0 then 0 else 2)
      digit := fun _ => 1, lin := fun _ _ => opens, const := fun _ _ => 0, decDigits := pick 1, decCol := fun _ => pick
          1 }
  seed _ _ := ()
  kemSeed _ _ _ := ()
  coins _ _ _ _ := false
  tail x _ := x + 1
  first := first
  holds := four
  limit := limit
  solve _ ω o := (![o (0, ()), ω (), 0], 0)
  cover _ _ := LinearMap.single Zp (fun _ => Zp) 0 ∘ₗ LinearMap.proj ()

variable (first : Finset Zp) (limit : ℕ) {t : Bool}
instance : Fact (∀ r i j s s', (toy first limit t).Opens r i j s s') := ⟨fun _ _ _ _ _ => .inr rfl⟩
theorem toy_streamed (M : Finset Zp) (d : ℕ) (i : Zp) (hi : i ∈ M) (h : d < #M) :
    (toy first limit t).base.streamed M d i ⊆ M.erase i ∧ #((toy first limit t).base.streamed M d i) = d := by
  have h' : d ≤ #(M.erase i) := by rw [card_erase_of_mem hi]; omega
  simp only [toy]
  rw [dif_pos h']
  exact (exists_subset_card_eq h').choose_spec
theorem act_none (b) : (toy first limit t).act (b, ∅) = four := sdiff_empty
theorem act_one (b c) : (toy first limit t).act (b, {c}) = four.erase c := sdiff_singleton_eq_erase c _
theorem card_three {c} (h : c ∈ four) : #(four.erase c) = 3 := by rw [card_erase_of_mem h, card_four]
theorem toy_live (t : Bool := true) : (toy first limit t).Live :=
  ⟨⟨card_four.ge, Nat.succ_pos 2, in_four.2.2.2.2⟩,
    fun M d i hi h => (toy_streamed first limit M d i hi h).2, fun _ _ _ => .inr rfl,
    ⟨pick_sound 1, fun _ => pick_sound 1⟩,
    ⟨fun _ _ => 1, fun x => funext fun _ => by simp [toy, sum_range_succ, add_comm]⟩,
    pick_finds 1, fun _ => pick_finds 1⟩
/-- The small game meets the premises, with the term Split at 5 / 3329^36 for each read. -/
theorem toy_ok (t : Bool := true) : (toy first 1 t).Ok 4 5 (1 / 3329 ^ 36) where
  sizes := ⟨card_four.ge, card_four.le, by change #four + 1 < 6; rw [card_four]; decide,
    (toy_live first 1 t).sizes.2.2, le_rfl, by decide, by decide⟩
  check := ⟨by positivity, fun M κ d y h => le_of_eq (by
    have := hankelUniversal Zp 36 38 3 le_rfl d y (by rintro rfl; cases κ <;> simp at h)
    rwa [ZMod.card, Nat.cast_ofNat] at this)⟩
  streamed := toy_streamed first 1
  layout M h := ⟨fun _ _ e => congrArg Prod.fst e, fun _ => by change 0 < _; omega,
    fun _ _ _ _ e => Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst e :)) rfl, fun _ => by change 0 < _; omega⟩
  slots := slots
  sound := (toy_live first 1 t).sound
  finds := pick_finds 1
  solve y t := ⟨fun _ => rfl, funext fun s => by simp [toy, opens]⟩
  cover y ω t := ⟨fun _ => by simp [toy], funext fun s => by simp [toy, opens]⟩
  tail := (toy_live first 1 t).tail

theorem ready {n : (toy first limit t).τ.Name} (hn : n = (0, first)) (h : #first ≤ 1) : Ready n
    (toy first limit t).init := by
  subst hn
  exact ⟨⟨rfl, rfl⟩, Nat.zero_le _, h, fun j hj => ⟨⟨(mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2, notMem_empty _,
      notMem_empty _⟩,
    rfl, rfl, rfl, rfl, rfl⟩⟩
theorem play_one {w : Toy} {real α} {𝒜 : w.Adversary α} {E : α → w.Draws → w.State → Prop}
    (h : ∀ z, ∃ r, Runs (Game.host real z) 𝒜 w.init r ∧ E r.1 z r.2) : play real 𝒜 E = 1 :=
  (chance_of_runs fun z => (h z).imp fun _ a => ⟨a.1, iff_true_intro a.2⟩).trans share_true

/-- An honest batch reaches a final root under the premise on X, and the secret is answered, with deadlines or none. -/
theorem batch_fixed (t : Bool) : play true (wholeBatch (w := toy ∅ 1 t) (0, ∅) 1)
    (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := play_one fun z => by
  obtain ⟨σ, h1, h2, -⟩ := wholeBatch_runs (z := z) (toy_live ∅ 1 t) (ready ∅ 1 rfl (by simp))
    (by rw [act_none, card_four]; exact Nat.le_succ 3) (act_none ..).le (j := 1) (act_none ∅ 1 0 ▸ in_four.1) (.inl rfl)
        (empty_subset _) (by simp) fun _ _ => Subset.rfl
  exact ⟨_, h1, rfl, h2⟩

/-- Party 4 is corrupt, posts two joins and no dealing. The batch is void, the replay names party 4, and the next batch
reaches a final root without it. -/
theorem void_and_rerun : play true (.ask (.corrupt 4) fun _ => voiding (w := toy ∅ 1) (0, ∅) 4 true
    (wholeBatch (1, {4}) 1))
    (fun b _ σ => b = true ∧ (∃ t, (t, true) ∈ σ.fixed) ∧ (σ.mem 1).batch = 1 ∧ (σ.mem 1).out = {4}) = 1 :=
  play_one fun z => by
    let σ₀ := step z (toy ∅ 1).init true (.corrupt 4)
    have e : σ₀ = { corrupt := {4}, exposed := {4} } := by
      simp only [σ₀, step]
      rw [if_neg (by simp [toy]), if_pos ⟨in_four.2.2.2.1, by simp [toy]⟩]
      rfl
    have S : ((toy ∅ 1).act (0, ∅)).erase 4 = (toy ∅ 1).act (1, {4}) := by rw [act_none, act_one]
    have c3 : 3 ≤ #((toy ∅ 1).act (1, {4})) := by rw [act_one, card_three in_four.2.2.2.1]
    have m1 : 1 ∈ (toy ∅ 1).act (1, {4}) := act_one ∅ 1 1 4 ▸ mem_erase.2 ⟨apart.2.2.1, in_four.1⟩
    obtain ⟨σ₁, l, k, c, h, -, run⟩ := voiding_runs (z := z) (α := Bool) (σ := σ₀) (n := (0, ∅)) (c := 4) (ek := true)
      (toy_live ∅ 1) rfl (by decide) (by simp) (act_none ∅ 1 0 ▸ in_four.2.2.2.1) nofun (S ▸ c3)
      (by rw [e]; exact mem_singleton_self _) (by rw [e]; exact mem_singleton_self _)
      (by rw [e]; exact ⟨rfl, rfl⟩) fun j hj => by
        rw [e]
        exact ⟨⟨(mem_sdiff.1 (mem_of_mem_erase hj)).1, notMem_empty _,
            by simpa using ne_of_mem_erase hj, notMem_empty _⟩, rfl⟩
    rw [S] at l h
    obtain ⟨σ₂, h1, h2, h3⟩ := wholeBatch_runs (z := z) (σ := σ₁) (n := (1, {4})) (toy_live ∅ 1)
      ⟨c, by decide, by simp, fun j hj => ⟨(h j hj).1, by rw [(h j hj).2]; exact ⟨rfl, empty_union _, rfl, rfl, rfl⟩⟩⟩
      c3 sdiff_subset m1 (.inl (k.trans (by rw [e])))
      (by rw [l.same.1, l.same.2.2.1, e]; simpa [toy] using in_four.2.2.2.1)
      (by rw [l.same.1, e]; exact (card_le_card (t := {4}) fun i hi => by
        simp at hi; simp [hi.elim id (·.2)]).trans (by simp)) fun i hi => by rw [l.mem i hi, e]; exact empty_subset _
    exact ⟨_, Runs.ask (run _ _ h1), rfl, h2, h3 1 m1⟩
/-- In that run the log stays timely, with a second post delivered, and the replay names party 4. -/
theorem named_in_time : play true (.ask (.corrupt 4) fun _ => voiding (w := toy ∅ 1) (0, ∅) 4 true (.ret ()))
    (fun _ _ σ => σ.late = false ∧ (σ.mem 1).found = some ({4}, {4})) = 1 := play_one fun z => by
  let σ₀ := step z (toy ∅ 1).init true (.corrupt 4)
  have e : σ₀ = { corrupt := {4}, exposed := {4} } := by
    simp only [σ₀, step]
    rw [if_neg (by simp [toy]), if_pos ⟨in_four.2.2.2.1, by simp [toy]⟩]
    rfl
  obtain ⟨σ₁, -, -, -, h, o, run⟩ := voiding_runs (z := z) (α := Unit) (σ := σ₀) (n := (0, ∅)) (c := 4) (ek := true)
    (toy_live ∅ 1) rfl (by decide) (by simp) (act_none ∅ 1 0 ▸ in_four.2.2.2.1) nofun
    (by rw [act_none, card_three in_four.2.2.2.1]; rfl) (by rw [e]; exact mem_singleton_self _)
    (by rw [e]; exact mem_singleton_self _) (by rw [e]; exact ⟨rfl, rfl⟩) fun j hj => by
      rw [e]
      exact ⟨⟨(mem_sdiff.1 (mem_of_mem_erase hj)).1, notMem_empty _, by simpa using ne_of_mem_erase hj,
        notMem_empty _⟩, rfl⟩
  exact ⟨_, Runs.ask (run _ _ (Runs.ret ..)), o rfl (by rw [e]; exact ⟨rfl, fun _ _ _ => rfl, rfl⟩),
    by rw [(h 1 (act_none ∅ 1 0 ▸ mem_erase.2 ⟨apart.2.2.1, in_four.1⟩)).2]⟩
end Seed.Witness.Phase
