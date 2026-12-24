import Block.Witness.Moves
/-! # Key generation through the relay -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- The relay returns each sum as it reads it, and plays party 1 and the coordinator on named shares that are all 0. It
gives the key and `dq`. -/
def keygen : Relay (Key × Vec 5 ℤ) := do
  name 0 gen
  let (_, v) ← round 0 (.inl (.keygen com (.keygen 0))) ⟨0, gen, none, []⟩
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, s) ← round 0 (.inr x₁) ⟨0, gen, none, [x₁]⟩
  let sd : LateSeed := ungroup (s .seed)
  vow 0 (.seed sd) ⟨0, gen, none, [.seed sd, x₁]⟩
  let (l, o) ← round 0 (.inr .go) ⟨0, gen, none, [.go, .committed, .seed sd, x₁]⟩
  let t := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t
  vow 0 x₃ ⟨0, gen, none, [x₃, .go, .committed, .seed sd, x₁]⟩
  let _ ← go 0 (.inr (.listed fun j => if j = 0 then (l.map (·.2.2)).getD 0 else 0))
  pure (keyOf sd t, dqOf 0 (v .conv).1)

/-- A table with `A = 0` and a constant hash whose challenge passes the filter. -/
def table : Table | .hash _ => Moulin.Witness.answer | .expandA _ => 0 | .weights .. => 0
def prep0 : Prep := (Prep.empty.name caps bad 0 gen named0).give 0 0 false (deliver bad gen named0 ⟨keying0.total 0, 0, keying0.wide, 0⟩ 0)
def held : Machine := (fetched .init 0 false got0).store 0 0 ⟨⟨key0, com⟩, false, 0, 0⟩
theorem name0 : Prep.empty.name caps bad 0 gen named0 = { Prep.empty with named := update Prep.empty.named 0 (gen, named0), count := (1, 0, 0) } :=
  if_pos ⟨rfl, fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 0, 1) by decide, trivial⟩
theorem pair0 (L) : Pair01 ⟨0, gen, none, L⟩ := ⟨rfl, Subset.rfl⟩
theorem dq_zero : dqOf 0 0 = 0 := funext fun _ => by simp [dqOf, KeyVec.s1_zero]
theorem shift_zero (g) : Block.shift g 0 0 = 0 := funext fun _ => by simp [Block.shift, KeyVec.s1_zero]
theorem X_zero (g) : keying0.X g = 0 := funext fun _ => by simp [Keying.X, keying0, KeyVec.s1_zero]
theorem set_set (m : Machine) (n r r') : (m.set n r).set n r' = m.set n r' := by simp [Machine.set]
theorem set_runs (m : Machine) (n r) : (m.set n r).runs n = r := update_self ..

/-- Party 0 in key generation, after the view `L`. -/
def km (L : List In) : Machine := (fetched .init 0 false got0).set 0 (Run.keying 0 gen L)
theorem km_got (L) : (km L).got 0 false = got0 := by simp [km, Machine.set, fetched_got]
theorem km_step (L x) : (km L).step 0 0 (.inr x) = (km L).keying 0 0 0 gen (x :: L) := by simp only [Machine.step, km, set_runs]
theorem km_next (L L') : (km L).set 0 (Run.keying 0 gen L') = km L' := set_set ..
abbrev bits : F := bitsOf (true, true)
abbrev view₂ : List In := [.seed 0, .sums 0 0 0]
abbrev view₅ : List In := .opened 0 bits 0 :: .go :: .committed :: view₂
section
variable (z : Prep × Pair) (B : Board rounds)
theorem k₀ : Run0 table ((fetched .init 0 false got0).keying 0 0 0 gen []) z B =
    Run0 table (km []).quiet z (B.act bad 0 (.send (Place.at ⟨0, gen, none, []⟩) 0)).2 := by
  have this (h : Auth) : got0.keying.first true got0.wide (gen.weight Fp 0 • h) = 0 := by
    simp only [got0, Keying.first_total, if_true, zero_add, keying0, Prod.fst_zero, KeyVec.s1_zero]
    exact (congrArg _ (by ext <;> simp)).trans (Field.of_zero _)
  exact run_send 0 (by rw [show (fetched .init 0 false got0).got 0 false = got0 by simp [fetched_got]]; exact this _) _
theorem k₁ : Run0 table ((km []).step 0 0 (.inr (.sums 0 0 0))) z B =
    Run0 table (km [.sums 0 0 0]).quiet z (B.act bad 0 (.send (Place.at ⟨0, gen, none, [.sums 0 0 0]⟩) 0)).2 := by
  have : got0.keying.seed = 0 := by
    simp only [got0, Keying.seed_total, keying0, group_zero]; exact Field.of_zero _
  rw [km_step, ← km_next [] [.sums 0 0 0]]; exact run_send 0 (by rw [km_got, this]) _
theorem k₂ : Run0 table ((km [.sums 0 0 0]).step 0 0 (.inr (.seed 0))) z B =
    Run0 table (km view₂).quiet z (B.act bad 0 (.commit (Place.at ⟨0, gen, none, view₂⟩) 0)).2 := by
  have : got0.keying.seedCheck true 0 0 = 0 := by simp [got0, Keying.seedCheck_total, keying0]
  rw [km_step, ← km_next [.sums 0 0 0] view₂]; exact run_commit (by rw [km_got]; exact this) _
theorem k₃ (L) : (km L).step 0 0 (.inr .committed) = (km L).given (act (.release (Place.at ⟨0, gen, none, L⟩))) (km (.committed :: L)).quiet := by
  rw [km_step, ← km_next L (.committed :: L)]; rfl
theorem k₄ (p : (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₂⟩))).1) :
    Run0 table ((km (.committed :: view₂)).step 0 0 (.inr .go)) z B = .pure (((some (0, 0, 0), []), km (.go :: .committed :: view₂)), z,
      ((B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₂⟩))).2.act bad 0
        (.send (Place.at ⟨0, gen, none, .go :: .committed :: view₂⟩) (Field.opened.of (0, bits, slotsAt 0)))).2) := by
  have e : got0.keying.opened true 0 0 = Field.opened.of (0, bits, slotsAt 0) := by
    simp only [got0, Keying.opened_total, X_zero, group_zero, if_true, bits_zero, show keying0.κ = 0 from rfl, image_zero]; rfl
  have l : listing 0 got0.dealt.2 = 0 := funext fun _ => by simp [listing, got0]
  rw [km_step]
  refine (run_passes p).trans ((run_ora ..).trans ((run_ora ..).trans ((run_send (Field.opened.of (0, bits, slotsAt 0)) ?_ _).trans ?_)))
  · simp only [km_got, table, if_true, shift_zero, group_zero, e]
    rw [show Field.opened.of ((fun _ => 0), 0) = 0 from Field.of_zero _, ite_self, add_zero]
  · simp only [km_got, km_next, table, if_true, l]; rfl
theorem k₅ : Run0 table ((km (.go :: .committed :: view₂)).step 0 0 (.inr (.opened 0 bits 0))) z B =
    Run0 table (km view₅).quiet z (B.act bad 0 (.commit (Place.at ⟨0, gen, none, view₅⟩) 0)).2 := by
  have this (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : got0.keying.openedCheck true 0 0 X b t = 0 := by simp [got0, Keying.openedCheck_total, keying0]
  rw [km_step]
  refine (run_ora ..).trans ((run_ora ..).trans ((run_commit (by rw [km_got]; exact this ..) _).trans ?_))
  rw [km_next]
theorem k₆ (p : (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₅⟩))).1) :
    Run0 table ((km (.committed :: view₅)).step 0 0 (.inr (.listed fun j => if j = 0 then 0 else 0))) z B =
      .pure (((none, [.key key0]), held), z, (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₅⟩))).2) := by
  have ok : Accepted bits 0 ∧ Conforms com (table (.weights (label 0) 0)) 0 (dqOf 0 0) fun j => if j = 0 then 0 else 0 :=
    ⟨⟨rfl, rfl, fun _ => by simp [q]⟩, fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp⟩⟩
  rw [km_step]
  refine (run_passes p).trans ((run_ora ..).trans ((congrArg (Run0 table · z _) (if_pos ok)).trans ?_))
  rw [dq_zero, show (km _).store 0 0 _ = held by simp only [km, held, Machine.store, set_set]; rfl]; rfl
end
theorem mem_of_eq {α : Type} {p : PMF α} {a : α} (h : p = .pure a) : a ∈ p.support := h ▸ mem_pure a

variable {cmd : ℕ → Command τ} {c : Config (scheme caps)}
theorem Stops.sure_keygen (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen 0)) (A : At cmd c 0 [] .init .empty (.init _)) :
    Sure table keygen c fun r c' => r = (key0, 0) ∧ ∃ B, Fresh B 16 ∧ At cmd c' 1 [(0, .key key0)] held prep0 B := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .conv = 0 ∧ (0 : Val) .seed = 0 := ⟨rfl, rfl, rfl⟩
  refine .bind ((sure_name A 0 gen).mono fun _ _ A => .bind ((sure_round (o := none) (l := []) (m' := km []) (b' := prep0) (v := 0)
    (B₀ := .init _) one A (.inr ⟨h₀ ▸ rfl, rfl, rfl⟩) (pair0 _) (fun _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl ?_).mono ?_))
  · refine mem_fetch ?_ (name0 ▸ rfl) (mem_map keying0 zero_keying rfl) ?_
    · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
    · rw [deliver0]; exact mem_of_eq (k₀ ..)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, Prod.fst_zero, Prod.snd_zero]
  refine .bind ((sure_round one A (.inl ⟨rfl, rfl⟩) (pair0 _) F rfl (mem_of_eq (k₁ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, ungroup_zero]
  refine .bind ((sure_vow one A (pair0 _) F rfl rfl (k₂ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_round one A (.inl ⟨rfl, rfl⟩) (pair0 _) (F.mono (j' := 4) (Nat.le_of_ble_eq_true rfl)) rfl (mem_of_eq (k₄ _ _ p))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective 0]
  refine .bind ((sure_vow one A (pair0 _) F rfl rfl (k₅ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  exact .bind ((sure_go one A (.inl ⟨rfl, rfl⟩) (mem_of_eq (k₆ _ _ p))).mono fun _ _ ⟨_, A⟩ =>
    .pure ⟨by rw [dq_zero]; rfl, _, F.mono (Nat.le_of_ble_eq_true rfl), A⟩)
theorem can_keygen (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen 0)) (A : At cmd c 0 [] .init .empty (.init _)) :
    Can table keygen c fun r c' => r = (key0, 0) ∧ ∃ B, Fresh B 16 ∧ At cmd c' 1 [(0, .key key0)] held prep0 B := (Stops.sure_keygen one h₀ A).can
end Block.Witness
