import KeyMoves.Bytes.Witness.ControlKit

/-! # Control: the term for the KEM is needed

* `bare_told`: where the secret of an encapsulation is its ciphertext, a listener forms the half of a leaf between two honest places. It tells the worlds apart
  with a chance near 1, and all premises hold.
* `ccas_needed`: the claim `Realizes` without its terms of IND-CCA security is false.

The frame has two honest places, and the list has two fillers. The run ends after round 0 at one place. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (T₀ rings_ok)

abbrev bareFrame := small 2 1 (toy true false)
def twoLines (P : Public) : Com (On T₀) := ⟨⟨0, false⟩, 0, [some (P.ek 0, P.vk 0), some (P.ek 1, P.vk 1), none, none]⟩
def invitation (P : Public) : Invite (On T₀) := .setup (twoLines P) .whole {1, 2}
/-- String number `i` of an answer. -/
def stringAt (r : @Answer T₀) (i : ℕ) : ℕ := (r.elim [] (·.2)).getD i 0
/-- The listener reads the secret from the ciphertext, forms the half and compares its hash with the one in the leaf. On equal keys it gives true at once. -/
def listener : @Network T₀ Prop := fun P => if P.ek 0 = P.ek 1 then pure True else do
  let ask := call (R := fun _ : @Move T₀ => @Answer T₀)
  let _ ← ask (.act (.enter 0 (twoLines P) 1) 0)
  let o ← ask (.act (.invite 0 (invitation P) false) 0)
  let d ← ask (.str (.hash (.half (invitation P) (0, stringAt o 0) ⟨false, 1⟩ ⟨false, 2⟩ ⟨0, .own (stringAt o 1)⟩)))
  let h ← ask (.str (.prf (keyBits (toKey (stringAt o 1))) (stringAt d 0)))
  let x ← ask (.str (.key false (stringAt h 0) (0, stringAt o 0) ⟨false, 1⟩ ⟨false, 2⟩))
  pure (stringAt x 0 = stringAt o 2)

/-- The slot of the encapsulation, and the state after the first act. -/
def theSlot : bareFrame.Slot := (⟨0, by decide⟩, ⟨0, by decide⟩, true, ⟨1, by decide⟩)
def entered (P : Public) : State (On T₀) := State.put {} 0 { seat := some (twoLines P, 1) }
/-- All calls of the game, written out. -/
def written (P : Public) : Prog (Call bareFrame) Call.Ans Prop := let v := invitation P; let i : Role := ⟨false, 1⟩; let j : Role := ⟨false, 2⟩
  .ask (.str (.own 0 0 0)) fun n => .ask (.kem (.link theSlot)) fun y => let ct : Ct (On T₀) := ⟨0, .own y.1⟩
  .ask (.str (.hash (.half v (0, n) i j ct))) fun d => .ask (.str (.prf (keyBits y.2) d)) fun h =>
  .ask (.str (.hash (.tagKey v (0, n) i j ct))) fun d' => .ask (.str (.prf (keyBits y.2) d')) fun g =>
  .ask (.str (.key false h (0, n) i j)) fun a => .ask (.str (.key true g (0, n) i j)) fun b =>
  .ask (.str (.hash (.leaf v (0, n) ⟨i, j, P.ek 1, ct, .own a, .own b⟩))) fun e => .ask (.sign 0 e) fun _ =>
  .ask (.str (.hash (.half v (0, n) i j ct))) fun d₂ => .ask (.str (.prf (keyBits (toKey y.1)) d₂)) fun h₂ =>
  .ask (.str (.key false h₂ (0, n) i j)) fun a₂ => .ret (a₂.val = a.val)
variable {P : Public} (ne : P.ek 0 ≠ P.ek 1)
include ne
theorem owner_two : owner P bareFrame (twoLines P) 2 = some ⟨1, by decide⟩ := by
  have a : (twoLines P).line 2 = some (P.ek 1, P.vk 1) := rfl
  show [(⟨0, by decide⟩ : Fin bareFrame.n), ⟨1, by decide⟩].find? _ = _
  exact (List.find?_cons_of_neg (by simp [a, ne.symm])).trans (List.find?_cons_of_pos (by simp [a]))
theorem two_admissible : Admissible P bareFrame (twoLines P) := by
  have f : (twoLines P).f = 1 := show (4 - (4 - 1) / 3 - 1) / 2 = 1 by decide
  refine ⟨⟨le_rfl, show 4 ≤ 128 by decide, by rw [f]; exact le_rfl, show 4 ≤ 7 by decide, show [P.ek 0, P.ek 1].Nodup by simpa using ne,
    fun _ => ⟨by rw [f]; rfl, show 4 ≤ 25 by decide⟩⟩, (card_le_card (t := {1}) fun j hj => mem_singleton.2 ?_).trans f.ge⟩
  obtain ⟨a, b, c⟩ := mem_filter.1 hj
  have : 1 ≤ j ∧ j ≤ 4 := mem_Icc.1 a
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  exacts [rfl, absurd ((owner_two ne).symm.trans c) nofun, absurd b Bool.false_ne_true, absurd b Bool.false_ne_true]
theorem enter_eq : enter (F := bareFrame) P {} 0 (twoLines P) 1 = pure ([], [], entered P) := by
  unfold enter guard
  rw [if_pos ⟨by decide, rfl, rfl, rfl, two_admissible ne⟩]; rfl
theorem encaps_eq : encaps (F := bareFrame) P 0 (twoLines P) (twoLines P) 2 0 =
    (fun y : ℕ × GyreHelped.Links.Key => (⟨0, .own y.1⟩, .own (keyBits y.2))) <$> ask (.kem (.link theSlot)) := by
  have : slot P bareFrame 0 (twoLines P) (twoLines P) 2 0 = some theSlot := by
    rw [slot, dif_pos ⟨by decide, by decide⟩, owner_two ne]; simp [theSlot]
  unfold encaps; rw [this]; rfl
theorem both_written (C) : realCode (F := bareFrame) C listener P = written P ∧ idealCode (F := bareFrame) C listener P = written P := by
  have s : seat (F := bareFrame) (entered P) 0 = pure (twoLines P, 1) := rfl
  have p : (invitation P).peers ⟨false, 1⟩ = [⟨false, 2⟩] := rfl
  have g : (invitation P).side false = twoLines P ∧ (⟨false, 1⟩ : Role) ∈ (invitation P).invited ∧ Admissible P bareFrame ((invitation P).side false) ∧
      Admissible P bareFrame ((invitation P).side true) ∧ ∀ l ∈ (invitation P).invited, (((invitation P).side l.new).line l.index).isSome = true :=
    ⟨rfl, show _ ∈ roles {1, 2} ∅ by decide, two_admissible ne, two_admissible ne, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, nofun⟩⟩⟩
  have e : encaps (F := bareFrame) P 0 (twoLines P) ((invitation P).side false) 2
    ((((entered P).place 0).kept ((invitation P).side false) 2).getD ((entered P).place 0).count) = _ := encaps_eq ne
  constructor <;> simp only [realCode, idealCode, listener, if_neg ne, serve_seq, serve_call, world, Wire, if_true, idealStep, step, enter_eq ne, map_pure, OptionT.run_pure,
    pure_bind, Option.elim, invite, s, guard, if_pos g, p, List.mapM_cons, List.mapM_nil, e] <;> rfl
omit ne
theorem both_cases (C) (W : Prog (Call bareFrame) Call.Ans Prop → Prop) (a : P.ek 0 = P.ek 1 → W (pure True)) (b : P.ek 0 ≠ P.ek 1 → W (written P)) :
    W (realCode (F := bareFrame) C listener P) ∧ W (idealCode (F := bareFrame) C listener P) := by
  by_cases e : P.ek 0 = P.ek 1
  · simp only [realCode, idealCode, listener, if_pos e]; exact ⟨a e, a e⟩
  · rw [(both_written e C).1, (both_written e C).2]; exact ⟨b e, b e⟩
theorem written_calls : (written P).Calls Call.isOracle 12 ∧ (written P).Calls Call.encaps 1 ∧ (written P).Calls isCheck 0 := by
  simp [written, Prog.Calls, Call.isOracle, Call.encaps, isCheck]
theorem listener_moves : Weighs Move.weight (listener P) 8300 ∧ (listener P).Calls (Move.marks Act.opensCoin) 0 ∧ (listener P).Calls Move.weighs 0 ∧
    (listener P).Calls (Move.marks Act.tests) 0 := by
  unfold listener; split
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩⟩ <;>
        simp [Move.weight, Act.strings, Invite.strings, invitation, Ora.strings, Word.strings]
    all_goals exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩

theorem bare_told : Premises bareFrame (picks bareFrame) listener (2 / 2305843009213693951) (2 / 2305843009213693951) (1 / 2305843009213693951) (1 / 2 ^ 256)
      12 1 8300 0 0 0 ∧
    realChance (realCode (F := bareFrame) (picks bareFrame) listener) = 1 ∧ idealChance (idealCode (F := bareFrame) (picks bareFrame) listener) ≤ 1 / 2 ^ 248 ∧
    eufs (realCode (F := bareFrame) (picks bareFrame) listener) = 0 ∧ rest bareFrame (1 / 2 ^ 256) 12 1 8300 ≤ 1 / 2 ^ 200 := by
  have calls (P) := both_cases (P := P) (picks bareFrame) (fun c => c.Calls Call.isOracle 12 ∧ c.Calls Call.encaps 1 ∧ c.Calls isCheck 0)
    (fun _ => ⟨trivial, trivial, trivial⟩) fun _ => written_calls
  refine ⟨⟨inferInstance, toy_spread _ _, fun _ => rings_ok, picks_ok _, fun P => ⟨(calls P).1.1, (calls P).1.2.1⟩, fun P => ⟨(calls P).2.1, (calls P).2.2.1⟩,
    fun _ => listener_moves⟩, real_seen fun keys coins links G => (both_cases _ (Obeys _ _ · id) (fun _ => trivial) fun _ => ?_).1,
    (ideal_rare (fun P => (calls P).2.1) theSlot (fun x : Long => toKey x.val) fun keys links t G inj no rare =>
      (both_cases _ (Obeys _ _ · Not) (fun e => absurd (inj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) e) (by decide)) fun _ => ?_).2).trans ?_,
    eufs_zero (fun P => (calls P).1.2.2) fun _ => rfl, rest_tiny (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · simp only [written, Obeys, Sees, true_and]
    rintro n - _ rfl d e h e₁ - - - - a e₂ - - - - - - d₂ f h₂ f₁ a₂ f₂
    cases e.symm.trans f; cases e₁.symm.trans f₁; cases e₂.symm.trans f₂; rfl
  · simp only [written, Obeys, Sees, true_and]
    rintro n - _ rfl d e h e₁ - - - - a e₂ - - - - - - d₂ f h₂ f₁ a₂ f₂ w
    cases e.symm.trans f
    by_cases same : h.val = h₂.val
    · exact no ⟨_, _, _, _, fun z => rare (keyBits.injective (Ora.prf.inj (Sum.inl.inj (Sum.inr.inj z))).1), e₁, f₁, congrArg Sum.inl same⟩
    · exact no ⟨_, _, _, _, fun z => same (Ora.key.inj (Sum.inl.inj (Sum.inr.inj z))).2.1, e₂, f₂, congrArg Sum.inl w.symm⟩
  · have := twice_pairs
    show (2 : ℕ) ^ 2 * twice pairs + (1 / 2 ^ 256 + (12 : ℕ) ^ 2 / (2 : ℝ) ^ 256) ≤ _
    norm_num at this ⊢; linarith
/-- **The claim without the terms for the KEM is false.** -/
theorem ccas_needed : ¬ RealizesWithOnly eufs := fun h => by
  obtain ⟨a, b, c, d, e⟩ := bare_told
  have := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ a
  simp only [b, d] at this
  norm_num at this c e; linarith

end KeyMoves.Bytes.Witness
