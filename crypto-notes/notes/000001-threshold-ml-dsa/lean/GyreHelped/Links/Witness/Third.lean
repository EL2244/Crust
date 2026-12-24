import GyreHelped.Links.Witness.Service
/-! # A control for the term in the square of the number of links

The tests of step 3 are not counted among the guesses of `Hides`. With two honest parties, one of them takes all three steps while its
peer has sent nothing, on a guessed MAC. The guess passes with chance `2^-256` on the real links and never on the ideal ones, with no
call of the oracle, no test of a later MAC and no nonce (`third_needed`). So the bound needs the term `n²/2^256`, or some term in its place
(`hides_needs_links`). The term is not shown tight: at these four links it is `16/2^256`, against a guess of `2^-256`. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels Net Hide
open scoped BigOperators ENNReal
local instance : Hide.Slots := ⟨1⟩

/-- Party 0 takes steps 1, 2 and 3 on zero ciphertexts and the MAC 0, while party 1 has sent nothing. -/
def unsent : duo.Client plain := fun _ => do
  let _ ← ask₂ (.first () 0 fun _ => ()); let _ ← ask₂ (.second () 0 (fun _ => ()) 0)
  let a ← ask₂ (.third () 0 0 0); pure (a = true)
theorem duo_link (f : Bool) : duo.link (0 : Fin 1) f 0 1 = some ⟨(0, f, 0, 1), mem_univ _, mem_univ _, Fin.zero_ne_one⟩ :=
  dif_pos ⟨mem_univ _, mem_univ _, Fin.zero_ne_one⟩
theorem card_duo : Fintype.card (duo.Link 1) = 4 := by
  rw [Fintype.card_subtype, show (4 : ℕ) = #{x : Fin 1 × Bool × Fin 2 × Fin 2 | x.2.2.1 ≠ x.2.2.2} by decide]
  exact congrArg card (by ext x; simp)
theorem unsent_real : onReal 1 true unsent = 1 / 2 ^ 256 := by
  rw [chance_real]
  refine (congrArg _ ((mean_congr _ fun z _ => (mean_congr _ fun own _ => ?_).trans (mean_const _ ε)).trans (mean_const _ ε))).trans
    (by simp)
  obtain ⟨a, e⟩ : ∃ a : (q : Kem.Ask plain (duo.Pair 1) (duo.Link 1)) → q.Reply,
      (if true = true then Kem.ideal duo.host z else Kem.real z) = fun q => pure (a q) := by
    refine ⟨fun q => match q with
      | .link x => ((z.links x).1, z.uniform ((Kem.owner duo.host (fun x => (z.links x).1) (duo.host x) (z.links x).1).getD x))
      | .open k c => (Kem.owner duo.host (fun x => (z.links x).1) k c).elim c z.uniform, funext fun q => ?_⟩
    cases q with
    | link x => rfl
    | «open» k c =>
      simp only [if_true, Kem.ideal, Kem.spared]
      cases Kem.owner duo.host (fun x => (z.links x).1) k c <;> rfl
  rw [e]
  have j (q T) : joint (fun q => (pure (a q) : Prog Empty Nil _)) (Raw.law (N := duo) (κ := plain)) (.inl q) T = pure (a q, T) := by
    simp only [joint, lawWith_pure, PMF.pure_map]; rfl
  have j' (x T) : joint (fun q => (pure (a q) : Prog Empty Nil _)) (Raw.law (N := duo) (κ := plain)) (.inr x) T = ro Raw.law x T := rfl
  simp only [unsent, ask₂, serve_seq, serve_call, serve_pure, real, start, enter_nil (N := duo), slot_one (N := duo), mem_univ, if_true,
    peers_zero, duo_link, encapsulate, Option.elim, kem, oracle, bind_map_left, bind_assoc, pure_bind, Ends.put, update_self,
    map_bind, map_pure, mean_lawWith_call_seq, j, j', mean_pure']
  refine (mean_congr _ fun r₁ h₁ => (mean_congr _ fun r₂ h₂ => ?_).trans (mean_const _ ε)).trans (mean_const _ ε)
  rw [ro_none _ (by
    rw [(mem_ro _ h₂).1]
    refine (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _).trans ?_
    rw [(mem_ro _ h₁).1]
    exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _), mean_map]
  refine (mean_congr _ fun v _ => ?_).trans ((mean_ind_eq _ (0 : Key)).trans (key_apply 0))
  by_cases c : v = (0 : Key)
  · subst c
    rw [if_pos (by intro b y hy; split at hy <;> cases hy; rfl), ind_pos rfl]
    simp only [bind_assoc, pure_bind, mean_lawWith_call_seq, j, j', mean_lawWith_pure, ind_pos, mean_const]
  · rw [if_neg fun h => c (h 1 _ rfl).symm, ind_neg c]
    simp only [pure_bind, mean_lawWith_pure]
    exact ind_neg (by simp)
theorem unsent_ideal : Net.chance 1 unsent = 0 := by
  rw [chance_ideal]
  refine (congrArg _ ((mean_congr _ fun z _ => ?_).trans (mean_const _ 0))).trans ENNReal.toReal_zero
  simp only [unsent, ask₂, serve_seq, serve_call, serve_pure, ideal, Book.empty, enter_nil (N := duo), slot_one (N := duo), mem_univ,
    if_true, peers_zero, duo_link, Net.enclose, Net.keyWith, Option.elim, priv, bind_map_left, bind_assoc, pure_bind, Ends.put, update_self,
    map_bind, map_pure, mean_lawWith_call_seq]
  refine (mean_congr _ fun r _ => ?_).trans (mean_const _ 0)
  rw [if_neg]
  · simp only [pure_bind]
    rw [if_neg fun h => h 1 _ rfl]
    simp only [pure_bind, mean_lawWith_pure]
    exact ind_neg (by simp [Book.Clash])
  · intro h
    obtain ⟨b, -, h⟩ := List.mem_filterMap.1 (by simpa only [List.append_nil] using h)
    obtain ⟨y, -, h⟩ := Option.map_eq_some_iff.1 h
    injection h with _ h
    exact absurd h (by decide)
/-- **Control: the tests of step 3 have to be paid for.** With two honest parties and four links, a guessed MAC passes step 3 with chance
`2^-256` on the real links and never on the ideal ones, with no call of the oracle, no test of a later MAC and no nonce. So the bound of
`Hides` fails without its term in the square of the number of links. -/
theorem third_needed : onReal 1 true unsent = 1 / 2 ^ 256 ∧ Net.chance 1 unsent = 0 ∧ Fintype.card (duo.Link 1) = 4 ∧
    (∀ e, (unsent e).Calls Ask.guesses 0 ∧ ∀ a, (unsent e).Calls (Ask.draws a) 0) ∧
    ¬ Kem.chance duo.host true (onKem 1 unsent) ≤ Net.chance 1 unsent + (4 * (0 : ℕ)) / 2 ^ 256 + #duo.honest * ((0 : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
  refine ⟨unsent_real, unsent_ideal, card_duo, fun e => ⟨?_, fun a => ?_⟩, ?_⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · rw [show Kem.chance duo.host true (onKem 1 unsent) = _ from unsent_real, unsent_ideal]
    simp
/-- **Control:** the claim `Hides` with its term `n²/2^256` left out is false. -/
theorem hides_needs_links : ¬ ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (S Q Nn : ℕ), N.honest ⊆ N.members →
    (∀ e, (B e).Calls Ask.guesses Q) → (∀ e a, (B e).Calls (Ask.draws a) Nn) →
    Kem.chance N.host true (onKem S B) ≤ Net.chance S B + (4 * Q) / 2 ^ 256 + #N.honest * (Nn : ℝ) ^ 2 / 2 ^ 257 := fun h =>
  third_needed.2.2.2.2 (h duo plain unsent 1 0 0 Subset.rfl (fun e => (third_needed.2.2.2.1 e).1) fun e => (third_needed.2.2.2.1 e).2)
end GyreHelped.Links.Witness
