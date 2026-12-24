import Refine.MoulinBlock.Statement.Honest
import Refine.MoulinBlock.Statement.PlayedKeys
import Refine.MoulinBlock.Witness.Startable
import Refine.MoulinUnaided.Proof.Messages
/-! # Two signers start a block, and key sessions store shares -/
noncomputable section
namespace Refine.MoulinBlock.Witness
open Common _root_.Moulin Classical
open _root_.MoulinUnaided (Accepted Conforms dqOf slotsAt)
open Refine.MoulinUnaided.Wire
variable [Grade]

def signer (j : ℕ) : Identity := ⟨blank, blank, List.replicate 1568 (if j = 0 then 0 else 1)⟩
def share (k : Size) (O : Calls) (j : ℕ) : Share := ⟨group k O, pair k, j + 1, 0, 0, blank⟩
theorem starts_at (k : Size) (ε ω : Type) (O : Calls) (fresh) {j} (hj : j < 2) : ∃ z, Blocking.party (ε := ε) (ω := ω) O (fun _ => True)
    (signer j) (share k O j) (encode (parts (job k O))) fresh = .ok z := by
  have place : (job k O).place (j + 1) = .ok j := by interval_cases j <;> simp [Job.place, job]
  have listed : (pair k).place (signer j).pub = .ok j := by
    interval_cases j <;> (rw [Com.place, pair_keys, if_pos (by decide +kernel)]; exact congrArg _ (by decide +kernel))
  simp only [Blocking.party, admit_eq (job_formed k O) rfl rfl (task_short k _), ok_bind, check, place, listed,
    show (share k O j).com = pair k from rfl, show (share k O j).group = group k O from rfl, if_pos (admits k O),
    show (share k O j).index = j + 1 from rfl, if_true, Coins.nonce, due, pure, Except.pure, MoulinUnaided.Wire.begin]
  rw [if_pos (by interval_cases j <;> simp [Job.channel, Parties.places, senders, nonces, plain, job])]
  exact ⟨_, rfl⟩
theorem joinable : Honest.Joinable := fun k ε ω O => by
  refine ⟨pair k, group k O, signer, share k O, by cases k <;> rfl, pair_valid k,
    ⟨hash_length _ _, List.length_replicate, List.length_replicate⟩, fun fresh => ?_⟩
  obtain ⟨z₀, h₀⟩ := starts_at k ε ω O (fresh 0) two_pos
  obtain ⟨z₁, h₁⟩ := starts_at k ε ω O (fresh 1) one_lt_two
  refine ⟨fun j => (if j = 0 then z₀ else z₁).1, fun j => (if j = 0 then z₀ else z₁).2, _, encode (parts (job k O)),
    by rw [Blocking.coordinator, check, if_pos (by exact admits k O)]; rfl, fun j hj => ⟨rfl, rfl, ?_, fun i hi => ?_, ?_⟩⟩
  · interval_cases j <;> rfl
  · interval_cases j <;> interval_cases i <;> rfl
  · interval_cases j
    exacts [h₀, h₁]

omit [Grade] in
theorem conforms (c g) : Conforms c g 0 (dqOf 0 0) (listsOf []) := fun j =>
  ⟨0, by simp, by simp [weigh, dqOf, show ∀ x, _root_.MoulinUnaided.KeyVec.s1 0 x = 0 from fun _ => by
    simp [_root_.MoulinUnaided.KeyVec.s1, _root_.MoulinUnaided.KeyVec.values, _root_.MoulinUnaided.ungroup]], fun _ _ => by simp [listsOf]⟩
omit [Grade] in
theorem tilde_zero : tildeOf 0 = 0 := by
  have z (g) : slotsAt 0 g = _root_.MoulinUnaided.group (0 : Fin 1536 → Fp) (finProdFinEquiv g) := by
    simp only [slotsAt, _root_.MoulinUnaided.group, _root_.MoulinUnaided.slotOf, _root_.MoulinUnaided.slot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self]
  exact MoulinUnaided.slotsAt_injective (funext fun g => (epsilon_spec (p := fun t : Vec 6 Fp =>
    ∀ g, slotsAt t g = _root_.MoulinUnaided.group (0 : Fin 1536 → Fp) (finProdFinEquiv g)) ⟨0, z⟩ g).trans (z g).symm)
theorem storable : Storable := fun ε ω O => by
  let ps : Parties := ⟨false, [], 0⟩
  let new := pair .small
  let y₀ : Landed := ⟨[], ps, [packMod (List.ofFn (coords (_root_.MoulinUnaided.bitsOf (true, true))))], [], none⟩
  let s : Making ε ω := ⟨none, new, [], [], .empty, .start, none, 0, 0, .nonces⟩
  have opened : s.opened y₀ = (_root_.MoulinUnaided.bitsOf (true, true), 0, 0) := by
    have none' (n a) (h : 3 ≤ a) : chunk n ((List.ofFn (coords (_root_.MoulinUnaided.bitsOf (true, true)))).drop a) 0 = 0 := by
      rw [List.drop_of_length_le (by simpa using h)]; rfl
    simp only [Making.opened, Making.gen, s, y₀, Option.isNone_none, if_true, Landed.values, List.getD_cons_zero, read_pack count_P,
      none' _ 3 le_rfl, none' _ 24 (by norm_num), tilde_zero]
    refine Prod.ext ((LinearEquiv.symm_apply_eq _).2 (funext fun i => ?_)) rfl
    fin_cases i <;> rfl
  have acc : Accepted (_root_.MoulinUnaided.bitsOf (true, true)) 0 := ⟨rfl, rfl, fun _ => by simp [q]⟩
  refine ⟨fun | .hash _ => 0 | .expandA _ => 0 | .weights _ sd => weightsOf O [] sd,
    { Block.Machine.init with got := fun _ _ => { (default : Block.Fetched) with
      dealt := (authOf (List.ofFn (0 : Fin 5901 → Fp)), wideOf (0 : Fin 1301 → Fq)) } },
    0, ⟨0, 0, 0⟩, 0, ⟨ps, 0, fun _ => [], [], [], true, none, 0, none⟩, new, ⟨[], ps, [], [], none⟩, rfl, pair_valid _,
    fun expand => ⟨s, ⟨new.T, new.indices.toFinset, default⟩, 0, y₀, ⟨"key-open", none⟩, y₀, ?_⟩,
    fun K E => ⟨⟨new, new, group .small O, [], [], .empty, 0, .nonces⟩, ⟨default, ⟨new.T, new.indices.toFinset, default⟩⟩, 0, ?_⟩⟩
  · simp only [Making.close, Checking.settle, if_true, opened, show s.gen = true from rfl, check, if_pos acc,
      show y₀.listed q 1 = [] from rfl, if_pos (conforms _ _), add_zero]
    exact ⟨_, _, _, rfl, trivial, trivial, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, first⟩ : ∃ x, (joining O K E).step ⟨ps, 0, fun _ => [], [], [], true, none, 0, none⟩
        ⟨new, new, group .small O, [], [], .empty, 0, .sumsOpen ⟨0, 0, 0⟩ (weightsOf O [] 0) 0⟩ ⟨[], ps, [], [], none⟩ =
        .ok (x, ⟨ps, 0, fun _ => [], [], [], true, none, 0, none⟩, ⟨new, new, group .small O, [], [], .empty, 0, .handed ⟨0, 0, 0⟩⟩) := by
      simp only [joining, check, show Landed.listed ⟨[], ps, [], [], none⟩ q 1 = [] from rfl, if_pos (conforms _ _)]
      exact ⟨_, rfl⟩
    obtain ⟨r, z, second, e⟩ : ∃ r z, (joining O K E).step ⟨ps, 0, fun _ => [], [], [], true, none, 0, none⟩
        ⟨new, new, group .small O, [], [], .empty, 0, .handed ⟨0, 0, 0⟩⟩ ⟨[], ps, [], [], none⟩ = .ok r ∧ r.2.2.phase = .stored z := by
      simp only [joining, check]
      rw [if_pos (by simp [ps])]
      exact ⟨_, _, rfl, rfl⟩
    exact ⟨_, _, _, r, z, rfl, rfl, rfl, first, second, e⟩
end Refine.MoulinBlock.Witness
