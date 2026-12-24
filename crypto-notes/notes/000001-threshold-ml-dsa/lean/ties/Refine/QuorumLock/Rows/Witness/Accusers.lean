import Refine.QuorumLock.Rows.Main
import Refine.QuorumLock.Witness.Cheater
/-! # Corrupt voters do reject honest rows -/
namespace Refine.QuorumLock.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Polynomial Finset Rust quorum_lock
open quorum_lock.vote (Vote)
open _root_.QuorumLock.Opening
open scoped Classical
variable {F : Type} [Field F] {U : F} {K T f : ℕ} {p : Params}

/-- The parties of C send votes with false tags, and all others send their locks. Each honest row is rejected by exactly C. -/
theorem accused (hU : Root U) (hp : Sized p K T f) (c : alloc.vec.Vec Elem) (hc : AllReduced c.val ((K + 1) * T * (f + 1)))
    (a : Std.Array Elem 5#usize) (ha : ∀ k : Fin K, Reduced a.val[k.val]!) (inst : Seed) (m : Slice U8)
    (x : Fin p.n.val → Slice U8) (hx : ∀ i, (x i).val.length = p.payload.val) (ht : 0 < p.tag.val)
    (C : Finset (Fin p.n.val)) :
    let Φ := dealtFrom U K T f c
    let α := multsFrom U K a
    ∃ (X : Ext) (H : Hashes F) (sent : Slice (alloc.vec.Vec U8)) (votes : _), Plays U X p H ∧ Lists p votes sent.val ∧
      Mults U X (H.digest inst m.val) α ∧ voters p votes = univ ∧ (∀ i ∉ C, SentLock U Φ p inst m (x i) sent.val i) ∧
      ∀ j ∉ C, rejecters (Rejects U H p (H.digest inst m.val) votes) (voters p votes) j = C := by
  intro Φ α
  obtain ⟨v, -, rfl, rfl⟩ := id hp
  have := v.most; have := v.f_lt; have := v.payload
  have : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul v.tag v.most
  let w : Vote := ⟨.repeat _ 0#u8, .repeat _ 0#u8, .from (List.replicate (p.f.val + 1) field.ZERO) (by simp; scalar_tac),
    .from (List.replicate (p.tag.val * p.n.val) 1#u8) (by simp; scalar_tac), .from (List.replicate p.payload.val 0#u8) (by simp; scalar_tac)⟩
  obtain ⟨b', -, hb'⟩ := spec_imp_exists (vote_encode_spec v w ⟨by simp [w], by simp [w, zero_reduced]⟩ (by simp [w]) (by simp [w]))
  obtain ⟨X, hX, hα, locks⟩ := exact_calls hU hp c hc a a ha ha inst m x hx
  replace hα := hα m.val
  rw [if_pos rfl] at hα
  choose b hb using locks m
  let sent : Slice (alloc.vec.Vec U8) := .from (List.ofFn fun i => if i ∈ C then b' else b i) (by simp; scalar_tac)
  obtain ⟨votes, hl⟩ := lists_exist p sent.val v
  have honest : ∀ i ∉ C, SentLock U Φ p inst m (x i) sent.val i := fun i hi => hb i _ (by simp [sent, hi])
  have e0 : ∀ i ∈ C, votes i = some w := fun i hi => (hl i b' (by simp [sent, hi]) w).1 hb'
  have all : voters p votes = univ := eq_univ_of_forall fun i => by
    by_cases h : i ∈ C
    · simp [voters, e0 i h]
    · obtain ⟨w, e, -⟩ := (honest i h).casts hU hX hl hα
      simp [voters, e]
  have here : ∀ i, i ∈ voters p votes := fun i => all ▸ mem_univ i
  refine ⟨X, _, sent, votes, hX, hl, hα, all, honest, fun j hj => ?_⟩
  obtain ⟨fits, -, -, sub, -⟩ := locks_stand F U _ K _ _ Φ α p inst m sent votes Cᶜ x hU hX hl hα
    (fun i hi => honest i (mem_compl.1 hi)) j (mem_compl.2 hj)
  refine Subset.antisymm (fun i hi => by simpa using (mem_sdiff.1 (sub hi)).2) fun i hi =>
    mem_filter.2 ⟨here i, w, e0 i hi, (mem_filter.1 (here j)).2, fun h => ?_⟩
  have room : p.tag.val ≤ p.tag.val * p.n.val - j.val * p.tag.val := by
    have := Nat.mul_le_mul_left p.tag.val (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ, Nat.mul_comm _ j.val] at this
    omega
  have ones : tagAt p w j = List.replicate p.tag.val 1#u8 := by
    simp only [tagAt, w, alloc.vec.Vec.from_val, List.drop_replicate, List.take_replicate, Nat.min_eq_left room]
  rw [ones, fits] at h
  exact absurd (((List.replicate_right_inj ht.ne').1 h).trans (if_pos rfl)) (by decide)

end Refine.QuorumLock.Rows
