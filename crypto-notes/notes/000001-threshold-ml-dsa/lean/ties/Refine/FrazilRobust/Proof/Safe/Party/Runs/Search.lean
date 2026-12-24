import Refine.SeedEngineFirm.Proof.Claiming
import Refine.SeedEngineFirm.Proof.Dispute.Bounds
/-! # The answers of a party in a search are short -/
noncomputable section
namespace Refine.RobustRuns
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngineFirm Refine.SeedEngineFirm.Dispute
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {d : Dying} {r : run.Run} {aes : Cipher}

theorem gives_le {p : Pen} {text n m sig sig'} (h : p.Gives text n sig) (k : p.Gives text m sig') : n ≤ m :=
  not_lt.1 fun c => nomatch k.2.2.1.symm.trans (h.2.2.2 m k.1 c)
theorem sworn_le (ok : d.Ok) (s : d.Sent) {q a} (e : sworn d q = some a) : a.2.length ≤ 1472 := by
  obtain ⟨c, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, k, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 e).2
  obtain ⟨pd, k⟩ := Option.ite_none_right_eq_some.1 k
  obtain ⟨c, ec, k⟩ := Option.bind_eq_some_iff.1 k
  rw [spotValue_length, ← Option.some.inj (Option.ite_none_right_eq_some.1 k).2]
  exact ((s.facts ok).sites _ _ _ pd c ec).inside.2
variable [X : Ext] (W : Words64) (A : Aes X aes) (h : Acts r d.x) (ok : d.Ok) (s : d.Sent)
include W A h ok s
theorem answer_short {R T : Type} [CommRing R] {D : ℕ → Dead R T} {I} (G : Dispute.InRing D I d.b.P) (p : Passes (D (deg d.b.P)) d) {i}
    (hi : i < (ringsOf d.b.P 0).length) (e : (ringsOf d.b.P 0)[i]! = (D (deg d.b.P)).whole) {c} (ec : d.x.crew = some c) (y q) :
    ∀ x ∈ answer (D (deg d.b.P)) (viewIn (D (deg d.b.P)) d.b i) (ownIn (D (deg d.b.P)) aes d y i) q, x.length < 2 ^ 50 := by
  have F := ok.rules.1.plan.1
  have four := (F.laid.tallies.2 (SeedEngineFirm.tallies d.b.P)[0]! (by
    rw [getElem!_pos _ _ (by rw [tally_one ok]; omega)]; exact List.getElem_mem _)).1
  obtain ⟨i, rfl⟩ : ∃ j : Usize, j.val = i := ⟨⟨.ofNat _ i⟩, usize_mk_val _ (by simp [ringsOf] at hi; scalar_tac)⟩
  obtain ⟨v, -, -, v2, v3, v4⟩ := spec_imp_exists (work_spec Proof.needs.others Proof.needs.below W A h ok s G p i hi e)
  obtain ⟨g, -, hg⟩ := spec_imp_exists (Slots.holds_of G.laws.toLevels v4)
  have p1 := (p _ hi e).1
  have T := Tested.facts G.laws ok.rules.1 p1
  have on := s.1
  refine answer_lt G.laws (s.facts ok) T (a := ⟨r.me, r.setup, c, v.replay, v.word, g⟩) (o := ownIn _ aes d y i.val)
    ⟨⟨h.fixed.2.1, ?_, h.fixed.2.2.1⟩, ⟨?_, fun l _ => by simp [ownIn, ec]⟩, ⟨?_, ?_, by simp [ownIn, ec]⟩, ⟨v2, v3, hg⟩, ?_⟩ q
  · rw [← Batch.Proof.listed_toFinset]; exact List.mem_toFinset.2 (ok.seen.1 ▸ h.bounds.1)
  · exact ok.seen.1 ▸ (h.crew c ec).1.pairs
  · rw [(ok.keys.2 c ec).sets, on.2.2.1, on.1, ← ok.seen.1]; rfl
  · exact (h.crew c ec).1.covers.1
  have ll : (testAt d.b.P 0 i.val).lasts.val.length ≤ 32 := T.test.2.1.lasts_le
  have lv : (testAt d.b.P 0 i.val).levels.val.length = (testAt d.b.P 0 i.val).blocks.val.length := T.test.2.1.levels.1
  refine ⟨by simp [ownIn, Slots.replay, viewIn], ?_, List.ext_getElem (by simp [ownIn, Slots.replay, lv]; rfl) fun j h1 h2 => ?_⟩
  · simp only [ownIn, Slots.replay, Slots.terms, List.length_append, List.length_map, cap]
    split <;> split <;> simp <;> omega
  · have hj : j < (nats (testAt d.b.P 0 i.val).blocks.val).length := by simp at h2 ⊢; exact h2
    simp only [ownIn, Slots.replay, Slots.values, List.getElem_map, List.getElem_range, List.length_map, List.length_range, Slots.blocks]
    rw [getElem!_pos (nats (testAt d.b.P 0 i.val).blocks.val) j hj]
    rfl
theorem respond_short (p : Passes (deadK (deg d.b.P)) d ∧ Passes deadF d ∧ Passes deadP d ∧ Passes (deadL (deg d.b.P)) d) {y q x}
    (hi : q.test < (ringsOf d.b.P 0).length) (e : respond aes d y q = some x) : x.length < 2 ^ 50 := by
  have hP := ok.rules.1.plan.1.terms
  have N := Proof.needs
  obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
  rcases ring_cases ok hi with k | k | k | ⟨k, b⟩ <;> rw [k] at e
  exacts [answer_short W A h ok s (ringK N W A hP) p.1 hi k ec _ q x e, answer_short W A h ok s (ringF N W A hP) p.2.1 hi k ec _ q x e,
    answer_short W A h ok s (ringP N W A hP) p.2.2.1 hi k ec _ q x e, answer_short W A h ok s (ringL N W A hP b) p.2.2.2 hi k ec _ q x e]

end Refine.RobustRuns
