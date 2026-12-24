import Refine.NunatakCores.Proof.Release
import Refine.NunatakCores.Witness.Party
/-! # A holder that tells a release -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.NunatakCores.Proof Classical
open nunatak_cores.party (Party Approval)
open Common (Bytes)

/-- Ten bytes that name attempt 0 of the batch of zeros. -/
def head (kind : U8) : Slice U8 := .from (kind :: List.replicate 9 0#u8) (by have := @usize_big; simp; omega)

/-- **At a holder whose one attempt waits for its release, Next tells one hash.** Control: Close on this attempt tells none. -/
theorem tells_met [nunatak_cores.Ext] (W : Words64) : ∃ (P : Party) (A : Approval), FitParty P ∧
    (∃ v l P', party.release.Party.sign_and_tell P A (head 2#u8) = .ok (.Ok (v, l), P') ∧ l.val.length = 1) ∧
    ∃ v l P', party.release.Party.sign_and_tell P A (head 3#u8) = .ok (.Ok (v, l), P') ∧ l.val = [] := by
  obtain ⟨-, -, Q, -, hQ, ep, ej, ew, -⟩ := party W oneBlock oneBlock_row 0#usize (by decide)
  obtain ⟨v, -, fv, -⟩ := spec_imp_exists ((onViews_holds W _ _ _ (ep ▸ oneBlock_row) hQ.limits).1 (copies 1536 0#u32 (by omega)).deref zero64
    (by rw [deref_val, copies_val, List.length_replicate]))
  let f : pool.Flight := ⟨zero64, v, zero64, 2#usize, false, (.ZERO, .ZERO), copies 1280 0#u8 (by omega)⟩
  let a : pool.Open := ⟨zero64, 0#usize, 3#u32, 0#u32, none, copies 2 ⟨zero64, 0#usize⟩ (by omega), zeroAttempt, some f⟩
  let P : Party := { Q with pool := ⟨.new _, one a⟩ }
  have g : bytes zero64.val = List.replicate 64 0 := by simp [zero64, bytes]; rfl
  have mem {φ : Type} (ρ : pool.Flight → φ) : memory ρ P.pool = ⟨[], [opened ρ a]⟩ := by simp [memory, P, one_val]
  have hP : FitParty P := ⟨hQ.share, hQ.keys, hQ.layer, hQ.limits, by
    show FitMemory Q.share.group.profile Q.share.me.val (memory id P.pool)
    rw [mem, ep, ej]
    refine ⟨by simp [Memory.Apart, Memory.names, Memory.keys, opened, a], nofun, fun x hx => ?_⟩
    cases List.mem_singleton.1 hx
    refine ⟨signs_zero, by show Approve oneBlock 3 0; simp [Approve, members, oneBlock, twoOfThree], zeroAttempt_fits, by simp [opened, a, copies_val, oneBlock], fun _ _ => nofun, fun y hy => ?_⟩
    cases hy
    exact ⟨fv, SeedEngine.Proof.isF_zero.1, by simp [f, oneBlock], fun _ => by simp only [f, id, copies_val, List.length_replicate]⟩, by simp [P, ew]⟩
  let A : Approval := ⟨Q.share.group.kid, Q.share.group.tr, zero64, zero64⟩
  have found : (memory flying P.pool).attempt (List.replicate 8 0) 0 = some 0 := by
    simp only [Memory.attempt, mem, List.findIdx?_cons, opened, a, g]
    rw [if_pos (decide_eq_true ⟨rfl, by decide +kernel⟩)]
  have st : P.share.group.profile.stages.val = 1 := by show Q.share.group.profile.stages.val = 1; rw [ep]; rfl
  have run (k : U8) (more m') (e : Signer.entry P A (memory flying P.pool) (bytes (head k).val) = some (.ok (0, more), m')) :
      ∃ v l P', party.release.Party.sign_and_tell P A (head k) = .ok (.Ok (v, l), P') ∧
        l.val.map (bytes ·.val) = (Release.dueOf 1 (memory flying P.pool) (bytes (head k).val)).toList := by
    have ne : bytes (head k).val ≠ [] := by simp [head, bytes]
    have drop : (bytes (head k).val).drop (10 + 0) = [] := by simp [head, bytes]
    obtain ⟨⟨r, P'⟩, er, x, l, rfl, hl⟩ := spec_imp_exists ((Release.holds W P A (head k)).2 hP more m' (by
      rw [Signer.signs, if_pos ⟨rfl, rfl⟩, Signer.entries, e]
      · simp [drop, Signer.entries]
      · exact ne))
    refine ⟨x, l, P', er, ?_⟩
    rw [hl, Signer.released, e, ← st, Release.due_told hP A e]
    · simp [drop, Signer.released]
    · exact ne
  obtain ⟨w, bits⟩ : ∃ w, releaseBits P.share.group.profile = some w := by
    show ∃ w, releaseBits Q.share.group.profile = _
    rw [ep]; exact ⟨_, if_neg (by simp [width, oneBlock, twoOfThree, nats])⟩
  have b2 : bytes (head 2#u8).val = 2 :: List.replicate 9 0 := by simp [head, bytes]; exact ⟨rfl, rfl⟩
  have b3 : bytes (head 3#u8).val = 3 :: List.replicate 9 0 := by simp [head, bytes]; exact ⟨rfl, rfl⟩
  have at8 (k : Fin 256) : ((k :: List.replicate 9 (0 : Fin 256)).drop 1).take 8 = List.replicate 8 0 := rfl
  have at9 (k : Fin 256) : ((k :: List.replicate 9 (0 : Fin 256)).getD 9 0).val = 0 := rfl
  refine ⟨P, A, hP, ?_, ?_⟩
  · obtain ⟨x, l, P', e, hl⟩ := run 2#u8 _ _ (by
      simp only [Signer.entry, b2, at8, at9, found]
      rw [if_neg (by simp; split <;> omega)]
      simp [mem, opened, a, f, flying, A, Signer.advance, st, releaseMessage, bits]
      rfl)
    refine ⟨x, l, P', e, ?_⟩
    have := congrArg List.length hl
    simp only [Release.dueOf, Signer.target, b2, at8, at9, found] at this
    simpa [mem, opened, a, f, flying] using this
  · obtain ⟨x, l, P', e, hl⟩ := run 3#u8 [] _ (by
      simp only [Signer.entry, b3, at8, at9, found]
      rw [if_neg (by simp; split <;> omega)]
      simp [mem]
      rfl)
    exact ⟨x, l, P', e, by simpa [Release.dueOf, b3] using hl⟩

end Refine.NunatakCores.Witness
