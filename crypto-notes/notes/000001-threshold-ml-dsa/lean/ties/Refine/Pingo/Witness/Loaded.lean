import Refine.Pingo.Witness.Keys
import Refine.Pingo.Witness.World
import Refine.Pingo.Proof.Rounds
/-! # The laws hold together, and a string of round 5 loads -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
open Coin (Row)
namespace Witness
open Witness.Keys

@[reducible] def both : Keys := { calls with toExt := Witness.world }
theorem obeys_both : @Obeys both crypto :=
  @Obeys.mk both crypto (@Obeys.kemKey calls _ obeys) (@Obeys.identity calls _ obeys) (@Obeys.valid calls _ obeys) (@Obeys.encaps calls _ obeys)
    (@Obeys.decaps calls _ obeys) (@Obeys.sign calls _ obeys) (@Obeys.verify calls _ obeys)
/-- The three laws hold in one instance, with a verify that accepts all, and load gives a store there. -/
theorem joint (hw : Words64) : ∃ (_ : Keys) (_ : Nonempty Scores.KeptWords) (C : Crypto), Obeys C ∧ Proposes ∧ Matrices ∧
    (∀ a b c d, C.verify a b c d = true) ∧
    ∃ (desc stored cert : Slice U8) (filed : Digest × Usize) (s : key.Store), keygen.load desc filed stored cert = ok (.Ok s) := by
  let _ := both
  have held : party.held.length = 6 := by decide +kernel
  have l := Rl.loaded_ok verifies record_formed party (by decide) fun _ _ => List.length_replicate
  obtain ⟨d, hd⟩ := slice_of desc (by rw [desc_length]; norm_num)
  obtain ⟨c, hc⟩ := slice_of cert (by rw [cert, List.length_replicate]; decide)
  dsimp only at l
  generalize e : two party.i ++ _ ++ _ ++ _ = m at l
  obtain ⟨s, hs⟩ := slice_of m (by
    rw [← e]
    simp only [List.length_append, two_length, record_formed.length, tagOf, Rl.hashed_length,
      Rl.flat_length party.seed 32 _ fun _ _ => List.length_replicate, held]; norm_num)
  obtain ⟨-, a⟩ := loads crypto obeys_both hw tabulates
  obtain ⟨kid, hk⟩ := digest_of (hashed "pingo/key-id" record.bytes 64) (Rl.hashed_length ..)
  have a2 := (a d s c).2 kid 0#usize
  rw [hk, hd, hc, hs, show (0#usize).val = party.i.val from rfl, l] at a2
  obtain ⟨_ | _, e, h⟩ := spec_imp_exists a2
  · exact ⟨both, inferInstance, crypto, obeys_both, Witness.proposes, Witness.matrices, fun _ _ _ _ => rfl, d, s, c, _, _, e⟩
  · exact h.elim

/-- The message of round 3 of party j on the contribution x and an sd of zeros. -/
def entry (sid x : Bytes) (j : ℕ) : Bytes := let f := cshake "pingo/key-commit" (sid ++ two j ++ .replicate 64 0)
  read f 0 64 ++ xor x (read f 64 7936)
/-- The premise of Reloads can be met: round 5 of the text gives a value for a run that lists padded contributions of zeros. -/
theorem certifies (C : Crypto) (hC : ∀ a b c d, (C.sign a b c d).isSome) {ρ : Row} (s : Run ρ)
    (hl : s.listed = (range ρ.N).flatMap (entry s.k.sid (putBits (.replicate 2816 10) (.replicate 2816 0) ++
      putBits (.replicate 1536 23) (.replicate 1536 0)))) : ∃ msg y, (s.certify C msg).run = some (.ok (y, [])) := by
  have z (n b : ℕ) (h : 0 < b) : ∀ v ∈ List.replicate n 0, v < b := fun v hv => List.eq_of_mem_replicate hv ▸ h
  have l1 : (putBits (.replicate 2816 10) (.replicate 2816 0)).length = 3520 := Rl.bits_length ..
  have l2 : (putBits (.replicate 1536 23) (.replicate 1536 0)).length = 4416 := Rl.bits_length ..
  have g1 := Rl.bits_back 2816 10 _ List.length_replicate (z 2816 _ (by norm_num))
  have g2 := Rl.bits_back 1536 23 _ List.length_replicate (z 1536 _ (by norm_num))
  have q := z 1536 Common.q (by norm_num [Common.q])
  unfold Run.certify image'
  generalize putBits (.replicate 2816 10) (.replicate 2816 0) = a at *
  generalize putBits (.replicate 1536 23) (.replicate 1536 0) = b at *
  generalize getBits (.replicate 2816 10) = G at *
  generalize getBits (.replicate 1536 23) = G' at *
  generalize List.replicate 2816 0 = u at *
  generalize List.replicate 1536 0 = w at *
  have lr (f i n) : (read f i n).length = n := List.length_ofFn
  have lo : (a ++ b).length = 7936 := by rw [List.length_append, l1, l2]
  have m := Eats.mapM (f := fun j => (do
      let sd ← take 64
      need (read (s.sealing j sd) 0 64 = (slice s.listed 8000 j).take 64) .Test
      within (xor ((slice s.listed 8000 j).drop 64) (read (s.sealing j sd) 64 7936)) do pure (← orElse .Malformed (G (← take 3520)), ← (do
        let t ← orElse .Malformed (G' (← take 4416))
        need (∀ v ∈ t, v < Common.q) .Malformed
        pure t)) : P (List ℕ × List ℕ))) (range ρ.N) (fun _ => .replicate 64 0) (fun _ => (u, w)) fun j hj => by
    have e : slice s.listed 8000 j = entry s.k.sid (a ++ b) j := by
      rw [hl, Rl.slice_flat _ 8000 _ j (by simpa using hj) fun _ _ => by
        rw [entry, List.length_append, lr, Pingo.xor, List.length_zipWith, lr, lo]; rfl, List.getElem_range]
    refine (Eats.take List.length_replicate).bind1 ((Eats.need ?_).bind0 ?_)
    · rw [e]; exact (List.take_left' (lr ..)).symm
    · rw [e, entry, List.drop_left' (lr ..), Run.sealing, Rd.xor_twice _ _ (by rw [lo, lr])]
      exact Eats.within ((Eats.take l1).bind ((Eats.orElse g1).bind0
        (((Eats.take l2).bind1 ((Eats.orElse g2).bind0 ((Eats.need q).bind0 (f := fun _ => pure w) (.pure w)))).bind1 (.pure _))))
  refine ⟨(range ρ.N).flatMap fun _ => .replicate 64 0, ?_⟩
  have := m []
  rw [List.append_nil] at this
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse]
  generalize e : C.sign _ _ _ _ = o
  obtain ⟨sg, rfl⟩ := Option.isSome_iff_exists.1 (e ▸ hC _ _ _ _ : o.isSome)
  exact ⟨_, rfl⟩
/-- All premises of Reloads hold together, and the string loads. -/
theorem reloads_met : ∃ (C : Crypto) (ρ : Row) (s : Run ρ) (msg rest record stored sig cert : Bytes),
    (setup C s.desc []).run = some (.ok (ρ, [])) ∧ s.k.sid.length = 64 ∧ s.k.salt.length = 64 ∧ s.rho.length = 32 ∧
    (∀ H ∈ s.k.held, (s.k.seed H).length = 32) ∧ (s.certify C msg).run = some (.ok ((record, stored, sig), rest)) ∧ cert.length = 4627 * ρ.N ∧
    (∀ j < ρ.N, C.verify (identityOf s.desc j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) ∧
    ∃ x k, (loaded C s.desc (hashed "pingo/key-id" record 64) s.k.i cert stored).run = some (.ok (⟨ρ, x, k⟩, [])) := by
  let k : Keyed first := ⟨replicate 64 0, replicate 64 0, [], ⟨0, by decide⟩, fun _ => replicate 32 0⟩
  let s : Run first := ⟨desc, [], [], 4, k, [], [], (range first.N).flatMap (entry k.sid (putBits (.replicate 2816 10) (.replicate 2816 0) ++
      putBits (.replicate 1536 23) (.replicate 1536 0))), replicate 32 0, [], []⟩
  obtain ⟨msg, ⟨r, st, sg⟩, h⟩ := certifies crypto (fun _ _ _ _ => rfl) s rfl
  have su : (setup crypto s.desc []).run = some (.ok (first, [])) := by have := set_up []; rwa [List.append_nil] at this
  obtain ⟨x, k', e, -⟩ := reloading.1 crypto first s msg [] r st sg cert su List.length_replicate List.length_replicate List.length_replicate
    (fun _ _ => List.length_replicate) h List.length_replicate fun _ _ => rfl
  exact ⟨crypto, first, s, msg, [], r, st, sg, cert, su, List.length_replicate, List.length_replicate, List.length_replicate,
    fun _ _ => List.length_replicate, h, List.length_replicate, fun _ _ => rfl, x, k', e⟩
end Witness

end Refine.Pingo
