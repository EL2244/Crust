import MoulinMajority.Sealed.OnBytes.Keys.Witness.StoresScript
import MoulinMajority.Witness.SigningOnBytes.Script
import MoulinMajority.Witness.SigningOnBytes.Wave
/-! # The key 0 with its shares on a line -/
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Run.Script
open MoulinMajority.Witness.More (fineTable)
theorem keyRun_at {g T δ r N κ wd M key} (he : KeyEarly T δ r N κ) (hl : KeyLate g T δ r N κ wd M key) :
    ∃ B, KeyRun g (plainOf T) B ((D (.keygen 0) T δ r N).reply 1).sid wd key
      fun j => shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) := by
  have k : Kind (.keygen 0) := .inl rfl
  have s₀ : Sit := ⟨0, by decide⟩
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done s₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) s₀ (k.old ▸ mem_univ _)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepK T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := Script.early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo : (fun j => outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j)) = own := funext fun j => by
    rw [← d0, ← entry_out k b1 he.long he.done j]; rfl
  have part (j) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo, ← d0]; simp only [out_eq k b1 (he.done j), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) : Wk (Tight (.keygen 0) j (own j)) 4 (fun _ _ => True) (q₀ j) 0 := wk_keying (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ (mem_univ j))) (he.done j)
    rw [part j .seedCoin nofun nofun]; exact van_of_cut (u _).1) _
  have st (j) : 4 ≤ M ∧ ∃ sh m f, stores (lateAt g (.keygen 0) univ own q₀ 4 j).1 = [(key, sh)] ∧ lq g (.keygen 0) univ own q₀ 4 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) univ own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm (w j) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨le, sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  refine ⟨B, κ, fun n j => (lateAt g (.keygen 0) univ own q₀ n j).1,
    lq g (.keygen 0) univ own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j => ⟨fun n u => ?_, ?_⟩⟩
  · rw [eo]; exact late_of k hl.calm (st s₀).1 w whole_late
  · exact (walk_at hl.calm (w j) n (by have := (st j).1; omega)).2.resolve_right fun c => by omega
  · obtain ⟨-, sh, m, f, a, b, c⟩ := st j
    rw [eo]
    refine ⟨⟨sh, a, by rw [c]⟩, m, f, b, ?_⟩
    rw [show B 27 = _ from whole_late (t := .keygen 0) 4]; simp only [lateB, b]
theorem keyRun_fine : ∃ (T : _) (B : _) (key : KeyInfo) (c : ℕ → Vals), KeyRun fineTable T B 0 (fun _ => 0) key (fun j => curve 1 c (Tri.point j)) ∧ key.t = 0 ∧ c 0 = 0 := by
  obtain ⟨T, δ, N, κ, key, he, hl, hT, -, c, c0, hc⟩ := MoulinMajority.Sealed.Keys.Seen.key_zero fineTable fun _ _ _ _ => rfl
  obtain ⟨B, h⟩ := keyRun_at he hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := he.long; omega⟩
  have e : ((D (.keygen 0) T δ keyR (n + 1)).reply 1).sid = 0 := by
    have := L_head (.keygen 0) T δ keyR n
    simp only [D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl
  rw [e, funext hc] at h
  exact ⟨_, B, key, c, h, hT, c0⟩
end MoulinMajority.ByteMove.Run
