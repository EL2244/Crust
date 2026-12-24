import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.ScriptKey
/-! # The move beside a corrupt member: StoresScript -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinHelped.ByteMove.Hand.Script hiding At Kind ListTight Local S0 SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out fit_congr fitted_local hand_deal keys_alike lateB late_congr late_of listOf_eq listOf_out list_one list_zero next_eq on0 out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread wk_tagList
open MoulinHelped.Moved.ByteMove.Hand.Script
open MoulinHelped.ByteMove.Run.Script (fol_done)
theorem keyRun_zero : ∃ g T B key v, KeyRun g T B 0 (fun _ => 0) key v := by
  obtain ⟨T, δ, N, κ₀, key, zero, he, hl⟩ := key_beside (trio_ok 2) (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  set g := Chain.table
  set r := keyReplies2
  set κ : Sit → PrepResult Tri := fun _ => κ₀
  set wd : Sit → Vals := fun _ => 0
  have k : Script.Kind (.keygen 0) := rfl
  have h₀ : (⟨0, by decide⟩ : Sit) ∈ Tri.members 0 := (on0 _).2 (by decide)
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done _ h₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) ⟨0, by decide⟩ (k.old ▸ h₀)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepOn 0 T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo (j) (hj : j ∈ Tri.members 0) : outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j) = own j := by
    rw [← d0, ← entry_out k zero b1 he.long hj (he.done j hj)]; rfl
  have part (j) (hj : j ∈ Tri.members 0) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo j hj, ← d0]; simp only [out_eq k b1 hj (he.done j hj), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) (hj : j ∈ S0) : Wk (Tight (.keygen 0) j (own j)) 8 (fun _ _ => True) (q₀ j) 0 := wk_keying hj (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ hj)) (he.done j hj)
    rw [part j hj .seedCoin nofun nofun]; exact van_of_cut (u _)) _
  have st (j) (hj : j ∈ S0) : ∃ sh m f, stores (lateAt g (.keygen 0) S0 own q₀ 8 j).1 = [(key, sh)] ∧ lq g (.keygen 0) S0 own q₀ 8 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j hj
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) S0 own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm hj (w j hj) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  have e : ((D (.keygen 0) T δ r N).reply 1).sid = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := he.long; omega⟩
    have := L_head (.keygen 0) T δ r n
    simp only [D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl
  rw [← e]
  refine ⟨g, plainOf T, B, key, fun j => shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) (own j),
    ⟨κ, fun n j => (lateAt g (.keygen 0) S0 own q₀ n j).1, lq g (.keygen 0) S0 own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j hj => ⟨fun n u => ?_, ?_⟩⟩⟩
  · exact late_congr (fun j hj => (eo j (k.act ▸ hj)).symm) (late_of k hl.calm (by omega) w whole_late)
  · rw [k.act] at hj; exact (walk_at hl.calm hj (w j hj) n (by omega)).2.resolve_right fun c => by omega
  · rw [k.act] at hj
    obtain ⟨sh, m, f, a, -, c⟩ := st j hj
    exact ⟨sh, a, by simp only [c]; rw [eo j hj]⟩
end MoulinHelped.Moved.ByteMove.Hand
