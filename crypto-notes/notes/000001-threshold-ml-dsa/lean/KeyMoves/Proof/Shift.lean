import KeyMoves.Proof.ShiftRuns
import KeyMoves.Proof.ShiftDeal
import KeyMoves.Proof.ShiftRepair
import KeyMoves.Proof.ShiftLoads
import KeyMoves.Proof.ShiftReads

/-! # A move of the table and of the secrets commutes with each step, and with each course -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {σ : Shift T} {k : ℕ → T.V} {t δ : Pos T → Val T} {st : State T}

theorem step_shift {x : Act T} (h : Compat D C σ k t δ st x) :
    val (t + δ) (step D C (k + σ.key) x (st.shift σ)) = (val t (step D C k x st)).map fun r => (r.1, r.2.shift σ) := by
  refine (?_ : Moved σ t (t + δ) _ _ _) id
  cases x
  exacts [enter_shift, bear_shift, keepFirst_shift h, badPoint_shift h, publish_shift, takeGenesis_shift h, invite_shift h, hear_shift, openCoins_shift,
    takeTask_shift, disclose_shift, complain_shift, send_shift, roots_shift h, accept_shift, admit_shift, dropSetup_shift, deal_shift h, bind_shift h,
    openCoin_shift h, combine_shift h, commit_shift h, openShare_shift h, echoShare_shift h, passOffset_shift, confirm_shift, store_shift h, ask_shift,
    answer_shift h, file_shift h, testCell_shift h, mend_shift h,
    .same (barePoint_shift h) fun _ _ => .done (fun _ => rfl) fun _ => rfl, vouch_shift (barePoint_shift h),
    holdBare_shift, drawSalt_shift, sendTerm_shift h, sendVerdict_shift h, testVerdict_shift h, holdPadded_shift, grow_shift, see_shift, erase_shift,
    restart_shift, lose_shift, look_shift h, unwrap_shift, openSeal_shift h, weights_shift h, sign_shift, point_shift h, piece_shift h, stream_shift h, link_shift h,
    showSeed_shift]
theorem midStep_shift {k' : ℕ → T.V} {x : Act T} (h : CompatMid D C σ k t δ st x) (nm : Named T) :
    val (t + δ) (midStep D C k' (k + σ.key) false x (st.shift σ, nm)) = (val t (midStep D C k' k false x (st, nm))).map fun r => (r.1, r.2.1.shift σ, r.2.2) := by
  cases x
  case point => exact (midPoint_shift h).out
  case piece => exact (midPiece_shift h).out
  case stream => exact (midStream_shift h).out
  all_goals exact mid_of_step (step_shift h)
theorem real_shift {xs : List (Act T)} (h : ∀ x ys, x :: ys <:+ xs → Compat D C σ k t δ (after D C k t ys) x) :
    states D C (k + σ.key) (t + δ) xs = (states D C k t xs).map (·.shift σ) ∧
    replies (real D C (k + σ.key)) {} (t + δ) xs = replies (real D C k) {} t xs := by
  have key (zs) (hz : zs <:+ xs) := host_shift (logs := State.logs) (g := (·.shift σ)) (s₀ := {}) (xs := zs) (fun x s => plain_step D C k s x)
    (fun x s => plain_step D C (k + σ.key) s x) (fun _ => rfl) rfl fun x ys hy => step_shift (stateAfter_real D C k t ys ▸ h x ys (hy.trans hz))
  exact ⟨states_shift fun ys hy => by rw [← stateAfter_real, ← stateAfter_real]; exact (key ys hy).1, (key xs (List.suffix_refl _)).2⟩
theorem mid_shift {k' : ℕ → T.V} {xs : List (Act T)} (h : ∀ x ys, x :: ys <:+ xs → CompatMid D C σ k t δ (after D C k t ys) x) :
    states D C (k + σ.key) (t + δ) xs = (states D C k t xs).map (·.shift σ) ∧
    replies (mid D C k' (k + σ.key) false) ({}, {}) (t + δ) xs = replies (mid D C k' k false) ({}, {}) t xs := by
  have key (zs) (hz : zs <:+ xs) := host_shift (logs := fun z : State T × Named T => z.1.logs) (g := fun z => (z.1.shift σ, z.2)) (s₀ := ({}, {})) (xs := zs)
    (plain_midStep D C k' k false) (plain_midStep D C k' (k + σ.key) false) (fun _ => rfl) rfl fun x ys hy =>
      midStep_shift (stateAfter_mid D C k' k false t ys ▸ h x ys (hy.trans hz)) _
  exact ⟨states_shift fun ys hy => by rw [← stateAfter_mid D C k' _ false, ← stateAfter_mid D C k' _ false]; exact congrArg Prod.fst (key ys hy).1,
    (key xs (List.suffix_refl _)).2⟩

end KeyMoves
