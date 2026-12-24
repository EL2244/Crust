import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Session
/-! # B2: a party opens its piece of the coin -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

theorem step_coinCommitments (hs : s.secrets = C.p) {t string tid o c} (h : s.run r = .coinCommitted t string tid o c)
    (L : ByParty Digest) : C.step s r (.coinCommitments L) =
      if On (· ∈ t.signers) L ∧ L C.p.id = some c then (.coinOpener o, s.put r (.coinOpened t string tid o L))
      else (.dropped, s.put r .idle) := by
  simp only [Setting.step, _root_.Graupel.step, h, hs]
  split <;> rfl

theorem bytes_eq_ofFn {n : ℕ} {l : List U8} {f g : Fin n → Fin 256} (hl : Are l f) : bytes l = List.ofFn g ↔ f = g := by
  rw [hl]; exact ⟨fun e => List.ofFn_injective e, fun e => e ▸ rfl⟩

theorem check_list_own (st : party.Signer) (x : Slice U8) (own : Slice U8) (t : Task) (string : Seed) (n : ℕ)
    (hx : C.HoldsSigner st t string) (ho : own.length = n) (hn : n ≤ 2 ^ 20) :
    party.Signer.check_list st x own ⦃ out => out = if x.length ≠ n * #t.signers then .Err .Malformed
      else if (x.val.drop (n * place t.signers C.p.id)).take n = own.val then .Ok () else .Err .OwnEntryChanged ⦄ := by
  have := check_list_spec C st x own t string hx (by omega); rw [ho] at this; exact this

theorem opensCoin' (hs : s.secrets = C.p) : C.OpensCoin s r := by
  intro st x t string tid o c hrun hst
  rw [hrun] at hst
  obtain ⟨hsg, htid, hc, ho⟩ := hst
  have hcl := check_list_own C st.signer x (Array.to_slice st.commitment) t string 64 hsg
    (by rw [Slice.length, to_slice_val]; scalar_tac) (by norm_num)
  refine ⟨fun L hL hx => ?_, fun hx => ?_⟩
  · have hxl : x.length = 64 * #t.signers := by
      rw [Slice.length, ← bytes_length, hx, row_length, entries_length hL]
    obtain ⟨v, hv⟩ : ∃ v, L C.p.id = some v := Option.isSome_iff_exists.1 ((hL _).2 hsg.2.1)
    have hpiece : bytes ((x.val.drop (64 * place t.signers C.p.id)).take 64) = List.ofFn v := by
      rw [bytes_take, bytes_drop, hx]
      exact row_piece _ _ _ (by rw [entries_place hL hsg.2.1, hv])
    have hcm : bytes (Array.to_slice st.commitment).val = List.ofFn c := by
      rw [← hc, to_slice_val]; exact (ofFn_fixed 64 _ (by scalar_tac)).symm
    have key : (x.val.drop (64 * place t.signers C.p.id)).take 64 = (Array.to_slice st.commitment).val ↔
        L C.p.id = some c := by
      rw [hv, Option.some_inj, ← bytes_inj, hpiece, hcm]
      exact ⟨fun e => List.ofFn_injective e, fun e => e ▸ rfl⟩
    rw [step_coinCommitments C s r hs hrun L]
    unfold party.CoinCommitted.open_coin
    simp only [lift, bind_tc_ok]
    step with hcl
    by_cases e : L C.p.id = some c
    · simp only [hxl, ne_eq, not_true_eq_false, if_false, key.2 e, if_true] at *
      step*
      rw [if_pos ⟨hL, e⟩]
      simp only [reply, State.put, Function.update_self, Setting.Opened]
      refine ⟨?_, hsg, htid, hL, by rw [v1_post]; exact hx, ho⟩
      rw [message_post, v_post, ← ho]; simp [alloc.vec.Vec.deref]
    · simp only [hxl, ne_eq, not_true_eq_false, if_false, (not_congr key).2 e] at *
      step*
  · unfold party.CoinCommitted.open_coin
    simp only [lift, bind_tc_ok]
    step with hcl
    simp only [hx, ne_eq, not_false_eq_true, if_true] at *
    step*
end Refine.Graupel
