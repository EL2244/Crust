import Refine.Mqom.Proof.Answers
import Refine.Mqom.Proof.Presign
import Refine.Mqom.Proof.Challenge
import Refine.Mqom.Proof.VerifyLoop
/-! Verification -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem ev_check_none (F : (scheme P).Functions) (pk : PK P) (μ) (σ : Signature P)
    (h : ev (othersOf F) (deriveChallenge σ.id σ.nonce) = none) : ev F ((scheme P).check pk μ (some σ)) = false := by
  rw [Scheme.check, ev_lift]
  generalize hG : (fun q => ev F _) = G
  have h1 : ev G ((deriveChallenge σ.id σ.nonce).lift fun q => Prog.ask (S := VerSig (O P) 2 256 1 256) (.other q)) = none := by
    rw [ev_lift, ← hG]; exact h
  show ev G (verify pk (some σ)) = _
  rw [verify, ev_bind, h1]; rfl

theorem ev_check_mk (F : (scheme P).Functions) (pk : PK P) (μ id salt nonce z c aux α₁) :
    ev F ((scheme P).check pk μ (some ⟨id, salt, nonce, z, c, aux, α₁⟩)) =
      (ev (othersOf F) (deriveChallenge id nonce)).elim false fun i =>
        let r := assemble pk salt (evalLines (othersOf F) pk salt i z c aux α₁)
        lastOf F (presigId F r.1 r.2) μ == id := by
  cases h : ev (othersOf F) (deriveChallenge id nonce) with
  | none => exact ev_check_none F pk μ ⟨id, salt, nonce, z, c, aux, α₁⟩ h
  | some i => rw [ev_check F pk μ ⟨id, salt, nonce, z, c, aux, α₁⟩ h, ev_recompute]; rfl

theorem evalLines_entry (pk : PK P) (salt : K) (i : Indices P) (B : Nat → K) {e : Nat} (he : e < P.tau) :
    (evalLines (fns P D) pk salt i (.ofFn fun e => .ofFn fun j => blockOf P B e j)
      (.ofFn fun e => (blockOf P B e P.ell, blockOf P B e (P.ell + 1))) (.ofFn fun e => blockOf P B e (P.ell + 2))
      (.ofFn fun e => blockOf P B e (P.ell + 3)))[e] =
    let t := shown D P salt e i[e].toNat (blockOf P B e)
    let com₁ := ev (fns P D) (lineCommit salt e (t.map (·.com)) (blockOf P B e (P.ell + 2)))
    let r : L P := omega i[e].toNat
    ⟨t.map (·.com), blockOf P B e (P.ell + 2), com₁, ⟨pack (uAt r t + mulVec (ev (fns P D) (gamma com₁))
      (zAt (ev (fns P D) (Selection.Mqom.equations pk.seed)) pk.y r (xAt r t (blockOf P B e (P.ell + 2)))) +
      scale r (.ofFn fun c => elem (blockOf P B e (P.ell + 3)).val c)) 128⟩, blockOf P B e (P.ell + 3)⟩ := by
  simp only [evalLines, Fin.getElem_fin, Vector.getElem_ofFn, ev_leavesWith]
  rw [opened_congr _ _ _ (z' := blockOf P B e) fun j hj => by simp [getD_lt _ _ hj]]
  simp only [evalLine, ev_bind, ev_pure]; rfl

theorem verify_spec {k : keys.PublicKey} (h : Set P k.params) (msg sig : Slice U8) : k.verify msg sig ⦃ b =>
    b = ev (standard P D) ((scheme P).check (pkOf P k) (toBits (xof 3 (bits msg.val) 256))
      (Signature.parse P (bits sig.val))) ⦄ := by
  have hs := h.sizes
  have hd := h.depth
  have := usize_big
  have b1 : (P.ell + 4) * P.tau ≤ 15 * 17 := Nat.mul_le_mul (by omega) (by omega)
  unfold keys.PublicKey.verify
  step with signature_bytes_spec h as ⟨n, hn⟩
  rw [Nat.mul_assoc] at hn
  rw [Signature.parse, length_bits, Nat.mul_assoc 128]
  split <;> rename_i hl
  · rw [ite_eq_left (by simp at hl; scalar_tac), spec_ok]; rfl
  have hl : sig.val.length = 52 + 16 * ((P.ell + 4) * P.tau) := by simp at hl; scalar_tac
  rw [ite_eq_right (by omega)]
  step with array_spec as ⟨id, hid⟩
  step with array_spec as ⟨a, ha⟩
  step as ⟨salt, hsalt⟩
  step with array_spec as ⟨a1, ha1⟩
  have e1 : ofBits 256 (bits sig.val) = dig id := by
    rw [dig, hid, bits_take, TfCore.ofBits_take _ (by simp)]; rfl
  have e2 : blockAt (bits sig.val) 2 = salt := by
    rw [hsalt, ha, bits_take, bits_drop, TfCore.ofBits_take _ (by simp), blockAt]
  have e3 : ofBits 32 ((bits sig.val).drop 384) = (core.num.U32.from_le_bytes a1).bv := by
    rw [u32_from_le, ha1, bits_take, bits_drop, TfCore.ofBits_take _ (by simp)]
  rw [e1, e2, e3, ev_check_mk]
  simp only [Std.lift, bind_tc_ok]
  generalize core.num.U32.from_le_bytes a1 = nonce
  step with derive_spec (D := D) h as ⟨c, hc⟩
  generalize ev (fns P D) (deriveChallenge (dig id) nonce.bv) = i at hc ⊢
  match c, i, hc with
  | none, none, _ => simp
  | some c, some i, ⟨_, _, hc⟩ =>
  rw [Option.elim_some]
  dsimp only at hc ⊢
  step as ⟨s, hs1⟩
  step with parse_blocks_spec as ⟨o, ho⟩
  rw [hs1, bits_drop, show (sig.val.drop 52).length / 16 = (P.ell + 4) * P.tau by simp; omega] at ho
  change _ = tab _ (blockAt ((bits sig.val).drop 416)) at ho
  generalize blockAt ((bits sig.val).drop 416) = B at ho ⊢
  step as ⟨size, hsize⟩
  step with verify_loop_spec (D := D) (I := fun e => (i.getD e 0).toNat) h salt
    (by rw [hc, toList_eq_tab i 0]; simp [tab]) (fun e _ => BitVec.isLt _) ho
    as ⟨lv, co, al, r, x, u, h1, h2, h3, h4, h5, h6, h7⟩
  step with line_commitments_spec (D := D) h salt (by rw [deref_val, h1]) (by rw [deref_val, h2]) as ⟨com, hcom⟩
  step with verify_answers_spec (D := D) h h4.deref (by rw [deref_val, h5]) (by simpa using h6) (by rw [deref_val, h7])
    (by rw [deref_val, hcom]) (by rw [deref_val, h3]) as ⟨ans, hans⟩
  generalize hL : evalLines _ _ _ _ _ _ _ _ = lines
  have hl (e : Nat) (he : e < P.tau) := (congrArg (·[e]) hL).symm.trans (evalLines_entry (pkOf P k) salt i B he)
  have map {α : Type} (g : Line P → α) (g' : Nat → α) (H : ∀ e (he : e < P.tau), g lines[e] = g' e) :
      lines.toList.map g = tab P.tau g' :=
    List.ext_getElem (by simp) fun e he _ => by simp [tab, H e (by simpa using he)]
  step with split_answers_spec _ (pkOf P k) salt (lines := lines) as ⟨pa, hid, hpa, hhid⟩
  · rw [deref_val, hans, answersOf, List.flatMap_def, List.flatMap_def,
      map _ _ fun e he => by rw [hl e he, ← getD_lt i 0 he]]; rfl
  step with prefix_new_spec (pub := (assemble (pkOf P k) salt lines).1) h rfl as ⟨pre, hpre⟩
  · rw [deref_val, hcom, assemble, Vector.toList_map, map _ _ fun e he => by rw [hl e he, ← getD_lt i 0 he]]
  step with message_spec as ⟨μ, hμ⟩
  step with signature_id_spec (D := D) hpre hhid as ⟨id', hid'⟩
  refine spec_mono (digest_eq_spec _ _) fun b hb => ?_
  rw [hb, hid', ← hμ, toBits_dig]

end Refine.Mqom
