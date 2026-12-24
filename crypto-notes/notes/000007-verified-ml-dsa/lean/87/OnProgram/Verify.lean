import OnProgram.Unhint
/-! The verifier. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream verifyO rowsA ballO Orc.wOf Fips.verify hintBitUnpack
theorem verify.gives (inp msg priv coins : Vec) (bi : Bnd inp 256) (bp : Bnd priv 256) :
    verify.Gives O [inp, msg, priv, coins] fun tr => ∃ r, Gives O (Fips.verify inp.toList msg.toList priv.toList) r ∧
      tr = (if inp.size = 2592 ∧ priv.size = 4627 ∧ msg.toList ≠ [] then [.reveal priv.toList] else []) ++ [.reply [if r = some true then 1 else 0] []] := by
  have z : msg.toList = [] ↔ msg.size = 0 := by rw [← List.length_eq_zero_iff, length_toList']
  by_cases hM : msg.toList = []
  · have := z.1 hM
    vc_start
    vc_split
    · vc
      refine ⟨_, gives_verify O .., ?_⟩
      have e : verifyO O inp.toList msg.toList priv.toList = some false := by unfold verifyO; exact if_pos (.inr (.inr hM))
      rw [if_neg fun x => x.2.2 hM, e, if_neg (by decide), toList_zeros]; rfl
    · omega
  have nz := mt z.2 hM
  clear z
  have acc := accepts O (pk := inp.toList) (M := msg.toList) (σ := priv.toList) hM
  have giv := gives_verify O inp.toList msg.toList priv.toList
  generalize verifyO O inp.toList msg.toList priv.toList = V at acc giv
  rw [length_toList', length_toList'] at acc
  have z1 : (zeros 1).toList = [0] := toList_zeros
  have no : inp.size = 2592 → priv.size = 4627 → ¬ V = some true → ∃ r, Gives O (Fips.verify inp.toList msg.toList priv.toList) r ∧
      [Ev.reveal priv.toList, Ev.reply (zeros 1).toList []] = (if inp.size = 2592 ∧ priv.size = 4627 ∧ msg.toList ≠ [] then [Ev.reveal priv.toList] else []) ++
        [(Ev.reply [if r = some true then 1 else 0] [] : Ev)] := fun a b c =>
    ⟨V, giv, by rw [if_pos ⟨a, b, hM⟩, if_neg c, z1]; rfl⟩
  vc_start
  vc_split
  · vc
    refine ⟨V, giv, ?_⟩
    rw [if_neg fun x => by have := x.1; have := x.2.1; omega, if_neg fun x => by have := acc.1 x; omega, z1]; rfl
  have si : inp.size = 2592 := by omega
  have sp : priv.size = 4627 := by omega
  have eC : Sig.Encode.sigC priv.toList = (slice priv 0 64).toList :=
    (Sig.Encode.sigC_take (by rw [length_toList']; omega) fun b m => bp.mem (List.mem_of_mem_take m)).trans toList_slice_zero.symm
  have eH : Sig.Encode.sigH priv.toList = hintBitUnpack (slice priv 4544 83).toList := by
    rw [Sig.Encode.sigH_drop (by rw [length_toList']; omega) fun _ => bp.mem, toList_slice, List.drop_drop, List.take_of_length_le (by simp; omega)]
  rw [eC, eH, Fips.rho_eq (by rw [length_toList']; omega) fun b m => bi.mem (List.mem_of_mem_take m), ← toList_slice_zero, short_sig, ← toList_slice] at acc
  replace no := no si sp
  clear eC eH
  vc
  · refine no fun x => ?_
    obtain ⟨_, _, H, e, _, _, s, _⟩ := acc.1 x
    rw [e] at h_unhint
    rw [bit_pos fun i hi => by rw [h_unpack20.1.2 i (by simpa [sz_z] using hi)]; exact s i (by omega)] at h_vin
    have : ok = 1 := h_unhint.1
    omega
  · refine no fun x => ?_
    obtain ⟨_, _, H, _, s, u, _⟩ := acc.1 x
    rw [bit_pos s] at h_expand
    rw [bit_pos u] at h_open_ball
    omega
  obtain ⟨H, eH⟩ : ∃ H, hintBitUnpack (slice priv 4544 83).toList = some H := by
    cases e : hintBitUnpack (slice priv 4544 83).toList with
    | none => rw [e] at h_unhint; have : ok_0 = 0 := h_unhint.1; omega
    | some H => exact ⟨H, rfl⟩
  have hH := h_unhint.2 H eH
  have bh : Bnd h 2 := Is.bnd hH (by decide) fun n _ => by cases H (n / 256) (n % 256) <;> decide
  have e0 : ∀ n, n < 1792 → rd z_0 n = Spec.unpack 20 (slice priv 64 4480).toList 0 n := fun n hn =>
    h_unpack20.1.2 n (by simpa using hn)
  have s1 : ∀ n, n < 1792 → 121 ≤ Spec.unpack 20 (slice priv 64 4480).toList 0 n ∧
      Spec.unpack 20 (slice priv 64 4480).toList 0 n < 1048456 := fun n hn => by
    rw [← e0 n hn]
    exact Classical.byContradiction fun x => by rw [bit_neg fun y => x (y n (by omega))] at h_vin; omega
  have s2 : ¬ Short (rowsA O (slice inp 0 32).toList) := fun x => by rw [bit_neg fun y => y x] at h_expand; omega
  have s3 : 256 ≤ (ballO O (slice priv 0 64).toList).2 := Classical.byContradiction fun x => by
    rw [bit_neg x] at h_open_ball; omega
  have hA := h_expand.2 (by rw [h_expand.1, bit_pos s2])
  have hC := h_open_ball.1
  have hz : Coefs z 7 fun l => ofInts (Sig.Encode.sigZ priv.toList l) := ⟨sz_z, fun n hn => by
    have := s1 n hn
    rw [h_ffrom.2 n (by omega)]
    show (524288 + 8380417 - rd z_0 n) % 8380417 = (coef (ofInts (Sig.Encode.sigZ priv.toList (n / 256))) (n % 256)).toNat
    rw [Sig.Polys.coef_ofInts _ (Nat.mod_lt _ (by decide)), sigZ_eq _ hn, ← toList_slice, e0 n hn]
    omega⟩
  have h1 : ∀ n, n < 2048 → (rd t n : Int) = coef (keyT inp.toList (n / 256)) (n % 256) := fun n hn => by
    rw [keyT_eq _ hn, ← toList_slice, h_unpack10.1.2 n (by simpa using hn)]
  have b1 : Bnd t 1024 := h_unpack10.2
  have key : V = some true ↔ (slice priv 0 64).toList = stream O .shake256 (mu.toList ++ Sig.Encode.w1Encode (Orc.wOf inp.toList
      priv.toList H (rowsA O (slice inp 0 32).toList) (ballO O (slice priv 0 64).toList).1)) 64 := by
    rw [acc, xof_mu, xof_tr]
    exact ⟨fun ⟨_, _, _, e, _, _, _, x⟩ => by rw [eH] at e; cases e; exact x, fun x => ⟨si, sp, H, eH, s2, s3, s1, x⟩⟩
  clear acc no h_unhint h_unpack10 h_unpack20 h_vin h_ffrom h_expand h_open_ball e0 s1 s2 s3 eH hc hc_0 hc_1 xof_mu xof_tr
  vc_for Fill t t₀ (fun n => 8192 * rd t₀ n) n
  · exact Fill.start
  · have e := inv.here
    have := b1 n
    vc
    exact inv.wr (by omega) (by rw [e])
  have h2 : Coefs t 8 fun i => keyT inp.toList i * 8192 := Is.congr (inv.is sz_t) fun n hn => by
    have := b1 n
    show _ = (coef (keyT inp.toList (n / 256) * 8192) (n % 256)).toNat
    rw [times_8192, ← h1 n hn]; omega
  clear inv h1 b1
  vc_call fback.spec
  have bw := h_fback.bnd
  generalize hW : Orc.wOf inp.toList priv.toList H (rowsA O (slice inp 0 32).toList) (ballO O (slice priv 0 64).toList).1 = W at key
  have eW : ∀ n, n < 2048 → W (n / 256) (n % 256) = useHint 261888 (rd h n == 1) (rd w n : Nat) := fun n hn => by
    rw [← hW, wOf_rows _ _ _ _ _ (by omega) (Nat.mod_lt _ (by decide)), ← matA_eq, ← sib_eq, (coef_at h_fback hn).1, hH.2 n hn]
    rw [Signer.Spec.flat]
    dsimp only
    rw [show ∀ x : Bool, (x.toNat == 1) = x by decide]
  clear hW h_fback hH hz h2 hA hC
  vc_for Fill b b₀ (fun n => (useHint 261888 (rd h (2 * n) == 1) (rd w (2 * n) : Nat)).toNat +
    16 * (useHint 261888 (rd h (2 * n + 1) == 1) (rd w (2 * n + 1) : Nat)).toNat) n
  · exact Fill.start
  · have := bh (2 * n); have := bh (2 * n + 1); have := bw (2 * n); have := bw (2 * n + 1)
    vc
    exact inv.wr (by omega) (by rw [← h_use_hint.2, ← h_use_hint_0.2])
  have eb : b.toList = Sig.Encode.w1Encode W := by
    rw [Pm.w1Encode_eq, Pm.pack_congr (g := fun n => (useHint 261888 (rd h n == 1) (rd w n : Nat)).toNat) fun n hn => by rw [eW n hn],
      show 2048 = 2 * 1024 from rfl, pack_four _ _ fun n => by
        have u := Rounding.useHint_cases Sig.Polys.valid (rd h n == 1) (rd w n : Nat)
        have d := Rounding.decompose_spec Sig.Polys.valid (rd w n : Nat)
        simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv] at u d
        omega]
    exact Is.toList (inv.is sz_b)
  clear inv eW
  vc
  refine ⟨V, giv, ?_⟩
  have e1 : ∀ x, (wr (zeros 1) 0 x).toList = [x] := fun x => by rw [toList_wr, z1]; rfl
  rw [if_pos ⟨si, sp, hM⟩, e1, h_same]
  refine congrArg (fun x => [Ev.reveal priv.toList, Ev.reply [x] []]) (ite_iff ?_)
  rw [key, ← eb, ← xof_tr]
  exact ⟨fun e => by rw [e], fun e => Array.toList_inj.1 e.symm⟩
end MlDsa.PCode
