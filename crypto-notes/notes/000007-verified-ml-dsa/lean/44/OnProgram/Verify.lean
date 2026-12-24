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
      tr = (if inp.size = 1312 ∧ priv.size = 2420 then [.reveal priv.toList] else []) ++ [.reply [if r = some true then 1 else 0] []] := by
  have acc := accepts O (pk := inp.toList) (M := msg.toList) (σ := priv.toList)
  have giv := gives_verify O inp.toList msg.toList priv.toList
  generalize verifyO O inp.toList msg.toList priv.toList = V at acc giv
  rw [length_toList', length_toList'] at acc
  have z1 : (zeros 1).toList = [0] := toList_zeros
  have no : inp.size = 1312 → priv.size = 2420 → ¬ V = some true → ∃ r, Gives O (Fips.verify inp.toList msg.toList priv.toList) r ∧
      [Ev.reveal priv.toList, Ev.reply (zeros 1).toList []] = (if inp.size = 1312 ∧ priv.size = 2420 then [Ev.reveal priv.toList] else []) ++
        [(Ev.reply [if r = some true then 1 else 0] [] : Ev)] := fun a b c =>
    ⟨V, giv, by rw [if_pos ⟨a, b⟩, if_neg c, z1]; rfl⟩
  vc_start
  vc_split
  · vc
    refine ⟨V, giv, ?_⟩
    rw [if_neg (by omega), if_neg fun x => by have := acc.1 x; omega, z1]; rfl
  have si : inp.size = 1312 := by omega
  have sp : priv.size = 2420 := by omega
  have eC : Sig.Encode.sigC priv.toList = (slice priv 0 32).toList :=
    (Sig.Encode.sigC_take (by rw [length_toList']; omega) fun b m => bp.mem (List.mem_of_mem_take m)).trans toList_slice_zero.symm
  have eH : Sig.Encode.sigH priv.toList = hintBitUnpack (slice priv 2336 84).toList := by
    rw [Sig.Encode.sigH_drop (by rw [length_toList']; omega) fun _ => bp.mem, toList_slice, List.drop_drop, List.take_of_length_le (by simp; omega)]
  rw [eC, eH, Fips.rho_eq (by rw [length_toList']; omega) fun b m => bi.mem (List.mem_of_mem_take m), ← toList_slice_zero, short_sig, ← toList_slice] at acc
  replace no := no si sp
  clear eC eH
  vc
  · refine no fun x => ?_
    obtain ⟨_, _, H, e, _, _, s, _⟩ := acc.1 x
    rw [e] at h_unhint
    rw [bit_pos fun i hi => by rw [h_unpack18.1.2 i (by simpa [sz_z] using hi)]; exact s i (by omega)] at h_vin
    have : ok = 1 := h_unhint.1
    omega
  · refine no fun x => ?_
    obtain ⟨_, _, H, _, s, u, _⟩ := acc.1 x
    rw [bit_pos s] at h_expand
    rw [bit_pos u] at h_open_ball
    omega
  obtain ⟨H, eH⟩ : ∃ H, hintBitUnpack (slice priv 2336 84).toList = some H := by
    cases e : hintBitUnpack (slice priv 2336 84).toList with
    | none => rw [e] at h_unhint; have : ok_0 = 0 := h_unhint.1; omega
    | some H => exact ⟨H, rfl⟩
  have hH := h_unhint.2 H eH
  have bh : Bnd h 2 := Is.bnd hH (by decide) fun n _ => by cases H (n / 256) (n % 256) <;> decide
  have e0 : ∀ n, n < 1024 → rd z_0 n = Spec.unpack 18 (slice priv 32 2304).toList 0 n := fun n hn =>
    h_unpack18.1.2 n (by simpa using hn)
  have s1 : ∀ n, n < 1024 → 79 ≤ Spec.unpack 18 (slice priv 32 2304).toList 0 n ∧
      Spec.unpack 18 (slice priv 32 2304).toList 0 n < 262066 := fun n hn => by
    rw [← e0 n hn]
    exact Classical.byContradiction fun x => by rw [bit_neg fun y => x (y n (by omega))] at h_vin; omega
  have s2 : ¬ Short (rowsA O (slice inp 0 32).toList) := fun x => by rw [bit_neg fun y => y x] at h_expand; omega
  have s3 : 256 ≤ (ballO O (slice priv 0 32).toList).2 := Classical.byContradiction fun x => by
    rw [bit_neg x] at h_open_ball; omega
  have hA := h_expand.2 (by rw [h_expand.1, bit_pos s2])
  have hC := h_open_ball.1
  have hz : Coefs z 4 fun l => ofInts (Sig.Encode.sigZ priv.toList l) := ⟨sz_z, fun n hn => by
    have := s1 n hn
    rw [h_ffrom.2 n (by omega)]
    show (131072 + 8380417 - rd z_0 n) % 8380417 = (coef (ofInts (Sig.Encode.sigZ priv.toList (n / 256))) (n % 256)).toNat
    rw [Sig.Polys.coef_ofInts _ (Nat.mod_lt _ (by decide)), sigZ_eq _ hn, ← toList_slice, e0 n hn]
    omega⟩
  have h1 : ∀ n, n < 1024 → (rd t n : Int) = coef (keyT inp.toList (n / 256)) (n % 256) := fun n hn => by
    rw [keyT_eq _ hn, ← toList_slice, h_unpack10.1.2 n (by simpa using hn)]
  have b1 : Bnd t 1024 := h_unpack10.2
  have key : V = some true ↔ (slice priv 0 32).toList = stream O .shake256 (mu.toList ++ Sig.Encode.w1Encode (Orc.wOf inp.toList
      priv.toList H (rowsA O (slice inp 0 32).toList) (ballO O (slice priv 0 32).toList).1)) 32 := by
    rw [acc, xof_mu, xof_tr]
    exact ⟨fun ⟨_, _, _, e, _, _, _, x⟩ => by rw [eH] at e; cases e; exact x, fun x => ⟨si, sp, H, eH, s2, s3, s1, x⟩⟩
  clear acc no h_unhint h_unpack10 h_unpack18 h_vin h_ffrom h_expand h_open_ball e0 s1 s2 s3 eH hc hc_0 hc_1 xof_mu xof_tr
  vc_for Fill t t₀ (fun n => 8192 * rd t₀ n) n
  · exact Fill.start
  · have e := inv.here
    have := b1 n
    vc
    exact inv.wr (by omega) (by rw [e])
  have h2 : Coefs t 4 fun i => keyT inp.toList i * 8192 := Is.congr (inv.is sz_t) fun n hn => by
    have := b1 n
    show _ = (coef (keyT inp.toList (n / 256) * 8192) (n % 256)).toNat
    rw [times_8192, ← h1 n hn]; omega
  clear inv h1 b1
  vc_call fback.spec
  have bw := h_fback.bnd
  generalize hW : Orc.wOf inp.toList priv.toList H (rowsA O (slice inp 0 32).toList) (ballO O (slice priv 0 32).toList).1 = W at key
  have eW : ∀ n, n < 1024 → W (n / 256) (n % 256) = useHint 95232 (rd h n == 1) (rd w n : Nat) := fun n hn => by
    rw [← hW, wOf_rows _ _ _ _ _ (by omega) (Nat.mod_lt _ (by decide)), ← matA_eq, ← sib_eq, (coef_at h_fback hn).1, hH.2 n hn]
    rw [Signer.Spec.flat]
    dsimp only
    rw [show ∀ x : Bool, (x.toNat == 1) = x by decide]
  clear hW h_fback hH hz h2 hA hC
  have ur : ∀ n, (useHint 95232 (rd h n == 1) (rd w n : Nat)).toNat < 2 ^ 6 := fun n => by
    have u := Rounding.useHint_cases Sig.Polys.valid (rd h n == 1) (rd w n : Nat)
    have d := Rounding.decompose_spec Sig.Polys.valid (rd w n : Nat)
    simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv] at u d
    omega
  vc_for Fill t t₀ (fun n => (useHint 95232 (rd h n == 1) (rd w n : Nat)).toNat) n
  · exact Fill.start
  · have := bh n; have := bw n
    vc
    exact inv.wr (by omega) h_use_hint.2
  have ht := inv.is sz_t
  vc_call pack.spec O _ _ 6 (by decide) (by omega) (by simp only [size_zeros]; omega) (ht.bnd (by decide) fun n _ => ur n)
  have eb : b.toList = Sig.Encode.w1Encode W := by
    rw [Pm.w1Encode_eq, h_pack, sz_t]
    exact Pm.pack_congr fun n hn => by
      have := Rounding.useHint_range Sig.Polys.valid (rd h n == 1) (rd w n : Nat)
      rw [eW n hn, Nat.mod_eq_of_lt (by omega)]; exact ht.2 n hn
  clear h_pack ht ur
  clear inv eW
  vc
  refine ⟨V, giv, ?_⟩
  have e1 : ∀ x, (wr (zeros 1) 0 x).toList = [x] := fun x => by rw [toList_wr, z1]; rfl
  rw [if_pos ⟨si, sp⟩, e1, h_same]
  refine congrArg (fun x => [Ev.reveal priv.toList, Ev.reply [x] []]) (ite_iff ?_)
  rw [key, ← eb, ← xof_tr']
  exact ⟨fun e => by rw [e], fun e => Array.toList_inj.1 e.symm⟩
end MlDsa.PCode
