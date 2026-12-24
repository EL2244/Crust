import MoulinProg.OPick1
import Prog.Asm
import Oracle.Assembled
/-! Assemble returns nothing or a valid signature. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (O : Oracle)
open Sig.Assemble Sig.Encode

attribute [local irreducible] E2E.Key.pk tab bytesOf Fips.expandA useHints Orc.rowsOf Fips.matrix
  Fips.challenge w1Of hOf zOf Fips.verify Threshold.Spec.unpack in
theorem verdict_valid {pk M ct : Bytes} (hb : IsBytes pk) (hl : 2592 ≤ pk.length) (hM : M ≠ []) (p : Nat → Rq) (k : Nat) (w : Nat → Nat → Int)
    (hct : ct = bytesOf (Vecs.cut48 (O (.shake256, bytesOf (O (.shake256, bytesOf (O (.shake256, pk.take 2592, 0)) ++ M, 0)) ++ w1Encode w, 0)))) :
    let σ := AsmCode.verdict (Pf.matA O (pk.take 32)) (AsmCode.keyT1 pk) (Pf.sib O ct) (zOf p (fun _ => 0) k) w ct
    σ = [] ∨ Gives O (Fips.verify (pk.take 2592) M σ) (some true) ∨ Gives O (Fips.verify (pk.take 2592) M σ) none := by
  intro σ
  have kp := AsmValid.keyFrom_self (pk := pk.take 2592) (fun x hx => hb x (List.mem_of_mem_take hx)) (by rw [List.length_take]; omega)
  have kr : rhoBytes (Orc.keyFrom (pk.take 2592)).ρ = pk.take 32 := by
    have := AsmValid.rho_bytes (l := pk.take 32) (fun x hx => hb x (List.mem_of_mem_take hx)) (by rw [List.length_take]; omega)
    rw [← this]
    unfold Orc.keyFrom
    rw [List.take_take]; rfl
  have kt : ∀ i, i < 8 → (ofInts fun j => (Orc.keyFrom (pk.take 2592)).t1 i j) = AsmCode.keyT1 pk i :=
    fun i hi => ofInts_congr fun j hj => by
      rw [AsmValid.keyFrom_t1 _ hi hj, Orc.unpack_congr (m := 2560) (b' := pk) (o' := 32) (by omega) fun k hk => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]]
  have eA : Pf.matA O (pk.take 32) = Fips.matrix (Orc.rowsOf O (pk.take 32)) := by unfold Pf.matA Orc.rowsOf tab; rfl
  have gc : Gives O (Fips.challenge ct) (Pf.sib O ct) := by
    unfold Fips.challenge
    exact Gives.map (T := Fips.sampleInBall ct) ((Lang.hash_gives O _ _ _).bind rfl) _
  by_cases hk : σ = []
  · exact .inl hk
  refine .inr ?_
  unfold σ AsmCode.verdict at hk ⊢
  split at hk
  case isFalse => exact absurd rfl hk
  next c =>
  rw [if_pos c]
  subst hct
  have r := Orc.valid_encoded O (Orc.keyFrom (pk.take 2592)) M hM _ _ w _ _ gc c.2.1 (inRange_of_short _ _ _ c.1) c.1
    (fun i hi j hj => by
      rw [kr, ← eA, AsmValid.useHints_congr (kt i hi), useHints]; exact c.2.2 i hi j hj) (by rw [kp])
  rwa [kp] at r
theorem asm_gives (pub sec inp msg priv coins : Vec) (hb : Bnd inp 256) :
    j_asm.Gives O [pub, sec, inp, msg, priv, coins] fun tr => ∃ σ, tr = [.reply σ []] ∧ (σ = [] ∨
      Gives O (Fips.verify (inp.toList.take 2592) msg.toList σ) (some true) ∨ Gives O (Fips.verify (inp.toList.take 2592) msg.toList σ) none) := by
  vc_start
  vc_step 1
  · vc
    exact ⟨[], rfl, .inl rfl⟩
  have hl : 2592 ≤ inp.toList.length := by rw [length_toList']; omega
  have hM : msg.toList ≠ [] := fun z => by have := congrArg List.length z; rw [length_toList', List.length_nil] at this; omega
  vc
  vc_for ∀ m, m < n → 512 ≤ rd w m ∧ rd w m < 16896
  · intro m hm; omega
  · vc
    intro m hm
    rw [rd_wr]; split
    · omega
    · exact inv m (by omega)
  have hw : IsWt w fun i j => (rd w (256 * i + j) : Int) - 512 :=
    ⟨⟨sz_w, fun m hm => by have := inv m hm; simp only [Nat.div_add_mod]; omega⟩, fun i j hi hj => by have := inv (256 * i + j) (by omega); dsimp only; omega⟩
  clear inv
  vc_for Bnd z 8380417
  · exact Bnd.zeros (by decide)
  · vc
    exact inv.wr (Nat.mod_lt _ (by decide))
  have hz : Coefs z 7 (polysQ fun n => rd z n) := (Threshold.Pf.res_iff (k := 7)).1 ⟨sz_z, fun m _ => by have := inv m; dsimp only; omega⟩
  have kk : k < 8192 := by omega
  vc_step 4
  vc_call high_spec O size_zeros h_offsets hw kk
  have b16 : Bnd u (2 ^ 4) := AsmCode.w1_bnd h_j_high
  vc_step 3
  have bi : IsBytes inp.toList := fun _ hx => hb.mem hx
  vc_call AsmCode.assemble_bytes O _ _ _ _ _ _ _ _ _ _ _ _ size_zeros hz h_expandA (by omega) hb sz_ct
    (Pf.bnd_of_bytes xof_ct (Lang.stream_lt _ _ _ _)) h_ballt h_j_high kk
  vc
  · rw [Threshold.Pf.stream_64] at xof_tr xof_mu
    rw [sz_u, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_eq] at h_pack
    rw [Threshold.Pf.stream_48, h_pack, xof_mu, xof_tr] at xof_ct
    refine ⟨_, rfl, ?_⟩
    rw [h_assemble.2]
    simp only [toList_slice_zero] at xof_ct ⊢
    exact verdict_valid O bi hl hM _ _ _ xof_ct
set_option maxRecDepth 4000 in
theorem asm_fits (a b c d e f : Nat) : j_asm.head.fits 0 [a, b, c, d, e, f] = true := rfl
/-- **A signature that Assemble returns passes the verifier, unless a stream runs out.** -/
theorem asm_valid (pub sec inp msg priv coins : Bytes) (hb : IsBytes inp) :
    ∃ σ, marks O j_asm [pub, sec, inp, msg, priv, coins] = [.reply σ []] ∧
      (σ = [] ∨ Gives O (Fips.verify (inp.take 2592) msg σ) (some true) ∨ Gives O (Fips.verify (inp.take 2592) msg σ) none) :=
  Proc.Gives.marks (ins := [pub, sec, inp, msg, priv, coins]) (asm_fits ..)
    (asm_gives O pub.toArray sec.toArray inp.toArray msg.toArray priv.toArray coins.toArray (Bnd.toArray (by decide) hb))
end Threshold.JPf
