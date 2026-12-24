import Common.Tools.Encoding
import Fips204.Proof.Model
import Fips204.Streams
import Refine.MoulinMajorityFull.Stock.Statement.Verdict
import Refine.MoulinMajorityFull.Proof.FipsPure
import Common.Hops.Proof.ExpandA.Transform
/-! # The verifier of FIPS 204 at the tables, beside the game's verifier

At the tables Algorithm 32 gives the table's matrix, since the streams of SHAKE128 under ExpandA hold enough values. So a
signature that Verify accepts passes the game's verifier, unless the first 256 bytes of H on its commitment hash do not serve
SampleInBall. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority

theorem input_eq (p : ExpandA.Spot) : Fips204.Streams.input p = Tables.entryBytes p := by
  simp [Fips204.Streams.input, Tables.entryBytes, Fips204.integerToBytes]
theorem stream_eq (g : Tables) (p : ExpandA.Spot) : Fips204.Streams.stream (xof g) p = g.entryStream p := by
  funext i
  have e := g.shake128_spot p i
  rw [← input_eq] at e
  generalize g.entryStream p = s at e ⊢
  simp only [Fips204.Streams.stream, xof]
  exact e
/-- With 448 turns or more, Algorithm 32 gives the matrix of the tables. -/
theorem expandA_tables (g : Tables) (rho : Shared.Gauss.Key) (b : Fips204.Bound) (hb : 448 ≤ b.ntt) :
    ∃ a ∈ Fips204.expandA Fips204.ml65 (xof g) b (List.ofFn rho), Fips204.toMat a = g.ora (.a rho) := by
  obtain ⟨a, ha, e⟩ := ((Fips204.Streams.agrees.2 (xof g) rho b).1
    (fun r s => by rw [stream_eq]; exact g.spot_full (rho, r, s)) hb)
  refine ⟨a, ha, ?_⟩
  simp only [Common.ExpandA.expandA, map_pure, Common.each_pure] at e
  have e' := Common.Prog.ret.inj e
  funext r s
  refine (congrFun (congrFun e' r) s).symm.trans ?_
  rw [stream_eq]
  show ExpandA.intt (ExpandA.rej (g.entryStream (rho, r, s))) = _
  rw [Tables.entryStream, ExpandA.rej_fill, ExpandA.intt_ntt]

theorem out_eq (g : Tables) (y : Bytes) : (xof g).out y = g.ora (.h y) := Fips.shake_H g y
theorem counter (tau : ℕ) (x : ℕ → Fin 256) (l : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) :
    (l.foldl (Fips204.ballStep tau x) s).2 = l.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    unfold Fips204.ballStep
    split_ifs <;> rfl
/-- Where 256 bytes serve SampleInBall, the standard's algorithm ends within them. -/
theorem ball_ends (g : Tables) (b : Fips204.Bound) (hb : b.ball = 256) (ct : Bytes) (h : ¬ Short (g.ora (.h ct))) :
    (Fips204.sampleInBall Fips204.ml65 (xof g) b ct).isSome := by
  have l : (List.ofFn ((xof g).out ct)).drop 8 = (List.range' 8 (256 - 8)).map ((xof g).H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
  refine Option.isSome_iff_exists.2 ⟨Vector.ofFn fun k => (Fips204.ballAfter Fips204.ml65.tau ((xof g).H ct) b.ball).1 k,
    (Fips204.sampleInBall_eq_some (by decide) ct _).2 ⟨?_, fun k => by simp only [Fin.getElem_fin, Vector.getElem_ofFn]⟩⟩
  rw [hb, Fips204.ballAfter, counter, ← l, out_eq]
  exact not_not.1 h

theorem formatted_eq (c m : Bytes) :
    Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes c.length 1 ++ c ++ m = formatted c m := by
  simp [formatted, Fips204.integerToBytes]
/-- A decoded signature has at most 55 hints. -/
theorem decoded_hints (sig : Bytes) : (Finset.univ.filter fun i => (decoded sig).h i).card ≤ 55 := by
  rcases e : (Fips204.sigDecode Fips204.ml65 sig).2.2 with _ | h
  · have : (decoded sig).h = fun _ => false := congrArg (Option.elim · _ _) e
    simp [this]
  · have : (decoded sig).h = Fips204.toVec (n := 6) h := congrArg (Option.elim · _ _) e
    rw [this]
    exact (Fips204.weight_toVec h).trans_le (Fips204.weight_le_omega (by rewrite [Fips204.sigDecode_form] at e; exact e))

theorem verifies_iff (g : Tables) (k : PK) (m : Bytes) (σ : Sig) :
    fixed (xof g).out (accepts (call : Bytes → P Common.Out) 55 k m σ) = PMF.pure True ↔
      Verifies g k m σ ∧ (Finset.univ.filter fun i => σ.h i).card ≤ 55 := by
  have e : (xof g).out = g.H := funext (out_eq g)
  have v : Verifies g k m σ ↔ Fips.Accepts g.H k (Fips.muOf g.H k m) σ := by
    rw [Verifies, show fixed g.ora (verify (fun y => (call (Box.Ora.h y) : Box.X Common.Out)) k m σ) =
      PMF.pure (Fips.Accepts g.H k (Fips.muOf g.H k m) σ) from rfl, PMF.pure_apply]
    simp
  rw [Fips204.fixed_accepts, Fips204.pure_eq_true, e, v]
  exact Iff.rfl
/-- The standard reads from the bytes of a stored key and the expanded matrix the key itself. -/
theorem toPK_eq (g : Tables) (r : Saved) (b : Fips204.Bound) (A : Vector (Vector Fips204.Rq 5) 6)
    (hA : Fips204.expandA Fips204.ml65 (xof g) b (Fips204.pkDecode Fips204.ml65 (r.pk g).encode).1 = some A) :
    Fips204.toPK (r.pk g).encode A = r.pk g := by
  have hpk : (r.pk g).encode.length = 1952 := PK.length_encode _
  obtain ⟨e1, e2⟩ := PK.encode_inj (Fips204.encode_toPK hpk A)
  have e3 : Fips204.toMat A = g.ora (.a r.rho) := by
    obtain ⟨a, ha, ea⟩ := expandA_tables g r.rho { b with ntt := max b.ntt 448 } (le_max_right _ _)
    have e4 := Fips204.expandA_keeps (p := Fips204.ml65) (X := xof g) _ b { b with ntt := max b.ntt 448 }
      ⟨le_rfl, le_rfl, le_max_left _ _, le_rfl⟩ A hA
    rw [← Fips204.rho_toPK hpk A, e1] at e4
    rw [← ea, Option.some.inj (e4.symm.trans ha)]
  cases hk : Fips204.toPK (r.pk g).encode A with
  | mk rho a t1 =>
    have e5 : a = Fips204.toMat A := (congrArg Common.PK.A hk).symm
    rw [hk] at e1 e2
    obtain rfl : rho = r.rho := e1
    obtain rfl : t1 = high r.t := e2
    rw [e5, e3]; rfl
theorem decoded_eq {signature ct : Bytes} {z : Vector Fips204.R 5} {h : Vector Fips204.R2 6}
    (e : Fips204.sigDecode Fips204.ml65 signature = (ct, z, some h)) :
    decoded signature = Fips204.toSig ct z h := by
  unfold decoded; rw [e]; rfl

/-- A signature that Verify accepts has a context of at most 255 bytes and a commitment hash of 48 bytes, and it passes the
game's verifier if 256 bytes serve SampleInBall. -/
theorem accepts_verifies (g : Tables) (r : Saved) (message signature context : Bytes)
    (h : Accepts g (r.pk g).encode message signature context) :
    context.length ≤ 255 ∧ (decoded signature).ct.length = 48 ∧
      (¬ Short (g.ora (.h (decoded signature).ct)) → Verifies g (r.pk g) (formatted context message) (decoded signature)) := by
  obtain ⟨b, hb⟩ := h
  unfold Fips204.verify at hb
  split_ifs at hb with hc
  · cases hb
  rw [formatted_eq] at hb
  have hv : Fips204.verifyInternal Fips204.ml65 (xof g) b (r.pk g).encode (formatted context message) signature = some true := by
    cases e : Fips204.verifyInternal Fips204.ml65 (xof g) b (r.pk g).encode (formatted context message) signature with
    | none => rw [e] at hb; cases hb
    | some v => rw [e] at hb; cases hb; rfl
  have hpk : (r.pk g).encode.length = 1952 := PK.length_encode _
  have hv' := hv
  rw [Fips204.verifyInternal, Fips204.verifyMu_eq] at hv'
  split_ifs at hv' with hl
  · cases hv'
  have hs : signature.length = 3309 := by
    by_contra n; exact hl (.inr n)
  refine ⟨by omega, ?_, fun full => ?_⟩
  · rewrite [decoded, Fips204.sigDecode_form]
    show (Fips204.part signature 0 48).length = 48
    simp [Fips204.part, hs]
  cases eh : (Fips204.sigDecode Fips204.ml65 signature).2.2 with
  | none => rw [eh] at hv'; cases hv'
  | some hint =>
  rw [eh, Option.elim_some] at hv'
  obtain ⟨A, hA, hv'⟩ := Option.bind_eq_some_iff.1 hv'
  obtain ⟨c, hc', hv'⟩ := Option.bind_eq_some_iff.1 hv'
  let b' : Fips204.Bound := { b with ball := 256 }
  have some' := ball_ends g b' rfl _ full
  obtain ⟨c', hc''⟩ := Option.isSome_iff_exists.1 some'
  have same : c' = c := by
    have e1 := Fips204.sampleInBall_keeps (p := Fips204.ml65) (X := xof g) _ b { b with ball := max b.ball 256 }
      ⟨le_max_left _ _, le_rfl, le_rfl, le_rfl⟩ c hc'
    have e2 := Fips204.sampleInBall_keeps (p := Fips204.ml65) (X := xof g) _ b' { b with ball := max b.ball 256 }
      ⟨le_max_right _ _, le_rfl, le_rfl, le_rfl⟩ c' hc''
    exact Option.some.inj (e2.symm.trans e1)
  subst same
  have hA' : Fips204.expandA Fips204.ml65 (xof g) b' (Fips204.pkDecode Fips204.ml65 (r.pk g).encode).1 = some A := hA
  have hb' : Fips204.verifyInternal Fips204.ml65 (xof g) b' (r.pk g).encode (formatted context message) signature = some true := by
    rw [Fips204.verifyInternal, Fips204.verifyMu_eq, if_neg hl, eh, Option.elim_some, hA', Option.bind_some]
    exact (congrArg (Option.bind · _) hc'').trans hv'
  obtain ⟨-, ct, z, h', ed, hacc⟩ := (Fips204.agrees (xof g) b' _ _ signature A le_rfl hpk hA' some').1 hb'
  rw [toPK_eq g r b A hA, ← decoded_eq ed] at hacc
  exact ((verifies_iff g _ _ _).1 hacc).1

theorem rho_decoded (g : Tables) (r : Saved) : (Fips204.pkDecode Fips204.ml65 (r.pk g).encode).1 = List.ofFn r.rho := by
  have hpk : (r.pk g).encode.length = 1952 := PK.length_encode _
  rw [← Fips204.rho_toPK hpk default, (PK.encode_inj (Fips204.encode_toPK hpk default)).1]
  rfl
theorem key_bytes (g : Tables) (r : Saved) : (r.pk g).encode = Fips204.pkEncode Fips204.ml65 (List.ofFn r.rho)
    (Vector.ofFn fun i => Vector.ofFn fun j => (Fips204.power2Round (r.t (finProdFinEquiv (i, j)))).1) := by
  have hpk : (r.pk g).encode.length = 1952 := PK.length_encode _
  have e2 := (PK.encode_inj (Fips204.encode_toPK hpk default)).2
  refine (Fips204.pkEncode_pkDecode (p := Fips204.ml65) (.inr (.inl rfl)) _ hpk).symm.trans ?_
  rw [rho_decoded]
  refine congrArg _ (Vector.ext fun i hi => Vector.ext fun j hj => ?_)
  have e := congrArg Fin.val (congrFun e2 (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)))
  have range := Fips204.t1_range (r.pk g).encode ⟨i, hi⟩ ⟨j, hj⟩
  have h := (finProdFinEquiv (m := 6) (n := 256)).symm_apply_apply (⟨i, hi⟩, ⟨j, hj⟩)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [Fips204.toPK, Fips204.toVec, h.1, h.2, Fin.val_ofNat, Saved.pk, high_form, Fin.getElem_fin] at e range
  simp only [Vector.getElem_ofFn, Fips204.power2Round, Fips204.d, Saved.pk]
  have lt := ZMod.val_lt (r.t (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)))
  generalize (r.t (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩))).val = t at e lt ⊢
  generalize (Fips204.pkDecode Fips204.ml65 _).2[i][j] = u at e range ⊢
  simp only [modpm] at e ⊢
  norm_num at e lt ⊢
  split_ifs at e ⊢ <;> omega

theorem accepts_iff (g : Tables) (r : Saved) (message signature context : Bytes) (full : ¬ Short (g.ora (.h (signature.take 48)))) :
    Accepts g (r.pk g).encode message signature context ↔ context.length ≤ 255 ∧ signature.length = 3309 ∧
      (Fips204.sigDecode Fips204.ml65 signature).2.2.isSome ∧ Verifies g (r.pk g) (formatted context message) (decoded signature) := by
  have ect : (decoded signature).ct = signature.take 48 := by rewrite [decoded, Fips204.sigDecode_form]; rfl
  have hpk : (r.pk g).encode.length = 1952 := PK.length_encode _
  refine ⟨fun h => ?_, fun ⟨hc, hs, hh, hv⟩ => ?_⟩
  · obtain ⟨hc, -, hv⟩ := accepts_verifies g r _ _ _ h
    obtain ⟨b, hb⟩ := h
    rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, Fips204.verifyMu_eq] at hb
    split_ifs at hb with hl
    · cases hb
    refine ⟨hc, by by_contra n; exact hl (.inr n), ?_, hv (ect ▸ full)⟩
    cases eh : (Fips204.sigDecode Fips204.ml65 signature).2.2 with
    | none => rw [eh] at hb; cases hb
    | some _ => rfl
  · obtain ⟨A, hA, -⟩ := expandA_tables g r.rho ⟨256, 0, 448, 0⟩ le_rfl
    rw [← rho_decoded g r] at hA
    obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 hh
    have ed : Fips204.sigDecode Fips204.ml65 signature = (_, _, some h) := Prod.ext rfl (Prod.ext rfl eh)
    refine ⟨⟨256, 0, 448, 0⟩, ?_⟩
    rw [Fips204.verify, if_neg (by omega), formatted_eq, (Fips204.agrees (xof g) ⟨256, 0, 448, 0⟩ _ _ signature A le_rfl hpk hA
      (ball_ends g _ rfl _ (ect.symm ▸ full :))).2 ⟨hs, _, _, h, ed, ?_⟩]
    · rfl
    · rw [toPK_eq g r _ A hA, ← decoded_eq ed]
      exact (verifies_iff g _ _ _).2 ⟨hv, decoded_hints signature⟩
end Refine.MoulinMajorityFull.Stock
