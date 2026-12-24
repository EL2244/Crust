import Nunatak.Band.Proof.Protocol.CoupleSettle
/-! # Preparing is coupled

The lazy parties draw the hidden nonce piece `x`, the hidden dither, the opening of the holder of the hidden piece and the
uniform tag keys; the simulator draws `ŵ₁`, the rounding `g`, a fresh opening and the same keys. The rounding of `x` is
uniform (`unif_gOf`), and where `J` is not `C` the hidden opening's `η` masks `ŵ₁`, so `ŵ₁` is uniform and independent; the
simulator's fresh `η` is then an extra draw that nothing reads. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Prep
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- What the simulator returns when it prepares an attempt. -/
def simPrepOut (v : SimState M × Log) (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (hat : Eta) (g : Vec 5 (ZMod 8))
    (fr : Eta × Omega) (ks : Signer → M.F × M.F) :
    Two (PW H E).R Ask.Reply (.inr (Ask.prepare (M := M) roles X u' own keys tags)) × SimState M × Log :=
  let T := newAttempt c roles g X u' own fr (fun _ => hat) keys ks tags
  ((g, (c.entry roles T.tag).map (hat, ·)), { v.1 with st := { v.1.st with attempts := v.1.st.attempts ++ [T] } }, v.2)

/-- The simulator's law when it prepares an attempt, above the online game. -/
theorem hostO_prep (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (v : SimState M × Log) :
    hostO H E c a s named (.inr (.prepare roles X u' own keys tags)) v =
      (unif Eta).bind fun hat => (unif (Vec 5 (ZMod 8))).bind fun g => (unif (Eta × Omega)).bind fun fr =>
        (unif (Signer → M.F × M.F)).map fun ks => simPrepOut H E c v roles X u' own keys tags hat g fr ks := by
  rw [hostO_of H E c a s named _ v (sample (unif Eta) >>= fun hat => sample (unif (Vec 5 (ZMod 8))) >>= fun g =>
      sample (unif (Eta × Omega)) >>= fun fr => sample (unif (Signer → M.F × M.F)) >>= fun ks =>
      pure (((simPrepOut H E c v roles X u' own keys tags hat g fr ks).1,
        (simPrepOut H E c v roles X u' own keys tags hat g fr ks).2.1), v.2)) (by
      simp only [simulator, serve_seq, serve_sample, serve_pure, LowerBounds.Exact.prog_bind_map, bind_assoc]
      rfl)]
  exact law_four _ _ _ _ _ _
end Prep

/-! ## The law of the simulator's draws, from the lazy parties' -/

theorem mean_unif_gOf (J : Piece) (X : Piece → NoncePiece) (K : Vec 5 (ZMod 8) → ℝ≥0∞) :
    mean (unif NoncePiece) (fun x => K (gOf (update X J x))) = mean (unif (Vec 5 (ZMod 8))) K := by
  rw [← mean_map, unif_gOf]

theorem mean_unif_shift (c0 : Eta) (K : Eta → ℝ≥0∞) :
    mean (unif Eta) (fun η => K (η + c0)) = mean (unif Eta) K :=
  mean_unif_equiv (Equiv.addRight c0) K

/-- **The simulator's draws have the law that the lazy parties' draws give them**, with an extra uniform `η` where the
hidden piece is `C` (there it is the simulator's `ŵ₁`) or is not (there it is the fresh opening's `η`). -/
theorem sim_draws_law (J : Piece) (X : Piece → NoncePiece) (hi : NoncePiece → Dither → Eta) (c0 : Eta)
    (F : Eta → Vec 5 (ZMod 8) → Eta × Omega → (Signer → M.F × M.F) → ℝ≥0∞) :
    mean (unif NoncePiece) (fun x => mean (unif Dither) fun d => mean (unif (Eta × Omega)) fun fr =>
      mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
        F (if J = 2 then e else hi x d + fr.1 + c0) (gOf (update X J x)) (if J = 2 then fr else (e, fr.2)) ks) =
    mean (unif Eta) (fun hat => mean (unif (Vec 5 (ZMod 8))) fun g => mean (unif (Eta × Omega)) fun fr =>
      mean (unif (Signer → M.F × M.F)) fun ks => F hat g fr ks) := by
  by_cases hJ : J = 2
  · simp only [hJ, if_true, mean_const]
    rw [mean_unif_gOf 2 X (fun g => mean (unif (Eta × Omega)) fun fr => mean (unif (Signer → M.F × M.F)) fun ks =>
      mean (unif Eta) fun e => F e g fr ks)]
    calc mean (unif (Vec 5 (ZMod 8))) (fun g => mean (unif (Eta × Omega)) fun fr =>
          mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e => F e g fr ks)
        = mean (unif (Vec 5 (ZMod 8))) (fun g => mean (unif (Eta × Omega)) fun fr =>
            mean (unif Eta) fun e => mean (unif (Signer → M.F × M.F)) fun ks => F e g fr ks) := by
          exact congrArg (mean (unif (Vec 5 (ZMod 8)))) (funext fun g =>
            congrArg (mean (unif (Eta × Omega))) (funext fun fr => mean_comm _ _ _))
      _ = mean (unif (Vec 5 (ZMod 8))) (fun g => mean (unif Eta) fun e =>
            mean (unif (Eta × Omega)) fun fr => mean (unif (Signer → M.F × M.F)) fun ks => F e g fr ks) := by
          exact congrArg (mean (unif (Vec 5 (ZMod 8)))) (funext fun g => mean_comm _ _ _)
      _ = _ := mean_comm _ _ _
  · simp only [hJ, if_false]
    calc mean (unif NoncePiece) (fun x => mean (unif Dither) fun d => mean (unif (Eta × Omega)) fun fr =>
          mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
            F (hi x d + fr.1 + c0) (gOf (update X J x)) (e, fr.2) ks)
        = mean (unif NoncePiece) (fun x => mean (unif Dither) fun d => mean (unif Eta) fun η =>
            mean (unif Omega) fun ω => mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
              F (hi x d + η + c0) (gOf (update X J x)) (e, ω) ks) := by
          exact congrArg (mean (unif NoncePiece)) (funext fun x => congrArg (mean (unif Dither)) (funext fun d =>
            mean_unif_prod _))
      _ = mean (unif NoncePiece) (fun x => mean (unif Dither) fun d => mean (unif Eta) fun η =>
            mean (unif Omega) fun ω => mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
              F η (gOf (update X J x)) (e, ω) ks) := by
          refine congrArg (mean (unif NoncePiece)) (funext fun x => congrArg (mean (unif Dither)) (funext fun d => ?_))
          have := mean_unif_shift (hi x d + c0) (fun η => mean (unif Omega) fun ω =>
            mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e => F η (gOf (update X J x)) (e, ω) ks)
          refine Eq.trans ?_ this
          exact congrArg (mean (unif Eta)) (funext fun η => by rw [show hi x d + η + c0 = η + (hi x d + c0) by abel])
      _ = mean (unif (Vec 5 (ZMod 8))) (fun g => mean (unif Eta) fun η =>
            mean (unif Omega) fun ω => mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
              F η g (e, ω) ks) := by
          simp only [mean_const]
          exact mean_unif_gOf J X (fun g => mean (unif Eta) fun η => mean (unif Omega) fun ω =>
            mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e => F η g (e, ω) ks)
      _ = mean (unif Eta) (fun η => mean (unif (Vec 5 (ZMod 8))) fun g =>
            mean (unif Omega) fun ω => mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
              F η g (e, ω) ks) := mean_comm _ _ _
      _ = mean (unif Eta) (fun η => mean (unif (Vec 5 (ZMod 8))) fun g =>
            mean (unif Eta) fun e => mean (unif Omega) fun ω => mean (unif (Signer → M.F × M.F)) fun ks =>
              F η g (e, ω) ks) := by
          refine congrArg (mean (unif Eta)) (funext fun η => congrArg (mean (unif (Vec 5 (ZMod 8)))) (funext fun g => ?_))
          calc mean (unif Omega) (fun ω => mean (unif (Signer → M.F × M.F)) fun ks => mean (unif Eta) fun e =>
                F η g (e, ω) ks)
              = mean (unif Omega) (fun ω => mean (unif Eta) fun e => mean (unif (Signer → M.F × M.F)) fun ks =>
                  F η g (e, ω) ks) :=
                congrArg (mean (unif Omega)) (funext fun ω => mean_comm _ _ _)
            _ = _ := mean_comm _ _ _
      _ = _ := by
          refine congrArg (mean (unif Eta)) (funext fun η => congrArg (mean (unif (Vec 5 (ZMod 8)))) (funext fun g => ?_))
          exact (mean_unif_prod (fun fr : Eta × Omega => mean (unif (Signer → M.F × M.F)) fun ks => F η g fr ks)).symm

section Couple
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

theorem not_settles_prep (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (st : State M) :
    ∀ j, ¬ Settles c (.prepare roles X u' own keys tags) st j := fun j ⟨_, _, _, h, _⟩ => by cases h

/-- **Preparing is coupled.** -/
theorem couple_prepare (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.prepare roles X u' own keys tags)) u)
      (hostO H E c a s named (.inr (.prepare roles X u' own keys tags)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles_prep c roles X u' own keys tags u.1), prep_law, hostO_prep]
  set J := lackedBy (c.role roles) with hJdef
  set T := prepAttempt c a roles X u' own keys tags with hT
  set hiF : NoncePiece → Dither → Eta := fun x d => highOf a.2 (update X J x) (update u' J d) with hiFdef
  set c0 : Eta := (own (holder J).rev).1 with hc0
  set hatOf : NoncePiece → Dither → Eta × Omega → Eta → Eta := fun x d fr e => if J = 2 then e else hiF x d + fr.1 + c0
  set frOf : Eta × Omega → Eta → Eta × Omega := fun fr e => if J = 2 then fr else (e, fr.2)
  set OutI := fun x d fr ks => ((prepReply c roles (T x d fr ks) : Two (PW H E).R Ask.Reply
      (.inr (Ask.prepare (M := M) roles X u' own keys tags))), ({ u.1 with attempts := u.1.attempts ++ [T x d fr ks] } : State M),
      book c (.prepare roles X u' own keys tags) u.1 u.2)
  set S := fun hat g fr ks => simPrepOut H E c v roles X u' own keys tags hat g fr ks
  refine Coupled.of_joint ((unif NoncePiece).bind fun x => (unif Dither).bind fun d => (unif (Eta × Omega)).bind fun fr =>
      (unif (Signer → M.F × M.F)).bind fun ks => (unif Eta).map fun e =>
        (OutI x d fr ks, S (hatOf x d fr e) (gOf (update X J x)) (frOf fr e) ks)) ?_ ?_ ?_
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind, mean_const]
    rfl
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind]
    exact sim_draws_law J X hiF c0 (fun hat g fr ks => φ (S hat g fr ks))
  · intro r hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, d, -, fr, -, ks, -, e, -, rfl⟩ := hr
    set T0 := T x d fr ks with hT0
    set T' := newAttempt c roles (gOf (update X J x)) X u' own (frOf fr e) (fun _ => hatOf x d fr e) keys ks tags
      with hT'
    have hhid : T0.hidden c = J := rfl
    have hmw : J ≠ 2 → T0.maskedW1 = hiF x d + fr.1 + c0 := fun hJ => by
      have hk : pieceOf (holder J) = J := pieceOf_holder hJ
      have hkr : pieceOf (holder J).rev ≠ J := fun e' =>
        rev_ne (holder J) ((by decide : Function.Injective (pieceOf : Signer → Piece)) (e'.trans hk.symm))
      have hs := sum_sub_rev (fun i => ((if pieceOf i = J then fr else own i) : Eta × Omega).1) (holder J)
      simp only [if_pos hk, if_neg hkr] at hs
      rw [← hc0] at hs
      show highOf a.2 (update X J x) (update u' J d) + (if pieceOf 0 = J then fr else own 0).1 +
        (if pieceOf 1 = J then fr else own 1).1 = highOf a.2 (update X J x) (update u' J d) + fr.1 + c0
      linear_combination hs
    have hown : ∀ k, pieceOf k ≠ J → T'.own k = T0.own k := fun k hk => by
      have e1 : T'.own k = if pieceOf k = J then frOf fr e else own k := rfl
      have e2 : T0.own k = if pieceOf k = J then fr else own k := rfl
      rw [e1, e2, if_neg hk, if_neg hk]
    have htag : ∀ k, pieceOf k ≠ J → T'.tag k = T0.tag k := fun k hk => by
      have e1 : T'.tag k = if c.At roles 0 then tags k else M.tag (macKeys (c.role roles) keys ks k) (T'.own k) := rfl
      have e2 : T0.tag k = if c.At roles 0 then tags k else M.tag (macKeys (c.role roles) keys ks k) (T0.own k) := rfl
      rw [e1, e2, hown k hk]
    have hentry : (c.entry roles T'.tag).map (hatOf x d fr e, ·) = (c.entry roles T0.tag).map (T0.maskedW1, ·) := by
      unfold Corruption.entry
      by_cases h1 : c.At roles 1
      · have hJ1 : J = 1 := by rw [hJdef, h1.2]; rfl
        have hJ2 : J ≠ 2 := by rw [hJ1]; decide
        have hh : hatOf x d fr e = T0.maskedW1 := by
          rw [hmw hJ2]; show (if J = 2 then e else hiF x d + fr.1 + c0) = _; rw [if_neg hJ2]
        rw [if_pos h1, if_pos h1, htag 0 (by rw [hJ1]; decide), hh]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : c.At roles 2
        · have hJ0 : J = 0 := by rw [hJdef, h2.2]; rfl
          have hJ2 : J ≠ 2 := by rw [hJ0]; decide
          have hh : hatOf x d fr e = T0.maskedW1 := by
            rw [hmw hJ2]; show (if J = 2 then e else hiF x d + fr.1 + c0) = _; rw [if_neg hJ2]
          rw [if_pos h2, if_pos h2, htag 1 (by rw [hJ0]; decide), hh]
        · rw [if_neg h2, if_neg h2, Option.map_none, Option.map_none]
    have r1 : (OutI x d fr ks).1 = (T0.g, (c.entry roles T0.tag).map (T0.maskedW1, ·)) := rfl
    have r2 : (S (hatOf x d fr e) (gOf (update X J x)) (frOf fr e) ks).1 =
        (T'.g, (c.entry roles T'.tag).map (hatOf x d fr e, ·)) := rfl
    have hg : T'.g = T0.g := rfl
    have hlen : u.1.attempts.length = v.1.st.attempts.length := hi.len.symm
    have hmw' : T0.hidden c ≠ 2 → T'.maskedW1 = T0.maskedW1 := fun hJ2 => by
      have hJ2' : J ≠ 2 := hJ2
      have e1 : T'.maskedW1 = hatOf x d fr e := rfl
      rw [e1, hmw hJ2']
      show (if J = 2 then e else hiF x d + fr.1 + c0) = _
      rw [if_neg hJ2']
    have hns : ¬ Settled c T0 := not_settled_new fun _ => rfl
    have hX : ∀ K, K ≠ T0.hidden c → T'.X K = T0.X K ∧ T'.u K = T0.u K := fun K hK => by
      have hK' : K ≠ J := hK
      have e1 : T0.X K = update X J x K := rfl
      have e2 : T0.u K = update u' J d K := rfl
      rw [e1, e2, update_of_ne hK', update_of_ne hK']
      exact ⟨rfl, rfl⟩
    have hom : ∀ k, (T'.own k).2 = (T0.own k).2 := fun k => by
      have e1 : T'.own k = if pieceOf k = J then frOf fr e else own k := rfl
      have e2 : T0.own k = if pieceOf k = J then fr else own k := rfl
      rw [e1, e2]
      split
      · have e3 : frOf fr e = if J = 2 then fr else (e, fr.2) := rfl
        rw [e3]; split <;> rfl
      · rfl
    have f1a : T'.roles = roles := rfl
    have f1b : T0.roles = roles := rfl
    have f1 : T'.roles = T0.roles := f1a.trans f1b.symm
    have f3a : T'.key = macKeys (c.role roles) keys ks := rfl
    have f3b : T0.key = macKeys (c.role roles) keys ks := rfl
    have f3 : T'.key = T0.key := f3a.trans f3b.symm
    have f4a : T'.message = fun _ => none := rfl
    have f4b : T0.message = fun _ => none := rfl
    have f4 : T'.message = T0.message := f4a.trans f4b.symm
    have f5a : T'.seen = fun _ => none := rfl
    have f5b : T0.seen = fun _ => none := rfl
    have f5 : T'.seen = T0.seen := f5a.trans f5b.symm
    have f6a : T'.band = fun _ => none := rfl
    have f6b : T0.band = fun _ => none := rfl
    have f6 : T'.band = T0.band := f6a.trans f6b.symm
    have f7a : T'.verdict = fun _ => none := rfl
    have f7b : T0.verdict = fun _ => none := rfl
    have f7 : T'.verdict = T0.verdict := f7a.trans f7b.symm
    have f8a : T'.stopped = fun _ => false := rfl
    have f8b : T0.stopped = fun _ => false := rfl
    have f8 : T'.stopped = T0.stopped := f8a.trans f8b.symm
    have g0a : T'.topHeard = fun _ => none := rfl
    have g0b : T0.topHeard = fun _ => none := rfl
    have g0c : T'.fineHeard = fun _ => none := rfl
    have g0d : T0.fineHeard = fun _ => none := rfl
    have hrel : ARel H E c a s (piecesOf s c named) T0 T' none :=
      ⟨f1, hg, f3, f4, f5, f6, f7, f8, hX, hom, fun k hk => ⟨hown k hk, htag k hk⟩,
        fun k _ => ⟨by rw [g0a, g0b], by rw [g0c, g0d]⟩,
        fun k => ⟨by rw [g0a, g0b], by rw [g0c, g0d]⟩, fun h => absurd h hns,
        fun _ => ⟨rfl, ⟨hns, fun k => by rw [f5b]⟩, hmw', fun k => ⟨by rw [g0b], by rw [g0d], by rw [f6b], by rw [f7b]⟩⟩⟩
    refine ⟨?_, ?_⟩
    · show (OutI x d fr ks).1 = (S (hatOf x d fr e) (gOf (update X J x)) (frOf fr e) ks).1
      rw [r1, r2, hentry, hg]
    · show CInv H E c a s (piecesOf s c named) ({ u.1 with attempts := u.1.attempts ++ [T0] },
          book c (.prepare roles X u' own keys tags) u.1 u.2)
        ({ v.1 with st := { v.1.st with attempts := v.1.st.attempts ++ [T'] } }, v.2)
      refine ⟨hi.log, hi.table, by simp [hi.len], fun k r r' hr hr' => ?_, fun k hk => ?_⟩
      · by_cases hk : k < u.1.attempts.length
        · rw [List.getElem?_append_left hk] at hr
          rw [List.getElem?_append_left (hlen ▸ hk)] at hr'
          exact hi.rel k r r' hr hr'
        · have hk' : k = u.1.attempts.length := by
            have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hk'
          rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hr
          rw [List.getElem?_append_right (le_of_eq hlen.symm), hlen, Nat.sub_self] at hr'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hr'
          subst hr; subst hr'
          rw [hi.past _ le_rfl]
          exact hrel
      · exact hi.past k (by simp at hk; omega)
end Couple
end Nunatak.Band.Protocol
