import Signer.WrapFactsA
import Signer.Land
import Signer.Laws
/-! Key generation, one attempt and the verifier on a fixed table. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf tab sigW1 solOf envLaw)
open Lang (stream)
open Fc
variable {E : Env} {O h : XQ → Y} {ρ : Rho} {s : Nat → Int} {K : Bytes} {tr : Y}

attribute [local irreducible] Fips.expandA
theorem tab_landed {pad : Orc.Pad} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : XQ → Y) : Tab E (landed E pad h) h where
  H x i hx := by unfold landed; rw [Orc.answer_h id E pad hx]; rfl
  xa ρ := Orc.gives_of_tr h (Orc.tr_expandA id E hp ρ)
  mat ρ := Orc.matrix_hats (Orc.envLaw_supp hE ρ)
  sb c := Orc.gives_of_tr h (Orc.tr_sampleInBall id E pad c)
theorem Tab.hash (T : Tab E O h) {x : Bytes} (hx : x.length ≠ 64) (n : Nat) :
    Gives O (hash .shake256 x n) (stream h .shake256 x n) := by
  have e : stream O .shake256 x n = stream h .shake256 x n := by
    unfold stream
    rw [show (fun j => Chunk.bytes (O (.shake256, x, j))) = fun j => Chunk.bytes (h (.shake256, x, j)) from
      funext fun j => by rw [T.H x j hx]]
  exact e ▸ Lang.hash_gives O .shake256 x n
theorem not_short (A : Mat) : ¬ Short (tab 56 (Orc.hats A)) := fun ⟨a, ha, hl⟩ => by
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 ha
  simp [Orc.hats, tab] at hl
theorem Fc.t_at (E : Env) (ρ : Rho) (s : Nat → Int) {n : Nat} (hn : n < 2048) :
    flat (Problems.abar (E.xa ρ) (Problems.polysQ s)) n = (((keyAt E ρ s).t.getD n 0).val : Int) := by
  have a : (keyAt E ρ s).t.getD n 0 = (Problems.abar (E.xa ρ) (Problems.polysQ s) (n / 256)).coeff (n % 256) := by
    unfold keyAt
    dsimp only
    rw [tOf, Orc.getD_tab _ _ hn]
  rw [a]; rfl
theorem Fc.pkOf_eq (E : Env) (ρ : Rho) (s : Nat → Int) :
    pkOf (rhoBytes ρ) (flat (Problems.abar (E.xa ρ) (Problems.polysQ s))) = (keyAt E ρ s).pk := by
  refine Sig.Codec.pkEncode_congr _ fun i j (hi : i < _) hj => ?_
  show (Rounding.power2Round (flat _ (256 * i + j))).1.toNat = _
  rw [t_at E ρ s (n := 256 * i + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.mul_le_mul_left 256 hi))]; rfl
theorem Fc.keygen_eq (ξ : Bytes) : keygen ξ = (hash .shake256 (ξ ++ [8, 7]) 128).bind fun x => (Fips.expandA (x.take 32)).bind fun A =>
    ((List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512).bind fun ss =>
      if Short A ∨ Short (ss.map Fips.halves) then
        .ret ((.reveal (x.take 32) :: ss.map fun s => .reveal (pattern s)) ++ [.reply [] []]) else
      (hash .shake256 (pkOf (x.take 32) (flat (Problems.abar (Fips.matrix A) (Problems.polysQ (secret ss))))) 64).bind fun tr =>
        .ret ((.reveal (x.take 32) :: ss.map fun s => .reveal (pattern s)) ++
          [.reveal ((pkOf (x.take 32) (flat (Problems.abar (Fips.matrix A) (Problems.polysQ (secret ss))))).drop 32),
            .reply (pkOf (x.take 32) (flat (Problems.abar (Fips.matrix A) (Problems.polysQ (secret ss)))))
              (skOf (x.take 32) (x.drop 96) tr (secret ss) (flat (Problems.abar (Fips.matrix A) (Problems.polysQ (secret ss)))))]) := rfl
theorem Fc.seedsOf_eq (ξ : Bytes) : seedsOf ξ = (hash .shake256 (ξ ++ [8, 7]) 128).bind fun x =>
    ((List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512).bind fun ss =>
      .ret (rhoOf (x.take 32), x.drop 96, ss) := rfl
theorem Fc.mask_eq (ρ : Bytes) (κ : Nat) : mask ρ κ =
    ((List.range 7).mapM fun r => hash .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640).bind fun v =>
      .ret (unpacked 20 524288 v.flatten 0) := rfl
theorem Fc.pass_eq (A : Mat) (s t : Nat → Int) (μ ρ : Bytes) (κ : Nat) : pass A s t μ ρ κ = (mask ρ κ).bind fun y =>
    (hash .shake256 (μ ++ high (Sig.Polys.matVec A (Problems.polysQ y))) 64).bind fun ct => (Fips.sampleInBall ct).bind fun b =>
      let c := Sig.Polys.toq (.ofCoeffs b.1)
      let z := cent fun l => Problems.polysQ y l + c * Problems.polysQ s l
      let r := fun i => Sig.Polys.matVec A (Problems.polysQ y) i - c * Problems.polysQ s (7 + i)
      let ct₀ := fun i => c * Problems.polysQ t i
      .ret ⟨ct, decide (256 ≤ b.2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩ := rfl
theorem Fc.gives_ret' {α : Type} {a b : α} (e : b = a) : Gives O (.ret a : Orc α) b := e
theorem keygen_gives (T : Tab E O h) {ξ : Bytes} (hξ : ξ.length = 32) {ss : List Bytes} (e : Gives h (seedsOf ξ) (ρ, K, ss)) :
    K.length = 32 ∧ Gives O (keygen ξ) ((.reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)) ++
      if Short (ss.map Fips.halves) then [.reply [] []] else
        [.reveal ((keyAt E ρ (secret ss)).pk.drop 32),
          .reply (keyAt E ρ (secret ss)).pk (skAt E ρ (secret ss) K (h (hpt (keyAt E ρ (secret ss)).pk)))]) := by
  have lx := Lang.length_stream h .shake256 (ξ ++ [8, 7]) 128
  have bx := Lang.stream_lt h .shake256 (ξ ++ [8, 7]) 128
  have g1 := T.hash (x := ξ ++ [8, 7]) (by rw [List.length_append, hξ]; decide) 128
  have g1' := Lang.hash_gives h .shake256 (ξ ++ [8, 7]) 128
  generalize stream h .shake256 (ξ ++ [8, 7]) 128 = x at lx bx g1 g1'
  have l2 : ∀ r : Nat, ((x.drop 32).take 64 ++ [r, 0]).length ≠ 64 := fun r => by
    rw [List.length_append, List.length_take, List.length_drop, lx]; simp
  have g2 := Orc.gives_mapM (O := O) (List.range 15) fun r _ => T.hash (l2 r) 512
  have g2' := Orc.gives_mapM (O := h) (List.range 15) fun r _ => Lang.hash_gives h .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512
  generalize (List.range 15).map (fun r => stream h .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512) = ss' at g2 g2'
  have u : (ρ, K, ss) = (rhoOf (x.take 32), x.drop 96, ss') := by
    rw [seedsOf_eq, Orc.gives_then g1', Orc.gives_then g2'] at e
    exact Orc.gives_ret e
  obtain ⟨rfl, rfl, rfl⟩ : ρ = rhoOf (x.take 32) ∧ K = x.drop 96 ∧ ss = ss' := by simpa using u
  have er : rhoBytes (rhoOf (x.take 32)) = x.take 32 :=
    rhoBytes_rhoOf (by rw [List.length_take, lx]; rfl) fun b hb => bx b (List.mem_of_mem_take hb)
  refine ⟨by rw [List.length_drop, lx], ?_⟩
  have gA := T.xa (rhoOf (x.take 32))
  have ek := pkOf_eq E (rhoOf (x.take 32)) (secret ss)
  have g3 := Orc.gives_64 O (keyAt E (rhoOf (x.take 32)) (secret ss)).pk
  rw [T.H _ _ (by rw [(Orc.pk_facts _).1]; decide)] at g3
  unfold skAt
  rw [er] at gA ek ⊢
  rw [keygen_eq, Orc.gives_then g1, Orc.gives_then gA, Orc.gives_then g2]
  by_cases c : Short (ss.map Fips.halves)
  · rw [if_pos (.inr c), if_pos c]; exact gives_ret' rfl
  · rw [if_neg (not_or.2 ⟨not_short _, c⟩), if_neg c, T.mat, ek, Orc.gives_then g3]
    exact gives_ret' rfl
theorem sk_parts (hK : K.length = 32) : (skAt E ρ s K tr).take 32 = rhoBytes ρ ∧ ((skAt E ρ s K tr).drop 32).take 32 = K ∧
    ((skAt E ρ s K tr).drop 64).take 64 = bytesOf tr := by
  have l := Orc.rhoBytes_len ρ
  unfold skAt skOf
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.append_assoc]; exact List.take_left' l
  · simp only [List.append_assoc]; rw [List.drop_left' l]; exact List.take_left' hK
  · rw [List.append_assoc, List.append_assoc, List.drop_left' (by rw [List.length_append, l, hK])]
    exact List.take_left' (Problems.PF.bytesOf_length _)
theorem Fc.take_cut (y : Y) : (bytesOf y).take 64 = bytesOf (Problems.cutC y) := by
  apply List.ext_getElem
  · rw [List.length_take, Problems.PF.bytesOf_length, Problems.PF.bytesOf_length]; rfl
  · intro i h1 h2
    unfold bytesOf at *
    rw [List.getElem_take, List.getElem_map, List.getElem_map, List.getElem_finRange]; rfl
theorem Fc.long_ne (y : Y) (x : Bytes) (hx : x ≠ []) : (bytesOf y ++ x).length ≠ 64 := by
  have := List.length_pos_iff.2 hx
  rw [List.length_append, Problems.PF.bytesOf_length]; omega
theorem Fc.w1_ne (w : Nat → Nat → Int) : Sig.Encode.w1Encode w ≠ [] := fun e => by
  have := Orc.length_w1 w
  rw [e] at this; cases this
theorem Fc.high_ne (w : Nat → Sig.Polys.Rq) : high w ≠ [] := w1_ne _
theorem Fc.msg_ne {O : XQ → Y} {pk M σ : Bytes} (e : Gives O (Fips.verify pk M σ) (some true)) : M ≠ [] := fun c => by
  rw [Orc.verify_eq, if_pos (.inr (.inr c))] at e
  exact absurd (Orc.gives_ret e) (by decide)
theorem pass_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (μ seed : Y) (κ : Nat) {y : Nat → Int}
    (hy : Gives h (mskS seed κ) y) :
    ∃ p, Gives O (pass (E.xa ρ) (unpacked 3 2 (skAt E ρ s K tr) 128) (unpacked 13 4096 (skAt E ρ s K tr) 1568) (bytesOf μ) (bytesOf seed) κ) p ∧
      PassEq p (passOf E (keyAt E ρ s) (realView (E.xa ρ) E.chal s { μ := bytesOf μ } y
        (h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y)))))) := by
  have g1 := Orc.gives_mapM (O := O) (List.range 7) fun r _ => T.hash (long_ne seed [(κ + r) % 256, (κ + r) / 256] (List.cons_ne_nil _ _)) 640
  have g1' := Orc.gives_mapM (O := h) (List.range 7) fun r _ =>
    Lang.hash_gives h .shake256 (bytesOf seed ++ [(κ + r) % 256, (κ + r) / 256]) 640
  generalize (List.range 7).map (fun r => stream h .shake256 (bytesOf seed ++ [(κ + r) % 256, (κ + r) / 256]) 640) = v at g1 g1'
  have m : Gives O (mask (bytesOf seed) κ) (unpacked 20 524288 v.flatten 0) := by
    rw [mask_eq, Orc.gives_then g1]; exact gives_ret' rfl
  have m' : Gives h (mask (bytesOf seed) κ) (unpacked 20 524288 v.flatten 0) := by
    rw [mask_eq, Orc.gives_then g1']; exact gives_ret' rfl
  have ey := hy.unique (m'.map cut)
  generalize unpacked 20 524288 v.flatten 0 = y' at m ey
  have e3 : ∀ n < 1792, y' n = y n := fun n hn => by rw [ey]; exact (if_pos hn).symm
  have ew : high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')) = high (commitment (E.xa ρ) { μ := bytesOf μ } y) :=
    high_on fun i _ => by rw [commitment_bare, matVec_on _ fun l hl => polysQ_on (n := 7) e3 hl]
  have g2 := Orc.gives_cut O (bytesOf μ ++ high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')))
  rw [T.H _ _ (long_ne _ _ (high_ne _))] at g2
  have e0 : h (.shake256, bytesOf μ ++ high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')), 0) =
      h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y))) := by rw [ew]; rfl
  rw [e0] at g2
  generalize h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y))) = Y at g2 ⊢
  have g3 := T.sb (Problems.cutC Y)
  have ec : E.chal Y = .ofCoeffs (Sig.sibLoop (fun t => ((bytesOf (E.sb (Problems.cutC Y))).getD (t / 8) 0).testBit (t % 8))
      ((bytesOf (E.sb (Problems.cutC Y))).drop 8) 196 fun _ => 0).1 := by
    rw [Env.chal, take_cut, Env.sib, Orc.bytes_decode]; rfl
  rw [← take_cut] at g3
  have l0 : (rhoBytes ρ ++ K ++ bytesOf tr).length = 128 := by
    rw [List.length_append, List.length_append, Orc.rhoBytes_len, hK, Problems.PF.bytesOf_length]
  have e1 : ∀ n < 3840, unpacked 3 2 (skAt E ρ s K tr) 128 n = s n := fun n hn => by
    have := hs n hn
    unfold skAt skOf
    rw [List.append_assoc]
    exact unpacked_packed 3 2 s l0 _ hn (by omega) (by omega)
  have e2 : ∀ n < 2048, unpacked 13 4096 (skAt E ρ s K tr) 1568 n = t0f (keyAt E ρ s) n := fun n hn => by
    have sp := Rounding.power2Round_spec (flat (Problems.abar (E.xa ρ) (Problems.polysQ s)) n)
    have a := unpacked_packed 13 4096 (n := 8) (o := 1568) (fun n => (Rounding.power2Round (flat (Problems.abar (E.xa ρ) (Problems.polysQ s)) n)).2)
      (pre := rhoBytes ρ ++ K ++ bytesOf tr ++ packed 3 2 15 s) (by rw [List.length_append, l0, length_packed]) [] hn
      (by omega) (by omega)
    rw [List.append_nil] at a
    exact Eq.trans a (congrArg (fun x : Int => (Rounding.power2Round x).2) (t_at E ρ s hn))
  have c := pass_core (E := E) (ρ := ρ) e1 e2 e3 (bytesOf μ) Y
  refine ⟨_, ?_, c⟩
  rw [pass_eq, Orc.gives_then m, Orc.gives_then g2, Orc.gives_then g3, ← ec]
  exact gives_ret' rfl
attribute [local irreducible] Orc.wOf Problems.Key.pk Orc.hats tab bytesOf in
theorem Fc.verify_full (T : Tab E O h) (k : Key) (M σ : Bytes) (e : Gives O (Fips.verify k.pk M σ) (some true)) :
    ∃ c, Gives O (Fips.sampleInBall (Sig.Encode.sigC σ)) c ∧ ¬ c.2 < 256 := by
  rw [Orc.verify_eq] at e
  by_cases hl : k.pk.length ≠ 2592 ∨ σ.length ≠ 4627 ∨ M = []
  · rw [if_pos hl] at e; exact absurd (Orc.gives_ret e) (by decide)
  rw [if_neg hl] at e
  cases hs : Sig.Encode.sigH σ with
  | none => rw [hs] at e; exact absurd (Orc.gives_ret e) (by decide)
  | some hh =>
  rw [hs] at e
  dsimp only at e
  rw [Orc.pk_rho k, Orc.gives_then (T.xa k.ρ), Orc.gives_then (Orc.gives_64 O _), Orc.gives_then (Orc.gives_64 O _)] at e
  obtain ⟨c, h1, e⟩ := Gives.bind_iff.1 e
  by_cases ho : (∃ a ∈ tab 56 (Orc.hats (E.xa k.ρ)), a.length < 256) ∨ c.2 < 256
  · rw [if_pos ho] at e; exact absurd (Orc.gives_ret e) (by decide)
  exact ⟨c, h1, fun a => ho (.inr a)⟩
theorem verify_facts (T : Tab E O h) (k : Key) (M σ : Bytes) (e : Gives O (Fips.verify k.pk M σ) (some true)) :
    ∃ w1, sigW1 E k σ = some w1 ∧ let x := solOf E k σ w1 (h (hpt (bytesOf (h (hpt k.pk)) ++ M)))
      Sig.Encode.sigC σ = (bytesOf (h (solPt x))).take 64 ∧ full E (h (solPt x)) = true ∧
      x.Ok (E.xa k.ρ) k.t (E.chal (h (solPt x))) ∧ ∀ n < 1792, (x.z n).natAbs < 524168 := by
  have g := Orc.verify_gives O E k (T.xa k.ρ) (fun c => by
    have a := (T.sb c).map fun c => (.ofCoeffs c.1 : Sig.NP Int)
    rw [Env.sib, Orc.bytes_decode]; exact a) M σ e
  rw [Orc.verifyProg_gives] at g
  cases hw : sigW1 E k σ with
  | none => rw [hw] at g; cases g
  | some w1 =>
    rw [hw] at g
    have ct := of_decide_eq_true g.symm
    rw [T.H _ _ (long_ne _ _ (w1_ne _)), T.H _ _ (long_ne _ _ (msg_ne e)), T.H k.pk _ (by rw [(Orc.pk_facts k).1]; decide)] at ct
    refine ⟨w1, rfl, ?_⟩
    intro x
    have ct' : Sig.Encode.sigC σ = (bytesOf (h (solPt x))).take 64 := ct
    refine ⟨ct', ?_, ?_, fun n hn => ?_⟩
    · obtain ⟨c, h1, ho⟩ := verify_full T k M σ e
      rw [ct', take_cut] at h1
      rw [h1.unique (T.sb _)] at ho
      exact decide_eq_true (Nat.le_of_not_lt ho)
    · have := Problems.PK.solOf_ok E k σ hw (h (hpt (bytesOf (h (hpt k.pk)) ++ M)))
      rw [ct'] at this
      exact this
    · unfold sigW1 at hw
      split at hw
      · next c =>
        have a := c.2 (n / 256) (by omega) (n % 256) (by omega)
        have b' := Sig.Encode.sigZ_range σ (n / 256) (n % 256)
        rw [Sig.Polys.norm_centred _ (by omega)] at a
        exact a
      · cases hw
end MlDsa.Signer.Sd
