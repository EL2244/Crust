import Rime.Mldsa87.Standard.Proof
import Rime.Proof.Shake.Stock
import Rime.Proof.Shake.StockRead
/-! # The identity scheme as code beside FIPS 204 on bytes

The scheme `Rime.Shake.Stock.scheme` cuts its streams and fills in zeros where they run out. Where key generation, Sign
or Verify of FIPS 204 at ML-DSA-87 ends within these streams, the scheme gives the same value. -/
noncomputable section
namespace Rime.Shake.Stock
open Classical Finset Common Shared.Games Shared.GamesRime
open Fips204 (Xof ml87)

/-- The answers of both oracles where they are the functions of X. -/
def table (X : Xof) (L : ℕ) : (z : Hash) → Ans L z
  | .inl y => fun i => X.G y i
  | .inr y => fun i => X.H y i
def AsStandard : Prop := ∀ (X : Xof) (b : Fips204.Bound) (L : ℕ), 640 ≤ L → b.ball ≤ 256 → b.bounded ≤ 640 → b.ntt ≤ 448 →
  b.tries ≤ 1000 →
  (∀ (xi : Key) pk sk, Fips204.keyGen ml87 X b xi.bytes = some (pk, sk) →
    (∃ vk, fixed (table X L) ((scheme L).key xi) = .pure vk ∧ vk.bytes = pk) ∧
    ∀ ctx m (rnd : Key) r, Fips204.sign ml87 X b sk m ctx rnd.bytes = some r →
      fixed (table X L) ((scheme L).sign xi ctx m rnd) = .pure r) ∧
  ∀ (vk : B 2592) ctx m y r, Fips204.verify ml87 X b vk.bytes m y ctx = some r →
    fixed (table X L) ((scheme L).verify vk ctx m y) = .pure (decide (r = some true))

end Rime.Shake.Stock

namespace Shared.Games.Roster.Core.Stock
open Classical Finset Common
open Rime.Shake.Stock (signWith)
open Fips204 (Xof Bound ml87 flat toVec R Rq integerToBytes every_eq_some take_out norm_eq_size flat_add flat_sub flat_neg flat_modq flat_centre)
open Fips204.Mldsa87 (gameMatrix keyOf)
variable {X : Xof} {b : Bound} {t : Table}

theorem verify_games (pk : Groups.Stock.Key) (msg y : Bytes) : Groups.Stock.verify pk msg y =
    (Rime.Mldsa87.Strong.sigDecode y).elim (pure False) fun s => Rime.Mldsa87.verify (M := P) call ⟨pk.1, pk.2.1, pk.2.2⟩ msg s := by
  have b : Groups.Stock.ball = Rime.Mldsa87.sampleInBall := by
    funext o k; unfold Groups.Stock.ball Rime.Mldsa87.sampleInBall; generalize List.drop 8 (List.ofFn o) = l; rfl
  rw [Rime.Mldsa87.Strong.sigDecode, Groups.Stock.verify]
  cases Standard.sigDecode Standards.Fips204.ML_DSA_87 y with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.elim_some, Rime.Mldsa87.verify, Rime.Mldsa87.recompute, Rime.Mldsa87.digest, b, bind_assoc, pure_bind]
    rfl
theorem le_eq (n k : ℕ) : Groups.le n k = integerToBytes k n :=
  List.ext_getElem (by simp [Groups.le, integerToBytes]) (by simp [Groups.le, integerToBytes])
theorem polys_flat {α : Type} {n : ℕ} (v : Vector (Vector α 256) n) : Standard.polys (flat v) = v :=
  Fips204.flat_ext (flat_polys _)
theorem short_poly (hb : b.bounded ≤ 640) {y : Bytes} {a : R} (e : Fips204.rejBoundedPoly ml87 X b y = some a) (k : Fin 256) :
    bounded (X.h y 640) k = a[k] := by
  have e := Fips204.rejBoundedPoly_keeps (p := ml87) (X := X) y b { b with bounded := 640 } ⟨le_rfl, hb, le_rfl, le_rfl⟩ a e
  rw [((Fips204.first256_eq_some ..).1 e).2 k, bounded_form, List.filter_flatMap, List.map_flatMap]
  have one : ∀ z : Fin 256, ([z.val % 16, z.val / 16].filter (· < 15)).map (fun b => (2 : ℤ) - ((b % 5 : ℕ) : ℤ)) =
      [z.val % 16, z.val / 16].filterMap (Fips204.coeffFromHalfByte ml87) := by
    rewrite [Fips204.coeffFromHalfByte_fun]; decide +kernel
  dsimp only
  generalize X.h y 640 = l
  rw [List.flatMap_congr fun z _ => one z]; rfl
theorem mask_poly (y : Bytes) (k : Fin 256) : unmask y k = (Fips204.bitUnpack y (2 ^ 19 - 1) (2 ^ 19))[k] := by
  unfold unmask Fips204.bitUnpack
  rw [Seal.wrap_eq, Seal.wrap_eq, if_pos (by norm_num), Fips204.Adapt.fit_eq]; rfl
theorem sig_eq {ct : Bytes} {z : Vector R 7} {h : Vector (Vector Bool 256) 8} (l : ct.length = 64)
    (hz : size (flat z) < 524288 - 120) (hh : #{i | flat h i} ≤ 75) :
    sigEncode ct (flat z) (flat h) = Fips204.sigEncode ml87 ct z h := by
  have ok : _ ∧ _ := ⟨fun i : Fin 7 => within_polys i (in_range hz), (ones_polys (flat h)).le.trans hh⟩
  rw [sigEncode_eq _ _ _ ok]
  revert ok; rw [polys_flat, polys_flat]; intro ok
  have e : ct = Fips204.Adapt.bytesIn (Groups.Stock.padded (ml87.lambda / 4) ct).toList := (Groups.Stock.padded_self l).symm
  exact ((congrArg (Fips204.sigEncode ml87 · z h) e).trans (Fips204.sigEncode_std (p := ml87) _ z h ok)).symm
theorem w1_eq (w : Vector Rq 8) : Fips204.w1Encode ml87 (w.map (·.map (Fips204.highBits ml87))) =
    bitPack 4 fun i => (useHint false (flat w i)).val := by
  have h (r : Fq) : Fips204.highBits ml87 r = Fips204.useHint ml87 false r := by
    unfold Fips204.highBits Fips204.useHint; exact Standard.highBits_eq _ r
  have := Fips204.Mldsa87.w1Encode_toVec (.replicate _ (.replicate _ false)) w
  rw [Rime.Mldsa87.w1Encode_form] at this
  simp only [toVec, Fin.getElem_fin, Vector.getElem_replicate] at this
  refine Eq.trans (congrArg _ (Vector.ext fun i _ => Vector.ext fun j _ => ?_)) this
  simp only [Vector.getElem_map, Vector.getElem_zipWith, Vector.getElem_replicate, h]
theorem app_eq (A : Vector (Vector Rq 7) 8) (v : Vector Rq 7) :
    flat ((Fips204.matrixVectorNTT A (v.map Fips204.ntt)).map Fips204.intt) =
      app (fun r s k => (Fips204.intt A[r][s])[k]) (flat v) := by
  rw [Fips204.applied]
  funext c
  refine sum_congr rfl fun j _ => congrArg (ringMul · _ j c.modNat) ?_
  rw [← Fips204.intt_get]; rfl
theorem tests {α β : Type} {a b c d a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℕ} {x : α} {r : Option α} {g : α → β} {y : β}
    (ha : a₀ = a₁) (hb : b₀ = b₁) (hc : c₀ = c₁) (hd : d₀ = d₁)
    (e : (if a ≥ a₀ ∨ b ≥ b₀ then pure none else if c ≥ c₀ ∨ d > d₀ then pure none else pure (some x) : Option _) = some r)
    (h : a < a₁ → d ≤ d₁ → y = g x) : (if a < a₁ ∧ b < b₁ ∧ c < c₁ ∧ d ≤ d₁ then some y else none) = r.map g := by
  subst ha hb hc hd
  split_ifs at e with c1 c2 <;> cases e
  · exact if_neg (by omega)
  · exact if_neg (by omega)
  · exact (if_pos (by omega)).trans (congrArg some (h (by omega) (by omega)))

/-- The table t answers as X does. -/
structure Follows (X : Xof) (t : Table) : Prop where
  (hash : ∀ y, hashAt t y = X.out y) (stream : ∀ y, streamAt t y = X.h y 640) (mat : ∀ rho, matAt t rho = gameMatrix X rho)
variable (f : Follows X t)
include f
theorem short_eq (hb : b.bounded ≤ 640) {n r : ℕ} {seed : Bytes} {s : Vector R n} {c : Fin n → ℕ} (hc : ∀ i, c i = r + i)
    (e : Fips204.every (fun i => Fips204.rejBoundedPoly ml87 X b (seed ++ integerToBytes (c i) 2)) = some s) :
    shortAt t seed n r = flat s := funext fun i => by
  rw [shortAt, f.stream, le_eq, ← hc, short_poly hb ((every_eq_some ..).1 e i.divNat)]; rfl
theorem mask_eq (seed : Bytes) (kappa : ℕ) : maskAt t seed kappa = flat (Fips204.expandMask ml87 X seed kappa) := funext fun i => by
  have c : 32 * (1 + Fips204.bitlen (ml87.gamma1 - 1)) = 640 := by decide +kernel
  rw [maskAt, f.stream, le_eq, mask_poly]
  simp only [flat, Fips204.expandMask, Fin.getElem_fin, Vector.getElem_ofFn, c]
theorem attempt_eq (hb : b.ball ≤ 256) (A s1 s2 t0 mu seed kappa rho K tr) {r}
    (e : Fips204.attempt ml87 X b A ((Fips204.modq s1).map Fips204.ntt) ((Fips204.modq s2).map Fips204.ntt)
      ((Fips204.modq t0).map Fips204.ntt) mu seed kappa = some r) :
    fixed t (attempt ⟨rho, K, tr, flat s1, flat s2, flat t0⟩ (fun r s k => (Fips204.intt A[r][s])[k]) mu seed kappa) =
      .pure (r.map fun a => Fips204.sigEncode ml87 a.1 (Fips204.centre a.2.1) a.2.2) := by
  obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
  have bl : Groups.Stock.ball = Rime.Mldsa87.sampleInBall := by
    funext o k; unfold Groups.Stock.ball Rime.Mldsa87.sampleInBall; generalize List.drop 8 (List.ofFn o) = l; rfl
  unfold attempt
  simp only [Groups.Stock.w1_form, highBits_form, lowBits_form]
  rw [at_bind t (at_expandMask t ..), at_bind t (at_hash t _), at_bind t (at_hash t _), mask_eq f, ← flat_modq, ← app_eq,
    ← w1_eq, f.hash, f.hash, take_out _ (by norm_num)]
  generalize Fips204.modq (Fips204.expandMask ml87 X seed kappa) = y at ec e ⊢
  generalize (Fips204.matrixVectorNTT A (y.map Fips204.ntt)).map Fips204.intt = w at ec e ⊢
  have l : (X.h (mu ++ Fips204.w1Encode ml87 (w.map (·.map (Fips204.highBits ml87)))) 64).length = 64 := Fips204.h_length ..
  rw [show ml87.lambda / 4 = 64 from rfl] at ec e
  generalize X.h (mu ++ Fips204.w1Encode ml87 (w.map (·.map (Fips204.highBits ml87)))) 64 = ct at ec e l ⊢
  rw [bl, Fips204.Mldsa87.ball_out hb ec, ← flat_modq, ← flat_modq, ← flat_modq, ← Fips204.scaled, ← Fips204.scaled,
    ← Fips204.scaled, ← flat_add, ← flat_sub, ← flat_centre, ← flat_centre]
  dsimp only at e
  generalize (Fips204.scalarVectorNTT _ ((Fips204.modq s1).map Fips204.ntt)).map Fips204.intt = c1 at e ⊢
  generalize (Fips204.scalarVectorNTT _ ((Fips204.modq s2).map Fips204.ntt)).map Fips204.intt = c2 at e ⊢
  generalize (Fips204.scalarVectorNTT _ ((Fips204.modq t0).map Fips204.ntt)).map Fips204.intt = c0 at e ⊢
  generalize Fips204.add y c1 = z at e ⊢
  generalize Fips204.sub w c2 = u at e ⊢
  have lo : (fun i => (decompose (flat u i)).2) = flat (u.map (·.map (Fips204.lowBits ml87))) := funext fun i => by
    simp only [flat, Fin.getElem_fin, Vector.getElem_map, Fips204.lowBits_form, Fips204.decompose_eq (p := ml87) rfl]
  have hi : (fun i => Standards.Fips204.MakeHint (P := Standards.Fips204.ML_DSA_87) (-flat c0 i : Fq) (flat u i + flat c0 i : Fq)) =
      flat (Vector.zipWith (Vector.zipWith (Fips204.makeHint ml87)) (Fips204.neg c0) (Fips204.add u c0)) := funext fun i => by
    simp only [flat, Fips204.neg, Fips204.add, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith]
    unfold Fips204.makeHint; rfl
  simp only [congrFun hi]
  rw [lo]
  generalize Vector.zipWith (Vector.zipWith (Fips204.makeHint ml87)) (Fips204.neg c0) (Fips204.add u c0) = h at e ⊢
  have n : (h.toList.map (·.count true)).sum = #{i | flat h i} := by rw [Fips204.ones_std, ← ones_polys, polys_flat]
  rw [n, norm_eq_size, norm_eq_size, norm_eq_size] at e
  exact congrArg PMF.pure (tests (by decide) (by decide) (by decide) rfl e fun u v => sig_eq l u v)
omit f in
theorem loop_eq {α : Type} {step : ℕ → Stock.X (Option Bytes)} {g : ℕ → Option (Option α)} {out : α → Bytes} {a : α}
    (h : ∀ n r, g (7 * n) = some r → fixed t (step n) = .pure (r.map out)) : ∀ left m n, m ≤ left →
    Fips204.attempts ml87 g m (7 * n) = some a → ∃ j, fixed t (loop step left n) = .pure (some (out a), j)
  | _, 0, _, _, e => nomatch e
  | left + 1, m + 1, n, l, e => by
    obtain ⟨r, er, e⟩ := Option.bind_eq_some_iff.1 e
    rw [loop, at_bind t (h n r er)]
    cases r with
    | none => exact loop_eq h left m (n + 1) (by omega) e
    | some x => cases e; exact ⟨_, rfl⟩
theorem key_tie (h2 : b.bounded ≤ 640) (h3 : b.ntt ≤ 448) (xi : Rho) {pk sk}
    (e : Fips204.keyGenInternal ml87 X b (List.ofFn xi) = some (pk, sk)) : let s := Fips204.skDecode ml87 sk
    ∃ rho : Rho, s.rho = (List.ofFn rho) ∧ keyAt t xi = (pk, ⟨rho, s.K, s.tr, flat s.s1, flat s.s2, flat s.t0⟩) := by
  obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨s1, s2⟩, hS, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨s1', e1, hS⟩ := Option.bind_eq_some_iff.1 hS
  obtain ⟨s2', e2, hS⟩ := Option.bind_eq_some_iff.1 hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hS)
  obtain ⟨hpk, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  intro s
  have es : s = _ := Fips204.skDecode_skEncode (.inr (.inr rfl)) _
    ⟨Fips204.part_h _ (by omega), Fips204.part_h _ (by omega), Fips204.h_length _ _⟩ (Fips204.every_small e1)
    (Fips204.every_small e2) fun i j => by
      simp only [Fin.getElem_fin, Vector.getElem_map]; exact (Fips204.power2Round_spec _).2.2.2
  rw [es, hpk]
  clear es s e
  have i : List.ofFn xi ++ integerToBytes ml87.k 1 ++ integerToBytes ml87.l 1 = List.ofFn xi ++ [8, 7] := List.append_assoc ..
  rw [i] at hA e1 e2 hpk ⊢
  unfold keyAt
  rw [f.hash]
  generalize List.ofFn xi ++ [8, 7] = y at *
  have p0 : Fips204.part (X.h y 128) 0 32 = List.ofFn (Spread.head (X.out y)) :=
    Fips204.h_take (X := X) y (m := 32) (by norm_num)
  have p1 : (take 96 (X.out y)).drop 32 = Fips204.part (X.h y 128) 32 64 := by
    rw [take_out _ (by norm_num), ← Fips204.h_take (n := 128) y (by norm_num), List.drop_take]; rfl
  have p2 : (take 128 (X.out y)).drop 96 = Fips204.part (X.h y 128) 96 32 := by
    rw [take_out _ (by norm_num), Fips204.part, List.take_of_length_le (by rw [List.length_drop, Fips204.h_length])]
  rw [p0] at hA hpk
  refine ⟨_, p0, ?_⟩
  dsimp only
  rw [p1, p2, short_eq f h2 (fun _ => (Nat.zero_add _).symm) e1, short_eq f h2 (fun _ => Nat.add_comm ..) e2]
  generalize Spread.head (X.out y) = rho at *
  have k : (pubAt t rho (flat s1') (flat s2')).encode = pk := by
    obtain ⟨l, d⟩ := Fips204.pk_trip (p := ml87) (List.ofFn rho) _ List.length_ofFn fun i j => by
      rw [show ∀ t : Vector Rq ml87.k, (t.map (·.map fun r => (Fips204.power2Round r).1))[i][j] = (Fips204.power2Round t[i][j]).1
        from fun t => by simp]
      exact ⟨(Fips204.power2Round_spec _).2.1, (Fips204.power2Round_spec _).2.2.1⟩
    rw [hpk] at l d
    refine Eq.trans ?_ (Fips204.Mldsa87.encode_toPK l A)
    refine congrArg₂ (fun a b => Standard.pkEncode Standards.Fips204.ML_DSA_87 a b)
      (List.ofFn_injective ((Fips204.Mldsa87.rho_toPK l A).trans (congrArg (·.1) d))).symm (funext fun i => ?_)
    simp only [pubAt, Rime.Mldsa87.Standard.keyOf, d]
    rw [f.mat, ← Fips204.Mldsa87.matrix_tie h3 hA, ← flat_modq, ← flat_modq, ← app_eq, ← flat_add]
    simp only [toVec, flat, Fin.getElem_fin, Vector.getElem_map, Fips204.power2Round_form]; rfl
  rw [k, f.hash, take_out _ (by norm_num), f.mat, ← Fips204.Mldsa87.matrix_tie h3 hA, ← flat_modq, ← flat_modq, ← app_eq, ← flat_add]
  refine congrArg (fun v => (pk, Secret.mk _ _ _ _ _ v)) (funext fun i => ?_)
  simp only [flat, Fin.getElem_fin, Vector.getElem_map, Fips204.power2Round_form]; rfl
theorem sign_tie (h1 : b.ball ≤ 256) (h3 : b.ntt ≤ 448) (h4 : b.tries ≤ 1000) {sk ctx m r} {rho rnd : Rho}
    (e0 : (Fips204.skDecode ml87 sk).rho = (List.ofFn rho)) (e : Fips204.sign ml87 X b sk m ctx (List.ofFn rnd) = some r) :
    let s := Fips204.skDecode ml87 sk
    ∃ j, fixed t (signWith ⟨rho, s.K, s.tr, flat s.s1, flat s.s2, flat s.t0⟩ ctx m rnd) = .pure (r, j) := by
  intro s
  unfold Fips204.sign at e
  unfold signWith
  split_ifs at e with c
  · cases e; exact ⟨0, by rw [if_neg (by omega)]; rfl⟩
  obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨A, hA, e2⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨⟨ct, z, h⟩, ea, e3⟩ := Option.bind_eq_some_iff.1 e2
  obtain rfl := Option.some.inj e3
  rw [e0] at hA
  rw [← Fips204.Mldsa87.format_eq] at ea
  rw [if_pos (by omega), at_bind t (at_expandA t _), at_bind t (at_hash t _), at_bind t (at_hash t _), f.hash, f.hash,
    take_out _ (by norm_num), take_out _ (by norm_num), f.mat, ← Fips204.Mldsa87.matrix_tie h3 hA]
  exact loop_eq (fun n r er => attempt_eq f h1 A s.s1 s.s2 s.t0 _ _ _ rho s.K s.tr er) 1000 _ 0 h4 ea
omit f in
theorem ends_of (h1 : b.ball ≤ 256) {pk M y v s} (l : pk.length = 2592) (d : Rime.Mldsa87.Strong.sigDecode y = some s)
    (e : Fips204.verifyInternal ml87 X b pk M y = some v) : ∃ A, Rime.Mldsa87.Standard.Ends X b pk A (Fips204.sigDecode ml87 y).1 := by
  have ly : y.length = 4627 := by
    by_contra n
    exact nomatch ((Rime.Mldsa87.Strong.sigDecode_form y).trans (if_neg n)).symm.trans d
  have e : Fips204.verifyMu ml87 X b pk (X.h (X.h pk 64 ++ M) 64) y = some v := e
  have hl : ml87.pkLen = 2592 := rfl
  have hsl : ml87.sigLen = 4627 := rfl
  rw [Fips204.verifyMu_eq, if_neg (by omega)] at e
  rcases g : (Fips204.sigDecode ml87 y).2.2 with _ | h <;> rw [g] at e
  · exact nomatch (Fips204.Mldsa87.decode_none ly g).symm.trans d
  obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨A, h1, l, hA, Option.isSome_iff_exists.2 ⟨c, hc⟩⟩
theorem decode_tie (h3 : b.ntt ≤ 448) {pk A} (l : pk.length = 2592) (hA : A ∈ Fips204.expandA ml87 X b (Fips204.pkDecode ml87 pk).1) :
    Roster.Stock.decode (fun _ => matAt t fun i => pk.getD i 0) pk = ((keyOf pk A).rho, (keyOf pk A).A, (keyOf pk A).t1) := by
  have a : matAt t (fun i => pk.getD i 0) = (keyOf pk A).A :=
    (f.mat _).trans (Fips204.Mldsa87.matrix_tie h3 (by rwa [← Fips204.Mldsa87.rho_toPK l A] at hA)).symm
  have k := (keys ((keyOf pk A).rho, (keyOf pk A).A, (keyOf pk A).t1)).2.2
  have e : Groups.Stock.Key.encode ((keyOf pk A).rho, (keyOf pk A).A, (keyOf pk A).t1) = pk := Fips204.Mldsa87.encode_toPK l A
  rewrite [e] at k
  rewrite [a]; exact k
theorem inner_tie (h1 : b.ball ≤ 256) (h3 : b.ntt ≤ 448) {pk M y v} (l : pk.length = 2592)
    (e : Fips204.verifyInternal ml87 X b pk M y = some v) :
    fixed X.out (Groups.Stock.verify (Roster.Stock.decode (fun _ => matAt t fun i => pk.getD i 0) pk) M y) = .pure (v = true) := by
  rewrite [verify_games]
  cases d : Rime.Mldsa87.Strong.sigDecode y with
  | none =>
    refine congrArg PMF.pure (eq_false fun a => ?_).symm
    subst a
    exact (Fips204.Mldsa87.covers X b _ _ y h1 e).elim fun A ends =>
      Fips204.Mldsa87.point_none _ _ _ d ((Fips204.Mldsa87.accepts_iff X b pk A _ y ends).1 e)
  | some s =>
    refine (ends_of h1 l d e).elim fun A ends => ?_
    have i := (Fips204.Mldsa87.accepts_iff X b pk A M y ends).trans (Fips204.Mldsa87.point_some _ _ _ _ d)
    rewrite [e, Option.some_inj] at i
    rewrite [decode_tie f h3 l ends.2.2.1, Option.elim_some]
    generalize keyOf pk A = k at i
    exact (Fips204.Mldsa87.fixed_verify X.out k M s).trans (congrArg PMF.pure (propext i).symm)
theorem verify_tie (h1 : b.ball ≤ 256) (h3 : b.ntt ≤ 448) {pk ctx m y r} (l : pk.length = 2592)
    (e : Fips204.verify ml87 X b pk m y ctx = some r) : fixed t (verify pk ctx m y) = .pure (r = some true) := by
  unfold Fips204.verify at e
  unfold verify
  split_ifs at e with c
  · obtain rfl := Option.some.inj e
    rw [if_neg (by omega)]; exact congrArg PMF.pure (eq_false nofun).symm
  obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  rewrite [← Fips204.Mldsa87.format_eq] at e1
  rewrite [if_pos ⟨l, by omega⟩, at_bind t (at_expandA t _), lift,
    Rime.Model.Sim.fixed_via (fun y => (at_hash t y).trans (congrArg _ (f.hash y))), Option.some_inj]
  exact inner_tie f h1 h3 l e1
end Shared.Games.Roster.Core.Stock

namespace Rime.Shake.Stock
open Classical Common Shared.Games Shared.GamesRime Rime.Model
open Shared.Games.Roster.Core.Stock (Follows key_tie sign_tie verify_tie)

theorem asStandard : AsStandard := fun X b L hL h1 h2 h3 h4 => by
  choose t ht using fun z => Sim.Drawless.pure (table X L) (plain_onto (L := L) z)
  have e {β : Type} (p : Roster.Core.Stock.X β) : fixed (table X L) (p.via (onto L)) = fixed t p := Sim.fixed_via ht p
  obtain ⟨r1, r2, r3⟩ := reads L (table X L)
  have s (y) (i : ℕ) (h : i < 640) : Whole.stream (table X L (.inr y)) i = X.H y i := dif_pos (by omega)
  have f : Follows X t := by
    refine ⟨fun y => ?_, fun y => ?_, fun rho => ?_⟩
    · exact (pure_inj ((Roster.Core.Stock.at_hash t y).symm.trans ((e _).symm.trans (r1 y)))).trans
        (funext fun i => s y i (by omega))
    · exact (pure_inj ((Roster.Core.Stock.at_stream t y).symm.trans ((e _).symm.trans (r2 y)))).trans
        (congrArg List.ofFn (funext fun i => s y i i.isLt))
    · refine (pure_inj ((Roster.Core.Stock.at_expandA t rho).symm.trans ((e _).symm.trans (r3 rho)))).trans
        (funext₂ fun r c => congrArg (fun y => Wide.intt (Wide.rej (table X L (.inl y)))) ?_)
      simp [B.bytes, Fips204.integerToBytes]
  refine ⟨fun xi pk sk k => ?_, fun vk ctx m y r v => ?_⟩
  · obtain ⟨rho, e0, k⟩ := key_tie f h2 h3 xi k
    refine ⟨?_, fun ctx m rnd r g => ?_⟩
    · obtain ⟨u, hu⟩ := plain_front xi t (e _)
      have c := front_key t xi hu
      refine ⟨_, at_key e xi hu, (bytes_pack _ (by rw [← c]; exact key_length t xi)).trans ?_⟩
      rw [← c, k]
    · obtain ⟨j, g⟩ := sign_tie f h1 h3 h4 e0 g
      rw [sign_eq, Common.Hop.fixed_map, e, Common.Hop.fixed_bind, Roster.Core.Stock.at_fromSeed, PMF.pure_bind, k, g, PMF.pure_map]
  · rw [verify_eq, Common.Hop.fixed_map, e, verify_tie (pk := vk.bytes) f h1 h3 List.length_ofFn v, PMF.pure_map]; congr
end Rime.Shake.Stock
