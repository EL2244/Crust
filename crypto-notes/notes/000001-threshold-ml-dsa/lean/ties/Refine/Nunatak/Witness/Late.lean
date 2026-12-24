import Refine.Nunatak.Proof.Keygen.Bind.Collision
import Refine.Nunatak.Witness.KeygenBind
/-!
# Equal digests can be met, an import's digest does not name its key, and the prices of the bounds by instances

The prices are arithmetic on the heuristics of Statement.JoinedLate, JoinedLateLink and Collision, at n₁ = 2^20 runs, N = 2^26
signing requests and 2^128 calls.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Collision
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Linked (Identity)

/-- **The premises of Agreed hold**: at constant hashes two parties of a generation and one of an import give one digest. -/
def Met : Prop := Words64 → ∀ _ : nunatak.Ext, ∃ (X : nunatak.Ext) (H : Hashes) (keys : Identity), @Runs X H ∧
  (∀ p, (identityKeys keys p).length < 2 ^ 30) ∧
  ∃ own x st z y x' st' z' y' K x'' st'' z'' y'', Holds H own x st ∧ Holds H own x' st' ∧ HoldsImport H own K x'' st'' ∧ st.me ≠ st'.me ∧
    @nunatak.keygen.Keygen.bind X x keys z = ok (.Ok y) ∧ @nunatak.keygen.Keygen.bind X x' keys z' = ok (.Ok y') ∧
    @nunatak.keygen.Keygen.bind X x'' keys z'' = ok (.Ok y'') ∧
    bytes y.1.digest.val = bytes y'.1.digest.val ∧ bytes y.1.digest.val = bytes y''.1.digest.val
/-- **The digest of an import's run does not name the dealt key**: for each hash, list and own seeds, party 0 with one dealing and
party 1 with another give one digest in the private call bind. -/
def Blind : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H → ∀ keys, Linked.Keyed keys →
  ∀ mine : Party → Std.Array U8 32#usize, (KemAgrees H fun p => bytes (mine p).val) →
  ∀ K K' : Dealing, tOf (expandA K.rho) (∑ p, K.piece p) = K.t → tOf (expandA K'.rho) (∑ p, K'.piece p) = K'.t →
  ∃ x st z y x' st' z' y', HoldsImport H (bytes (mine 0).val) K x st ∧ HoldsImport H (bytes (mine 1).val) K' x' st' ∧
    st.me = 0 ∧ st'.me = 1 ∧ nunatak.keygen.Keygen.bind x keys z = ok (.Ok y) ∧ nunatak.keygen.Keygen.bind x' keys z' = ok (.Ok y') ∧
    bytes y.1.digest.val = bytes y'.1.digest.val
/-- The constant hashes, with any function f of 64 bytes as the hash of the digest. -/
def hashing (f : Bytes → Std.Array U8 64#usize) : Hashes := { Witness.HH with sha := fun x => bytes (f x).val }
/-- **The premises on two imports hold at each hash of 64 bytes**, for dealings of any two seeds of the matrix, with a stand-in for ML-KEM. -/
def ImportsMet : Prop := Words64 → ∀ (_ : nunatak.Ext) f (r r' : Rho), ∃ (X : nunatak.Ext) (keys : Identity), @Runs X (hashing f) ∧
  (∀ own, KemAgrees (hashing f) own) ∧ (∀ p, (identityKeys keys p).length < 2 ^ 30) ∧
  ∃ (K K' : Dealing) (own : Bytes), ∃ x st z y x' st' z' y', K.rho = r ∧ K'.rho = r' ∧
    tOf (expandA K.rho) (∑ p, K.piece p) = K.t ∧ tOf (expandA K'.rho) (∑ p, K'.piece p) = K'.t ∧ HoldsImport (hashing f) own K x st ∧
    HoldsImport (hashing f) own K' x' st' ∧ st.me = 0 ∧ st'.me = 1 ∧ @nunatak.keygen.Keygen.bind X x keys z = ok (.Ok y) ∧
    @nunatak.keygen.Keygen.bind X x' keys z' = ok (.Ok y') ∧ y.1.digest = y'.1.digest
/-- **The prices**: MLWE for one instance and the stock terms at their solvers' work, both at the forger's work with 257 bits for MLWE, and
at 2^157 bytes the PRF terms and ML-KEM once and twice, the MAC of signing and three collisions. -/
def Prices : Prop := (2 : ℝ) ^ 9 < 3 * 2 ^ 26 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) ∧ (2 : ℝ) ^ 20 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) = 4 ∧
  (2 : ℝ) ^ 20 * (2 ^ 128 * 2 ^ 35 / 2 ^ 176) = 2 ^ 7 ∧
  (2 : ℝ) ^ 20 * (2 ^ 128 / 2 ^ 181) + 2 ^ 20 * (3 * 2 ^ 26) * (2 ^ 128 / 2 ^ 257) < 1 / 2 ^ 32 ∧
  ((1 / 2 ^ 55 : ℝ) < 31 * 2 ^ 40 * (2 ^ 157 / 2 ^ 256) ∧ (31 : ℝ) * 2 ^ 40 * (2 ^ 157 / 2 ^ 256) < 1 / 2 ^ 54) ∧
  (62 : ℝ) * 2 ^ 40 * (2 ^ 157 / 2 ^ 256) < 1 / 2 ^ 53 ∧ (2 : ℝ) * 2 ^ 40 * (2 ^ 157 / 2 ^ 252) = 1 / 2 ^ 54 ∧
  (2 : ℝ) ^ 40 * (2 ^ 157 / 2 ^ 252) = 1 / 2 ^ 55 ∧ (2 : ℝ) ^ 20 * 2 ^ 20 * (2 ^ 157 / 2 ^ 256) = 1 / 2 ^ 59 ∧
  (3 : ℝ) * ((2 ^ 157) ^ 2 / 2 ^ 513) < 1 / 2 ^ 197

theorem prices : Prices := by
  unfold Prices
  set_option exponentiation.threshold 1000 in norm_num
open Drive Honest in
theorem plan_binds [nunatak.Ext] {H : Hashes} {job last keys At step b length I input reply}
    (P : Plan H job last keys At step b length I input reply) (three : 3 ≤ last) {ks} (k : identityKeys ks = keys) (D : Distinct keys)
    (short : ∀ p, (keys p).length < 2 ^ 30) (x : Party → Node) (h : Now At I 0 x) (p : Party) :
    ∃ x₁ st z w st', At p x₁ st ∧ I 1 p st ∧ nunatak.keygen.Keygen.bind x₁ ks z = ok (.Ok w) ∧ I 2 p st' ∧
      bytes w.1.digest.val = digestOf H (b st) keys st' := by
  subst k
  obtain ⟨y₀, e₀, n₁, b₀⟩ := P.one (z := fun _ => alloc.vec.Vec.deref (alloc.vec.Vec.new U8)) (by omega) h fun p => by rw [P.zero]; rfl
  obtain ⟨i₁, c₁, r₁⟩ := P.hand (v := fun p => (y₀ p).2) (by omega) b₀
  obtain ⟨st, a, i⟩ := n₁ p
  obtain ⟨s, me⟩ := P.stage _ (by omega) p st i
  obtain ⟨o, eo, io, so⟩ := P.step 1 (by omega) p (y₀ p).1 st i
  obtain ⟨_, er, g⟩ := spec_imp_exists ((P.calls p).bind _ st ks (alloc.vec.Vec.deref (i₁ p)) a short)
  rw [if_neg (not_not.2 s), if_neg (not_not.2 D), deref_val', c₁, eo] at g
  obtain ⟨w, rfl, -, -, g₁, -⟩ := Gives.ok g
  exact ⟨_, st, _, w, o.2, a, i, er, io, g₁⟩
open Drive Honest Witness Witness.Binding in
theorem two_dealings (W : Words64) [nunatak.Ext] (H : Hashes) (R : Runs H) {keys} (Y : Linked.Keyed keys) (mine : Party → Std.Array U8 32#usize)
    (kem : KemAgrees H fun p => bytes (mine p).val) (K K' : Dealing)
    (s : tOf (expandA K.rho) (∑ p, K.piece p) = K.t) (s' : tOf (expandA K'.rho) (∑ p, K'.piece p) = K'.t) :
    ∃ x st z y x' st' z' y', HoldsImport H (bytes (mine 0).val) K x st ∧ HoldsImport H (bytes (mine 1).val) K' x' st' ∧ st.me = 0 ∧ st'.me = 1 ∧
      nunatak.keygen.Keygen.bind x keys z = ok (.Ok y) ∧ nunatak.keygen.Keygen.bind x' keys z' = ok (.Ok y') ∧
      bytes y.1.digest.val = bytes y'.1.digest.val := by
  obtain ⟨-, J, -⟩ := bound W H R
  choose x hx using fun p => taken_on R (mine p) K p
  choose x' hx' using fun p => taken_on R (mine p) K' p
  have P := plan_import (identityKeys keys) R kem (fun p => freshOf H (bytes (mine p).val) 0) s (J · K)
  have P' := plan_import (identityKeys keys) R kem (fun p => freshOf H (bytes (mine p).val) 0) s' (J · K')
  obtain ⟨a, st, z, y, u, h, i, e, j, d⟩ := plan_binds P (by omega) rfl Y.1 Y.2 x (fun p => ⟨_, hx p, rfl⟩) 0
  obtain ⟨a', st', z', y', u', h', i', e', j', d'⟩ := plan_binds P' (by omega) rfl Y.1 Y.2 x' (fun p => ⟨_, hx' p, rfl⟩) 1
  refine ⟨a, st, z, y, a', st', z', y', h, h', (P.stage 1 (by omega) 0 st i).2, (P'.stage 1 (by omega) 1 st' i').2, e, e', ?_⟩
  rw [d, d', j, j']; rfl
open Drive Honest Witness Witness.Binding in
theorem agreed_met (W : Words64) (E : nunatak.Ext) : ∃ (X : nunatak.Ext) (H : Hashes), @Runs X H ∧
    ∃ own x st z y x' st' z' y' K x'' st'' z'' y'', Holds H own x st ∧ Holds H own x' st' ∧ HoldsImport H own K x'' st'' ∧ st.me ≠ st'.me ∧
      @nunatak.keygen.Keygen.bind X x numbered z = ok (.Ok y) ∧ @nunatak.keygen.Keygen.bind X x' numbered z' = ok (.Ok y') ∧
      @nunatak.keygen.Keygen.bind X x'' numbered z'' = ok (.Ok y'') ∧
      bytes y.1.digest.val = bytes y'.1.digest.val ∧ bytes y.1.digest.val = bytes y''.1.digest.val := by
  letI := XX E
  have R := runs E
  obtain ⟨G, J, -⟩ := bound W HH R
  have short (p) : (identityKeys numbered p).length < 2 ^ 30 := by simp [numbered_keys]
  let K : Dealing := ⟨0, tOf (expandA 0) (∑ _p : Party, 0), fun _ => 0⟩
  choose x hx using started R
  choose x' hx' using taken R K
  have P := plan_generate (identityKeys numbered) R (kem_ok fun _ => Witness.Binding.ownAt HH) (fun _ => freshOf HH (Witness.Binding.ownAt HH) 0) inOrder_roles G
  have P' := plan_import (K := K) (identityKeys numbered) R (kem_ok fun _ => Witness.Binding.ownAt HH) (fun _ => freshOf HH (Witness.Binding.ownAt HH) 0) rfl (J · K)
  obtain ⟨a, st, z, y, u, h, i, e, j, d⟩ := plan_binds P (by omega) rfl numbered_distinct short x (fun p => ⟨_, hx p, rfl⟩) 0
  obtain ⟨a', st', z', y', u', h', i', e', j', d'⟩ := plan_binds P (by omega) rfl numbered_distinct short x (fun p => ⟨_, hx p, rfl⟩) 1
  obtain ⟨a'', st'', z'', y'', u'', h'', i'', e'', j'', d''⟩ :=
    plan_binds P' (by omega) rfl numbered_distinct short x' (fun p => ⟨_, hx' p, rfl⟩) 2
  refine ⟨XX E, HH, R, _, a, st, z, y, a', st', z', y', K, a'', st'', z'', y'', h, h', h'', ?_, e, e', e'', ?_, ?_⟩
  · rw [(P.stage 1 (by omega) 0 st i).2, (P.stage 1 (by omega) 1 st' i').2]; decide
  · rw [d, d']; rfl
  · rw [d, d'']; rfl

theorem met : Met := fun W E =>
  let ⟨X, H, R, r⟩ := agreed_met W E
  ⟨X, H, Witness.Binding.numbered, R, fun p => by simp [Witness.Binding.numbered_keys], r⟩
theorem blind : Blind := fun W _ H R _ Y m k K K' s s' => two_dealings W H R Y m k K K' s s'
def calling (f : Bytes → Std.Array U8 64#usize) (K : nunatak.Ext) : nunatak.Ext :=
  { Witness.XX K with hash_sid := fun x => ok (f (bytes x.val)) }
theorem runs_hashing (f) (K : nunatak.Ext) : @Runs (calling f K) (hashing f) := by
  have r := Witness.runs K
  let X := Witness.XX K
  let H := Witness.HH
  exact @Runs.mk (calling f K) (hashing f) (@Runs.stream X H r) (fun x => (spec_ok _).2 rfl) (@Runs.digest X H r) (@Runs.mac X H r)
    (@Runs.weights X H r) (@Runs.head X H r) (@Runs.point X H r) (@Runs.hedge X H r) (@Runs.coins X H r) (@Runs.sizes X H r)
    (@Runs.publicKey X H r) (@Runs.encaps X H r) (@Runs.decaps X H r) (@Runs.belowQ X H r) (@Runs.below X H r) (@Runs.plenty X H r)
theorem importsMet : ImportsMet := fun W E f r r' => by
  have kem (own) : KemAgrees (hashing f) own := fun _ _ _ => ⟨_, rfl, rfl⟩
  let K : Dealing := ⟨r, tOf (expandA r) (∑ _p : Party, 0), fun _ => 0⟩
  let K' : Dealing := ⟨r', tOf (expandA r') (∑ _p : Party, 0), fun _ => 0⟩
  obtain ⟨x, st, z, y, x', st', z', y', h, h', m, m', e, e', d⟩ :=
    @two_dealings W (calling f E) (hashing f) (runs_hashing f E) Witness.Binding.numbered
      ⟨Witness.Binding.numbered_distinct, fun p => by simp [Witness.Binding.numbered_keys]⟩ (fun _ => Array.repeat 32#usize 0#u8) (kem _) K K' rfl rfl
  exact ⟨calling f E, _, runs_hashing f E, kem, fun p => by simp [Witness.Binding.numbered_keys], K, K', _, x, st, z, y, x', st', z', y',
    rfl, rfl, rfl, rfl, h, h', m, m', e, e', Aeneas.Std.Array.ext _ _ (bytes_inj.1 d)⟩

end Refine.Nunatak.Keygen.Collision
