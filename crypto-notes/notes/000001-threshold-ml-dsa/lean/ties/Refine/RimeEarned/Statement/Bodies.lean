import Refine.RimeEarned.Statement.Values
import Refine.Mldsa.Statement.Listed
import Rust.RimeEarnedHash.Funs
import Rust.RimeHash.Funs
/-! # What the hashes and the calls of ML-DSA-87 compute

The files of hashes and three functions of ext.rs are translated a second time. Some call the crate rime, whose bodies are
translated down to Keccak-p (Rust.RimeHash). With these bodies the laws on outside calls hold at the standards' functions, so
ML-KEM-1024 alone keeps a law. -/
noncomputable section
namespace Refine.RimeEarned
open Fips204 Rust RimeCapped
open Refine.Mldsa (used Filled)

open rime_earned_hash in
/-- The instance with the translated bodies, and the calls of ML-KEM of X. -/
abbrev bodies (X : rime_earned.Ext) : rime_earned.Ext :=
  have : rime_hash.Ext := { X.toExt with }
  have : rime_earned_hash.Ext := ⟨rime_hash.ext.identity, rime_hash.ext.sign, rime_hash.ext.verify, rime_hash.hash.shake256, rime_hash.hash.f⟩
  { X with
    capped_hash_f := capped.hash.f, capped_hash_labelled := capped.hash.labelled, capped_hash_shake256 := capped.hash.shake256
    capped_ext_identity := capped.ext.identity, capped_ext_sign := capped.ext.sign, capped_ext_verify := capped.ext.verify
    pieces_ramp_group := pieces.ramp.group, pieces_ramp_piece := pieces.ramp.piece
    pieces_ramp_group_key := pieces.ramp.group_key, pieces_ramp_noise := pieces.ramp.noise
    pieces_ramp_sub_seed := pieces.ramp.sub_seed, pieces_ramp_sub_seed64 := pieces.ramp.sub_seed64
    pieces_ramp_run := pieces.ramp.run, pieces_ramp_draw := pieces.ramp.draw
    pieces_ramp_coin_commitment := pieces.ramp.coin_commitment, pieces_ramp_contribution := pieces.ramp.contribution
    pieces_ramp_keygen_mask := pieces.ramp.keygen_mask, pieces_ramp_seal := pieces.ramp.seal
    pieces_labels_description := pieces.labels.description, pieces_labels_entry := pieces.labels.entry
    pieces_labels_view := pieces.labels.view, pieces_labels_pair := pieces.labels.pair
    pieces_labels_seed_digest := pieces.labels.seed_digest, pieces_labels_salt := pieces.labels.salt
    pieces_labels_opening := pieces.labels.opening, pieces_labels_key_identifier := pieces.labels.key_identifier }
/-- SHAKE256, cSHAKE256 with an empty name, KMACXOF256 and ML-DSA-87 on the key of a seed, where a blank key neither signs nor verifies. -/
def standard (φ : Fns) : Fns :=
  { φ with
    shake := Keccak.shake256
    labelled := Keccak.cshake256
    wide := Keccak.cshake256
    F := fun k purpose n label => Keccak.kmacXof256 k (le 1 purpose ++ le 4 n ++ label) (Rime.ascii "rime")
    identity := fun k => (keyGen ml87 real used k).elim [] (·.1)
    sign := fun k ctx msg rnd => (keyGen ml87 real used k).bind fun x =>
      if Filled ml87 x.1 then (Fips204.sign ml87 real used x.2 msg ctx rnd).join else none
    verify := fun vk ctx msg sig => Filled ml87 vk ∧ Fips204.verify ml87 real used vk msg sig ctx = some (some true) }
def Bodies : Prop := ∀ (X : rime_earned.Ext) φ, @Computes X φ → @Computes (bodies X) (standard φ)
/-- A signature that the coordinator's last step gives passes ML-DSA.Verify in the format of the row, on the context and the message
that the coordinator holds. The step reveal sets these to its arguments, and the later steps keep them. -/
def Verified : Prop := ∀ φ g (t t' : Desk),
  (∀ v sig, t.responded φ g v = .ok (t', .signed sig) → Fips204.verify g.ρ.P real used g.pk t.msg sig t.ctx = some (some true)) ∧
  (∀ ctx msg r, t.reveal φ g ctx msg = .ok (t', r) → t'.ctx = ctx ∧ t'.msg = msg) ∧
  ((∃ v r, t.revealed φ g v = .ok (t', r)) ∨ (∃ v, t.flagged g v = .ok t') ∨ (∃ r, t.ask φ g = some (t', r)) ∨
    (∃ v r, t.responded φ g v = .ok (t', r)) ∨ (∃ r, t.again = .ok (t', r)) → t'.ctx = t.ctx ∧ t'.msg = t.msg)
/-- The group lies on a row, and its matrix and tr are those of FIPS 204 for its key. -/
def Group.Stock (g : Group) : Prop :=
  g.ρ ∈ rows ∧ g.pk.length = g.ρ.P.pkLen ∧ expandA g.ρ.P real used (g.pk.take 32) = some g.A ∧ g.tr = real.h g.pk 64
/-- At these functions mu and the commitment hash of a pick under such a group are those of FIPS 204 too, and c' with the constant
term 1 is its challenge. So each signature that is assembled on a pick for the mu of ctx and msg passes Verify on ctx and msg. -/
def Assembles : Prop := ∀ φ (g : Group), g.Stock → let ψ := standard φ
  ∀ ctx msg U a I y z sig, ctx.length ≤ 255 → g.pick ψ (g.mu ψ ctx msg) U a I = some y →
    Mldsa.assembleOn g.ρ.P g.A (y.c.set 0 1) g.pk y.ctilde z (polys g.ρ.k y.w₁) = some sig →
    Fips204.verify g.ρ.P real used g.pk msg sig ctx = some (some true)
end Refine.RimeEarned
