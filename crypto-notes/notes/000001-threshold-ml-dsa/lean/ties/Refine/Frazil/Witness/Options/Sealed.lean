import Refine.Frazil.Witness.Options.Rows
import Refine.Frazil.Proof.Keygen.Sealed
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
import Refine.Frazil.Proof.Party
import Refine.SeedEngine.Proof.Sealed.Process
/-! # Parties and key generation on sealed keys -/
noncomputable section
namespace Refine.Frazil.Honest.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Holder Classical
open frazil.profile (Profile)
open seed_engine.keys (Keys)
variable [X : Ext] {aes : Cipher} (hX : Real X aes) {p : Profile} (h : Loose p)

/-- A row that a party takes, on valid terms. -/
def Taken (p : Profile) : Prop := p.seeds = .All ∧ p.firm = false ∧ Valid ⟨p.n, p.f, .repeat 64#usize 0#u8, .Aes, p.slots⟩
omit X in
theorem salted {k : Keys} (on : k.«seal».isSome) (first : ∀ s ∈ k.«seal», s.drawn.val = 0) (kid share fresh) :
    ∃ x k', seed_engine.name.Salt.sealed k kid share fresh = .ok (.Ok x, k') := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 on
  obtain ⟨⟨r, k'⟩, a, b⟩ := spec_imp_exists (SeedEngine.Proof.Sealed.salts_holds k kid share fresh)
  rw [e, Option.filter_some, if_pos (by simp [first s e])] at b
  obtain ⟨x, _, rfl, -⟩ := b
  exact ⟨x, k', a⟩
include hX h
/-- A new party at holder 0. -/
theorem party_met (taken : Taken p) : ∃ sh k P, sh.group.profile = p ∧ Either k ∧ (Guarded p ↔ k.«seal».isSome) ∧ (∀ s ∈ k.«seal», s.drawn.val = 0) ∧
    party.Party.new sh k = .ok (.Ok P) ∧ FitParty P ∧ P.signer.share = sh ∧ P.signer.keys = k ∧ P.work = none ∧ sh.me.val = 0 ∧
    Serves k.terms p ∧ GroupOn Loose sh.group ∧ P.drawn.val = [] := by
  obtain ⟨k, hk, e, me, -, on, first⟩ := keys_met (Guarded p) taken.2.2
  have serves : Serves k.terms p := e ▸ ⟨rfl, rfl, rfl⟩
  obtain ⟨sh, fit, family, made, rfl, e'⟩ := share_met hX.words h taken.1 hk serves on
  have a := hk.fit.seeded
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((Holder.starts_holds aes hX).2.1 none sh k fit (.inr ⟨rfl, hk⟩) ⟨a.valid, a.me, a.seeds, a.sets, a.signed⟩)
  rcases r with P | _
  · exact ⟨sh, k, P, rfl, hk, on, first, er, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.2.1, e' ▸ me, serves, fit.group, hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact absurd ⟨family, made, taken.2.1⟩ hr.2
theorem salt_met (taken : Taken p) (on : Guarded p) : ∃ sh k P fresh, ∃ b : Slice U8, sh.group.profile = p ∧ Seal.Sealed k ∧
    party.Party.new sh k = .ok (.Ok P) ∧ FitParty P ∧ party.Party.impl.salt P fresh b ⦃ r _ => ∃ v, r = .Ok v ⦄ := by
  obtain ⟨sh, k, P, e, hk, on', first, new, fit, -, rfl, idle, -, -, -, first'⟩ := party_met hX h taken
  have own := congrArg Option.isSome fit.signer.own
  rw [ownOf, Option.isSome_map, Option.isSome_map, on'.1 on] at own
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 own
  let fresh : Digest := .repeat 64#usize 0#u8
  obtain ⟨s, k', es⟩ := salted (on'.1 on) first P.signer.share.group.kid x.digest fresh
  refine ⟨sh, _, P, fresh, (alloc.vec.Vec.new U8).deref, e, ⟨hk, on'.1 on⟩, new, fit,
    spec_mono ((joins_holds hX.words P fit).1 fresh _ (.Ok s) k' (by rw [nextSalt, ex]; exact es)) fun ⟨r, _⟩ t => ?_⟩
  have none : bytes (alloc.vec.Vec.new U8).deref.val = [] := rfl
  simp only [uncurry'_pair, idle, none, Option.isSome_none, Bool.false_eq_true, if_false] at t
  rw [if_pos (by rw [settle_last (.inl (by simp [byteAt]))])] at t
  rw [if_neg (by rw [first']; exact fun z => by simpa using congrArg List.length z)] at t
  exact t.imp fun _ => And.left
theorem keygen_met (taken : Taken p) (flat : ¬ Spreads p) (on : Guarded p) (nobody : namedSet p = 0) : ∃ k kems fresh, Seal.Sealed k ∧ Serves k.terms p ∧
    ∃ K out k', keygen.Keygen.sealed p k kems fresh = .ok (.Ok (K, out), k') := by
  obtain ⟨kems, id, cap, among⟩ := Keygen.Proof.list_met p.n.val taken.2.2.2.2.1
  obtain ⟨k, hk, e, -, run, on', first⟩ := keys_met (Guarded p) (t := ⟨p.n, p.f, id, .Aes, p.slots⟩) taken.2.2
  replace among := among k (by rw [e]) (by rw [e])
  have serves : Serves k.terms p := e ▸ ⟨rfl, rfl, rfl⟩
  let fresh : Digest := .repeat 64#usize 0#u8
  let kid : Digest := arr 64#usize (fix _ (Keygen.standIn p k.terms))
  obtain ⟨s, k', es⟩ := salted (on'.1 on) first kid kid fresh
  obtain ⟨⟨G, l⟩, planned⟩ := (Joined.takes Joined.engine hX.words p k.terms serves).1 ⟨h, taken.1, flat⟩
  refine ⟨k, kems, fresh, ⟨hk, on'.1 on⟩, serves, ?_⟩
  obtain ⟨⟨r, k''⟩, er, t⟩ := spec_imp_exists (Keygen.Proof.startsSealed_holds hX.words p none k kems fresh kid _ _ k' cap (.inr ⟨rfl, hk⟩) planned
    ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [Keygen.standIn, digest, Refine.Mldsa.read]))) es)
  simp only [uncurry'_pair] at t
  rw [if_neg (by simpa [among, on, nobody, run] using ((shares_holds hX.words).2.2.1 p k hk).2 ⟨taken.1, serves⟩)] at t
  obtain ⟨-, K, out, rfl, -⟩ := t
  exact ⟨K, out, k'', er⟩

end Refine.Frazil.Honest.Witness
