import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Keys
import Refine.SeedEngine.Witness.Keys
import Fips204.Main
import Fips204.Witness.Run.Key65
/-! # Keys that can be imported, and shares that fit

Each key of the standard's key generation passes the owner's tests, and a published one exists. Under each row, each holder has a share
that fits and has admitted keys. -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.NunatakCores.Proof Classical
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (ml65 real skDecode keyGen expandA)
open Refine.Mldsa (used)

/-- **A key of the standard's key generation can be imported,** and its group has its public key. -/
theorem generated_importable {xi pk sk : Bytes} (e : keyGen ml65 real used xi = some (pk, sk)) :
    Importable sk ∧ publicKey (skDecode ml65 sk).rho (keyT sk) = pk := by
  obtain ⟨-, ls, A, hA, n1, n2, t0, epk, tr⟩ := (Fips204.Main.correct ml65 (.inr (.inl rfl)) _ _ _ _).1 xi e
  have small {n : ℕ} {v : Vector Fips204.R n} (h : Fips204.norm v ≤ 4) : Fips204.norm (Fips204.centre (Fips204.modq v)) ≤ 4 := by
    rwa [Fips204.centre_modq v fun i j => by have := (Fips204.norm_le v 4).1 h i j; omega]
  obtain rfl := Mldsa.expandA_total hA
  have hA : expandA ml65 real used (skDecode ml65 sk).rho = some _ := hA
  exact ⟨⟨ls.trans (by decide +kernel), small n1, small n2, by rw [hA]; rfl, congrArg _ t0, tr.trans (congrArg (real.h · 64) epk)⟩, epk.symm⟩

/-- **A published key can be imported.** -/
theorem importable : ∃ sk, Importable sk := by
  obtain ⟨pk, sk, e, -⟩ := Fips204.Witness.KeyCase.holds (.inr (.inl rfl)) Fips204.Witness.key65_check
  exact ⟨sk, (generated_importable ((Fips204.Main.monotone _ _ _ [] [] [] []).1 _ _ (by simp [Fips204.Bound.Le, Fips204.Bound.least, used]) _ e)).1⟩

/-- **Its stored form passes.** -/
theorem kept : ∃ s, KeptKey s := by
  obtain ⟨sk, h⟩ := importable
  have e : bodyOf (ended "nunatak-cores/owner-key" sk) = sk := by simp [bodyOf, ended, digest, Mldsa.read]
  exact ⟨ended "nunatak-cores/owner-key" sk, by rw [Untorn, e], e.symm ▸ h⟩

/-- Control: the empty string cannot be imported. -/
theorem not_importable : ¬ Importable [] := fun h => absurd h.1 (by decide)

/-- n copies of x. -/
def copies {T : Type} (n : ℕ) (x : T) (h : n ≤ 2 ^ 20) : alloc.vec.Vec T :=
  .from (List.replicate n x) (by have := @usize_big; simp; omega)
theorem copies_val {T : Type} (n : ℕ) (x : T) (h : n ≤ 2 ^ 20) : (copies n x h).val = List.replicate n x := alloc.vec.Vec.from_val ..

/-- Valid terms take the digest of some list of ML-KEM keys. -/
theorem listed (t : seed_engine.keys.Terms) (h : Valid t) : ∃ d kems, FewKeys kems ∧ Lists { t with holders := d } kems := by
  have n : t.n.val ≤ 31 := h.2.2.1
  obtain ⟨x, ex⟩ : ∃ x : alloc.vec.Vec U8, x.val.length = 1568 := ⟨copies 1568 0#u8 (by omega), by rw [copies_val, List.length_replicate]⟩
  obtain ⟨kems, e⟩ : ∃ s : Slice (alloc.vec.Vec U8), s.val = List.replicate t.n.val x :=
    ⟨(copies t.n.val x (by omega)).deref, (deref_val _).trans (copies_val ..)⟩
  have each : ∀ y ∈ kems.val, y.val.length = 1568 := fun y m => by rw [e] at m; rw [List.eq_of_mem_replicate m, ex]
  obtain ⟨d, ed⟩ : ∃ d : Array U8 64#usize, bytes d.val = digest "seed-engine/holders" (kems.val.map (bytes ·.val)).flatten :=
    ⟨.from (unbytes (digest "seed-engine/holders" (kems.val.map (bytes ·.val)).flatten)) (by simp [digest, Mldsa.read]), by simp⟩
  exact ⟨d, kems, ⟨by rw [e, List.length_replicate]; omega, fun y m => by rw [each y m]; omega⟩, by rw [e, List.length_replicate], each, ed⟩

/-- Keys of a run exist. -/
theorem ran (t : seed_engine.keys.Terms) (h : Valid t) (j : Usize) (hj : j.val < t.n.val) :
    ∃ k, Fit k ∧ k.terms = t ∧ k.me = j ∧ k.origin = .Run := by
  obtain ⟨k, F, rfl, rfl⟩ := SeedEngine.Witness.fits t h j hj
  exact ⟨{ k with origin := .Run, salt := .repeat 64#usize 0#u8 }, ⟨F.valid, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, F.covers, F.tag,
    by simp [NameFits, bytes]; rfl, F.plain⟩, rfl, rfl, rfl⟩

/-- **Under valid terms, each dealer's key and each holder, some dealt keys fit a record.** Control: they do not fit the record of a run. -/
theorem on_record (t : seed_engine.keys.Terms) (h : Valid t) (j : Usize) (hj : j.val < t.n.val) (key : Slice U8) :
    ∃ k kems, Fit k ∧ k.terms = { t with holders := k.terms.holders } ∧ k.me = j ∧ FewKeys kems ∧ OnRecord k (some key) kems ∧
      ¬ OnRecord k none kems := by
  obtain ⟨a, kems, few, lists⟩ := listed t h
  obtain ⟨k, F, et, rfl⟩ := SeedEngine.Witness.fits { t with holders := a } h j hj
  obtain ⟨d, -, hd⟩ := SeedEngine.Proof.origin_of key
  obtain ⟨x, ex⟩ : ∃ x : Array U8 64#usize, bytes x.val = dealtName (bytes d.val) k.terms (bytes k.salt.val) (bytes k.tag.digest.val) :=
    ⟨.from (unbytes (dealtName (bytes d.val) k.terms (bytes k.salt.val) (bytes k.tag.digest.val))) (by simp [dealtName, digest, Mldsa.read]), by simp⟩
  exact ⟨{ k with origin := .Dealt d, «name» := x }, kems, ⟨F.valid, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, F.covers, F.tag, ex, F.plain⟩,
    by rw [et], rfl, few, ⟨⟨d, rfl, hd⟩, et ▸ lists⟩, fun c => nomatch c.1⟩

/-- Keys of a run exist in either form. The sealed ones have marks of zeros and have drawn no salt. -/
theorem eitherRun (t : seed_engine.keys.Terms) (h : Valid t) (j : Usize) (hj : j.val < t.n.val) (on : Bool) :
    ∃ k, Either k ∧ k.terms = t ∧ k.me = j ∧ on = k.«seal».isSome ∧ (∀ s ∈ k.«seal», s.drawn.val = 0) ∧ k.origin = .Run := by
  obtain ⟨k, F, rfl, rfl, o⟩ := ran t h j hj
  cases on
  · exact ⟨k, F.either, rfl, rfl, by simp [F.plain], by simp [F.plain], o⟩
  have n : k.terms.n.val ≤ 31 := h.2.2.1
  refine ⟨{ k with «seal» := some ⟨.repeat 32#usize 0#u8, copies k.terms.n.val (.repeat 64#usize 0#u8) (by omega), .repeat 64#usize 0#u8, 0#u64⟩ },
    ⟨F.either.fit, ?_, fun _ => ?_⟩, rfl, rfl, rfl, ?_, o⟩
  · rintro _ ⟨⟩; simp [copies_val, F.pairs]
  · simp [markOf, copies_val, hj, bytes]; rfl
  · rintro _ ⟨⟩; rfl

theorem either (t : seed_engine.keys.Terms) (h : Valid t) (j : Usize) (hj : j.val < t.n.val) (on : Bool) :
    ∃ k, Either k ∧ k.terms = t ∧ k.me = j ∧ on = k.«seal».isSome ∧ ∀ s ∈ k.«seal», s.drawn.val = 0 :=
  let ⟨k, a, b, c, d, e, _⟩ := eitherRun t h j hj on; ⟨k, a, b, c, d, e⟩

/-- Sealed keys that have drawn no salt give one. -/
theorem first_salt {k : seed_engine.keys.Keys} (on : k.«seal».isSome) (z : ∀ s ∈ k.«seal», s.drawn.val = 0) (kid share fresh) :
    ∃ s k', seed_engine.name.Salt.sealed k kid share fresh = .ok (.Ok s, k') ∧ Salted k k' ∧ s.kid = kid ∧ s.setup = k'.«name» ∧
      printOf k' = saltPrint s := by
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 on
  obtain ⟨⟨r, k'⟩, h, g⟩ := spec_imp_exists (SeedEngine.Proof.Sealed.salts_holds k kid share fresh)
  simp only [uncurry'_pair, e, Option.filter_some, z t e] at g
  rw [if_pos (by decide)] at g
  obtain ⟨x, y, rfl, rfl, -, -, h1, h2, h3, -⟩ := g
  exact ⟨x, _, h, .inr ⟨t, e, y, rfl⟩, h1, h2, by rw [h3, printOf, printOf, e]; rfl⟩

/-- **Under each row each holder has a share that fits and has admitted keys of its form.** -/
theorem share (p : Profile) (h : Row p) (j : Usize) (hj : j.val < p.n.val) :
    ∃ sh k, FitShare sh ∧ Either k ∧ HasAdmitted sh k ∧ sh.group.profile = p ∧ sh.me = j ∧ ∀ s ∈ k.«seal», s.drawn.val = 0 := by
  obtain ⟨sk, ls, -, -, hA, -⟩ := importable
  have lr : (skDecode ml65 sk).rho.length = 32 := by simp [skDecode, Fips204.part, ls]
  have zero : ∀ n, Mldsa.AllRed (List.replicate n (Array.repeat 256#usize 0#u32)) n := fun n =>
    ⟨by simp, fun i hi c _ => by
      rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate, Array.repeat_val, SeedEngine.Proof.Residue.replicate_zero rfl]; decide⟩
  let holders := Array.repeat 64#usize 0#u8
  obtain ⟨o, -, ho⟩ := spec_imp_exists (group_new_spec p holders holders (.from (unbytes (skDecode ml65 sk).rho) (by simpa using lr))
    (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (by rw [Array.repeat_val]; exact zero 6))
  cases o with
  | none => simp only [Array.from_val, bytes_unbytes] at ho; rw [ho] at hA; cases hA
  | some g =>
    obtain ⟨hg, rfl, e, -⟩ := ho
    obtain ⟨a, b, c, -, -, w⟩ := Keys.sizes h
    obtain ⟨k, hk, et, em, on, z⟩ := either ⟨g.profile.n, g.profile.f, holders, .Aes, g.profile.slots⟩
      ⟨h.f_le.1, a, b, h.holders.2.2, c, h.slots_le.2, by have := h.slots; dsimp only; omega⟩ j hj g.profile.sealed
    have := Nat.mul_le_mul b w
    have red : ∀ n, RedF (List.replicate n seed_engine.fq.F.ZERO) := fun n x hx => List.eq_of_mem_replicate hx ▸ SeedEngine.Proof.isF_zero.1
    let sh : key.Share := ⟨g, j, copies 5 (Array.repeat 256#usize 0#u32) (by omega), copies 6 (Array.repeat 256#usize 0#u32) (by omega),
      copies 256 .ZERO (by omega), copies (allWords g.profile) .ZERO (by omega), copies (256 * g.profile.n.val) .ZERO (by omega),
      copies (g.profile.n.val * allWords g.profile) .ZERO (by omega), copies (256 * g.profile.n.val) .ZERO (by omega),
      Array.repeat 32#usize 0#u8, .Run, Array.repeat 64#usize 0#u8⟩
    refine ⟨{ sh with setup := .from (unbytes (boundOf sh (Seal.delta k))) (by simp [boundOf, digest, Mldsa.read]) }, k,
      ⟨hg, hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hk,
      ⟨⟨by rw [et]; exact ⟨rfl, rfl, rfl⟩, by rw [et, e], em, on⟩, by rw [Array.from_val, bytes_unbytes]; rfl⟩, rfl, rfl, z⟩
    all_goals simp only [sh, copies_val, List.length_replicate, zero, red, and_self]

end Refine.NunatakCores.Witness
