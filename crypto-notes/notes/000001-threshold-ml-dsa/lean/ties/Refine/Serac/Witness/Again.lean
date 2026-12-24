import Refine.Serac.Proof.Dealer.Handed
import Refine.Serac.Proof.Dealer.Holds
import Refine.Serac.Witness.Keys
/-! # A string can be taken, and it passes when it comes again -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Refine.Serac.Proof Refine.Serac.Proof.Dealer Classical
open serac.key (Group Share)
open serac.profile (Profile)
open Refine.NunatakCores (bodyOf Untorn)
open Common (Bytes)

theorem body_ended (l : String) (x : Bytes) : bodyOf (ended l x) = x := by
  simp [bodyOf, ended, digest, Mldsa.read]
/-- A share whose kid is the digest of d and of 4,645 bytes x, with any origin, on which holds passes. -/
theorem passes_on (W : Words64) (p : Profile) (h : Row p) (j : Usize) (hj : j.val < N p) (d : Array U8 64#usize) (o : seed_engine.keys.Origin)
    (x : Group → Bytes) (hx : ∀ g, FitGroup g → (x g).length = 4645) :
    ∃ (g : Group) (sh : Share) (k : seed_engine.keys.Keys) (s : Slice U8), FitGroup g ∧ FitShare sh ∧ Either k ∧ (∃ kems, NunatakCores.FewKeys kems ∧ NunatakCores.OnRecord k none kems) ∧ sh.group = { g with kid := sh.group.kid } ∧ sh.group.profile = p ∧ sh.me = j ∧ sh.origin = o ∧
      bytes sh.group.kid.val = digest "serac/dealt" (bytes d.val ++ x g) ∧ HasAdmitted sh k ∧
      bytes s.val = ended "serac/string" (x g ++ le 1 sh.me.val ++ vectors sh) ∧ dealer.holds.holds d sh k s = ok true := by
  obtain ⟨s0, k, kems, f0, hk, ⟨suits, -⟩, rfl, rfl, -, listed⟩ := recorded p h j hj
  let kid : Array U8 64#usize := .from (unbytes (digest "serac/dealt" (bytes d.val ++ x s0.group))) (by simp [digest, Mldsa.read])
  let s1 : Share := { s0 with group := { s0.group with kid := kid }, origin := o }
  let s2 : Share := { s1 with keys := .from (unbytes (boundOf s1 (Seal.delta k))) (by simp [boundOf, digest, Mldsa.read]) }
  have f2 : FitShare s2 := ⟨fit_kid f0.group kid, f0.me, f0.s1, f0.s2, f0.ring, f0.gamma, f0.tag, f0.tags, f0.sigmas⟩
  have adm : HasAdmitted s2 k := ⟨suits, by simp only [s2, Array.from_val, bytes_unbytes]; rfl⟩
  have lv := vectors_length f2
  have lb := vectorBytes_le f2.group.row
  have lx := hx _ f0.group
  let b := x s0.group ++ le 1 s2.me.val ++ vectors s2
  have big := NunatakCores.Proof.Keys.umax W
  have len : (ended "serac/string" b).length ≤ Usize.max := by
    simp only [ended, b, List.length_append, lx, lv, le_length, digest, Mldsa.read, List.length_ofFn, big]; omega
  let s : Slice U8 := .from (unbytes (ended "serac/string" b)) (by simpa using len)
  have es : bytes s.val = ended "serac/string" b := by simp [s]
  have ek : bytes s2.group.kid.val = digest "serac/dealt" (bytes d.val ++ x s0.group) := by simp [s2, s1, kid]
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((holdsString W).1 d s2 k s f2).1 hk)
  refine ⟨s0.group, s2, k, s, f0.group, f2, hk, ⟨kems, listed⟩, rfl, rfl, rfl, rfl, ek, adm, es, ?_⟩
  rw [er, hr.2 ⟨by rw [Untorn, es, body_ended], adm, ?_⟩]
  rw [es, body_ended]
  refine ⟨?_, ?_⟩
  · rw [ek]; simp only [b, List.append_assoc]; rw [List.take_left' lx]
  · simp only [b, List.append_assoc]; rw [List.drop_left' lx]

/-- **A string is taken, and holds and matched pass on the share that it gave.** Control: both fail on the empty string. -/
theorem again (W : Words64) (p : Profile) (h : Row p) (plain : p.sealed = false) (j : Usize) (hj : j.val < N p) (d : Array U8 64#usize) (fresh) :
    ∃ (known : dealer.Known) (k : seed_engine.keys.Keys) (s : Slice U8) (sh : Share), known.dealer = d ∧ known.profile = p ∧ k.me = j ∧
      dealer.take known (.from [] (by simp)) k s fresh = ok (.Ok sh) ∧ dealer.holds.holds d sh k s = ok true ∧
      dealer.holds.holds d sh k (.from [] (by simp)) = ok false ∧ ∃ x, dealer.handed.handed sh = ok x ∧
      dealer.handed.matched d s j x.val.to_slice = ok true ∧ dealer.handed.matched d (.from [] (by simp)) j x.val.to_slice = ok false := by
  obtain ⟨g, s2, k, s, fg, f, hk, ⟨kems, few, on⟩, eg, ep, em, -, ek, adm, es, -⟩ := passes_on W p h j hj d .Run groupBytes (fun g hg => groupBytes_length hg)
  let known : dealer.Known := ⟨p, ⟨kems⟩, none, d⟩
  have listed : known.kems.deref = kems := Slice.ext _ _ (deref_val _)
  have lg := groupBytes_length fg
  have back : { s2.group with kid := g.kid } = g := by rw [eg]
  have eb : bodyOf (bytes s.val) = groupBytes g ++ le 1 s2.me.val ++ vectors s2 := by rw [es, body_ended]
  have me : s2.me.val < 256 := by have := f.me; have := f.group.row.sizes; omega
  have B : Brings known k (bodyOf (bytes s.val)) s2 := by
    refine ⟨f, ?_, g.kid, ⟨?_, ⟨plain, listed ▸ on⟩, ?_, ?_⟩, ?_⟩
    · rw [ek, dealtKid, eb, List.append_assoc, List.take_left' lg]
    · exact ep
    · rw [back, adm.1.2.1, eg]
    · rw [eb, adm.1.2.2.2.1, List.append_assoc, getElem!_pos _ _ (by simp [lg]), List.getElem_append_right (by omega)]
      simp [lg, le, Nat.mod_eq_of_lt me]
    · rw [back, eb, dealtString]
  have T := (takesString W).2 known (.from [] (by simp)) k s fresh (.inl hk) (listed ▸ few)
  obtain ⟨r, er, hr⟩ := spec_imp_exists T
  have U : Untorn "serac/string" (bytes s.val) := by rw [Untorn, es, body_ended]
  rw [if_neg (not_not.2 U)] at hr
  cases r with
  | Err e => exact absurd hr.2 (by simp only [not_or, not_not]; exact ⟨by simp, s2, B, adm.1, hk.fit.tag.1⟩)
  | Ok sh =>
    obtain ⟨br, -, -, ad, -⟩ := hr
    obtain ⟨r, e2, h2⟩ := spec_imp_exists (((holdsString W).1 d sh k s br.1).1 hk)
    obtain ⟨r', e3, h3⟩ := spec_imp_exists (((holdsString W).1 d sh k (.from [] (by simp)) br.1).1 hk)
    have R := (holdsString W).2.1 known k _ sh br
    have torn : ¬ Untorn "serac/string" (bytes (Slice.from [] (by simp) : Slice U8).val) := fun c => by
      simpa [Untorn, ended, digest, Mldsa.read] using congrArg List.length c
    have ej : sh.me = j := ad.1.2.2.2.1.symm.trans (adm.1.2.2.2.1.trans em)
    obtain ⟨x, e4, h4⟩ := spec_imp_exists (handed_spec W sh br.1)
    obtain ⟨y, e5, h5⟩ := spec_imp_exists (matched_spec W d s j x.val.to_slice)
    obtain ⟨z, e6, h6⟩ := spec_imp_exists (matched_spec W d (.from [] (by simp)) j x.val.to_slice)
    refine ⟨known, k, s, sh, rfl, rfl, adm.1.2.2.2.1.trans em, er, by rw [e2, h2.2 ⟨U, ad, R⟩],
      by rw [e3, (Bool.eq_false_iff (b := r')).2 fun c => torn (h3.1 c).1], x, e4, ?_, by rw [e6, (Bool.eq_false_iff (b := z)).2 fun c => torn (h6.1 c).1]⟩
    rw [e5, h5.2 ⟨U, by rw [to_slice_val, h4, ← ej]; exact (handsDigest W).2.2.1 d _ sh br.1 R⟩]

end Refine.Serac.Witness
