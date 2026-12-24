import Refine.Serac.Proof.Dealer.Calls
/-! # A holder takes its string -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK bodyOf Untorn)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

theorem group_bytes : key.GROUP_BYTES ⦃ r => r.val = 4645 ⦄ := by
  unfold key.GROUP_BYTES
  have : key.POLY.val = 736 := by simp [key.POLY]
  have := @usize_big
  step*
theorem pieces (l : List U8) (h : 4645 < l.length) : l = l.take 4645 ++ [l[4645]!] ++ l.drop 4646 := by
  rw [getElem!_pos l _ h, ← List.take_succ_eq_append_getElem h, List.take_append_drop]
theorem at_eq (l : List U8) (h : 4645 < l.length) : ((bytes l)[4645]!).val = (l[4645]!).val := by
  rw [getElem!_pos (bytes l) 4645 (by simp; omega), getElem!_pos l 4645 h]; simp [bytes]
theorem names_take (b : Bytes) : NamesRow (b.take 4645) ↔ NamesRow b := by simp [NamesRow, List.take_take]
theorem names_group {g : Group} (h : FitGroup g) : NamesRow (groupBytes g) :=
  ⟨_, h.row, by simp [groupBytes, List.append_assoc, profileBytes_length]⟩
theorem fit_kid {g : Group} (h : FitGroup g) (kid : Array U8 64#usize) : FitGroup { g with kid } := ⟨h.row, h.t, h.pk, h.tr, h.matrix, h.spare⟩
/-- A string that brings a share begins with its group under the salt, and ends with its vectors. -/
theorem brought {k keys b} {sh : Share} (h : Brings k keys b sh) : ∃ salt, Begins b { sh.group with kid := salt } ∧
    NamesCaller k keys b { sh.group with kid := salt } ∧ sh.me = keys.me ∧ vectors sh = b.drop 4646 := by
  obtain ⟨fit, -, salt, n, e⟩ := h
  have fg := fit_kid fit.group salt
  have lg := groupBytes_length fg
  have me : sh.me.val < 256 := by have := fit.me; have := fit.group.row.sizes; omega
  refine ⟨salt, ⟨by rw [e]; simp [dealtString, lg], fg, by rw [e, dealtString, List.append_assoc, List.take_left' lg]⟩, n,
    UScalar.eq_of_val_eq ?_, by rw [e, dealtString, List.drop_left' (by simp [lg])]⟩
  rw [← n.2.2.2, e, dealtString, List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_right lg.le, lg]
  simp [le, Fin.ofNat, Nat.mod_eq_of_lt me]

theorem kid_spec (d) (g : Slice U8) : dealer.kid d g ⦃ r => bytes r.val = digest "serac/dealt" (bytes d.val ++ bytes g.val) ⦄ := by
  unfold dealer.kid
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec "serac/dealt" _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr]; simp [joined, parts, Array.make]
theorem meets_eq (W : Words64) (k : dealer.Known) (keys) (few : NunatakCores.FewKeys k.kems.deref) :
    dealer.Known.meets k keys = ok (decide (Meets k keys)) := by
  unfold dealer.Known.meets Meets
  split
  · simp_all
  rcases e : k.setup with _ | v <;> simp_all [NunatakCores.Proof.recorded_eq W _ _ few]
theorem takesString : TakesString := by
  refine fun W => ⟨kid_spec, ?_⟩
  intro k kids keys dealt fresh
  dsimp only
  intro hkeys few
  have big := umax W
  unfold dealer.take
  refine whole_cut _ (by constructor <;> decide) dealt _ _ _ (fun c => (spec_ok _).2 (by rw [if_pos (show ¬ Untorn _ _ from c)]))
    fun len u c hlen hu => ?_
  simp only [if_neg (not_not.2 (show Untorn _ _ from c)), show bodyOf (bytes dealt.val) = bytes u.val from hu.symm]
  clear hu c dealt
  rename' u => dealt
  step with group_bytes as ⟨i1, e1⟩
  split
  · have c : ¬ 4645 < (bytes dealt.val).length := by rw [bytes_length]; scalar_tac
    refine (spec_ok _).2 ⟨?_, .inr fun ⟨sh, h, _⟩ => let ⟨_, b, _⟩ := brought h; c b.1⟩
    rw [if_neg (by rintro (h | ⟨g, h, -⟩) <;> exact c h.1), if_neg fun ⟨_, g, h⟩ => c h.1, if_neg fun ⟨sh, h⟩ => let ⟨_, b, _⟩ := brought h; c b.1]
  have hl : 4645 < dealt.val.length := by scalar_tac
  have hl' : 4645 < (bytes dealt.val).length := by rwa [bytes_length]
  step with group_bytes as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨s0, _, _⟩
  simp only [ct.open_slice, bind_tc_ok]
  step with group_bytes as ⟨i4, e4⟩
  step as ⟨s, hs, ls⟩
  have hs : s.val = dealt.val.take 4645 := by rw [hs, e4]; simp [List.slice]
  have eb : bytes s.val = (bytes dealt.val).take 4645 := by rw [hs, bytes_take]
  step with group_decode_spec W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    obtain ⟨h1, h2⟩ := hr
    have no : ∀ g, ¬ Begins (bytes dealt.val) g := fun g h => h2 ⟨g, h.2.1, h.2.2.trans eb.symm⟩
    refine ⟨?_, .inr fun ⟨sh, h, _⟩ => let ⟨_, b, _⟩ := brought h; no _ b⟩
    rw [h1, eb, names_take, if_neg (c := _ ∧ ∃ g, Begins _ g) fun ⟨_, g, h⟩ => no g h,
      if_neg (c := ∃ sh, Brings k keys _ sh) fun ⟨sh, h⟩ => let ⟨_, b, _⟩ := brought h; no _ b]
    refine if_congr ⟨fun c => .inl ⟨hl', c.2⟩, ?_⟩ rfl rfl
    rintro (c | ⟨g, c, -⟩)
    exacts [⟨by simp [hs]; omega, c.2⟩, (no g c).elim]
  | Ok g =>
    obtain ⟨fg, eg⟩ := hr
    have bg : Begins (bytes dealt.val) g := ⟨hl', fg, eg.trans eb⟩
    have one {g'} (h : Begins (bytes dealt.val) g') : g' = g := group_inj W h.2.1 fg (h.2.2.trans bg.2.2.symm)
    have refuse (c : ¬ NamesCaller k keys (bytes dealt.val) g) {Old : Prop} {d : Decidable _} {d' : Decidable _} {rest : Abort} :
        Abort.Order = (@ite _ (4645 < (bytes dealt.val).length ∧ ¬ NamesRow (bytes dealt.val) ∨ ∃ g, Begins (bytes dealt.val) g ∧
          ¬ NamesCaller k keys (bytes dealt.val) g) d .Order (@ite _ (Old ∧ ∃ g, Begins (bytes dealt.val) g) d' .Used rest)) ∧
          (Old ∨ ¬ ∃ sh, Brings k keys (bytes dealt.val) sh ∧ Suits sh keys ∧ keys.tag.digest.val = []) :=
      ⟨(if_pos (.inr ⟨g, bg, c⟩)).symm, .inr fun ⟨sh, h, _⟩ => let ⟨_, b, n, _⟩ := brought h; c (one b ▸ n)⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
    step with profileEq_spec g.profile k.profile as ⟨b, hb⟩
    apply WP.spec_bind (Pₘ := fun c : Bool => (c = true ↔ g.profile = k.profile ∧ Meets k keys))
    · split <;> simp_all [meets_eq W k keys few]
    intro same hsame
    split
    swap
    · exact (spec_ok _).2 (refuse fun c => ‹¬ same = true› (hsame.2 ⟨c.1, c.2.1⟩))
    obtain ⟨c1, c2⟩ := hsame.1 ‹_›
    rw [array_ne, bind_tc_ok]
    split
    · rename_i other
      exact (spec_ok _).2 (refuse fun c => of_decide_eq_true other c.2.2.1)
    rename_i among
    replace among : g.holders = keys.terms.holders := by simpa using among
    step with group_bytes as ⟨i5, e5⟩
    step as ⟨y, hy⟩
    have hy : (UScalar.cast .Usize y).val = ((bytes dealt.val)[4645]!).val := by
      rw [at_eq _ hl, getElem!_pos dealt.val _ hl, hy]; simp [e5]
    split
    · exact (spec_ok _).2 (refuse fun c => bne_iff_ne.1 ‹(_ != keys.me) = true› (UScalar.eq_of_val_eq (hy.trans c.2.2.2)))
    have c3 : ((bytes dealt.val)[4645]!).val = keys.me.val := by
      by_contra c; exact ‹¬ (_ != keys.me) = true› (bne_iff_ne.2 fun e => c (by rw [← hy, e]))
    have names : NamesCaller k keys (bytes dealt.val) g := ⟨c1, c2, among, c3⟩
    have fine : ¬ (4645 < (bytes dealt.val).length ∧ ¬ NamesRow (bytes dealt.val) ∨ ∃ g, Begins (bytes dealt.val) g ∧
        ¬ NamesCaller k keys (bytes dealt.val) g) := by
      rintro (c | ⟨g', b', c⟩)
      · exact c.2 ((names_take _).1 (bg.2.2 ▸ names_group fg))
      · exact c (one b' ▸ names)
    step with group_bytes as ⟨i8, e8⟩
    step as ⟨s3, hs3, _⟩
    have hs3 : s3.val = dealt.val.take 4645 := by rw [hs3, e8]; simp [List.slice]
    step with kid_spec k.dealer s3 as ⟨kid, hk⟩
    have hk : bytes kid.val = dealtKid k (bytes dealt.val) := by
      rw [hk, dealtKid, hs3, bytes_take]
    have old : dealtKid k (bytes dealt.val) ∈ kids.val.map (bytes ·.val) ↔ kid ∈ kids.val := by
      rw [← hk, List.mem_map]
      exact ⟨fun ⟨a, ha, e⟩ => Aeneas.Std.Array.ext _ _ (bytes_injective e) ▸ ha, fun h => ⟨kid, h, rfl⟩⟩
    rw [contains_eq _ (fun a b => array_eq a b), bind_tc_ok]
    split
    · rename_i c
      have o := old.2 (by simpa using c)
      exact (spec_ok _).2 ⟨(if_pos ⟨o, g, bg⟩).symm, .inl o⟩
    rename_i c
    have fresh' : dealtKid k (bytes dealt.val) ∉ kids.val.map (bytes ·.val) := fun o => c (by simpa using old.1 o)
    step with group_bytes as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨v, hv, _⟩
    have hv : v.val = dealt.val.drop 4646 := by rw [hv, show i10.val = 4646 by omega]
    step with of_vectors_spec W { g with kid } keys.me v (fit_kid fg kid) as ⟨r, hr⟩
    cases r with
    | Ok sh =>
      obtain ⟨s1, s2, s3, s4, -⟩ := hr
      simp only [bind_tc_ok]
      have brings (own o d) : Brings k keys (bytes dealt.val) { sh with own, origin := o, keys := d } := by
        refine ⟨FitShare.with' s1 _ _ _, by simp only [s2, hk], g.kid, by simp only [s2]; exact names, ?_⟩
        have c := congrArg bytes (pieces dealt.val hl)
        simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at c
        show _ = groupBytes { sh.group with kid := g.kid } ++ le 1 sh.me.val ++ vectors sh
        rw [s2, s3, s4, hv, ← c3, at_eq _ hl]
        exact c.trans (by rw [← hs, ← eg])
      step with names_spec sh keys as ⟨n, hn⟩
      split
      · obtain ⟨su, plain⟩ := hn.1 ‹_›
        replace hkeys := hkeys.resolve_right (not_not.2 plain)
        step with draw_own_spec W sh fresh s1 as ⟨sh', d1, d2⟩
        step with digest_either W keys hkeys as ⟨z, hz⟩
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_slice, bind_tc_ok]
        step with bind_spec W sh' (.Dealt k.dealer) z.val.to_slice (d1 ▸ FitShare.with' s1 _ _ _) as ⟨u, u1, u2⟩
        rw [to_slice_val, hz] at u2
        refine ⟨by rw [u1, d1]; exact brings .., fresh', plain, ⟨by rw [u1, d1]; exact su, u2⟩, by rw [u1], by rw [u1, d1]; exact d2⟩
      · refine (spec_ok _).2 ⟨by rw [if_neg fun c => fresh' c.1, if_pos ⟨_, brings sh.own sh.origin sh.keys⟩], .inr fun ⟨u, h, su, plain⟩ => ?_⟩
        obtain ⟨salt, b', -, m, -⟩ := brought h
        have eu : u.group = sh.group := by rw [s2, ← one b', ← Aeneas.Std.Array.ext _ _ (bytes_injective (h.2.1.trans hk.symm))]
        exact ‹¬ n = true› (hn.2 ⟨⟨eu ▸ su.1, eu ▸ su.2.1, eu ▸ su.2.2.1, s3.symm, eu ▸ su.2.2.2.2⟩, plain⟩)
    | Err e =>
      simp only [bind_tc_ok, Take.passed_on, spec_ok]
      have no : ¬ ∃ sh, Brings k keys (bytes dealt.val) sh := fun ⟨sh, h⟩ => by
        obtain ⟨salt, b', -, m, w⟩ := brought h
        refine hr.2 ⟨sh, h.1, ?_, m, by rw [w, hv, bytes_drop]⟩
        rw [← one b', ← Aeneas.Std.Array.ext _ _ (bytes_injective (h.2.1.trans hk.symm))]
      exact ⟨by rw [hr.1, if_neg fun c => fresh' c.1, if_neg no], .inr fun ⟨sh, h, _⟩ => no ⟨sh, h⟩⟩

end Refine.Serac.Proof.Dealer
