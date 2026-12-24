import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LinkK1Front
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem k1_first_source (x : link.Link) (rosters : Std.Array Committee 2#usize) (count : Usize)
    (L1 : Line) (a : Option Answer) (hh : x.line.host.isSome) (hf : Line.fresh x.line 0 = (a, L1))
    (ha : ∀ y, a ≠ some (.fresh (some y))) :
    k1_data x rosters count ⦃ r => r = (.Err .Source, { x with line := L1 }) ⦄ := by
  have hs : link.line.Line.fresh x.line hash.FOR_KEM ⦃ r => r.1 = .Err .Source ∧ r.2 = L1 ⦄ := by
    rw [line_fresh_err (pu := hash.FOR_KEM) x.line L1 a hh (by rw [for_kem]; exact hf) ha]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  unfold k1_data encapsulate_fresh
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with hs as ⟨r, l1, hr⟩
  obtain ⟨rr, ll⟩ := r
  simp only at l1 hr
  subst l1 hr
  step*
  subst x_post
  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok,
    core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch]
  step*

theorem k1_first_t9 (hG : G.Ok) {t : MoulinMajority.Task G} (hnp : NewPoints t) (x : link.Link) (hc : QuorumIs x.quorum.val t)
    (hs : Small t) (hp : x.place.val < (allParties t).length)
    (rosters : Std.Array Committee 2#usize) (count : Usize) (L1 : Line) (y1 : Bytes) (hh : x.line.host.isSome)
    (hf : Line.fresh x.line 0 = (some (.fresh (some y1)), L1))
    (keyAt : ℕ → Bytes) (hk : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s ⦃ k => bytes k.val = keyAt q ⦄)
    (hn : 32 * (madePlaces t x.place.val).length ≤ 2 ^ 25)
    (hlen : ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).map (·.1.length)).sum ≤ Usize.max ∧
      32 * (madePlaces t x.place.val).length ≤ Usize.max)
    (hbad : ¬ ∀ q ∈ madePlaces t x.place.val, X.valid (keyAt q)) :
    k1_data x rosters count ⦃ r => r = (.Err (.Failed .KemInput), { x with line := L1 }) ⦄ := by
  have hs1 : link.line.Line.fresh x.line hash.FOR_KEM ⦃ r => r.1 = .Ok (hash.opened 136#usize (X.calls.g (label "source") y1)) ∧
      r.2 = L1 ⦄ := by
    rw [line_fresh_ok (pu := hash.FOR_KEM) x.line L1 y1 hh (by rw [for_kem]; exact hf)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  unfold k1_data encapsulate_fresh
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with hs1 as ⟨r, l1, hr⟩
  obtain ⟨rr, ll⟩ := r
  simp only at l1 hr
  subst l1 hr
  step*
  subst x_post
  simp only
  step as ⟨r1, hr1⟩
  step as ⟨r2, hr2⟩
  have hk' : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then r2 else r1) s ⦃ k => bytes k.val = keyAt q ⦄ := by
    intro q hq s hs'
    have := hk q hq s hs'
    simpa [hr1, hr2] using this
  step with greet_encapsulate_spec hG hnp hc hs x.place hp r1 r2 keyAt hk' _ _ 0
    (source_reads y1) (by simpa using hn) (by simpa using hlen) as ⟨res, hres⟩
  obtain ⟨res1, res2⟩ := res
  obtain ⟨-, hres2⟩ := hres
  have hne : ((madePlaces t x.place.val).takeWhile fun q => X.valid (keyAt q)).length ≠ (madePlaces t x.place.val).length := by
    intro e
    apply hbad
    intro q hq
    have e2 := (List.takeWhile_prefix (fun q => X.valid (keyAt q)) (l := madePlaces t x.place.val)).eq_of_length e
    rw [← e2] at hq
    exact List.mem_takeWhile_imp (p := fun q => X.valid (keyAt q)) hq
  rw [if_neg hne] at hres2
  simp only at hres2
  subst hres2
  step*

theorem fresh_host {pu : ℕ} (l : Line) (h : l.host.isSome) : (Line.fresh l pu).2.host.isSome := by
  unfold Line.fresh Line.onHost
  split_ifs
  · exact h
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · rcases hh : l.host with _ | h'
      · simp [hh] at h
      · simp
    · simp only
      split_ifs <;> exact h

theorem k1_data_ok (hG : G.Ok) {t : MoulinMajority.Task G} (hnp : NewPoints t) (x : link.Link) (hc : QuorumIs x.quorum.val t)
    (hs : Small t) (hp : x.place.val < (allParties t).length)
    (rosters : Std.Array Committee 2#usize) (count : Usize) (hcount : 1 ≤ count.val) (hcount' : count.val < Usize.max) (L1 L2 : Line) (y1 y2 : Bytes)
    (hh : x.line.host.isSome)
    (hf1 : Line.fresh x.line 0 = (some (.fresh (some y1)), L1))
    (hf2 : Line.fresh L1 1 = (some (.fresh (some y2)), L2))
    (keyAt : ℕ → Bytes) (hk : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s ⦃ k => bytes k.val = keyAt q ⦄)
    (hn : 32 * (madePlaces t x.place.val).length ≤ 2 ^ 25)
    (hlen : ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).map (·.1.length)).sum ≤ Usize.max ∧
      32 * (madePlaces t x.place.val).length ≤ Usize.max)
    (hgood : ∀ q ∈ madePlaces t x.place.val, X.valid (keyAt q)) :
    k1_data x rosters count ⦃ r => ∃ sent secrets data, r.1 = .Ok (sent, secrets, data) ∧
      r.2 = { x with line := L2 } ∧
      bytes sent.val = (capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).flatMap (·.1) ∧
      bytes secrets.val = (capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).flatMap (fun y => List.ofFn y.2) ∧
      data.val.map (fun v => bytes v.val) = (X.toTables.source y2).read 0 64 :: List.replicate (count.val - 1)
        ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).flatMap (·.1)) ⦄ := by
  have hs1 : link.line.Line.fresh x.line hash.FOR_KEM ⦃ r => r.1 = .Ok (hash.opened 136#usize (X.calls.g (label "source") y1)) ∧
      r.2 = L1 ⦄ := by
    rw [line_fresh_ok (pu := hash.FOR_KEM) x.line L1 y1 hh (by rw [for_kem]; exact hf1)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have hh1 : L1.host.isSome := by have := fresh_host (pu := 0) x.line hh; rw [hf1] at this; exact this
  have hs2 : link.line.Line.fresh L1 hash.FOR_NONCE ⦃ r => r.1 = .Ok (hash.opened 136#usize (X.calls.g (label "source") y2)) ∧
      r.2 = L2 ⦄ := by
    rw [line_fresh_ok (pu := hash.FOR_NONCE) L1 L2 y2 hh1 (by rw [for_nonce]; exact hf2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  unfold k1_data encapsulate_fresh
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with hs1 as ⟨r, l1, hr⟩
  obtain ⟨rr, ll⟩ := r
  simp only at l1 hr
  subst l1 hr
  step*
  subst x_post
  simp only
  step as ⟨r1, hr1⟩
  step as ⟨r2, hr2⟩
  have hk' : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then r2 else r1) s ⦃ k => bytes k.val = keyAt q ⦄ := by
    intro q hq s hs'
    have := hk q hq s hs'
    simpa [hr1, hr2] using this
  step with greet_encapsulate_spec hG hnp hc hs x.place hp r1 r2 keyAt hk' _ _ 0
    (source_reads y1) (by simpa using hn) (by simpa using hlen) as ⟨res, hres⟩
  obtain ⟨res1, res2⟩ := res
  obtain ⟨-, hres2⟩ := hres
  have heq : ((madePlaces t x.place.val).takeWhile fun q => X.valid (keyAt q)).length = (madePlaces t x.place.val).length := by
    rw [List.takeWhile_eq_self_iff.2 (fun q hq => hgood q hq)]
  rw [if_pos heq] at hres2
  obtain ⟨caps, secs, hres1, hcaps, hsecs⟩ := hres2
  simp only at hres1
  subst hres1
  step*
  rename_i hcv
  rw [cf_post] at hcv
  injection hcv with hcv
  subst hcv
  try dsimp only
  step with hs2 as ⟨r, l2, hr⟩
  subst_vars
  step*
  try (rename_i hv; rw [cf1_post] at hv; injection hv with hv; subst hv)
  step with prep_nonce_spec _ _ (source_reads y2) as ⟨nn, st, hnn⟩
  have hwc : (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) count).val = [] := rfl
  step as ⟨d1, hd1⟩
  step with k1_data_loop_spec caps count hcount d1 (by rw [hd1, hwc]; simp; omega) as ⟨d2, hd2⟩
  refine ⟨caps, secs, d2, rfl, hcaps, hsecs, ?_⟩
  have e : d2.val.map (fun v => bytes v.val) = (d2.val.map (·.val)).map bytes := by simp [List.map_map]
  rw [e, hd2, hd1, hwc]
  simp [hnn, hcaps, List.map_replicate]

theorem k1_data_second_source (hG : G.Ok) {t : MoulinMajority.Task G} (hnp : NewPoints t) (x : link.Link) (hc : QuorumIs x.quorum.val t)
    (hs : Small t) (hp : x.place.val < (allParties t).length)
    (rosters : Std.Array Committee 2#usize) (count : Usize) (L1 L2 : Line) (y1 : Bytes) (a : Option Answer)
    (hh : x.line.host.isSome)
    (hf1 : Line.fresh x.line 0 = (some (.fresh (some y1)), L1))
    (hf2 : Line.fresh L1 1 = (a, L2)) (ha : ∀ y, a ≠ some (.fresh (some y)))
    (keyAt : ℕ → Bytes) (hk : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s ⦃ k => bytes k.val = keyAt q ⦄)
    (hn : 32 * (madePlaces t x.place.val).length ≤ 2 ^ 25)
    (hlen : ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces t x.place.val)).map (·.1.length)).sum ≤ Usize.max ∧
      32 * (madePlaces t x.place.val).length ≤ Usize.max)
    (hgood : ∀ q ∈ madePlaces t x.place.val, X.valid (keyAt q)) :
    k1_data x rosters count ⦃ r => r = (.Err .Source, { x with line := L2 }) ⦄ := by
  have hs1 : link.line.Line.fresh x.line hash.FOR_KEM ⦃ r => r.1 = .Ok (hash.opened 136#usize (X.calls.g (label "source") y1)) ∧
      r.2 = L1 ⦄ := by
    rw [line_fresh_ok (pu := hash.FOR_KEM) x.line L1 y1 hh (by rw [for_kem]; exact hf1)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have hh1 : L1.host.isSome := by have := fresh_host (pu := 0) x.line hh; rw [hf1] at this; exact this
  have hs2 : link.line.Line.fresh L1 hash.FOR_NONCE ⦃ r => r.1 = .Err .Source ∧ r.2 = L2 ⦄ := by
    rw [line_fresh_err (pu := hash.FOR_NONCE) L1 L2 a hh1 (by rw [for_nonce]; exact hf2) ha]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  unfold k1_data encapsulate_fresh
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with hs1 as ⟨r, l1, hr⟩
  obtain ⟨rr, ll⟩ := r
  simp only at l1 hr
  subst l1 hr
  step*
  subst x_post
  simp only
  step as ⟨r1, hr1⟩
  step as ⟨r2, hr2⟩
  have hk' : ∀ q ∈ madePlaces t x.place.val, ∀ s : U8,
      s.val = G.point ((allParties t).getD q ((allParties t)[x.place.val])) →
      Committee.key (if t.partyList.length ≤ q then r2 else r1) s ⦃ k => bytes k.val = keyAt q ⦄ := by
    intro q hq s hs'
    have := hk q hq s hs'
    simpa [hr1, hr2] using this
  step with greet_encapsulate_spec hG hnp hc hs x.place hp r1 r2 keyAt hk' _ _ 0
    (source_reads y1) (by simpa using hn) (by simpa using hlen) as ⟨res, hres⟩
  obtain ⟨res1, res2⟩ := res
  obtain ⟨-, hres2⟩ := hres
  have heq : ((madePlaces t x.place.val).takeWhile fun q => X.valid (keyAt q)).length = (madePlaces t x.place.val).length := by
    rw [List.takeWhile_eq_self_iff.2 (fun q hq => hgood q hq)]
  rw [if_pos heq] at hres2
  obtain ⟨caps, secs, hres1, hcaps, hsecs⟩ := hres2
  simp only at hres1
  subst hres1
  step*
  rename_i hcv
  rw [cf_post] at hcv
  injection hcv with hcv
  subst hcv
  try dsimp only
  step with hs2 as ⟨r, l2, hr⟩
  subst_vars
  step*
end Refine.MoulinMajorityFull
