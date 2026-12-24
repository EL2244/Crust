import Refine.GyreHelped.Proof.RunParts
/-! # An honest run ends as the model's attempt -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

attribute [-simp] List.ofFn_succ

theorem completes : Completes := by
  intro O P s e K c1 cσ xi u D msg x signer a A y w1 ct c v σ ht hs1 hs2 hm1 hm2 _ ⟨nd, hT, _⟩ hd hmu hch he hpsi hj hsum
  obtain ⟨⟨n, S, d, sh⟩, mu, chain, e0, psi0⟩ := x
  dsimp only at nd hT hd hmu hch he hpsi hj hsum
  subst hmu hch he hpsi
  have hN := P.signers
  have hq : P.N < q := by unfold q; omega
  have card : #S.toFinset = P.T := (List.toFinset_card_of_nodup nd).trans hT
  obtain ⟨sxi, sx, sE, sm, stag⟩ := flat_inj hsum
  simp only [total, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at sxi sx sE sm stag
  set E := Layer.packE (digits D w1) with hE
  have high : Layer.highOfPacked d E = w1 := by rw [highOfPacked_mod hd, hE, Layer.highOfPacked_packE]
  have hc : Wrapped.chal H (P.mu msg) w1 = c := rfl
  have pads (z : Bytes) (k : ℕ) : ∑ j ∈ S.toFinset, (signer j).key.pad O S z k = 0 :=
    pad_sum (fun j h => (hj j h).1) (fun j h => (hj j h).2.2.2.1) z k
  have held (j) (h : j ∈ S) := (hj j h).2.2.2.2.1
  have aS (j) (h : j ∈ S) : (a j).S = S := (hj j h).2.2.2.2.2.1
  have ad (j) (h : j ∈ S) : (a j).d = d := (hj j h).2.2.2.2.2.2
  have mem {j} (h : j ∈ S.toFinset) : j ∈ S := List.mem_toFinset.1 h
  have keyed (j) (h : j ∈ S) : (signer j).key.share = Witness.keyOf lock P.T A s K c1 cσ j := (hj j h).2.2.1
  let s1 (j) := ((signer j).round1 O msg (request1 (n, msg))).2
  have held1 (j) (h : j ∈ S) : (s1 j).held[(s1 j).place n]? = some (a j, .first msg) ∧ (s1 j).key = (signer j).key := by
    simp only [s1, round1_eq (held j h)]; exact ⟨held_set (held j h) _, trivial⟩
  let s2 (j) := ((s1 j).round2 O (request2 (n, E))).2
  have held2 (j) (h : j ∈ S) : (s2 j).held[(s2 j).place n]? = some (a j, .second msg E) ∧ (s2 j).key = (signer j).key := by
    simp only [s2, round2_eq (held1 j h).1]; exact ⟨held_set (held1 j h).1 _, (held1 j h).2⟩
  -- round 1
  let d1 := firstLink O n msg
  have one : S.mapM (fun j => ((signer j).round1 O msg (request1 (n, msg))).1) =
      .ok (S.map fun j => wire (ofFn (send1 (a j).share fun k => (signer j).key.pad O S d1 k))) :=
    mapM_ok fun j h => by rw [round1_eq (held j h), aS j h]
  have sum1 : Session.sumOne (P := P) ⟨⟨n, S, d, sh⟩, P.mu msg, d1, none, none⟩
      (S.map fun j => wire (ofFn (send1 (a j).share fun k => (signer j).key.pad O S d1 k))) = .ok E := by
    rw [Session.sumOne, sum_wire nd hT (by norm_num) fun _ => List.length_ofFn]
    refine congrArg Except.ok (funext fun k => ?_)
    have := congrFun sE k
    simp only [Pi.add_apply, Finset.sum_apply] at this
    simp only [Pi.add_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, _root_.dite_true, Option.getD_some, send1,
      sum_add_distrib, pads, add_zero, ← this]
    exact add_comm _ _
  -- round 2
  let d2 := nextLink O d1 (ofFn E)
  let p2 (j) : Vec 5 Fq × Vec 6 Fq := (fun i => (signer j).key.pad O S d2 i, fun i => (signer j).key.pad O S d2 (1280 + i))
  let o2 := Witness.second lock P.T A s K S.toFinset (fun j => (a j).share) c1 cσ p2 c
  have two : S.mapM (fun j => ((s1 j).round2 O (request2 (n, E))).1) = .ok (S.map fun j => wire (ofFn (o2 j).1 ++ ofFn (o2 j).2)) :=
    mapM_ok fun j h => by
      rw [round2_eq (held1 j h).1, (held1 j h).2, aS j h, ad j h, high, hc, keyed j h, (hj j h).1]; rfl
  have open2 := Witness.opens_round2 lock P.T A s K S.toFinset xi y (fun j => (a j).share) sh c1 cσ hq hN.1 card
    (by rw [add_comm]; exact sxi) (by rw [add_comm]; exact sx) p2
    (Prod.ext (funext fun i => by simp only [p2, Prod.fst_sum, Finset.sum_apply]; exact pads d2 i)
      (funext fun i => by simp only [p2, Prod.snd_sum, Finset.sum_apply]; exact pads d2 (1280 + i))) c
  have sum2 : Session.sumTwo (P := P) ⟨⟨n, S, d, sh⟩, P.mu msg, d2, some E, none⟩
      (S.map fun j => wire (ofFn (o2 j).1 ++ ofFn (o2 j).2)) = .ok v.2 := by
    simp only [Session.sumTwo]
    rw [sum_wire nd hT (by norm_num) fun _ => by simp, Session.c, high, hc]
    refine congrArg Except.ok (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := congrFun (congrArg Prod.fst open2) i
      simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply] at this
      simp only [Pi.add_apply, two_left]
      exact this
    · have := congrFun (congrArg Prod.snd open2) i
      have r (j) := two_right (o2 j).1 (o2 j).2 i
      simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at this
      simp only [Pi.add_apply, Pi.sub_apply, ht]
      rw [sub_eq_iff_eq_add]
      exact (congrArg (· + sh.2.1 i) (sum_congr rfl fun j _ => r j)).trans this
  have pass : Passes d P.t c (w1, v.2) ↔ Passes D P.t c v := passes_mod hd _ _ _
  simp only [d1] at one sum1
  simp only [run, allOf, one, Session.roundTwo, sum1, Session.claimOne, Bind.bind, Except.bind]
  simp only [s1, d2, d1] at two sum2
  simp only [two, Session.roundThree, sum2, Session.claimTwo, Session.c, high, hc, pass, decide_eq_true_eq, Bind.bind, Except.bind]
  by_cases ok : Passes D P.t c v
  swap
  · simp only [ok, if_false]
  simp only [ok, if_true]
  -- round 3
  let d3 := nextLink O d2 (ofFn v.2.1 ++ ofFn v.2.2)
  let g (j) := (signer j).key.seed O d3
  let p3 (j) : Third P.N := .of S ((signer j).key.pad O S d3)
  let o3 := Witness.third lock P.T A s K S.toFinset (fun j => (a j).share) c1 cσ g (fun i => unlocking O d3 i) p3 c
    (Witness.trueV lock s xi y E c)
  have three : S.mapM (fun j => ((s2 j).round3 O (request3 (n, v.2))).1) = .ok (S.map fun j => wire (Third.flat S (o3 j))) :=
    mapM_ok fun j h => by
      rw [round3_eq (held2 j h).1 v.2 (by rw [ad j h, high, hc]; exact pass.2 ok), (held2 j h).2, aS j h, ad j h, high, hc, keyed j h,
        (hj j h).1, (hj j h).2.1, ht]; rfl
  simp only [s2, s1] at three
  have p0 : ∑ j ∈ S.toFinset, p3 j = 0 := by
    rw [← third_of_sum, ← third_of_zero]; exact congrArg (Third.of S) (funext (pads d3))
  have open3 := Witness.opens lock P.T A s K S.toFinset xi y E (fun j => (a j).share) sh c1 cσ hq card
    (fun i h => by rw [add_comm]; exact stag i (mem h)) (modq e.1) (by rw [add_comm]; exact sm) g (fun i => unlocking O d3 i) p3 p0 c
  have unlock : Session.unlock O (P := P) ⟨⟨n, S, d, sh⟩, P.mu msg, d3, some E, some v.2⟩
      (S.map fun j => wire (Third.flat S (o3 j))) = .ok (modq e.1) := by
    simp only [Session.unlock, Session.locks, reduceCtorEq, if_false]
    rw [sum_wire nd hT (by omega) fun _ => by rw [third_length, hT], ← unpack_pack e.1 hm1, ← open3]
    refine congrArg (fun z => Except.ok (unpackMask z)) (congrArg₂ (· - ·) ?_ (sum_congr rfl fun i h => congrArg _ ?_))
    · rw [third_of_sum, Prod.fst_add, Prod.fst_sum]
      exact congrArg (· + _) (sum_congr rfl fun j _ => (third_of_flat _).1)
    · rw [third_of_sum, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
      exact congrArg (· + _) (sum_congr rfl fun j _ => (third_of_flat _).2 i (mem h))
  simp only [d3, d2, d1] at unlock
  simp only [three, Session.finish, unlock, Option.getD_some, high, Bind.bind, Except.bind]
  exact signature_ok ht ⟨hs1, hs2⟩ ⟨hm1, hm2⟩ ok
end Refine.GyreHelped
