import Refine.Freshet.Proof.Finalization.Reads
import Refine.Freshet.Proof.Finalization.Sign
/-! # The search among guesses -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (mem_upto nats_get fq_get vget vpush sto vto vfrom times more yes no val_cast shuffled_perm uadd umul)
variable {T : table.Table} {ch : notarization.Challenge}

theorem size_sat_sub (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val :=
  (usize_mk_val _ (by scalar_tac)).trans (by omega)
/-- A fold stays at a state that each step keeps. -/
theorem foldl_stay {α : Type} {F : α → ℕ → α} {a r : α} {k n : ℕ} (h : k ≤ n) (e : r = (List.range k).foldl F a)
    (hr : ∀ j, F r j = r) : r = (List.range n).foldl F a := by
  induction n, h using Nat.le_induction with
  | base => exact e
  | succ n _ ih => rw [List.range_succ, List.foldl_append, ← ih]; exact (hr n).symm

variable [Lock]
/-- The part of an attempt after the decoding. -/
def Spec.Shares.settle (y : Shares) (k : Task) (fit : List ℕ) : Try :=
  if fit.length < k.T.s.t then ⟨none, fit, y⟩ else
  let y := { y with met := y.met + 1 }
  if ∃ J ∈ y.failed, J ⊆ fit then ⟨none, fit, y⟩ else
  match y.sign k fit with
  | some σ => ⟨some σ, fit, y⟩
  | none => ⟨none, fit, { y with failed := y.failed ++ [fit.take (k.T.s.degree + 1)] }⟩
def tryOf (made : Option (alloc.vec.Vec U8)) (fit : List U32) (y : finalization.Shares) : Try :=
  ⟨made.map (bytes ·.val), nats fit, sharesOf y⟩
/-- z keeps the invariant and the shares in clear of y, and its counts have grown by n at most. -/
structure Searched (O : Oracles) (s : Setting) (y z : finalization.Shares) (n : ℕ) : Prop where
  (good : SharesGood O s z) (clear : z.clear = y.clear) (met : z.met.val ≤ y.met.val + n)
  (decodings : z.decodings.val ≤ y.decodings.val + n)
theorem Searched.inClear {y z : finalization.Shares} {n : ℕ} (h : Searched O s y z n) :
    (sharesOf z).inClear s = (sharesOf y).inClear s := by
  simp only [Shares.inClear, sharesOf, h.clear]

theorem attempt_spec (hT : Poised s T ch) {y : finalization.Shares} (hy : SharesGood O s y) (o : notarization.Opened)
    (coins : Bytes) (fit : Slice U32) (hf : (nats fit.val).Pairwise (· < ·)) (hc : nats fit.val ⊆ (sharesOf y).inClear s)
    (hm : y.met.val < Usize.max) : y.attempt T o ch fit ⦃ r z =>
      tryOf r fit.val z = (sharesOf y).settle (taskOf T o ch coins) (nats fit.val) ∧ Searched O s y z 1 ∧ z.decodings = y.decodings ⦄ := by
  have h := hT.sizes
  obtain ⟨-, f42, -, -, -, -, s5, -, d1, d2, -⟩ := h.ok.sizes
  have big := usize_big
  have ht := h.t
  have hd := h.degree
  generalize hS : Shares.settle _ _ _ = S
  unfold Shares.settle at hS
  rw [show (taskOf T o ch coins).T.s = s from hT.setting, nats_length] at hS
  unfold finalization.Shares.attempt
  dsimp only
  split
  · exact (spec_ok _).2 ⟨(yes hS (by scalar_tac)).symm, ⟨hy, rfl, by omega, by omega⟩, rfl⟩
  have lt : s.t ≤ fit.val.length := by scalar_tac
  replace hS := no hS (by omega)
  obtain ⟨m, em, hm'⟩ := more y.met hm
  rw [em, bind_tc_ok]
  have cnt := hy.count
  have good : SharesGood O s { y with met := m } :=
    ⟨hy.lock, hy.tally, hy.values, hy.shares, hy.clear, hy.fits, hy.failed, by dsimp only; omega⟩
  have ey : sharesOf { y with met := m } = { sharesOf y with met := (sharesOf y).met + 1 } := by
    simp only [sharesOf, hm']
  dsimp only at hS
  apply spec_bind (tried_spec { y with met := m } hy.failed fit hf)
  intro b hb
  split
  · exact (spec_ok _).2 ⟨by rw [yes hS (hb.1 ‹_›), tryOf, ey]; rfl, ⟨good, rfl, hm'.le, by dsimp only; omega⟩, rfl⟩
  replace hS := no hS fun c => ‹¬ _› (hb.2 c)
  apply spec_bind (final_sign_spec hT good o coins fit (hf.imp ne_of_lt) (fun i hi => (hy.cleared (hc hi)).has) (by omega))
  rintro (_ | σ) hσ <;> rw [ey] at hσ <;> rw [← hσ] at hS
  swap
  · exact (spec_ok _).2 ⟨by rw [← hS, tryOf, ey]; rfl, ⟨good, rfl, hm'.le, by dsimp only; omega⟩, rfl⟩
  obtain ⟨d, ed, hd'⟩ := more T.setting.degree (by omega)
  simp only [core.option.Option.is_none, Option.isNone_none, if_true, ed, bind_tc_ok]
  apply spec_bind (sto fit d (by omega))
  rintro J ⟨j1, -⟩
  rw [copy_vec _ fun _ => rfl, bind_tc_ok]
  apply spec_bind (vpush y.failed _ (by omega))
  rintro v ⟨v1, v2⟩
  have eJ : nats J.val = (nats fit.val).take (s.degree + 1) := by rw [j1, nats_take, hd', hd]
  refine (spec_ok _).2 ⟨?_, ⟨⟨hy.lock, hy.tally, hy.values, hy.shares, hy.clear, hy.fits, fun K hK => ?_, by dsimp only; omega⟩,
    rfl, hm'.le, by dsimp only; omega⟩, rfl⟩
  · rw [← hS]
    simp only [tryOf, sharesOf, hm', v1, List.map_append, List.map_singleton, vec_mk_val, eJ, Option.map_none]
  · rcases List.mem_append.1 (v1 ▸ hK) with c | c
    · exact hy.failed K c
    · rw [List.mem_singleton.1 c, vec_mk_val, eJ]
      exact hf.sublist (List.take_sublist ..)

theorem decode_sublist (y : Shares) (kept : List ℕ) (f : ℕ → Fq) : (y.decode s kept f).Sublist (y.inClear s) := by
  unfold Shares.decode
  split
  · exact List.nil_sublist _
  · split
    exacts [List.filter_sublist, List.nil_sublist _]

/-- A decoding and the attempt after it. -/
theorem turn_spec (hT : Poised s T ch) {y : finalization.Shares} (hy : SharesGood O s y) (o : notarization.Opened)
    (coins : Bytes) (kept m : Slice U32) {f : ℕ → Fq} (hn : (nats kept.val).Nodup) (hk : nats kept.val ⊆ (sharesOf y).inClear s)
    (hm : Mixes s (sharesOf y) m.val f) (h1 : y.met.val < Usize.max) (h2 : y.decodings.val < Usize.max) :
    y.decode T.setting kept m ⦃ fit y' => y'.attempt T o ch fit.deref ⦃ r z =>
      tryOf r fit.val z = (sharesOf y).attempt (taskOf T o ch coins) (nats kept.val) f ∧ Searched O s y z 1 ∧
        (nats fit.val).Sublist s.parties ⦄ ⦄ := by
  refine spec_mono (final_decode_spec hT.sizes y hy.clear kept m hn hk hm h2) ?_
  rintro ⟨fit, _⟩ ⟨h3, d, hd, rfl⟩
  have sub := h3 ▸ decode_sublist (s := s) (sharesOf y) (nats kept.val) f
  have sub' : (nats fit.val).Sublist s.parties := sub.trans List.filter_sublist
  have good : SharesGood O s { y with decodings := d } :=
    ⟨hy.lock, hy.tally, hy.values, hy.shares, hy.clear, hy.fits, hy.failed, hy.count⟩
  refine spec_mono (attempt_spec hT good o coins fit.deref (by rw [deref_val]; exact parties_rise.sublist sub')
    (by rw [deref_val]; exact sub.subset) h1) ?_
  rintro ⟨r, z⟩ ⟨z1, z2, z3⟩
  rw [deref_val] at z1
  refine ⟨?_, ⟨z2.good, z2.clear, z2.met, ?_⟩, sub'⟩
  · rw [z1, h3, ← show (taskOf T o ch coins).T.s = s from hT.setting]
    simp only [sharesOf, hd]
    rfl
  · rw [z3]
    dsimp only
    split at hd <;> omega

/-- One turn of the loop over the choices. -/
def Spec.Shares.turn (k : Task) (all g groups : ℕ) (order : List ℕ) (within : List (List ℕ)) (f : ℕ → Fq) (r : Try) (j : ℕ) : Try :=
  if 0 < g ∧ r.made = none ∧ r.fit.length + k.T.s.t ≤ all + k.T.s.degree then
    r.x.attempt k (without order within[j / groups * 10007 % within.length]! (j % groups) groups) f else r

theorem guess_loop_spec (hw : Wide) (hT : Poised s T ch) {y : finalization.Shares} (hy : SharesGood O s y) (o : notarization.Opened)
    (coins : Bytes) (P m fit : alloc.vec.Vec U32) (all g groups : Usize) (w : alloc.vec.Vec (Std.Array Usize 4#usize))
    (made : Option (alloc.vec.Vec U8)) {f : ℕ → Fq} {c : ℕ} (hn : (nats P.val).Nodup) (hP : nats P.val ⊆ (sharesOf y).inClear s)
    (hm : Mixes s (sharesOf y) m.val f) (ha : all.val ≤ 128) (hg : g.val ≤ 4) (g1 : 1 ≤ groups.val) (g2 : groups.val ≤ 128)
    (hc : c ≤ 128) (hW : w.val.map (picks g.val) = choices g.val 0 c) (hf : (nats fit.val).Sublist s.parties)
    (h1 : y.met.val < 2 ^ 61 + 2 ^ 38) (h2 : y.decodings.val < 2 ^ 61 + 2 ^ 38) :
    finalization.Shares.guess_loop y T.setting.n T.setting.f T.setting.t T.setting.slots T.setting.degree T.setting.groups
      T.setting.bits T.setting.span T.setting.nonce_second T.setting.inverses T.tab T.terms T.base T.keys T.extend T.bytes
      T.entries o ch P T.setting.n T.setting.f T.setting.t T.setting.slots T.setting.degree T.setting.groups T.setting.bits
      T.setting.span T.setting.nonce_second T.setting.inverses all g m groups w fit made 0#usize ⦃ z fit' made' =>
        tryOf made' fit'.val z = (List.range (groups.val * (choices g.val 0 c).length)).foldl
          (Shares.turn (taskOf T o ch coins) all.val g.val groups.val (nats P.val) (choices g.val 0 c) f) (tryOf made fit.val y) ∧
        Searched O s y z (2 ^ 35) ∧ (nats fit'.val).Sublist s.parties ⦄ := by
  have h := hT.sizes
  obtain ⟨-, f42, -, -, t1, -, s5, -, d1, d2, -⟩ := h.ok.sizes
  have n128 := h.ok.2
  have ht := h.t
  have hd := h.degree
  have wide : 2 ^ 62 ≤ Usize.max := hw
  have lw : w.val.length = (choices g.val 0 c).length := by rw [← hW, List.length_map]
  have bw : w.val.length ≤ 2 ^ 28 := by
    rw [lw]
    calc _ ≤ c ^ g.val := choices_length ..
      _ ≤ 128 ^ g.val := Nat.pow_le_pow_left hc _
      _ ≤ 128 ^ 4 := Nat.pow_le_pow_right (by decide) hg
  have bN : groups.val * w.val.length ≤ 2 ^ 35 := (Nat.mul_le_mul g2 bw).trans (by decide)
  have es : (taskOf T o ch coins).T.s = s := hT.setting
  generalize hF : Shares.turn (taskOf T o ch coins) all.val g.val groups.val (nats P.val) (choices g.val 0 c) f = F
  rw [← lw]
  generalize hN : groups.val * w.val.length = N at *
  unfold finalization.Shares.guess_loop
  refine loop.spec_decr_nat (fun u => N - u.2.2.2.val) (fun u => u.2.2.2.val ≤ N ∧
    tryOf u.2.2.1 u.2.1.val u.1 = (List.range u.2.2.2.val).foldl F (tryOf made fit.val y) ∧ Searched O s y u.1 u.2.2.2.val ∧
    (nats u.2.1.val).Sublist s.parties) _ _ _ ?_ ⟨by simp, rfl, ⟨hy, rfl, by simp, by simp⟩, hf⟩
  rintro ⟨z, ft, md, k⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  have far : Searched O s y z (2 ^ 35) := ⟨k3.good, k3.clear, by have := k3.met; omega, by have := k3.decodings; omega⟩
  have stop (c : ¬ (0 < g.val ∧ md = none ∧ ft.val.length + s.t ≤ all.val + s.degree)) :
      tryOf md ft.val z = (List.range N).foldl F (tryOf made fit.val y) :=
    foldl_stay k1 k2 fun j => by
      rw [← hF, Shares.turn, es]
      exact if_neg fun c' => c ⟨c'.1, Option.map_eq_none_iff.1 c'.2.1, by simpa [tryOf] using c'.2.2⟩
  have lf : ft.val.length ≤ 128 := by
    have := k4.length_le
    rw [nats_length, parties_length] at this
    omega
  unfold finalization.Shares.guess_loop.body
  dsimp only
  split
  swap
  · exact (spec_ok _).2 ⟨stop fun c => by scalar_tac, far, k4⟩
  have c1 : 0 < g.val := by scalar_tac
  rcases md with _ | σ
  swap
  · exact (spec_ok _).2 ⟨stop fun c => (nomatch c.2.1), far, k4⟩
  simp only [core.option.Option.is_none, Option.isNone_none, if_true]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  split
  swap
  · exact (spec_ok _).2 ⟨stop fun c => by scalar_tac, far, k4⟩
  have c2 : ft.val.length + s.t ≤ all.val + s.degree := by scalar_tac
  apply spec_bind (umul groups w.len (by rw [vec_len_val]; omega))
  intro n en
  rw [vec_len_val, hN] at en
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [k2, show k.val = N by scalar_tac], far, k4⟩
  have c3 : k.val < N := by scalar_tac
  have w0 : 0 < w.val.length := Nat.pos_of_ne_zero fun e => by rw [e] at hN; omega
  have st : finalization.STRIDE.val = 10007 := by simp [finalization.STRIDE]
  step as ⟨i, ei⟩
  have : i.val ≤ k.val := ei ▸ Nat.div_le_self ..
  apply spec_bind (umul i _ (by rw [st]; omega))
  intro i' ei'
  step as ⟨j, ej⟩
  have ej' : j.val = k.val / groups.val * 10007 % w.val.length := by rw [ej, ei', ei, st, vec_len_val]
  have lj : j.val < w.val.length := ej' ▸ Nat.mod_lt _ w0
  step as ⟨cc, ec⟩
  step as ⟨r, er⟩
  have pk : picks g.val cc = (choices g.val 0 c)[j.val]! := by rw [← hW, ec]; simp [lj]
  obtain ⟨-, p1, p2⟩ := choices_mem (show picks g.val cc ∈ choices g.val 0 c by
    rw [pk, getElem!_pos (choices g.val 0 c) _ (lw ▸ lj)]; exact List.getElem_mem _)
  have lr : r.val < groups.val := er ▸ Nat.mod_lt _ g1
  apply spec_bind (without_spec P.deref cc g r groups hg g1 g2 (by omega) p1 fun a ha => by have := (p2 a ha).2; omega)
  intro kept hk
  rw [deref_val] at hk
  have sub := hk ▸ without_sublist (nats P.val) (picks g.val cc) r.val groups.val
  have m1 := k3.met
  have m2 := k3.decodings
  apply spec_bind (turn_spec hT k3.good o coins kept.deref m.deref (f := f) (by rw [deref_val]; exact hn.sublist sub)
    (by rw [deref_val, k3.inClear]; exact fun _ h => hP (sub.subset h))
    (by rw [deref_val]; exact ⟨hm.1, hm.2.1, k3.inClear ▸ hm.2.2⟩) (by omega) (by omega))
  rintro ⟨ft', z'⟩ hz
  simp only [uncurry_apply_pair]
  apply spec_bind hz
  rintro ⟨md', z''⟩ ⟨z1, z2, z3⟩
  obtain ⟨k', ek, hk'⟩ := more k (by omega)
  simp only [uncurry_apply_pair, ek, bind_tc_ok]
  refine (spec_ok _).2 ⟨by dsimp only; omega, ?_, ⟨z2.good, z2.clear.trans k3.clear, ?_, ?_⟩, z3, by dsimp only; omega⟩
  · dsimp only
    rw [hk', List.range_succ, List.foldl_append, ← k2, z1, ← hF, List.foldl_cons, List.foldl_nil, Shares.turn, es,
      if_pos ⟨c1, rfl, by simpa [tryOf] using c2⟩, deref_val, hk, pk, ej', er, lw]
    rfl
  · have := z2.met; dsimp only; omega
  · have := z2.decodings; dsimp only; omega

omit [Lock] in
/-- The sizes of a search. -/
theorem guess_sizes (hs : s.Ok) {all g groups : ℕ} (h1 : s.t ≤ all) (h2 : all ≤ s.n) (hg : g = all + s.degree + 1 - 2 * s.t)
    (hG : groups = if g < 2 then all else (all - s.t - 1) / (g - 1)) :
    g ≤ 4 ∧ g ≤ all ∧ 1 ≤ groups ∧ groups ≤ all ∧ g ≤ (all + groups - 1) / groups ∧ (all + groups - 1) / groups ≤ 128 := by
  obtain ⟨f1, -, n1, -, t1, -, s5, -, d1, d2, -⟩ := hs.sizes
  have n128 := hs.2
  have key : 1 ≤ groups ∧ groups ≤ all ∧ groups * (g - 1) < all := by
    split at hG
    · exact ⟨by omega, by omega, by rw [show g - 1 = 0 by omega]; omega⟩
    · have := Nat.div_mul_le_self (all - s.t - 1) (g - 1)
      exact ⟨hG ▸ Nat.div_pos (by omega) (by omega), hG ▸ (Nat.div_le_self ..).trans (by omega), by rw [hG]; omega⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨by omega, by omega, k1, k2, (Nat.le_div_iff_mul_le k1).2 ?_, Nat.div_le_of_le_mul (by omega)⟩
  rcases g with _ | g
  · omega
  · rw [Nat.add_sub_cancel, Nat.mul_comm] at k3
    rw [Nat.succ_mul]; omega

theorem guess_spec [X : Ext] (U : Under X O x s) (hT : Poised s T ch) {y : finalization.Shares} (hy : SharesGood O s y)
    (o : notarization.Opened) (coins : A32) (round : U8) (P : alloc.vec.Vec U32) (hn : (nats P.val).Nodup)
    (hP : nats P.val ⊆ (sharesOf y).inClear s) (hl : s.t ≤ P.val.length) (h1 : y.met.val < 2 ^ 61 + 2 ^ 37)
    (h2 : y.decodings.val < 2 ^ 61 + 2 ^ 37) : y.guess T o ch coins round P ⦃ r z => ∃ made fit, r = made.map (·, fit) ∧
      tryOf made fit.val z = (sharesOf y).guess O (taskOf T o ch (bytes coins.val)) round.val (nats P.val) ∧
      Searched O s y z (2 ^ 36) ∧ (nats fit.val).Sublist s.parties ⦄ := by
  have h := hT.sizes
  obtain ⟨-, f42, -, -, t1, -, s5, -, d1, d2, -, g3, -⟩ := h.ok.sizes
  have n128 := h.ok.2
  have ht := h.t
  have hd := h.degree
  have hg := h.groups
  have wide : 2 ^ 62 ≤ Usize.max := U.wide
  have la : P.val.length ≤ s.n := by
    have := (hn.subperm fun i hi => (mem_inClear.1 (hP hi)).1).length_le
    rwa [parties_length, nats_length] at this
  have es : (taskOf T o ch (bytes coins.val)).T.s = s := hT.setting
  obtain ⟨w, ew, hw⟩ := times 256#usize 256 T.setting.groups (by omega)
  have hw' : w.val = s.width := by rw [hw, hg]; rfl
  unfold finalization.Shares.guess Shares.guess
  simp only [es, nats_length, ew, bind_tc_ok, lift]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  generalize hg' : core.num.Usize.saturating_sub b c = g
  have eg : g.val = P.val.length + s.degree + 1 - 2 * s.t := by rw [← hg', size_sat_sub]; scalar_tac
  rw [← eg]
  apply spec_bind (final_shown_spec h.ok hy round)
  rintro v ⟨v1, v2⟩
  step as ⟨n, en⟩
  apply spec_bind (label_private_spec U.runs U.wide coins y.dig v.deref n (by rwa [deref_val]))
  rintro d ⟨e1, e2, e3⟩
  have en' : n.val = s.width + P.val.length := by scalar_tac
  rw [deref_val, v1, en', ← List.append_assoc] at e3
  rw [show valsG O "freshet/private" ((taskOf T o ch (bytes coins.val)).coins ++ (sharesOf y).dig ++ _ ++ _) 0 _ = fq d.val
    from e3.symm]
  apply spec_bind (mixed_spec h hy d.deref (by rwa [deref_val]) (by rw [deref_val]; omega))
  intro m hm
  rw [deref_val] at hm
  generalize hG : (if g.val < 2 then P.val.length else (P.val.length - s.t - 1) / (g.val - 1)) = G
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := guess_sizes h.ok hl la eg hG.symm
  apply spec_bind (Pₘ := fun r : Usize => r.val = G)
  · split
    · exact (spec_ok _).2 (by rw [← hG, if_pos (by scalar_tac), vec_len_val])
    · have : ¬ g.val < 2 := by scalar_tac
      have lP : T.setting.t.val + 1 ≤ P.len.val := by rw [vec_len_val]; omega
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      rw [← hG, if_neg this, h8, h7, h6, h5, vec_len_val, ht]
  rintro groups rfl
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨c', h7⟩
  have ec' : c'.val = (P.val.length + groups.val - 1) / groups.val := by rw [h7, h6, h5, vec_len_val]
  rw [← ec'] at z5 z6 ⊢
  apply spec_bind (choices_spec U.wide g c' z1 z5 z6)
  intro W hW
  step as ⟨i8, h8⟩
  have e8 : i8.val = P.val.length - g.val := by scalar_tac
  apply spec_bind (vto P i8 (by omega))
  rintro K ⟨k1, -⟩
  have eK : nats K.val = (nats P.val).take (P.val.length - g.val) := by rw [k1, nats_take, e8]
  apply spec_bind (turn_spec hT hy o (bytes coins.val) K m.deref (eK ▸ hn.sublist (List.take_sublist ..))
    (eK ▸ fun i hi => hP (List.mem_of_mem_take hi)) (by rwa [deref_val]) (by omega) (by omega))
  rintro ⟨fit, y'⟩ hy'
  simp only [uncurry_apply_pair]
  apply spec_bind hy'
  rintro ⟨made, z⟩ ⟨a1, a2, a3⟩
  simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  apply spec_bind (vfrom d w (by omega))
  rintro d' ⟨b1, b2⟩
  apply spec_bind (final_shuffle_spec P.slice d' (fun j => ((fq d.val)[s.width + j]!).val) (by show P.val.length ≤ _; omega)
    fun j _ => by rw [b1, fq_get, val_cast (e1.get _), hw']; simp [List.getElem!_eq_getElem?_getD])
  intro Q hQ
  replace hQ : nats Q.val = shuffled (nats P.val) _ P.val.length := hQ
  have perm := hQ ▸ shuffled_perm (nats P.val) _ (j := P.val.length) (by simp)
  have m1 := a2.met
  have m2 := a2.decodings
  apply spec_bind (guess_loop_spec U.wide hT a2.good o (bytes coins.val) ⟨Q⟩ m fit P.len g groups W made (perm.nodup_iff.2 hn)
    (a2.inClear ▸ fun i hi => hP (perm.subset hi)) ⟨hm.1, hm.2.1, a2.inClear ▸ hm.2.2⟩ (by rw [vec_len_val]; omega) z1 z3
    (by omega) z6 hW a3 (by omega) (by omega))
  rintro ⟨z', fit', made'⟩ ⟨c1, c2, c3⟩
  rw [a1, eK, show nats (⟨Q⟩ : alloc.vec.Vec U32).val = _ from hQ, vec_len_val] at c1
  have m3 := c2.met
  have m4 := c2.decodings
  have post : ∃ made fit, made'.map (·, fit') = made.map (·, fit) ∧ tryOf made fit.val z' = _ ∧ Searched O s y z' (2 ^ 36) ∧
    (nats fit.val).Sublist s.parties := ⟨made', fit', rfl, c1, ⟨c2.good, c2.clear.trans a2.clear, by omega, by omega⟩, c3⟩
  unfold Shares.turn at post
  rw [es] at post
  cases made' <;> simp only [uncurry_apply_pair, branch_some, branch_none, from_residual_eq, bind_tc_ok] <;>
    refine (spec_ok _).2 ?_ <;> exact post

end Refine.Freshet
