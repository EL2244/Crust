import Refine.RimeOpen.Proof.JudgeRequests
import Refine.Rime.Proof.Coordinator.Signed
/-! # judge.rs: signed -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Rime.Open Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
  {t : Record φ κ} {x : judge.OpenSession}

/-- What the signature reads of a group, beside the rest. -/
structure Serves (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  keyed : Keyed O y g
  pk : bytes y.pk.val = g.pk.encode
  set : y.set = .MlDsa65
  expanded : ∃ k, y.«public» = some k ∧ k.set = .MlDsa65 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr
def signatureOf (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg ct : Bytes) (c : Challenge) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Option Bytes :=
  ((combine g.A g.key w1 ct c z).map sigBytes).filter fun s =>
    Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode msg s ctx = some (some true)
theorem signatureAt_eq {mu ctx msg : Bytes} {W : Vec 6 Fq} {p : Pick} {j : Fin 8} (h : p.point = mu ++ w1Encode ((cells g.A ℓ.hidden W).w1 j)) (z) :
    signatureAt O g mu ctx msg W p z = signatureOf O g ctx msg p.ctilde p.c (z + shiftOf (cells g.A ℓ.hidden W).shift) ((cells g.A ℓ.hidden W).w1 j) := by
  unfold signatureAt signatureOf
  dsimp only
  obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true h⟩ :
    ((List.finRange 8).find? fun j => decide (p.point = mu ++ w1Encode ((cells g.A ℓ.hidden W).w1 j))).isSome)
  have := List.find?_some e
  rw [decide_eq_true_eq] at this
  rw [e, Option.bind_some, w1Encode_injective (List.append_cancel_left (this.symm.trans h))]
section
variable {S : SignerSet (G φ κ)} {z : Fin ℓ.n → Fin ℓ.K → Outcome} (hl : x.records.val.length = (listOf S.1).length)
  (ho : ∀ a (ha : a < (listOf S.1).length), Outs x.records.val[a]! (z (listOf S.1)[a])) (m : Usize) (hm : m.val < ℓ.K)
include hl ho
theorem answered_spec : judge.OpenSession.answered x m ⦃ r => r = true ↔ ∀ j ∈ S.1, codeOf (z j ⟨m.val, hm⟩) = 1 ⦄ := by
  unfold judge.OpenSession.answered judge.OpenSession.answered_loop
  refine spec_mono (same_loop _ (fun k (b : Bool) => b = true ↔ ∀ a (ha : a < (listOf S.1).length), a < k → codeOf (z (listOf S.1)[a] ⟨m.val, hm⟩) = 1)
    _ _ (by simp) ?_ fun it it' a e => ?_) fun r h => h.trans ⟨fun b j hj => ?_, fun b a ha _ => b _ (signer_mem ha)⟩
  · intro k it it' b hk e hb
    have hk : k.val < (listOf S.1).length := by simpa [hl] using hk
    have c1 := (ho _ hk).1
    unfold judge.OpenSession.answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index _ k (by omega)) fun r hr => spec_bind (vec_index _ m (by
      rw [hr]; have := congrArg List.length c1; rw [nats_length, List.length_ofFn] at this; omega)) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : c.val = codeOf (z (listOf S.1)[k.val] ⟨m.val, hm⟩) := by rw [hc, hr, ← nats_get, c1, getElem!_pos _ _ (by simpa using hm)]; simp
    rw [Bool.and_eq_true, hb, decide_eq_true_iff, UScalar.eq_equiv, this]
    exact ⟨fun ⟨u, w⟩ a ha lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (u a ha) fun e => by subst e; exact w,
      fun u => ⟨fun a ha lt => u a ha (by omega), u _ hk (by omega)⟩⟩
  · unfold judge.OpenSession.answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    exact b a ha (by simpa [hl] using ha)
theorem combine_loop_spec (s : alloc.vec.Vec Poly) (hs : IsVq 5 s.val 0) : judge.OpenSession.combine_loop ⟨0#usize, x.records.len⟩ x.records m s
    ⦃ r => IsVq 5 r.val (∑ j ∈ S.1, responseOf (z j ⟨m.val, hm⟩)) ⦄ := by
  unfold judge.OpenSession.combine_loop
  refine spec_mono (same_loop _ (fun k (r : alloc.vec.Vec Poly) => IsVq 5 r.val (((listOf S.1).take k).map fun j => responseOf (z j ⟨m.val, hm⟩)).sum)
    _ _ hs ?_ fun it it' a e => ?_) fun r h => ?_
  · intro k it it' b hk e hb
    have hk : k.val < (listOf S.1).length := by simpa [hl] using hk
    obtain ⟨-, c2, c3⟩ := ho _ hk
    obtain ⟨v, v1, v2⟩ := c3 ⟨m.val, hm⟩
    unfold judge.OpenSession.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index _ k (by omega)) fun r hr => spec_bind (vec_index _ m (by rw [hr]; omega)) fun u hu => ?_
    rw [hr, List.getElem!_eq_getElem?_getD, show _[m.val]? = some v from v1, Option.getD_some] at hu
    subst hu
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    generalize z (listOf S.1)[k.val] ⟨m.val, hm⟩ = w at v2
    have none (h : u.val = []) : arith.add_mod 1#i32 u.deref b.slice ⦃ r => r = b.slice ⦄ := by
      unfold arith.add_mod arith.add_mod_loop
      refine spec_mono (same_loop _ (fun k r => r = b.slice) _ _ rfl (fun i _ _ _ hi => absurd hi (by simp [h])) fun it it' a e => ?_) fun _ h => h
      unfold arith.add_mod_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
    cases w with
    | answer w =>
      refine spec_bind (add_mod_spec _ _ b.slice hb (by simpa using v2.1) fun i hi => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · have a := (v2.2 ⟨i, hi⟩); have c := In.coef hb.2.1 (i := i) (by rw [hb.1]; omega)
        have : (q : ℤ) = 8380417 := rfl
        rw [deref_val, show (1#i32).val = 1 from rfl, one_mul, a.1, show coef b.slice.val i = coef b.val i from rfl, abs_lt, abs_lt]
        have := abs_le.1 a.2; omega
      · rw [deref_val, show vq 5 u.val = modq w from funext fun i => by rw [vq, (v2.2 i).1]; rfl] at hr
        simpa [responseOf] using hr
    | _ => exact spec_bind (none v2) fun r hr => (spec_ok _).2 ⟨_, rfl, by subst hr; rw [responseOf, add_zero] <;> first | exact hb | nofun⟩
  · unfold judge.OpenSession.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rwa [show (alloc.vec.Vec.len x.records).val = (listOf S.1).length by simpa using hl, List.take_length, sum_signers] at h
end
variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem signature_spec (hy : Serves O y g) (p : rime.steer.Pick) (v : Slice Poly) (ctx msg : Slice U8) {Z : Vec 5 Fq} {w1 : Vec 6 (ZMod 16)}
    (hz : IsVq 5 v.val Z) (hw : p.w1.val.length = 6) (hw' : ∀ i : Fin (6 * 256), coef p.w1.val i = (w1 i).val) (hc : p.ctilde.val.length = 48) :
    coordinator.signature y p v ctx msg ⦃ r => r.map (bytes ·.val) = 
      signatureOf O g (bytes ctx.val) (bytes msg.val) (bytes p.ctilde.val) (pz p.c) Z w1 ⦄ := by
  have l5 := hy.keyed.row.level.l'; have k6 := hy.keyed.row.level.k
  have hq : (q : ℤ) = 8380417 := rfl
  unfold coordinator.signature signatureOf
  refine spec_bind (Coord.unsigned_spec _ v _ (by simp [l5]) (by rw [hz.1, l5])) fun zq h1 =>
    spec_bind (Coord.unsigned_spec _ _ _ (by simp [k6]) (by rw [deref_val, hw, k6])) fun wq h2 => ?_
  rw [l5] at h1; rw [k6, deref_val] at h2
  have e1 : Refine.Mldsa.vq zq.val 5 = polys Z := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, polys, Vector.getElem_ofFn]
    rw [← hz.2.2, vq, Coord.coef_pair, ← Int.cast_natCast, h1 l hl i hi, ZMod.intCast_mod]
  have e2 : Refine.Mldsa.vi wq.val 6 = polys fun i => ((w1 i).val : ℤ) := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vi, Refine.Mldsa.ri, polys, Vector.getElem_ofFn]
    have := ZMod.val_lt (w1 (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩)))
    rw [h2 l hl i hi, ← Coord.coef_pair _ (⟨l, hl⟩ : Fin 6) ⟨i, hi⟩, hw', hq]; omega
  have red : Refine.Mldsa.AllRed zq.val 5 := ⟨by simp, fun l hl j hj => by
    have := h1 l hl j hj
    rw [hq] at this
    show _ < 8380417
    omega⟩
  rw [hy.set]
  refine spec_bind (Refine.Mldsa.sig_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sig hsig => ?_
  obtain ⟨key, hkey, hs, tr, hk⟩ := hy.expanded
  rw [hkey]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  obtain ⟨set, ka, kt, ktr⟩ := key
  obtain rfl : set = .MlDsa65 := hs
  have on := Combine.on_combine g.pk g.key rfl (Coord.toMat_hat g.A) (Vector.ofFn (pz p.c)) (bytes p.ctilde.val) Z w1
  rw [show g.pk.A = g.A from rfl] at on
  rw [show (Vector.ofFn (pz p.c)).get = pz p.c from funext fun k => Vector.getElem_ofFn .., ← e1, ← e2] at on
  generalize (combine g.A g.key w1 (bytes p.ctilde.val) (pz p.c) Z).map sigBytes = S at on
  refine spec_bind (Pₘ := fun r => S = if r.2 then some (bytes r.1.val) else none) (spec_bind (Coord.unsigned_poly_spec p.c) fun cq hcq => ?_) ?_
  · have made := Refine.Mldsa.assemble_for_spec ⟨.MlDsa65, ka, kt, ktr⟩ (hat g.A) cq p.ctilde.deref zq.to_slice wq.to_slice sig.slice hk
      fun j hj => by have := hcq j hj; rw [hq] at this; show _ < 8380417; omega
    have ec : Refine.Mldsa.rq cq = Fips204.toRq (Vector.ofFn (pz p.c)) := Vector.ext fun j hj => by
      simp only [Refine.Mldsa.rq, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map]
      rw [← Int.cast_natCast, hcq j hj, ZMod.intCast_mod]; rfl
    dsimp only at made
    erw [Refine.Mldsa.assembleOn_centre1 (P := Fips204.ml65) (hat g.A) ec] at made
    rw [to_slice_val, to_slice_val, deref_val, ← bytes_take,
      List.take_of_length_le (by rw [hc]; decide)] at made
    refine spec_bind made ?_
    rintro ⟨made, s⟩ ⟨a1, -, a3⟩
    cases made
    · exact (spec_ok _).2 (on.symm.trans (Option.not_isSome_iff_eq_none.1 fun c =>
        nomatch a1.2 ⟨by rw [hc]; decide, hsig.2.trans hn, red, by simp; decide, c⟩))
    · exact (spec_ok _).2 (on.symm.trans (a3 rfl))
  rintro ⟨s, made⟩ rfl
  cases made
  · exact (spec_ok none).2 rfl
  refine spec_bind (hX.stock _ _ ctx msg _) fun b hb => ?_
  rw [deref_val, deref_val, hy.pk, show Refine.Mldsa.par .MlDsa65 = Fips204.ml65 from rfl] at hb
  cases b
  · exact (spec_ok none).2 (by simp [Option.filter_some, show ¬ _ from fun c => nomatch hb.2 c])
  · exact (spec_ok (some s)).2 (by simp [Option.filter_some, hb.1 rfl])
variable (hy : Serves O y g) {z : Fin ℓ.n → Fin ℓ.K → Outcome} {c : OpenForm.Blame.Asked ℓ}
  (hl : x.records.val.length = (listOf t.S.1).length) (ho : ∀ a (ha : a < (listOf t.S.1).length), Outs x.records.val[a]! (z (listOf t.S.1)[a]))
  (hp : ArePicks g x.picks.val (t.content O g c).mu (t.opened O g c) (t.picks O g c)) (hc : bytes x.ctx.val = c.ctx) (hm : bytes x.msg.val = c.M)
include hy
omit hX hy X in
/-- What live attempt m gives. -/
abbrev combineAt (O : Oracles φ κ) (g : Group (G φ κ)) (t : Record φ κ) (c : OpenForm.Blame.Asked ℓ) (z : Fin ℓ.n → Fin ℓ.K → Outcome) (m : Fin ℓ.K) :
    Option Bytes := if t.Every z m then (t.picks O g c m).bind fun x =>
  signatureAt O g (t.content O g c).mu c.ctx c.M (t.opened O g c m) x (∑ j ∈ t.S.1, responseOf (z j m)) else none
include hl ho hp hc hm in
theorem combine_spec (k : Usize) (hk : k.val < ℓ.K) :
    judge.OpenSession.combine x y k ⦃ r => r.map (bytes ·.val) = combineAt O g t c z ⟨k.val, hk⟩ ⦄ := by
  have lv := hy.keyed.row.level
  unfold judge.OpenSession.combine combineAt
  refine spec_bind (Coord.zeros_spec _) fun s ⟨z1, z2⟩ => ?_
  rw [lv.l'] at z1 z2
  refine spec_bind (combine_loop_spec hl ho k hk s ⟨z1, in_of fun i hi => ?_, funext fun i => ?_⟩) fun s1 h1 =>
    spec_bind (vec_index _ k (hp.1 ▸ hk)) fun o e => ?_
  · rw [z2 i (by rwa [z1] at hi)]; decide
  · rw [vq, z2 i i.isLt]; rfl
  have := hp.2 ⟨_, hk⟩
  rw [← e] at this
  generalize t.picks O g c ⟨_, hk⟩ = w at this
  cases this with
  | none => exact (spec_ok none).2 (by simp)
  | some u =>
    obtain ⟨w6, j, w1, pt⟩ := u.w1
    refine spec_bind (answered_spec hl ho k hk) fun b hb => ?_
    cases b
    · exact (spec_ok none).2 (if_neg fun c => nomatch hb.2 c).symm
    rw [if_pos rfl, if_pos (show t.Every z _ from hb.1 rfl)]
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (offset_spec _ _ lv u.shift) fun v ⟨v1, v2, v3⟩ => spec_bind (Coord.add_short _ s1.slice (by rw [deref_val, v1]) (by
        rw [deref_val]; intro p hp j hj; exact ⟨(v2 p hp j hj).1, (v2 p hp j hj).2.trans (by decide)⟩) h1) fun s4 h4 =>
      spec_mono (signature_spec hX hy _ _ _ _ (by rw [deref_val]; exact h4) w6 w1 u.ctilde.2) fun r hr => ?_
    rw [hr, Option.bind_some, signatureAt_eq pt, deref_val, deref_val, deref_val, hc, hm, u.ctilde.1, u.c.1, v3]
theorem signed_spec (h : IsJ O g x t) (v : Slice (alloc.vec.Vec U8)) : judge.OpenSession.signed x y v ⦃ r x' =>
    AtStep O g t (IsJ O g) 3 v r x' (fun w => w matches .sign _) (∀ z : Fin ℓ.n → Fin ℓ.K → Outcome, t.Took O g v (fun j => .sign (z j)) →
      Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ IsJ O g x' { t with step := 4, outs := z }) ⦄ := by
  unfold judge.OpenSession.signed
  refine at_step (by have := line_sizes ℓ hy.keyed.row.mem; omega) h hy.keyed.gid 3#u8 (by decide) v (fun t (r : Res (Option (alloc.vec.Vec U8))) x' =>
    ∀ z : Fin ℓ.n → Fin ℓ.K → Outcome, t.Took O g v (fun j => .sign (z j)) →
      Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ IsJ O g x' { t with step := 4, outs := z }) _ fun x t h e hv => ?_
  replace e : t.step = 3 := e
  obtain ⟨l1, l2⟩ := h.at e (by decide)
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7, q8⟩ := h.knows.asked (by omega) (by omega)
  have lS := signers t.S
  have en (m : ℕ) (hm : m < (listOf t.S.1).length) := entry_get (v := v.val) (by omega) hm
  unfold judge.OpenSession.signed_loop0
  refine spec_bind (same_loop _ (fun k (s : alloc.vec.Vec judge.Record × U16) => ∃ out : List Unit,
    Turns t (fun j => t.Fails O g (· matches .sign _) j (entry v.val (listOf t.S.1) j)) (fun j _ c => ∀ w, signBytes w = entry v.val (listOf t.S.1) j →
      Judged O g t j (t.request j) (.sign w) → IsRec O g t.S 4 j (t.batch j) c ∧ Outs c w) x.records.val k s.1.val out s.2) _ _
    ⟨_, Turns.zero⟩ ?_ fun it it' a e => ?_) ?_
  · rintro i it it' ⟨s, f⟩ hi en' ⟨out, a⟩
    have hi : i.val < (listOf t.S.1).length := by simpa [l1] using hi
    have hs : i.val < s.val.length := by have := a.len; dsimp only at this; omega
    unfold judge.OpenSession.signed_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from en']; simp only [bind_tc_ok]
    refine spec_bind (Steer.vec_put s i hs) ?_
    rintro ⟨c, back⟩ ⟨c1, c2⟩
    refine spec_bind (slice_index v i (by omega)) fun b hb => ?_
    rw [← getElem!_pos, show s.val[i.val]! = _ from a.later _ le_rfl] at c1
    subst hb c1
    refine spec_bind (sign_need hX hy.keyed (signer_mem hi) e h.knows.taken (l2 _ hi).1 _) ?_
    rintro ⟨r, c'⟩ ⟨p1, p2, p3⟩
    rw [deref_val, ← en _ hi] at p2 p3
    have pc : IsParty c'.l (listOf t.S.1)[i.val] := p1 ▸ (l2 _ hi).1.party
    have r3 := vec_index (back c') i (by rw [c2]; simpa using hs)
    simp only [c2, set_get _ hs, if_true] at r3
    by_cases bad : t.Fails O g (· matches .sign _) (listOf t.S.1)[i.val] (entry v.val (listOf t.S.1) (listOf t.S.1)[i.val])
    · obtain ⟨_, rfl⟩ := p2 bad
      refine spec_bind (Pₘ := (· = false)) ((spec_ok _).2 rfl) fun b hb => spec_bind r3 fun u hu => ?_
      subst hb hu
      exact spec_bind (failing_spec (x := taken x) h.knows.quiet hi a.failed pc (by simp [bad])) fun f1 h1 => (spec_ok _).2 ⟨_, rfl, out, by
        dsimp only; rw [c2]; exact a.bad hi hs _ bad h1⟩
    · obtain ⟨w, k, b, j⟩ := not_not.1 bad
      cases w <;> simp at k
      obtain ⟨rfl, -⟩ := p3 _ b j
      refine spec_bind (Pₘ := (· = true)) ((spec_ok _).2 rfl) fun b hb => spec_bind r3 fun u hu => ?_
      subst hb hu
      exact spec_bind (failing_spec (x := taken x) h.knows.quiet hi a.failed pc (by simp [bad])) fun f1 h1 => (spec_ok _).2 ⟨_, rfl, out ++ [()], by
        dsimp only; rw [c2]; exact a.fine hi hs (fun w b j => (p3 w b j).2) h1⟩
  · unfold judge.OpenSession.signed_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rintro ⟨rs, f⟩ ⟨out, a⟩
  rw [show (alloc.vec.Vec.len x.records).val = (listOf t.S.1).length by simpa using l1] at a
  refine spec_bind (judge_spec (x := taken x) h.knows.quiet a.failed) fun r hr => ?_
  rcases hw : t.verdict _ with _ | w <;> rw [hw] at hr
  swap
  · obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, he⟩, h.over _ (h.marks hy.keyed.row.mem)⟩
  subst hr
  obtain ⟨-, g2⟩ := a.good fun m hm _ => verdict_good hw hm
  have g3 (z : Fin ℓ.n → Fin ℓ.K → Outcome) (hz : t.Took O g v fun j => .sign (z j)) (m : ℕ) (hm : m < (listOf t.S.1).length) :=
    g2 m hm hm (z _) (hz _ (signer_mem hm)).1 (hz _ (signer_mem hm)).2
  have lr : rs.val.length = (listOf t.S.1).length := a.len.trans l1
  have lk : x.live.val.length = ℓ.K := by simpa [left_length] using congrArg List.length q6
  obtain ⟨z0, hz0⟩ := took_some (β := Fin ℓ.K → Outcome) (d := ⟨fun _ => .idle⟩) (fun b => .sign b) (fun w k => by cases w <;> simp at k; exact ⟨_, rfl⟩) hw
  refine try_ok _ _ ?_
  unfold judge.OpenSession.signed_loop1
  refine spec_bind (same_loop _ (fun i (r : Option (alloc.vec.Vec U8)) => ∀ z, t.Took O g v (fun j => .sign (z j)) →
    r.map (bytes ·.val) = (List.range i).findSome? (Coord.onNat (combineAt O g t q z))) _ _ (by simp) ?_ fun it it' a e => ?_) fun s hs =>
    (spec_ok _).2 fun z hz => ⟨⟨_, rfl, ?_⟩, ⟨h.knows.gid, h.knows.set, h.knows.quiet, h.knows.sets, nofun, fun _ _ => ⟨q, q1, q2, q3, q4, q5, q6, q7,
      fun _ => q8 (by omega)⟩⟩, rfl, fun _ => pairs_get.2 ⟨lr, fun m hm => ⟨(g3 z hz m hm).1, fun _ => (g3 z hz m hm).2⟩⟩, nofun⟩
  · intro i it it' s hi e' hs
    have hi : i.val < ℓ.K := by simpa [taken, lk] using hi
    unfold judge.OpenSession.signed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e']; simp only [bind_tc_ok]
    have one (z) (hz : t.Took O g v fun j => .sign (z j)) := combine_spec (x := { taken x with step := 4#u8, records := rs }) hX hy lr
      (fun a ha => (g3 z hz a ha).2) (q8 (by omega)) q2 q3 i hi
    cases s
    · obtain ⟨r, er, -⟩ := spec_imp_exists (one z0 hz0)
      refine spec_bind (one z0 hz0) fun r' hr' => (spec_ok _).2 ⟨_, rfl, fun z hz => ?_⟩
      have := one z hz; have h0 := one z0 hz0
      rw [er, spec_ok] at this h0
      rw [List.range_succ, List.findSome?_append, ← hs z hz, hr', ← h0, this]; simp [Coord.onNat, hi]
    · exact (spec_ok _).2 ⟨_, rfl, fun z hz => by rw [List.range_succ, List.findSome?_append, ← hs z hz]; rfl⟩
  · unfold judge.OpenSession.signed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · dsimp only
    rw [hs z hz, show (alloc.vec.Vec.len (taken x).live).val = ℓ.K by simpa [taken] using lk, ← List.map_coe_finRange_eq_range, List.findSome?_map,
      Record.first, asked_eq hy.keyed.row.mem q1, Option.bind_some]
    congr 1; funext k; simp [Coord.onNat]
end Rime.Tie.OpenTie
