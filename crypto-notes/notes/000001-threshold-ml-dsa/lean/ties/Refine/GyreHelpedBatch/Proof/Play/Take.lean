import Refine.GyreHelpedBatch.Proof.Play.TakeParts
/-! # A take -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {O : Oracles} {key : Keys c} {ω : Table c.p lock} {T : Tab c} {k k' : Book c} {s s' : Rec c} {x x' : Code c}

variable {i : Fin c.N} {r : Run c.p} {q : GyreHelped.Request} {g : F11} {z : Holder c}
theorem take_same (hz : k.signers i r = some z) : k.put i r z = k := by
  simp only [Book.put, ← hz, update_eq_self]
/-- A refusal that strikes no nonce. -/
theorem take_refused [Wide] (G : Good O key ω T k s x) (hz : k.signers i r = some z) {b : Bytes} (hb : GyreHelped.Small b)
    (sm : GyreHelped.Small z.held) {a} (no : ∀ pk (y : HolderKey (c.setting r pk)), y.me = i → accept O y z.live b = (.error a, z.live)) :
    Follows' O key ω T x g (.take i r b) (.error a) .plain k s := by
  obtain ⟨hi, share, pk, hk, lv, hd, nh, code⟩ := G.signers.ok i r z hz
  refine .inr ⟨by simp, O, has_pure, take_call hb sm (fun _ => ⟨rfl, rfl⟩) code (z' := z) (fun x' cp cx cd => ?_)
    fun sp me _ _ t => ⟨_, _, [], no pk sp.key me, rfl, rfl, rfl, rfl, by simpa using t⟩⟩
  have := take_put G ⟨G.reach, .refl s⟩ (i := i) (r := r) (z' := z) List.prefix_rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ cp cx
    (fun _ _ _ _ _ _ _ hm => hm) (by rw [take_same hz]; exact ⟨hi, share, pk, hk, lv, hd, nh, cd⟩)
    fun r' ne z' hz' => G.signers.apart i r r' z hz z' hz' ne.symm
  rwa [take_same hz] at this
/-- The invariant after nonce `m` is struck, with more takes and attempts. -/
theorem take_struck (G : Good O key ω T k s x) (hz : k.signers i r = some z) (rc : Reach ω s' ∧ Extends s s') {m tk more share pk}
    (live : s.nonces[m]? = some (i, true)) (mem : ofFn (dig m) ∈ z.live) (e : s' = { s with nonces := s.nonces.set m (i, false), takes := tk })
    (hk : holderKey GyreHelped.expand slots ω s i r = some (share, pk)) {z'} (ez : z' = ⟨z.live.erase (ofFn (dig m)), z.issued, z.held ++ more⟩)
    (new : ∀ u ∈ more, ∃ a d, HeldOk O key T (k.put i r z') s' i r u a d) (nd : ((z.held ++ more).map fun h => k.attempt h.1).Nodup)
    (x' : Code c) (cp : x'.procs = x.procs) (cx : ∀ i' r', (i', r') ≠ (i, r) → x'.signers i' r' = x.signers i' r')
    (cd : ∀ y ∈ x'.signers i r, SignerOk O key ω T (k.put i r z') s' i r z' share pk y) : Good O key ω T (k.put i r z') s' x' := by
  obtain ⟨hi, -, -, -, ⟨n1, lv⟩, hd, -⟩ := G.signers.ok i r z hz
  have keep {m' : ℕ} {v} (ne : m' ≠ m) (h : s.nonces[m']? = some v) : s'.nonces[m']? = some v := by
    rw [e]; exact (List.getElem?_set_ne ne.symm).trans h
  have H := (take_held (k := k) (s := s) (k' := k.put i r z') (s' := s') rfl rc.2.takes (by rw [e]; exact ⟨rfl, rfl, rfl⟩) hd).1
  refine take_put G rc (by rw [e]) (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; exact ⟨rfl, rfl, rfl⟩) cp cx
    (fun i' r' ne y hy m' h1 h2 => keep (fun t => ?_) h2) ⟨hi, share, pk, Links.holderKey_stable G.reach.core rc.2 hk, ?_, ?_, ?_, cd⟩
    fun r' ne y hy b hb => G.signers.apart i r r' z hz y hy ne.symm b (by rw [ez] at hb; exact List.mem_of_mem_erase hb)
  · subst t
    obtain rfl : i' = i := congrArg Prod.fst (Option.some.inj (h2.symm.trans live))
    exact G.signers.apart i' r r' z hz y hy (fun t => ne (by rw [t])) _ mem h1
  · rw [ez]
    refine ⟨n1.erase _, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := (n1.mem_erase_iff).1 hb
    obtain ⟨m', rfl, hm⟩ := lv b h2
    exact ⟨m', rfl, keep (fun t => h1 (by rw [t])) hm⟩
  · rw [ez]; rw [ez] at H new; exact fun u hu => (List.mem_append.1 hu).elim (H u) (new u)
  · rw [ez]; exact nd

/-- A take that passes. -/
theorem take_passed [Wide] (G : Good O key ω T k s x) (hz : k.signers i r = some z) (rc : Reach ω s' ∧ Extends s s') {b rid shown given : Bytes}
    (hb : GyreHelped.Small b) (sm : GyreHelped.Small z.held) (rules : q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0)) {m share pk}
    (live : s.nonces[m]? = some (i, true)) (mem : ofFn (dig m) ∈ z.live) (num : ((requestOf r q).nonces i).val = m) {y : Spoken c} {l : ℕ}
    (hl : l = k.labels.idxOf y)
    (e : s' = { s with nonces := s.nonces.set m (i, false), takes := s.takes ++
      [(i, y.2, namedAt O key i r (q.S (c.setting r 0)) (dig l))] })
    (hk : holderKey GyreHelped.expand slots ω s i r = some (share, pk)) (hy : y ∈ k.labels) (inp : y.1 = [ofFn (dig r), rid, q.bytes, shown])
    (run : y.2.rid.run = r) (req : y.2.req = requestOf r q) {lane : Fin q.groups.length → Fin c.k → Lane}
    (pub : y.2.pub = ofFn fun p l => ((lane p l).1, (lane p l).d)) (spoke : ∀ a ∈ q.A (c.setting r 0), a ∉ c.Ch → (a, y) ∈ k.spoken)
    (tags : given = xorAll ((q.A (c.setting r 0)).map fun a =>
      GyreHelped.mac O (ofFn (key r (.inr i) (.inl a))) a i (dig l)))
    (spec : ∀ (O' : Oracles) (y : HolderKey (c.setting r pk)), y.me = i → accept O' y z.live b =
      if given ≠ xorAll ((q.A (c.setting r 0)).map fun a => GyreHelped.mac O' (y.helper a) a i (labelOf O' (c.setting r pk) rid q shown)) then
        (.error .Echo, z.live.erase (ofFn (dig m)))
      else (.ok ((List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
        ⟨(labelOf O' (c.setting r pk) rid q shown, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), (lane p s).d,
          .of (q.S (c.setting r 0)) fun t => ∑ a ∈ (requestOf r q).senders, helperWeight (requestOf r q).senders a (lanePt s) *
            GyreHelped.masks O' (y.helper a) a i (labelOf O' (c.setting r pk) rid q shown) q.groups[p] t⟩), z.live.erase (ofFn (dig m)))) :
    let new := (List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
      (((dig l, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), .held) :
        GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)
    Follows' O key ω T x g (.take i r b) (.ok (le 8 new.length)) (.masks l y (q.S (c.setting r 0))
      (q.groups.flatMap fun g => ((q.A (c.setting r 0)).filter (· ∉ c.Ch)).map fun a => (ofFn (key r (.inr i) (.inl a)), g, a, i)))
      (k.put i r ⟨z.live.erase (ofFn (dig m)), z.issued, z.held ++ new.reverse⟩) s' := by
  intro new
  obtain ⟨hi, share', pk', hk', -, hd, nh, code⟩ := G.signers.ok i r z hz
  cases hk.symm.trans hk'
  obtain ⟨-, -, -, -, f5, -⟩ := rules.1.facts
  set k' := k.put i r ⟨z.live.erase (ofFn (dig m)), z.issued, z.held ++ new.reverse⟩ with hk'
  have lt : l < k.labels.length := hl ▸ List.idxOf_lt_length_of_mem hy
  have l2 : l < 2 ^ 512 := by have := G.labels.nodup.2; omega
  have cached (n : Fq) (hn : n ∈ q.groups) (a) (ha : a ∈ q.A (c.setting r 0)) (ht : a ∉ c.Ch) : (T (.stream y.2 n.val a i)).isSome :=
    (G.labels.spoken a y (spoke a ha ht)).2.2 _ (req ▸ mem_groups.2 ⟨n, hn, rfl⟩) i (req ▸ mem_signers.2 rules.2) hi
  have att (n : Fq) (t : Fin c.k) : k.attempt (dig l, .ofNat _ n.val, .ofNat _ t.val) = some (y.2, n.val, t) := by
    have h1 : (Fin.ofNat (2 ^ 32) n.val).val = n.val := Nat.mod_eq_of_lt (value_lt n)
    have h2 : (Fin.ofNat (2 ^ 32) t.val).val = t.val := Nat.mod_eq_of_lt (by
      have := t.2; obtain ⟨-, ⟨_, _, _, _⟩, ⟨_, _⟩, -⟩ := c.valid; omega)
    simp only [Book.attempt, number_dig l2, List.getElem?_eq_getElem lt, Option.bind_some, h1, h2, t.2, dif_pos]
    simp [hl]
  have untaken (n t) : s.took (y.2, n, t) i = none := by
    rw [Engine.State.took, Option.map_eq_none_iff, List.find?_eq_none]
    rintro ⟨i', lab, nm⟩ hm t
    obtain ⟨rfl, rfl⟩ : i' = i ∧ lab = y.2 := by simpa using t
    have := (G.reach.basic.takes _ _ _ hm).2.2.2.2.1
    rw [req, num, live] at this
    cases this
  have fresh (p : Fin q.groups.length) (t : Fin c.k) (h : (lane p t).1 = false) : HeldOk O key T k' s' i r
      ((dig l, .ofNat _ q.groups[p].val, .ofNat _ t.val), q.S (c.setting r 0), .held) (y.2, q.groups[p].val, t) (lane p t).d := by
    have un := untaken q.groups[p].val t
    refine ⟨⟨att _ _, run⟩, ⟨by rw [req]; rfl, rules.2⟩, ?_, ?_, by rw [e]; exact take_unsent G.reach un,
      fun a ha ht => cached _ (List.getElem_mem _) a (mem_senders.1 (req ▸ ha)) ht⟩
    · rw [Engine.State.took, Option.map_eq_none_iff] at un
      rw [e, Engine.State.took, List.find?_append, un]; simp
    · have nd : (q.groups.map (·.val)).Nodup := rules.1.2.1.map (ZMod.val_injective _)
      have : (requestOf r q).groups.idxOf? q.groups[p].val = some p.val := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨(List.length_map _).symm ▸ p.2, List.getElem_map _, fun j hj t => ?_⟩
        have := nd.getElem_inj_iff (i := j) (j := p) (hi := by simp; omega) (hj := by simp)
        simp only [requestOf, List.getElem_map] at t this
        have := this.1 t; omega
      simp only [Name.pub, req, this, pub, Option.bind_some, List.getElem?_ofFn, p.2, dif_pos, Option.map_some, h]
  have inNew {u} (hu : u ∈ new) : ∃ (p : Fin q.groups.length) (t : Fin c.k), (lane p t).1 = false ∧
      u = ((dig l, .ofNat _ q.groups[p].val, .ofNat _ t.val), q.S (c.setting r 0), .held) := by
    obtain ⟨p, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    exact ⟨p, t, by simpa using (List.mem_filter.1 ht).2, rfl⟩
  have nd : ((z.held ++ new.reverse).map fun h => k.attempt h.1).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nh, ?_, fun a ha a' ha' t => ?_⟩
    · rw [List.map_reverse, List.nodup_reverse, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun p _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne fun p _ p' _ ne => ?_⟩
      · rw [List.map_map]
        refine ((List.nodup_finRange _).filter _).map fun t t' h => ?_
        simpa only [Function.comp, att, Option.some.injEq, Prod.mk.injEq, true_and] using h
      · simp only [Function.onFun, List.map_map, List.disjoint_left, List.mem_map, Function.comp, att]
        rintro _ ⟨t, -, rfl⟩ ⟨t', -, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
        exact ne (Fin.ext (rules.1.2.1.getElem_inj_iff.1 (ZMod.val_injective _ h.1)).symm)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ha'
      obtain ⟨p, t', -, rfl⟩ := inNew (List.mem_reverse.1 hu')
      obtain ⟨a, d, H⟩ := hd u hu
      obtain rfl := Option.some.inj (H.named.1.symm.trans (t.trans (att _ _)))
      have := H.took
      rw [untaken] at this; cases this
  obtain ⟨O', hO⟩ : ∃ O', O' = masked O T l y (q.S (c.setting r 0)) (q.groups.flatMap fun g =>
    ((q.A (c.setting r 0)).filter (· ∉ c.Ch)).map fun a => (ofFn (key r (.inr i) (.inl a)), g, a, i)) := ⟨_, rfl⟩
  have dg (l' p) : O'.digest l' p = if (l', p) = (label "label", y.1) then dig l else O.digest l' p := by
    rw [hO]; exact masked_digest O _ _
  have mc (k a j d) : GyreHelped.mac O' k a j d = GyreHelped.mac O k a j d := by rw [hO]; exact masked_mac O _ _ _ _
  refine .inr ⟨by simp, O', ?_, take_call hb sm (fun p => ?_) code
    (take_struck G hz rc live mem e hk rfl (fun u hu => ?_) nd) fun sp me hl' _ t => ?_⟩
  · rw [hO]
    refine has_masks O key fun w hw => ?_
    obtain ⟨n, hn, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact cached n hn a (List.mem_filter.1 ha).1 (of_decide_eq_true (List.mem_filter.1 ha).2)
  · rw [dg, dg, if_neg fun t => absurd (Prod.mk.inj t).1 (by decide), if_neg fun t => absurd (Prod.mk.inj t).1 (by decide)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p, t, h, rfl⟩ := inNew (List.mem_reverse.1 hu); exact ⟨_, _, fresh p t h⟩
  · have lab : labelOf O' (c.setting r pk) rid q shown = dig l := (dg _ _).trans (if_pos (by rw [inp]; rfl))
    refine ⟨_, _, _, (spec O' _ me).trans (if_neg (not_not.2 (by rw [lab, hl']; simp only [mc]; exact tags))), rfl, rfl, ?_, rfl, ?_⟩
    · simp only [Except.map, new, List.length_flatMap, List.length_map]
    · refine List.rel_append ((take_held (k := k) (s := s) (k' := k') (s' := s') rfl rc.2.takes (by rw [e]; exact ⟨rfl, rfl, rfl⟩) hd).2 _ _ t) ?_
      rw [List.map_reverse]
      refine List.rel_reverse ?_
      simp only [Except.toOption, Option.getD_some, List.map_flatMap, List.map_map, new]
      refine List.rel_flatMap (R := fun a b => a = b) (List.forall₂_same.2 fun _ _ => rfl) fun p p' e' => ?_
      subst e'
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun t ht => ⟨by simp only [Function.comp, lab], rfl, rfl, fun a d H => ?_⟩
      obtain ⟨rfl, rfl⟩ := (fresh p t (by simpa using (List.mem_filter.1 ht).2)).unique H List.prefix_rfl
      refine ⟨rfl, ?_⟩
      simp only [Function.comp, lab, hl']
      exact take_share f5 req (List.getElem_mem _) t hO

theorem step_take [Wide] (i : Fin c.N) (r : Run c.p) (b : Bytes) : Step O key (.take i r b) := by
  intro ω T k s x g v h k' s' G D
  have rc := D.reach G.reach
  simp only [shim, toParty] at D
  rcases hz : k.signers i r with _ | z <;> rw [hz] at D
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  dsimp only at D
  split_ifs at D with hb sm
  rotate_left
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  unfold take at D
  rcases rd : read (takeBytes c.k) b with _ | ⟨⟨q, rid, shown, given⟩, fits⟩ <;> rw [rd] at D <;> dsimp only at D
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e
    exact take_refused G hz hb sm fun pk y _ => by rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
  by_cases rules : q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0)
  swap
  · rw [if_pos rules] at D
    obtain ⟨e, rfl⟩ := did_pure.1 D; cases e
    exact take_refused G hz hb sm fun pk y me => by
      rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]; exact if_pos (me ▸ rules)
  rw [if_neg (not_not.2 rules)] at D
  rcases sh : read (shownBytes (g := q.groups.length) (k := c.k)) shown with _ | lane <;> rw [sh] at D <;> dsimp only at D
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e
    exact take_refused G hz hb sm fun pk y me => by
      rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
      dsimp only
      rw [if_neg (not_not.2 (me ▸ rules)), show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh]
  by_cases mem : q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] ∈ z.live
  swap
  · rw [if_pos mem] at D
    obtain ⟨e, rfl⟩ := did_pure.1 D; cases e
    exact take_refused G hz hb sm fun pk y me => by
      rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
      dsimp only
      rw [if_neg (not_not.2 (me ▸ rules)), show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh]
      exact if_pos (me ▸ mem)
  rw [if_neg (not_not.2 mem)] at D
  obtain ⟨hi, share, pk, hk, ⟨-, lv⟩, hd, nh, code⟩ := G.signers.ok i r z hz
  obtain ⟨m, em, live⟩ := lv _ mem
  have num : ((requestOf r q).nonces i).val = m := by rw [requestOf_nonce rules.2, em, nonceOf_dig (take_lt G.reach live)]
  have rq := requestOf_rules rules.1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.1.facts
  rw [em] at D mem
  -- what the specification does under any oracles
  have unfold' (O' : Oracles) (y : HolderKey (c.setting r pk)) (me : y.me = i) : accept O' y z.live b =
      if given ≠ xorAll ((q.A (c.setting r 0)).map fun a => GyreHelped.mac O' (y.helper a) a i (labelOf O' (c.setting r pk) rid q shown)) then
        (.error .Echo, z.live.erase (ofFn (dig m)))
      else (.ok ((List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
        ⟨(labelOf O' (c.setting r pk) rid q shown, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), (lane p s).d,
          .of (q.S (c.setting r 0)) fun t => ∑ a ∈ (requestOf r q).senders, helperWeight (requestOf r q).senders a (lanePt s) *
            GyreHelped.masks O' (y.helper a) a i (labelOf O' (c.setting r pk) rid q shown) q.groups[p] t⟩), z.live.erase (ofFn (dig m))) := by
    subst me
    rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
    dsimp only
    refine (if_neg (not_not.2 rules)).trans ?_
    rw [show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh, ← em]
    exact if_neg (not_not.2 (em ▸ mem))
  have refuse (e : s' = { s with nonces := s.nonces.set m (i, false) }) (lab : Dig) (P : Fin c.M → Bool) :
      let A : List (Fin c.M) := q.A (c.setting r 0)
      let pair (a : Fin c.M) := ofFn (key r (.inr i) (.inl a))
      (given = xorAll (A.map fun a => GyreHelped.mac O (pair a) a i lab) → ∃ a ∈ A, a ∉ c.Ch ∧ P a) →
      Follows' O key ω T x g (.take i r b) (.error .Echo) (.refused [ofFn (dig r), rid, q.bytes, shown] lab
        (if given = xorAll (A.map fun a => GyreHelped.mac O (pair a) a i lab) then
          (((A.filter (· ∉ c.Ch)).filter P).head?).map fun a =>
            ((label "mac", [pair a, le 4 a, le 4 i, ofFn lab]), GyreHelped.mac O (pair a) a i lab) else none))
        (k.put i r { z with live := z.live.erase (ofFn (dig m)) }) s' := by
    intro A pair lack
    have dg (w : Option (Inp × Bytes)) : (w.toList.foldl (setMac c) (setDigest O (label "label", [ofFn (dig r), rid, q.bytes, shown]) lab)).digest =
        (setDigest O (label "label", [ofFn (dig r), rid, q.bytes, shown]) lab).digest := by cases w <;> rfl
    refine .inr ⟨by simp, _, has_pure, take_call hb sm (fun p => by rw [dg]; exact take_setDigest (l := "label") (by decide) O _ _ p) code
      (take_struck G hz rc (more := []) live mem e hk (by simp) (by simp) (by simpa using nh)) fun sp me hl _ t => ⟨.error .Echo, _, [], ?_, rfl, rfl, rfl, rfl, ?_⟩⟩
    · rw [unfold' _ _ me, if_pos]
      rw [labelOf, dg, show (setDigest O (label "label", [ofFn (dig r), rid, q.bytes, shown]) lab).digest (label "label")
        [(c.setting r pk).kid, rid, q.bytes, shown] = lab from if_pos rfl, hl]
      split_ifs with right
      · obtain ⟨a, ha, hc, hP⟩ := lack right
        rcases h1 : ((A.filter (· ∉ c.Ch)).filter P).head? with _ | a₁
        · exact absurd (List.mem_filter.2 ⟨List.mem_filter.2 ⟨ha, by simpa using hc⟩, hP⟩) (List.head?_eq_none_iff.1 h1 ▸ List.not_mem_nil)
        · rw [right]; exact take_spoiled f6 (List.mem_filter.1 (List.mem_filter.1 (List.mem_of_head? h1)).1).1 _ rfl pair i lab
      · exact right
    · simpa using (take_held (k := k) (s := s) (k' := k.put i r { z with live := z.live.erase (ofFn (dig m)) }) (s' := s') rfl rc.2.takes
        (by rw [e]; exact ⟨rfl, rfl, rfl⟩) hd).2 _ _ t
  split at D
  · rename_i no
    obtain ⟨u, s₁, D₁, D₂⟩ := did_bind.1 D
    obtain ⟨e, rfl⟩ := did_pure.1 D₂; cases e
    rcases take_accept (lab := ⟨⟨r, 0, 0⟩, requestOf r q, []⟩) hi rq (mem_signers.2 rules.2) num live D₁ with ⟨-, e⟩ | ⟨-, said, -⟩
    · refine refuse e _ _ fun right => ?_
      rcases fd : k.labels.find? (·.1 = [ofFn (dig r), rid, q.bytes, shown]) with _ | y
      · obtain ⟨a, ha, ht⟩ := take_honest rq
        exact ⟨a, mem_senders.1 ha, ht, @decide_eq_true _ (_) fun u hu => by rw [fd] at hu; cases hu⟩
      · have := Option.filter_eq_none_iff.1 no y fd
        by_contra all
        refine this (@decide_eq_true _ (_) ⟨fun a ha hc => by_contra fun n => all ⟨a, ha, hc, @decide_eq_true _ (_) fun u hu => ?_⟩, right⟩)
        rw [fd] at hu; cases hu; exact n
    · obtain ⟨a, ha, ht⟩ := take_honest rq
      exact absurd rfl (G.labels.said a _ (said a ha ht))
  rename_i y found
  obtain ⟨fd, ok'⟩ := Option.filter_eq_some_iff.1 found
  obtain ⟨spoke, tags⟩ := @of_decide_eq_true _ (_) ok'
  rw [fd, Option.elim_some] at tags
  have hy : y ∈ k.labels := List.mem_of_find?_eq_some fd
  have inp : y.1 = [ofFn (dig r), rid, q.bytes, shown] := by simpa using List.find?_some fd
  obtain ⟨q', rid', lane', fits', -, e1, req, pub⟩ := G.labels.formed y hy
  rw [inp] at e1
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e1, -, e2, e3⟩ := e1
  have run : y.2.rid.run = r := Fin.ext (dig_inj (run_lt _) (run_lt _) e1.symm)
  obtain rfl : q = q' := (Request.bytes_inj (a := []) (b := []) fits.1 fits' (by simpa using e2)).1
  obtain rfl : lane = lane' := Hand.shownBytes_injective ((read_some sh).trans e3)
  rw [run] at req
  obtain ⟨u, s₁, D₁, D₂⟩ := did_bind.1 D
  rcases take_accept hi (req ▸ rq) (req ▸ mem_signers.2 rules.2) (req ▸ num) live D₁ with ⟨rfl, e⟩ | ⟨rfl, -, e⟩
  · have hs : (holderKey GyreHelped.expand slots ω s i r).isSome := by rw [hk]; rfl
    have born := _root_.GyreHelped.Links.born_of_key c.ok G.reach hs
    have lv : s.nonces[(y.2.req.nonces i).val]? = some (i, true) := by rw [req, num]; exact live
    rw [did_move] at D₁
    simp only [answerAt, answer, answerWith, lv, under_pure] at D₁
    rw [if_pos ⟨hi, trivial, req ▸ rq, req ▸ mem_signers.2 rules.2⟩, if_pos ⟨fun a ha hc =>
      (G.labels.spoken a y (spoke a (mem_senders.1 (req ▸ ha)) hc)).2.1, run ▸ born, run ▸ hs⟩] at D₁
    cases (Prod.mk.inj D₁).1
  obtain ⟨e', rfl⟩ := did_pure.1 D₂
  cases e'
  exact take_passed G hz rc hb sm rules live mem num rfl e hk hy inp run req pub spoke tags unfold'
end Refine.GyreHelpedBatch.Play
