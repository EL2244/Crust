import Refine.GraupelReshare.Proof.NewRun
import Refine.GraupelReshare.Proof.Weigh
import Refine.GraupelReshare.Proof.LeadCapsules
/-! # Round 2: the keys of a run -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay Lead
namespace Link
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
/-- The key of me with k, from the capsule s that went out with its secret, and the capsule that came. -/
def linked (dk : Host) (me k : Number) (tid : Digest) (s : Capsule × Key) (got : Capsule) : Key :=
  let half (x : Key) (a b : Number) := C.F.prf x (.pair a b tid (if me < k then s.1 else got) (if me < k then got else s.1))
  _root_.Graupel.xor (half s.2 me k) (half (C.M.decaps dk got) k me)
theorem links_run (me : Number) (tid : Digest) : ∀ (n : ℕ) (e : Fin n → Number) (caps : Fin n → Option Capsule) (g : Reshare.Ring C.M.kem),
    e.Injective → let g' := (C.run c g (each n fun k => (caps k).elim (pure ()) fun got => keys (.link r me (e k) tid got))).2
    g'.dk = g.dk ∧ g'.hk = g.hk ∧ g'.held = g.held ∧ (∀ j, (∀ k, e k ≠ j) → g'.made r j = g.made r j) ∧
      ∀ k, ∀ got ∈ caps k, ∀ s ∈ g.sent r (e k), g'.made r (e k) = linked C g.dk me (e k) tid s got
  | 0, _, _, g, _ => by simp only [each, run_pure]; exact ⟨trivial, trivial, trivial, fun _ _ => trivial, (·.elim0)⟩
  | n + 1, e, caps, g, he => by
    rw [Common.each_succ, run_bind, run_bind, run_pure]
    set g₁ := (C.run c g ((caps 0).elim (pure ()) fun got => keys (.link r me (e 0) tid got))).2 with hg
    have one : g₁.dk = g.dk ∧ g₁.hk = g.hk ∧ g₁.held = g.held ∧ (∀ j ≠ e 0, g₁.made r j = g.made r j ∧ g₁.sent r j = g.sent r j) ∧
        ∀ got ∈ caps 0, ∀ s ∈ g.sent r (e 0), g₁.made r (e 0) = linked C g.dk me (e 0) tid s got := by
      rw [hg]
      rcases caps 0 with _ | got
      · simp
      rw [Option.elim_some, run_keys, Reshare.Ring.answer]
      rcases g.sent r (e 0) with _ | s
      · simp
      · refine ⟨rfl, rfl, rfl, fun j hj => by simp [put, hj], ?_⟩
        rintro _ ⟨⟩ _ ⟨⟩; simp [put, linked]
    obtain ⟨a1, a2, a3, a4, a5⟩ := one
    obtain ⟨b1, b2, b3, b4, b5⟩ := links_run me tid n (fun k => e k.succ) (fun k => caps k.succ) g₁
      fun a b h => Fin.succ_injective _ (he h)
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun j hj => (b4 j fun k => hj _).trans (a4 j (hj 0).symm).1, ?_⟩
    refine Fin.cases (fun got h s hs => ?_) fun k got h s hs => ?_
    · rw [b4 _ fun k h => Fin.succ_ne_zero k (he h), a5 got h s hs]
    · rw [b5 k got h s (by rw [(a4 _ fun h => Fin.succ_ne_zero k (he h)).2]; exact hs), a1]

theorem pair_key_spec (a b : Usize) (tid : Str 64#usize) (x y s t : Slice U8) (me k : Number) (sent : Capsule × Key) (got : Capsule)
    (dk : Host) (ha : Counts a me) (hb : Counts b k) (hx : Are x.val sent.1) (hy : Are y.val got) (hs : Are s.val sent.2)
    (ht : Are t.val (C.M.decaps dk got)) : @graupel_reshare.kem_pair_key C.X a b tid x y s t ⦃ v =>
      Are v.val.val (linked C dk me k (dig tid) sent got) ⦄ := by
  have lt : a < b ↔ me < k := by rw [Fin.lt_def]; show a.val < b.val ↔ _; omega
  have pick : (if a < b then .ok (x, y) else .ok (y, x) : Result (Slice U8 × Slice U8)) ⦃ p =>
      Are p.1.val (if me < k then sent.1 else got) ∧ Are p.2.val (if me < k then got else sent.1) ⦄ := by
    by_cases h : me < k
    · rw [if_pos (lt.2 h), if_pos h, if_pos h]; exact ok_of ⟨hx, hy⟩
    · rw [if_neg (mt lt.1 h), if_neg h, if_neg h]; exact ok_of ⟨hy, hx⟩
  unfold graupel_reshare.kem_pair_key
  refine spec_bind pick ?_
  rintro ⟨lo, hi⟩ ⟨h1, h2⟩
  refine spec_bind (C.prfs.pair s a b tid lo hi _ me k _ _ hs ha hb h1 h2) fun u hu => ?_
  step as ⟨z1, e1⟩
  refine spec_bind (C.prfs.pair t b a tid lo hi _ k me _ _ ht hb ha h1 h2) fun w hw => ?_
  step as ⟨z2, e2⟩
  step as ⟨z, ez⟩
  unfold graupel_reshare.kem_pair_key_loop graupel.pads.PAIR_KEY
  refine index_loop _ (fun n (v : zeroize.Zeroizing (Str 32#usize)) => ∀ j < n, byte v.val.val[j]! = byte u.val[j]! ^^^ byte w.val[j]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi hn hv
    have hi' : i.val < 32 := hi
    simp only [graupel_reshare.kem_pair_key_loop.body, hn, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨d, _, hd⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases e : j = i.val
    · subst e
      have : v'.val[i.val]! = d := by rw [hv']; simp [hi']
      rw [this, byte_xor p q d hd, hp, hq, e1, e2, getElem!_pos u.val _ (by simpa using hi'), getElem!_pos w.val _ (by simpa using hi')]
    · have : v'.val[j]! = v.val.val[j]! := by rw [hv']; simp [List.getElem?_set, Ne.symm e]
      rw [this, hv j (by omega)]
  · intro it it' v hn hv
    simp only [graupel_reshare.kem_pair_key_loop.body, hn, bind_tc_ok]
    refine ok_of ⟨_, rfl, List.ext_getElem (by simp) fun j h1 h2 => ?_⟩
    have hj : j < 32 := by simpa using h2
    have get {l : List U8} {f : Key} (h : Are l f) : byte l[j]! = f ⟨j, hj⟩ := by
      have hl : j < l.length := by rw [← bytes_length, h]; simpa using hj
      have := congrArg (·[j]?) h
      simpa only [bytes, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, List.getElem?_ofFn, hj, _root_.dite_true,
        Option.some.injEq, getElem!_pos l j hl] using this
    have := hv j hj
    rw [get hu, get hw, getElem!_pos _ _ (by simpa using hj)] at this
    rw [List.getElem_ofFn]
    simp only [bytes, List.getElem_map]
    exact this

variable {C c g} {o : Role C.L}
theorem link_spec (x : graupel_reshare.Run) (host : Str 64#usize) (other : Usize) (u v s : Slice U8) (k : Number) (sent got)
    (hx : C.HoldsRun c g x o) (hh : Are host.val g.dk) (hk : o.q.Keyed o.me k) (ho : other.val = place (members o.q) k)
    (hu : Are u.val sent.1) (hv : Are v.val got) (hs : Are s.val sent.2) : @graupel_reshare.Run.link C.X x host other u v s ⦃ b y =>
      b = true ∧ ∃ z, y = { x with keys := z } ∧ z.val.val.length = x.keys.val.val.length ∧
        Are (C.keyAt y o.q k) (linked C g.dk o.me k (dig x.task.id) sent got) ∧
        ∀ j ∈ members o.q, j ≠ k → C.keyAt y o.q j = C.keyAt x o.q j ⦄ := by
  have := usize_big
  have hm := peers_sub hk
  obtain ⟨n1, n2⟩ := numbers_at C c g x o hx (me_mem C c g x o hx)
  obtain ⟨n3, n4⟩ := numbers_at C c g x o hx hm
  have pm := place_me C c g x o hx
  have hl := hx.2.2.2.2.2.2.2.2.2.2.1
  have hp := place_lt hm
  have h256 : #(members o.q) ≤ 256 := by simpa using (members o.q).card_le_univ
  unfold graupel_reshare.Run.link graupel.pads.PAIR_KEY
  refine spec_bind (C.kems.decapsulate host v got hv) ?_
  rintro _ ⟨t, rfl, ht⟩
  rw [show fixed 64 host.val = g.dk by rw [Rust.fixed, hh]; exact fix_ofFn _] at ht
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, full_index]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with pair_key_spec C a b x.task.id u v s t.val.to_slice o.me k sent got g.dk
    (by rw [Counts, ha, ← n2, getElem!_pos x.numbers.val _ n1]; congr 2) (by rw [Counts, hb, ← n4, getElem!_pos x.numbers.val _ n3]; congr 2) hu hv hs
    (by simpa using ht) as ⟨key, hkey⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s1, back, hs1, hlen, hback⟩
  have kl : key.val.val.length = 32 := by simp
  have : s1.length = key.val.to_slice.length := by simp only [Slice.length] at hlen ⊢; rw [hlen, to_slice_val, kl]; omega
  step as ⟨s3, hs3⟩
  have e : (back s3).val = x.keys.val.val.setSlice! (32 * place (members o.q) k) key.val.val := by
    rw [hback, hs3, ← ho, ← hi]; simp [alloc.vec.Vec.setSlice!]; rfl
  have put := fun j => NewRun.block_set x.keys.val.val key.val.val (place (members o.q) k) j kl (by omega)
  refine ⟨_, rfl, by rw [e, (put 0).1], ?_, fun j hj hne => ?_⟩
  · rw [Setting.keyAt, e]; rw [show List.take 32 (List.drop (32 * #{j ∈ members o.q | j < k}) _) = _ from (put _).2.trans (if_pos rfl)]; exact hkey
  · rw [Setting.keyAt, e]; exact (put _).2.trans (if_neg fun c => hne (place_inj hj hm c))

theorem joined_tags_spec (x : graupel_reshare.Run) (rid : Digest) (hx : C.Joined c g r x o rid) :
    @graupel_reshare.Run.joined_tags C.X x ⦃ v => bytes v.val =
      row (entries fun k => if o.q.Old k ∧ k ≠ o.me then some (C.tagOf g r o rid .joined rid k o.me) else none) ⦄ := by
  have := usize_big
  have hl : x.task.signers.val.length = #(olds o.q) := by rw [← bytes_length, hx.1.2.2.1, numbers_length, card_olds]
  have hc := card_le o.q.signers
  have ho := card_olds (q := o.q)
  have pm := place_me C c g x o hx.1
  have pl : ∀ k ∈ olds o.q, k ∈ members o.q ∧ place (members o.q) k = place (olds o.q) k := fun k hk => by
    rw [olds_eq] at hk; obtain ⟨j, hj, rfl⟩ := mem_map.1 hk
    exact ⟨old_mem.2 hj, (place_old hj).trans (place_olds j).symm⟩
  let v (k : Number) : Option Key := if k ≠ o.me then some (C.tagOf g r o rid .joined rid k o.me) else none
  let G (n : ℕ) : Bytes := ((olds o.q).sort[n]?).elim [] fun k => (v k).elim [] List.ofFn
  unfold graupel_reshare.Run.joined_tags graupel_reshare.Run.joined_tags_loop
  refine spec_mono (append_loop _ G 32 _ _ (fun n => by
    simp only [G]; generalize (olds o.q).sort[n]? = s
    rcases s with _ | k
    · exact Nat.zero_le _
    · rw [Option.elim_some]; generalize v k = s; rcases s with _ | t; exacts [Nat.zero_le _, List.length_ofFn.le]) ?_ ?_) fun y hy => ?_
  · intro i it it' w hi hn hw
    obtain ⟨k, hk, e⟩ := exists_place (S := olds o.q) (k := i.val) (by scalar_tac)
    obtain ⟨hm, hp⟩ := pl k hk
    have hi' : i.val < 128 := by scalar_tac
    have hw' : w.val.length ≤ 32 * 128 := by have : w.val.length ≤ 0 + 32 * i.val := hw; omega
    simp only [graupel_reshare.Run.joined_tags_loop.body, hn, bind_tc_ok]
    change WP.spec (if (i != x.place) = true then _ else _) _
    simp only [G, ← e, sort_place hk, Option.elim_some, v]
    by_cases c' : k = o.me
    · rw [if_neg (show ¬ (i != x.place) = true by
        rw [show i = x.place from UScalar.eq_of_val_eq (by rw [pm, ← c', hp, e])]; simp)]
      exact ok_of ⟨_, rfl, by simp [c']⟩
    · rw [if_pos (show (i != x.place) = true by
        simp only [bne_iff_ne]; rintro rfl; exact c' (place_inj hm (me_mem C c g x o hx.1) (by rw [hp, e, pm])))]
      step as ⟨s, hs⟩
      refine spec_bind (tag_spec C c g r x o i s x.id k rid .joined hx hm c' (by rw [hp, e]) (by rw [hs]; decide)) fun t ht => ?_
      step as ⟨s1, hs1⟩
      step as ⟨w', hw2⟩
      exact ⟨_, rfl, by rw [hw2, bytes_append, hs1, to_slice_val, ht, if_pos c', hx.2.1]; rfl⟩
  · intro it it' w hn; simp [graupel_reshare.Run.joined_tags_loop.body, hn]
  · rw [hy, vec_len_val, hl, row_by_place (olds o.q) v G fun j hj => by simp only [G, sort_place hj, Option.elim_some]]
    refine congrArg (fun l => row (entries l)) (funext fun k => ?_)
    simp only [v, mem_olds, ite_and]
end Link
end Refine.GraupelReshare
