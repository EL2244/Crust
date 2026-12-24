import Refine.SeedEngine.Proof.Link.GapCells
/-! # The tested wire of the ties -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open ControlFlow
variable {P : Plan} {s : store.Store} {x : Mem} {y : Linked} {R : Type} [CommRing R] {M : U32}

/-- What the sums u add to sum t under the modulus m. -/
def noted (R : Type) [CommRing R] (P : Plan) (x : Mem) (m t : ℕ) (u : Sums) : R :=
  if u.modulus.val = m then (residue m (x.points u.nu.val) t + noteAt P x u t : R) else 0
theorem sum_filter_ite {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → R) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem take_sum {α : Type} [Inhabited α] (l : List α) (f : α → R) {k : ℕ} (h : k < l.length) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k]! := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append, getElem!_pos l k h]; simp

theorem gapDealer_spec (h : Linking P s x) (hM : Modulo M R) (m : Usize) (hm : M.val = modValue m.val) {v : alloc.vec.Vec Dealer}
    (ev : v.val = dealers P) (p c : Usize) (hp : p.val < (dealers P).length) (hc : c.val = (dealerAt P p.val).sums.val.length)
    (t : ∀ u ∈ (dealerAt P p.val).sums.val, (x.points u.nu.val).There ∧ (replyAt P x u.gaps.val).There)
    {n} {G : ℕ → ℕ → R} (out : alloc.vec.Vec (Array U32 26#usize)) (ho : Cells M out.val n G) (hn : 0 < n) :
    link.State.gap_loop0_loop0 ⟨0#usize, c⟩ P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots P.parties P.nodes P.steps
      P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals
      s m v out M p ⦃ r => Cells M r.val n fun a t =>
        G a t + if a = 0 ∧ t < sumCount m.val then ((dealerAt P p.val).sums.val.map (noted R P x m.val t)).sum else 0 ⦄ := by
  have hd := dealerOk h.link hp
  unfold link.State.gap_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U32 26#usize)) => Cells M r.val n fun a t => G a t +
    if a = 0 ∧ t < sumCount m.val then (((dealerAt P p.val).sums.val.take k).map (noted R P x m.val t)).sum else 0) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · rintro k it it' o hk e u
    simp only [link.State.gap_loop0_loop0.body, e, bind_tc_ok]
    rw [hc] at hk
    refine spec_bind (dealer_at ev p hp) ?_
    rintro _ rfl
    refine spec_bind (cell_spec _ k hk) fun z ez => ?_
    have mem : z ∈ (dealerAt P p.val).sums.val := ez ▸ sumsAt_mem hk
    obtain ⟨s3, s4, -⟩ := hd.sums z mem
    obtain ⟨t1, t2⟩ := t z mem
    refine spec_bind (point_is h.stands _ s3.1) fun d1 h1 => ?_
    rw [s3.2.1, s3.2.2] at h1
    obtain ⟨-, a2, a3⟩ := tied_words h1
    step as ⟨nu, hnu⟩
    refine spec_bind (reply_is h.showing _ s4 t2) fun d2 h2 => ?_
    obtain ⟨-, b2, b3⟩ := tied_words h2
    step as ⟨e, he⟩
    have a1 := tied_word h1
    have b1 := tied_word h2
    rw [← hnu] at a1 a2 a3
    rw [← he] at b1 b2 b3
    have sz := sizes (sums_modulus hd mem).1
    split <;> rename_i c
    · rw [bind_tc_ok]
      subst c
      have ln : nu.len.val = sumCount z.modulus.val := by simpa using a3 t1
      step with notes_spec hM o u hn nu e nu.len (by omega) (by simp) (by rw [b3 t2, ln]) (fun z hz => hm ▸ a2 z hz)
        (fun z hz => hm ▸ b2 z hz) as ⟨r, hr⟩
      refine ⟨_, rfl, hr.congr fun a _ t _ => ?_⟩
      rw [take_sum _ _ hk, ← ez, ln]
      split
      · rw [noted, if_pos rfl, a1, b1, add_assoc]; rfl
      · rw [add_zero]
    · rw [bind_tc_ok]
      have c : ¬ z.modulus.val = m.val := fun e => c (UScalar.eq_of_val_eq e)
      apply spec_bind (Pₘ := fun r => r = o)
      · unfold link.State.gap_loop0_loop0_loop0
        refine index_loop _ (fun _ r => r = o) _ _ _ _ le_rfl rfl (fun i _ _ _ hi => by simp at hi) ?_
        rintro it it' _ e rfl
        simp only [link.State.gap_loop0_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl⟩
      rintro _ rfl
      refine (spec_ok _).2 ⟨_, rfl, u.congr fun a _ t _ => ?_⟩
      rw [take_sum _ _ hk, ← ez, noted, if_neg c, add_zero]
  · rintro it it' o e u
    simp only [link.State.gap_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hc, List.take_length] at u⟩

theorem dealers_spec (h : Linking P s x) (hM : Modulo M R) (m : Usize) (hm : M.val = modValue m.val) {v : alloc.vec.Vec Dealer}
    (ev : v.val = dealers P) (t : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, (x.points u.nu.val).There ∧ (replyAt P x u.gaps.val).There)
    {n} (out : alloc.vec.Vec (Array U32 26#usize)) (ho : Cells (R := R) M out.val n 0) (hn : 0 < n) :
    link.State.gap_loop0 ⟨0#usize, v.len⟩ P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots P.parties P.nodes P.steps
      P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals
      s m v out M ⦃ r => Cells M r.val n fun a t =>
        if a = 0 ∧ t < sumCount m.val then ((dealers P).map fun d => (d.sums.val.map (noted R P x m.val t)).sum).sum else 0 ⦄ := by
  unfold link.State.gap_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U32 26#usize)) => Cells M r.val n fun a t => if a = 0 ∧ t < sumCount m.val then
    (((dealers P).take k).map fun d => (d.sums.val.map (noted R P x m.val t)).sum).sum else 0) _ _ _ _ (by simp)
    (ho.congr fun _ _ _ _ => by simp) ?_ ?_
  · rintro p it it' o hp e u
    simp only [link.State.gap_loop0.body, e, bind_tc_ok]
    have hp : p.val < (dealers P).length := by rw [← ev]; simpa using hp
    refine spec_bind (dealer_at ev p hp) ?_
    rintro _ rfl
    refine spec_bind (gapDealer_spec h hM m hm ev p _ hp (by simp) (t _ (dealerAt_mem hp)) o u hn) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, hr.congr fun a _ t _ => ?_⟩
    split_ifs
    · rw [take_sum _ _ hp]; rfl
    · simp
  · rintro it it' o e u
    simp only [link.State.gap_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [ev])] at u

/-- What side k of vector i takes from sum t. -/
def sided (R : Type) [CommRing R] (P : Plan) (y : Linked) (x : Mem) (m i t k : ℕ) : R :=
  dot ((((y.weights[i]!)[t]!).drop (tiedBefore P i k)).map (↑)) ((residues m (x.points (sides P i)[k]!)).map (↑))
def tieSum (R : Type) [CommRing R] (P : Plan) (y : Linked) (x : Mem) (m a t i n : ℕ) : R :=
  ∑ k ∈ range n with (node P (sides P i)[k]!).slot.val = a, sided R P y x m i t k

theorem tie_spec (h : Linking P s x) (hM : Modulo M R) {m : ℕ} (hm : M.val = modValue m) {st : link.State}
    (e1 : nats3 st.weights = y.weights) (hy : Shaped P y) (ly : y.weights.length = P.ties.val.length) (i c : Usize)
    (hi : i.val < P.ties.val.length) (hc : c.val ≤ (sides P i.val).length) (em : 0 < c.val → modOf P i.val = m)
    (t : ∀ w ∈ sides P i.val, (x.points w).There) {G : ℕ → ℕ → R} (out : alloc.vec.Vec (Array U32 26#usize))
    (ho : Cells M out.val P.terms.slots.val G) :
    link.State.gap_loop1_loop0 ⟨0#usize, c⟩ st P.nodes P.ties s out M i 0#usize ⦃ st' r => st' = st ∧
      Cells M r.val P.terms.slots.val fun a t => G a t - if t < sumCount m then tieSum R P y x m a t i.val c.val else 0 ⦄ := by
  have W := h.words
  have um := umax W
  obtain ⟨c1, c2⟩ := h.link.ties _ hi
  have lw : i.val < st.weights.val.length := by
    have : st.weights.val.length = y.weights.length := by rw [← e1]; simp [nats3]
    omega
  have ew : y.weights[i.val]! = st.weights.val[i.val].val.map (nats ·.val) := by rw [← e1]; simp [nats3, lw]
  obtain ⟨w1, w2⟩ := hy.2 i.val (by omega)
  rw [ew] at w1 w2
  have w1 : st.weights.val[i.val].val.length = sumCount (modOf P i.val) := by simpa using w1
  have sz := sizes (modOf_le P i.val)
  unfold link.State.gap_loop1_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec (Array U32 26#usize) × Usize) => z.2.val = tiedBefore P i.val k ∧
    Cells M z.1.val P.terms.slots.val fun a t => G a t - if t < sumCount m then tieSum R P y x m a t i.val k else 0) _ _ _ _ (by simp)
    ⟨rfl, ho.congr fun _ _ _ _ => by simp [tieSum]⟩ ?_ ?_
  · rintro k it it' ⟨o, p⟩ hk e ⟨u1, u2⟩
    dsimp only at u1 u2
    simp only [link.State.gap_loop1_loop0.body, e, bind_tc_ok]
    obtain rfl := em (by omega)
    have hk : k.val < (sides P i.val).length := by omega
    have m := List.getElem_mem hk
    obtain ⟨n1, n2⟩ := c2 _ m
    refine spec_bind (sides_at P i hi) fun v hv => spec_bind (Proof.nats_at hv k hk) fun w hw => ?_
    rw [← hw] at n1 n2 m
    refine spec_bind (point_is h.stands w n1) fun d hd => ?_
    rw [n2] at hd
    obtain ⟨a1, a2, a3⟩ := tied_words hd
    step as ⟨side, hs⟩
    rw [← hs] at a1 a2 a3
    have a3 := a3 (t _ m)
    refine spec_bind (sides_at P i hi) fun v' hv' => spec_bind (Proof.nats_at hv' k hk) fun w' hw' => ?_
    obtain rfl : w' = w := UScalar.eq_of_val_eq (hw'.trans hw.symm)
    refine spec_bind (node_at w' n1) ?_
    rintro _ rfl
    apply spec_bind (Pₘ := fun _ : U64 => True)
    · unfold rule.TIE_SLOTS; step
    intro i4 _
    step as ⟨b, hb⟩
    subst hb
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    step as ⟨v4, hv4⟩
    have sc : tiedBefore P i.val (k.val + 1) = p.val + side.val.length := by
      rw [tiedBefore, sum_take_succ _ _ hk, ← hw', a3, u1, tiedBefore]
    have le : tiedBefore P i.val (k.val + 1) ≤ tied P i.val := sum_take_le _ _ _
    have cp := cap_eq
    have l4 : v4.len.val = sumCount (modOf P i.val) := by simpa [hv4] using w1
    step with side_spec W hM o u2 st.weights i p (node P w'.val).slot v4.len side lw (by omega) (w1.trans l4.symm)
      (h.framed.nodes _ n1).2.2.2.1 (fun z hz => hm ▸ a2 z hz) (by omega) (fun b hb => ⟨fun z hz => hm ▸ (w2 _ (List.mem_map_of_mem hb)).2 _
        (List.mem_map_of_mem hz), by
        have := (w2 _ (List.mem_map_of_mem hb)).1
        rw [nats_length] at this; omega⟩) as ⟨r, hr⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by rw [sc]; simpa using hp', hr.congr fun a _ t _ => ?_⟩
    have ek : (sides P i.val)[k.val]! = w'.val := by rw [getElem!_pos (sides P i.val) _ hk, hw']
    rw [tieSum, tieSum, sum_filter, sum_filter, sum_range_succ, ek, sided, ek, e1, images, a1, u1, l4]
    by_cases c : t < sumCount (modOf P i.val)
    · by_cases c' : a = (node P w'.val).slot.val
      · simp [c, c', sub_sub]
      · simp [c, c', Ne.symm c']
    · simp [c]
  · rintro it it' ⟨o, p⟩ e ⟨-, u⟩
    simp only [link.State.gap_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, u⟩

theorem ties_spec (h : Linking P s x) (hM : Modulo M R) (m : Usize) (hm : M.val = modValue m.val) {st : link.State}
    (e1 : nats3 st.weights = y.weights) (hy : Shaped P y) (ly : y.weights.length = P.ties.val.length)
    (t : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (x.points w).There) {G : ℕ → ℕ → R} (out : alloc.vec.Vec (Array U32 26#usize))
    (ho : Cells M out.val P.terms.slots.val G) :
    link.State.gap_loop1 ⟨0#usize, P.ties.len⟩ st P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots P.parties P.nodes P.steps
      P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals
      s m out M ⦃ r => Cells M r.val P.terms.slots.val fun a t => G a t - if t < sumCount m.val then
        ∑ i ∈ range P.ties.val.length with modOf P i = m.val, tieSum R P y x m.val a t i (sides P i).length else 0 ⦄ := by
  unfold link.State.gap_loop1
  refine index_loop _ (fun k (z : link.State × alloc.vec.Vec (Array U32 26#usize)) => z.1 = st ∧ Cells M z.2.val P.terms.slots.val
    fun a t => G a t - if t < sumCount m.val then ∑ i ∈ range k with modOf P i = m.val, tieSum R P y x m.val a t i (sides P i).length else 0)
    _ _ _ _ (by simp) ⟨rfl, ho.congr fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, o⟩ hi e ⟨rfl, u⟩
    have hi : i.val < P.ties.val.length := by simpa using hi
    simp only [link.State.gap_loop1.body, e, bind_tc_ok]
    refine spec_bind (modulus_spec P i h.link.ties hi) fun k hk => ?_
    apply spec_bind (Pₘ := fun c : Usize => c.val = if modOf P i.val = m.val then (sides P i.val).length else 0)
    · split <;> rename_i c
      · rw [if_pos (by rw [← hk, c])]
        exact spec_bind (sides_at P i hi) fun v hv => (spec_ok _).2 (len_nats hv)
      · rw [if_neg fun e => c (UScalar.eq_of_val_eq (hk.trans e))]
        exact (spec_ok _).2 rfl
    intro c hc
    step with tie_spec h hM hm e1 hy ly i c hi (by rw [hc]; split <;> omega) (fun a => by by_contra b; rw [if_neg b] at hc; omega)
      (t _ hi) o u as ⟨st', r, h1, h2⟩
    refine ⟨_, rfl, h1, h2.congr fun a _ t _ => ?_⟩
    rw [sum_filter, sum_filter, sum_range_succ, hc]
    split_ifs <;> simp [sub_sub, tieSum]
  · rintro it it' ⟨_, o⟩ e ⟨-, u⟩
    simp only [link.State.gap_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using u⟩

theorem copy_spec (out : alloc.vec.Vec (Array U32 26#usize)) (slots : Usize) (hs : slots.val ≤ out.val.length)
    (f : alloc.vec.Vec fq.F) (p : alloc.vec.Vec fp.P) (lf : f.val.length = slots.val) (lp : p.val.length = slots.val) :
    link.State.gap_loop2 ⟨0#usize, slots⟩ out f p ⦃ r r' => r.val.length = slots.val ∧ r'.val.length = slots.val ∧
      ∀ a < slots.val, (∀ t < 11, (r.val[a]!).val[t]! = (out.val[a]!).val[t]!) ∧ r'.val[a]! = out.val[a]! ⦄ := by
  unfold link.State.gap_loop2
  refine index_loop _ (fun k (z : alloc.vec.Vec fq.F × alloc.vec.Vec fp.P) => z.1.val.length = slots.val ∧ z.2.val.length = slots.val ∧
    ∀ a < k, (∀ t < 11, (z.1.val[a]!).val[t]! = (out.val[a]!).val[t]!) ∧ z.2.val[a]! = out.val[a]!) _ _ _ _ (by simp) ⟨lf, lp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨f, p⟩ hi e ⟨u1, u2, u3⟩
    dsimp only at u1 u2 u3
    simp only [link.State.gap_loop2.body, e, bind_tc_ok, Array.to_slice_mut, lift]
    have dg := Residue.degree_val
    step as ⟨f1, back, hf1, hb⟩
    step as ⟨a, ha⟩
    step as ⟨s2, hs1, hs2⟩
    have l1 : (Array.to_slice f1).length = s2.length := by simp [hs2, dg]
    step as ⟨s3, hs3⟩
    step as ⟨a1, ha1⟩
    step as ⟨p1, back1, hp1, hb1⟩
    refine ⟨_, rfl, by simp [hb, u1], by simp [hb1, u2], fun c hc => ?_⟩
    dsimp only
    rw [hb, hb1, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, Groups.get_set (by omega), Groups.get_set (by omega)]
    split_ifs with z
    · subst z
      rw [getElem!_pos out.val _ (by omega)]
      refine ⟨fun t ht => ?_, ha1⟩
      rw [← ha, Array.from_slice_val _ _ (by rw [hs3]; simpa [dg] using hs2), hs3, hs1, dg]
      simp_lists
    · exact u3 c (by omega)
  · rintro it it' ⟨f, p⟩ e u
    simp only [link.State.gap_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u⟩

theorem isVec_p26 {a b c : ℕ} (l : alloc.vec.Vec fp.P) (hl : l.val.length = c) (h : RedPs l.val) :
    IsVec a b .P26 c (.P l) (.p26 (elsP l.val)) := ⟨rfl, hl, h, rfl⟩

/-- The rows hold the parts of the gap under the modulus m, and both forms copy them. -/
theorem gap_rows (h : Linking P s x) (hM : Modulo M R) (m slots : Usize) (h1 : m.val ≤ 1) (hm : M = if m.val = 0 then mldsa.ring.Q else fp.MOD)
    {st} (e1 : nats3 st.weights = y.weights) (hy : Shaped P y) (n : GapNeeds P y x) (hs : slots.val ≤ P.terms.slots.val) :
    link.State.gap st P s m slots ⦃ r => ∃ (f : alloc.vec.Vec fq.F) (p : alloc.vec.Vec fp.P), r = (if m.val = 0 then .F f else .P p) ∧
      f.val.length = slots.val ∧ p.val.length = slots.val ∧ ∀ a < slots.val,
        (∀ t < 11, In M (f.val[a]!).val[t]! (if t < sumCount m.val then gapAt R P y x m.val a t else 0)) ∧
        ∀ t < 26, In M (p.val[a]!).val[t]! (if t < sumCount m.val then gapAt R P y x m.val a t else 0) ⦄ := by
  obtain ⟨n1, n2, n3⟩ := n
  unfold link.State.gap
  step with link_spec h.link as ⟨l, hl, _⟩
  step with fromElem_spec (core.clone.CloneArray 26#usize core.clone.CloneU32) (Array.repeat 26#usize 0#u32) (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 26#usize 0#u32) fun _ _ => rfl)
    exact e) P.terms.slots as ⟨o, ho⟩
  have c0 : Cells (R := R) M o.val P.terms.slots.val 0 := ⟨by simp [ho], fun a ha t ht => by
    have : ((o.val[a]!).val[t]!).val = 0 := by
      rw [show o.val[a]! = Array.repeat 26#usize 0#u32 by simp [ho, ha], Array.repeat_val]; exact Residue.replicate_zero rfl _ _
    exact ⟨this ▸ hM.pos, by rw [this]; exact Nat.cast_zero⟩⟩
  step with moduli_spec m h1 as ⟨k, hk, hv, _⟩
  rw [← hm] at hk
  rw [hk] at hv ⊢
  step with dealers_spec h hM m hv hl n2 o c0 h.framed.slots_bounds.1 as ⟨o1, g1⟩
  step with ties_spec h hM m hv e1 hy n1 n3 o1 g1 as ⟨o2, g2⟩
  step with fromElem_spec fq.F.Insts.CoreCloneClone fq.F.ZERO rfl slots as ⟨f, hf⟩
  step with fromElem_spec fp.P.Insts.CoreCloneClone fp.P.ZERO rfl slots as ⟨p, hp⟩
  step with copy_spec o2 slots (g2.1 ▸ hs) f p (by simp [hf]) (by simp [hp]) as ⟨r, p1, k1, k2, k3⟩
  apply spec_bind (Pₘ := fun _ => True)
  · unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns (Array.Insts.ZeroizeZeroize 26#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)).zeroize
      (fun a => Refine.Mldsa.array_zeroize_returns _ Refine.Mldsa.u32_returns a) o2.val
    simp [hm]
  intro _ _
  have cell : ∀ a < slots.val, ∀ t < 26, In M (o2.val[a]!).val[t]! (if t < sumCount m.val then gapAt R P y x m.val a t else 0) :=
    fun a ha t ht => by
      convert g2.2 a (by omega) t ht using 1
      by_cases c : t < sumCount m.val
      · simp only [c, and_true, if_true, gapAt, sum_filter_ite]; rfl
      · simp [c]
  refine spec_mono (P₀ := fun z => z = if m.val = 0 then .F r else .P p1) ?_ fun z e => ⟨r, p1, e, k1, k2, fun a ha =>
    ⟨fun t ht => (k3 a ha).1 t ht ▸ cell a ha t (by omega), fun t ht => (k3 a ha).2 ▸ cell a ha t ht⟩⟩
  split <;> rename_i c
  · subst c; exact (spec_ok _).2 rfl
  · rw [if_neg (show ¬ m.val = 0 from fun e => c (UScalar.eq_of_val_eq e))]; exact (spec_ok _).2 rfl

theorem gaps : LinkGaps := by
  rintro P s x st y m slots h ⟨e1, -, hy, -⟩ n h1 hs
  rcases two_cases h1 with c | c
  · refine spec_mono (gap_rows h modulo_q m slots h1 (by rw [if_pos c]) e1 hy n hs) ?_
    rintro _ ⟨f, p, rfl, l1, -, g⟩
    rw [if_pos c, linkGap, if_pos c, gapRing, if_pos c]
    rw [c] at g
    have isF : ∀ a < slots.val, IsF f.val[a]! (gapOf P y x a) := fun a ha =>
      Residue.isF_of _ (fun t ht => ⟨q_val ▸ ((g a ha).1 t ht).1, ((g a ha).1 t ht).2⟩) (by
        rw [sum_range_succ, sum_range_succ, if_neg (by decide), if_neg (by decide), gapOf, show inF 0 = 0 from map_zero _]
        simp only [zero_mul, add_zero]
        exact sum_congr rfl fun t ht => by rw [if_pos (show t < sumCount 0 from mem_range.1 ht)])
    refine ⟨rfl, l1, fun a ha => ?_, List.ext_getElem (by simp [elsF, l1]) fun a h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := (isF i (l1 ▸ hi)).1
      rwa [getElem!_pos f.val i hi] at this
    · have ha : a < slots.val := by simpa using h2
      have := (isF a ha).2
      rw [getElem!_pos f.val a (by omega)] at this
      simp only [elsF, List.getElem_map, List.getElem_range, this]
  · refine spec_mono (gap_rows h modulo_p m slots h1 (by rw [if_neg (by omega)]) e1 hy n hs) ?_
    rintro _ ⟨f, p, rfl, -, l1, g⟩
    have c0 : ¬ m.val = 0 := by omega
    rw [if_neg c0, linkGap, if_neg c0, gapRing, if_neg c0]
    rw [c] at g
    have mv : fp.MOD.val = 1021 := by simp [fp.MOD]
    have isP : ∀ a < slots.val, IsP26 p.val[a]! (gapOfP P y x a) := fun a ha =>
      isP26_of _ (fun t ht => ⟨mv ▸ ((g a ha).2 t ht).1, ((g a ha).2 t ht).2⟩) (by
        rw [gapOfP, ← sum_subset (range_subset_range.2 (show 20 ≤ 26 by omega)) fun t _ ht => by
          rw [if_neg (show ¬ t < sumCount 1 from fun a => ht (mem_range.2 a)), show inP 0 = 0 from map_zero _, zero_mul]]
        exact sum_congr rfl fun t ht => by rw [if_pos (show t < sumCount 1 from mem_range.1 ht)])
    have e : (List.range slots.val).map (gapOfP P y x) = elsP p.val := List.ext_getElem (by simp [elsP, l1]) fun a h1 h2 => by
      have ha : a < slots.val := by simpa using h1
      have := (isP a ha).2
      rw [getElem!_pos p.val a (by omega)] at this
      simp only [elsP, List.getElem_map, List.getElem_range, this]
    rw [e]
    refine isVec_p26 p l1 fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (isP i (l1 ▸ hi)).1
    rwa [getElem!_pos p.val i hi] at this

end Refine.SeedEngine.Batch.Proof.Link
