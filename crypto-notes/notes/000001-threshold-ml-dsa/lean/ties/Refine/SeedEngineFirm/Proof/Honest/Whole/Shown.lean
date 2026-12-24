import Refine.SeedEngineFirm.Proof.Honest.Whole.Rows
import Refine.SeedEngineFirm.Proof.Honest.Whole.Turn
/-! # What the replies show, and the rows of places -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngine.Batch.Check (entry row plain)
open Refine.SeedEngineFirm.Proof.Safe (moves mem_moves flows)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P Q : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {d p : ℕ}

/-- A fact on each place that its round sets holds for all past places. -/
theorem past {I : ℕ → Prop} (s : Steady aes k T Q x d) (L : Later Q P) (h : ∀ Q x d z y m w, Later Q P → Steady aes k T Q x d → Sends aes k T Q d x z y m →
    Takes T Q d y w m → ∀ p ∈ places Q (d + 1), I p) : ∀ p < Q.steps.val.length, (step Q p).round.val ≤ d → I p := by
  induction s with
  | first Q _ C => exact fun p hp le => by have := (C.firm.steps p hp).2.2.2.1; omega
  | round Q x d z y m w s S K _ ih =>
    intro p hp le
    obtain ⟨j, hj⟩ := someone s.common.firm
    exact le.lt_or_eq.elim (fun q => ih L p hp (by omega)) fun q =>
      h Q x d z y m w L s S K p ((s.common.firm.mem_places (by omega) (mid s S hj).sent.2.2).2 ⟨hp, q⟩)
  | calm Q x d Q' y _ o _ _ _ ih =>
    intro p hp le
    have old := o.steps p hp le
    exact ih (o.later _ L) p old (((o.later _ .refl).step p old).2 ▸ le)
theorem steady_of (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {o} (h : Together aes k T P x D o) (K : Keys k P) (hp : p < P.steps.val.length)
    (le : ∀ j ∈ members (preparers P), (step P p).round.val ≤ (x j).done) : ∃ u d, Steady aes k T P u d ∧ (step P p).round.val ≤ d := by
  obtain ⟨C, -, h⟩ := stands W A L h K
  obtain ⟨j, hj⟩ := someone C.firm
  obtain ⟨d, -, h⟩ := h.resolve_left fun ⟨_, J⟩ => by
    have := (((C.good hj).2 (now_eq (J j hj) nofun).1).1 (now_eq (J j hj) nofun).2).2.2.1
    have := le j hj
    have := (C.firm.steps p hp).2.2.2.1
    omega
  cases o with
  | none => exact ⟨x, d, h, Steady.done h j hj ▸ le j hj⟩
  | some m => obtain ⟨u, s, e, -⟩ := h; exact ⟨u, d, s, e j hj ▸ le j hj⟩
/-- The mask of a kept place stands in the table. -/
theorem mask_held {j} {x z y : Member} {k} (F : FirmOk Q) (M : Mid aes k T Q d j x z y) (hp : p ∈ places Q (d + 1)) (kind : (step Q p).kind = .Kept) {a}
    (ha : a ∈ (step Q p).mask) : z.mem.points a.val = T.points j a.val ∧ y.mem.points a.val = T.points j a.val := by
  have lp := ((F.mem_places (by omega) M.sent.2.2).1 hp).1
  obtain ⟨u, o, eu, eo⟩ := Safe.masked_of (F.steps p lp) (.inl kind)
  cases eu.symm.trans ha
  have n : ¬ Blind Q a.val := ((flows F).wires p lp (a, o) (mem_moves.2 (.inl ⟨eu, eo⟩))).2.2.2.2.elim early_off fun q b => by
    obtain ⟨G, i, e, -⟩ | ⟨G, i, e, -⟩ := b <;> rcases e with e | e <;> simp [e, Local] at q
  have ow := M.post.owed p (by rw [M.ready.1, M.ready.2.2.1]; exact hp)
  have := M.near.1 _ n (ow.1.1 (M.ready.1 ▸ kind) a (M.ready.1 ▸ ha))
  exact ⟨this.symm, (M.post.mem.2 _ (M.ready.1 ▸ n)).trans this.symm⟩
/-- The wire of a kept place is the mask plus the reply. -/
theorem wired (S : Sited P) (s : Steady aes k T P x d) (hp : p < P.steps.val.length) (le : (step P p).round.val ≤ d) : (step P p).kind = .Kept →
    ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ u ∈ (step P p).public, ∀ j ∈ members (preparers P),
      ((T.points j a.val).add (T.publics u.val)).There → T.points j o.val = (T.points j a.val).add (T.publics u.val) := by
  refine past (I := fun p => (step P p).kind = .Kept → ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ u ∈ (step P p).public, ∀ j ∈ members (preparers P),
    ((T.points j a.val).add (T.publics u.val)).There → T.points j o.val = (T.points j a.val).add (T.publics u.val)) s .refl
    (fun Q x d z y m w L s Sd K p hp => ?_) p hp le
  have F := s.common.firm
  obtain ⟨j0, h0⟩ := someone F
  have lp := ((F.mem_places (by omega) (mid s Sd h0).sent.2.2).1 hp).1
  rw [(L.step p lp).2, L.prep]
  intro kind a ha o ho u hu j hj t
  obtain ⟨e, he, after⟩ := replied s Sd K hp
  have cv := (K.each j hj).2.1
  have eu : T.publics u.val = e := (cv.2 _ ((after j hj).1 u hu ▸ decode_there F lp he)).trans ((after j hj).1 u hu)
  have q := (after j hj).2 (oneOut_of S L) a ha o ho
  rw [(mask_held F (mid s Sd hj) hp kind ha).2, ← eu] at q
  exact (cv.1 _ (q ▸ t)).trans q
theorem form_kind (F : FirmOk P) (hp : p < P.steps.val.length) (f : (step P p).form.isSome) : (step P p).kind = .Kept ∨ (step P p).kind = .Open := by
  have st := (F.steps _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases e : (step P p).kind <;> simp only [e] at st <;> simp_all

theorem masked_congr {y y' : ℕ → Vec} {s : Step} {u} (a : ∀ w ∈ s.mask, y w.val = y' w.val) (b : ∀ f ∈ s.form, ∀ w ∈ reads f ++ dotWires s, y w = y' w) :
    masked y s u = masked y' s u := by
  have : s.form.elim u (pointsAt y s) = s.form.elim u (pointsAt y' s) := Rows.elim_congr fun f hf => by
    have b := b f hf
    have ev : evaluate y s.ring s.count.val f = evaluate y' s.ring s.count.val f := by
      have m w (h : w ∈ formWires f) := b w (List.mem_append_left _ (List.mem_append_left _ h))
      unfold evaluate
      rw [Rows.elim_congr (f := fun a : Wire => y a.val) (g := fun a => y' a.val) fun a ha => m _ (Words.Rings.linear_wire ha),
        List.foldl_ext _ (fun sum p => sum.add ((y' p.1.val).mul (y' p.2.val))) _ fun _ p hp => by
          rw [m _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)), m p.2.val (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))]]
      exact Rows.elim_congr fun a ha => by
        have ha : f.star = some a := ha
        rw [b a.1.val (by simp [reads, starWires, ha]), b a.2.val (by simp [reads, starWires, ha])]
    unfold pointsAt
    rw [ev]
    refine Rows.elim_congr fun d hd => ?_
    have hd : s.dot = some d := hd
    rw [b d.left.wire.val (by simp [dotWires, hd])]
    cases e : s.inner with
    | none => rw [Option.elim_none, Option.elim_none, b d.right.wire.val (by simp [dotWires, hd, e])]
    | some i => rw [Option.elim_some, Option.elim_some, b i.left.wire.val (by simp [dotWires, hd, e]), b i.right.wire.val (by simp [dotWires, hd, e])]
  unfold masked
  rw [this]
  exact Rows.elim_congr fun w hw => by rw [a w hw]

/-- A past place shows its value if the table backs the places of its round. -/
theorem shows_past (W : Words64) {X : Ext} (A : Aes X aes) (Al : Aligns X) {o} (h : Together aes k T P x D o) (K : Keys k P) {s} (hs : s ∈ P.steps.val)
    (B : ∀ t ∈ P.steps.val, t.round = s.round → Backs T P t) (f : s.form.isSome) (le : ∀ j ∈ members (preparers P), s.round.val ≤ (x j).done) : Shows T s := by
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  have FP := (together_plan h).1
  obtain ⟨u, d, s, le⟩ := steady_of W A Al h K hp le
  refine past (I := fun p => (∀ t ∈ P.steps.val, t.round = (step P p).round → Backs T P t) → (step P p).form.isSome → Shows T (step P p)) s .refl
    (fun Q x d z y m w L s Sd Tk p hp B f => ?_) p hp le B f
  have F := s.common.firm
  have K' : Keys k Q := by rwa [Keys, L.prep, L.fixed.1] at K
  obtain ⟨j0, h0⟩ := someone F
  have hd := (mid s Sd h0).sent.2.2
  have worth q (hq : q ∈ places Q (d + 1)) (f : (step Q q).form.isSome) :
      Worth Q z q ((step Q q).parts.val.foldl (fun v a => v.add (T.values a.val)) (masked T.values (step Q q) .none)) := by
    have lq := ((F.mem_places (by omega) hd).1 hq).1
    obtain ⟨lq', eq⟩ := L.step q lq
    obtain ⟨lp, ep⟩ := (F.mem_places (by omega) hd).1 hp
    replace B := B _ (step_mem lq') (UScalar.eq_of_val_eq (by rw [eq, (L.step p lp).2, ep, ((F.mem_places (by omega) hd).1 hq).2]))
    have sh := form_shared FP lq' B (eq ▸ f)
    obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨-, parts, deg⟩ := B g (eq ▸ eg)
    have low : P.terms.f.val ≤ decoded P (step P q) := le_trans (by split <;> [omega; split <;> omega]) deg
    have dec : decoded P (step Q q) = decoded Q (step Q q) := by simp only [decoded, L.fixed.1]
    rw [eq] at sh parts low
    dsimp only at sh
    rw [dec, L.prep, shared_terms L.fixed.1] at sh
    have kind := form_kind F lq f
    have sub := fun j => Round.sender_mem (j := j) F.toFramed lq
    have held j (hj : j ∈ members (step Q q).senders.val) a (ha : a ∈ reads g ++ dotWires (step Q q) ++ nats (step Q q).parts.val) :
        T.points j a = (z j).mem.points a := by
      have M := mid s Sd (sub j hj)
      have ow := (M.post.owed q (by rw [M.ready.1, M.ready.2.2.1]; exact hq)).2
      rw [M.ready.1, M.ready.2.1] at ow
      exact M.near.1 a (free_off (Safe.free_form F lq eg ha).1) (ow (SeedEngine.Proof.mem_members.1 hj).2 g eg a ha)
    rw [Worth, if_pos kind]
    refine ⟨_, T.values, shared_more sh sub le_rfl fun j hj => ?_, fun a ha => ?_, rfl⟩
    · refine Eq.trans ?_ (Round.masked_form f _).symm
      refine masked_congr (fun a ha => ?_) fun g' hg a ha => held j hj a (List.mem_append_left _ (Option.mem_unique hg eg ▸ ha))
      refine (mask_held F (mid s Sd (sub j hj)) hq (kind.resolve_right fun c => ?_) ha).1.symm
      have st := (F.steps _ lq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [c] at st
      simp [st.1.1] at ha
    · have wire := ((F.steps q lq).2.2.2.2.2.2.2.2.2.2.1.2 a ha).2.2.2.2.1
      have := parts _ (List.mem_map_of_mem ha)
      rw [SharedIn, (L.node _ wire.1).2, wire.2.1, wire.2.2, L.prep, shared_terms L.fixed.1] at this
      exact shared_more this sub (dec ▸ low) fun j hj => held j hj _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  have lp := ((F.mem_places (by omega) hd).1 hp).1
  rw [(L.step p lp).2] at f ⊢
  obtain ⟨setup, seed, g, label, C, body⟩ := Round.crowd Sd.all
  obtain ⟨i, hi, hk⟩ := Desk.home_exists F.laid (by omega) hd hp
  have shown := (C.shows (e := fun q => (step Q q).parts.val.foldl (fun v a => v.add (T.values a.val)) (masked T.values (step Q q) .none)) body
    (lengths W A Al K' s Sd) hi fun a ha => by
      rcases Message.mem_loads (Desk.load_mem hi) with c | ⟨q, hq, u, c⟩
      · obtain ⟨l, hl, e⟩ := List.mem_map.1 (Desk.bundles_keys ▸ List.mem_map_of_mem (f := Desk.keys Q) c)
        obtain ⟨a1, a2⟩ := (Desk.raw_packed hl).2 a.1 (e ▸ List.mem_map_of_mem ha)
        obtain ⟨u, a1⟩ := Option.ne_none_iff_exists'.1 a1
        exact worth _ a2 ((F.steps _ ((F.mem_places (by omega) hd).1 a2).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u a1).2.2.2.1
      · obtain ⟨b1, b2, b3⟩ := Message.mem_unpacked F (by omega) hd hq
        rw [Desk.keys, c, (Vectors.single_is b2 b3).places] at hk
        rw [c, (Vectors.single_is b2 b3).places, List.mem_singleton] at ha
        obtain rfl : p = q := by simpa using hk
        exact ha ▸ worth _ hp f).2 p hk
  obtain ⟨e, he, after⟩ := replied s Sd Tk hp
  cases shown.symm.trans he
  exact fun u hu => ((Tk.each j0 h0).2.1.2 _ ((after j0 h0).1 u hu ▸ decode_there F lp he)).trans ((after j0 h0).1 u hu)
theorem replies_show : RepliesShow := fun W _ _ A Al _ _ _ _ _ _ _ _ O E h B _ hs => shows_past W A Al h ⟨⟨_, _, O⟩, E⟩ hs fun t ht _ => B t ht

/-- The row of a place is zero in the ring of the place. -/
theorem own_zero {R : Type} [CommRing R] {V Ty} {K : Line} (F : FirmOk P) (hp : p < P.steps.val.length) {L : Round.Lens P (step P p).ring R} (kit : Kit L V Ty)
    (rp : Repeats K (step P p)) (B : Backs T P (step P p)) (sh : Shows T (step P p)) (out : ∀ o ∈ (step P p).out, SharedIn T P (step P p).slot.val o.val)
    (wire : (step P p).kind = .Kept → ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ u ∈ (step P p).public, ∀ j ∈ members (preparers P),
      ((T.points j a.val).add (T.publics u.val)).There → T.points j o.val = (T.points j a.val).add (T.publics u.val)) :
    (∀ u ∈ K.public, Values (step P p).ring (step P p).count.val (T.publics u.val)) ∧ ∀ r < K.count.val, rowOf (own L) T.mem K r = 0 := by
  obtain ⟨ef, ed, ep, inner, er, ec, -, kind⟩ := rp
  have hm := F.toFramed.degree
  have ⟨_, pos, _, _, _, _, _, sl, hd, _, pa, _, ma, ou, _, ho, _, _, st⟩ := F.steps p hp
  have sh' := form_shared F hp B (by rw [ef]; rfl)
  obtain ⟨B, parts, -⟩ := B _ ef
  obtain ⟨⟨so, -, wires⟩, -⟩ := ho _ ef
  have ok := (F.toFramed.sized hp).ring
  have nz := (F.places _ (step_mem hp)).2.2.2.1
  generalize step P p = s at *
  have val {w c a} (q : IsWire P w s.ring c) (h : SharedIn T P a w) : Shared P s.ring c a (preparers P) P.terms.f.val (T.points · w) (T.values w) := by
    rwa [SharedIn, q.2.1, q.2.2] at h
  have has {c a y v} (h : Shared P s.ring c a (preparers P) P.terms.f.val y v) := (kit.values.1 h.1).1
  have ty {w} (m : w ∈ dotWires s) (e : (node P w).ring = s.ring) : Ty (T.values w) := by
    have := B w (List.mem_append_right _ m)
    rw [SharedIn, e] at this
    rw [((L.has ..).1 (has this)).1]; exact kit.wrap _
  obtain ⟨p1, p2⟩ := points_at kit (x := T.values) (f := K.form) rfl inner (fun w m => has (val (wires w m) (B w (by simp [reads, m]))))
    (fun q => by
      obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 q
      obtain ⟨_, w2, ⟨z, -⟩ | ⟨z, -⟩⟩ := so a q
      · exact z
      · have : FirmRing _ s.ring := w2.2.1 ▸ node_eq w2.1 ▸ F.rings.2 _ (List.getElem_mem w2.1)
        rcases z with z | z <;> simp [z, FirmRing, PlainRing, ShortRing] at this)
    fun d e => let ⟨a, b, _, c⟩ := hd d e
      ⟨a.1, b, ty (by simp [dotWires, show _ = some d from e]) a.2.2.2.2.2.1, ty (by simp [dotWires, show _ = some d from e, inner]) (c inner).2.1⟩
  have row r (hr : r < s.count.val) : rowOf (own L) T.mem K r = L.at' (pointsAt T.values s K.form) r - (K.wire.elim 0 fun a => L.at' (T.values a.val) r) -
      (K.public.elim 0 fun u => L.at' (T.publics u.val) r) + (s.parts.val.map fun a => L.at' (T.values a.val) r).sum := by
    rw [p2 r hr, rowOf, ed, ep]
    simp only [entry_own, row, plain, Check.dotAt, ec]
    cases e : s.dot with
    | none => simp only [Option.elim_none, Table.mem, own]; ring
    | some d =>
      obtain ⟨-, -, ⟨f, hf, a, b⟩, -⟩ := hd d e
      cases ef.symm.trans hf
      simp only [Option.elim_some, Table.mem, own, a, b, Option.elim_none, List.map_nil, List.sum_nil]; ring
  rw [ec]
  rcases kind with ⟨kind, a, b⟩ | ⟨kind, a, b⟩ <;> simp only [kind] at st
  · obtain ⟨⟨u, o, v, eu, eo, ev, -⟩, -⟩ := st
    have np : s.parts.val = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa [kind] using (pa.2 a ha).1
    refine ⟨by simp [b], fun r hr => ?_⟩
    have mask := val (ma u eu).1 (B _ (by simp [eu, nats]))
    have kept := val (ou o eo) (out o eo)
    have pub := sh v ev
    simp only [np, List.foldl_nil, masked, ef, eu, Option.elim_some, Vec.sub] at pub
    have hu := has mask
    have ring : ∀ n, s.ring ≠ .Z n := fun n e => nomatch kind.symm.trans (nz n e).1
    have pts j (hj : j ∈ members (preparers P)) := L.points_have ring pos mask hj
    have hv : (T.publics v.val).Has s.ring s.count.val := pub ▸ p1.add hu.neg
    have one := (L.curve hu mask r).add (.const _ _ _ _ (L.at' (T.publics v.val) r))
    have := (L.interp F.toFramed.preparers_lt (L.curve (has kept) kept r) (by have := two_f F; omega)).symm.trans
      ((Finset.sum_congr rfl fun j hj => by rw [wire kind u eu o eo v ev j hj ((pts j hj).add hv).there, L.at_add (pts j hj) hv]).trans
        (L.interp F.toFramed.preparers_lt one (by have := two_f F; omega)))
    rw [row r hr, a, eo, b, np, Option.elim_some, this, pub, L.at_add p1 hu.neg, L.at_neg hu]
    simp
  · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 st.1.2.2
    have pub := sh v ev
    have told a (ha : a ∈ s.parts.val) := val (pa.2 a ha).2.2.2.2.1 (parts _ (List.mem_map_of_mem ha))
    refine ⟨fun u hu => ?_, fun r hr => ?_⟩
    · cases (b ▸ hu).symm.trans ev
      rw [pub]
      exact Round.values_of hm (List.foldlRecOn (motive := Wide.Told (deg P) s.ring s.count.val) _ _ (Round.Values.told sh'.1 ok) fun _ q a ha =>
        q.add hm (Round.Values.told (told a ha).1 ok))
    simp only [masked, ef, st.1.1, Option.elim_some, Option.elim_none] at pub
    rw [row r hr, a, b, ev, Option.elim_some, pub, (L.fold p1 fun a ha => has (told a ha)).2]
    simp

/-- A row that is zero in its own ring holds in the ring of its check. -/
theorem row_lifts {R' T' : Type} [CommRing R'] {C : Field R' T'} {pt slot mk c t i} (F : FirmOk P) (hc : c ∈ tallies P) (ht : t ∈ c.tests.val)
    (B : Ringed P t C pt slot mk) (hi : i ∈ Slots.order t) {s} (es : (line P i).slot = some s) {ring} (er : (line P i).ring = ring)
    (vals : ∀ w ∈ rowWires (line P i), ∃ n, Values ring n (T.values w)) (own' : ∀ (R : Type) [CommRing R] (L : Round.Lens P ring R) V Ty, Kit L V Ty →
      (∀ u ∈ (line P i).public, ∃ n, Values ring n (T.publics u.val)) ∧ ∀ r < (line P i).count.val, rowOf (own L) T.mem (line P i) r = 0) :
    ∀ r < (line P i).count.val, C.shift (line P i).ring * rowOf (ringOf C (line P i)) T.mem (line P i) r = 0 := by
  have lt := (Safe.test_facts ((F.tallies.2 c hc).tests t ht)).1 i hi
  have kinds : C.narrow (line P i).ring ∨ (line P i).ring = C.whole ∧ (line P i).dot = none :=
    (List.mem_append.1 hi).imp (fun q => (B.ok.small i q).2.1) fun q => ⟨(B.ok.whole i q).2.1, (B.ok.whole i q).2.2.1⟩
  obtain ⟨R, _, L, V, Ty, G, kit, lift⟩ := (B.inRing _).1 (lifted F hc ht) ring (er ▸ kinds.imp_right (·.1)) (er ▸ F.small _ (line_mem lt))
  obtain ⟨pub, zero⟩ := own' R L V Ty kit
  have up {n v} (q : Values ring n v) : (L.val v).length = (lanesIn C (line P i) v).length ∧
      ∀ r, ((L.val v).getD r 0, (lanesIn C (line P i) v).getD r 0) ∈ G := by
    obtain ⟨a, b⟩ := kit.values.1 q
    have := lift.lanes _ b
    rw [← ((L.has ..).1 a).1] at this
    rw [lanesIn, er]
    exact ⟨this.1.symm, this.2⟩
  intro r hr
  refine er ▸ lift.kill _ (zero r hr ▸ rows_over (D := own L) (D' := ringOf C (line P i)) (fun w m n => ?_) (fun v m n => ?_) (fun q w m => ?_) r)
  · rw [entry_own, Track.entry_eq B.sited]; exact (up (vals w m).choose_spec).2 n
  · rw [entry_own, Track.entry_eq B.sited]; exact (up (pub v m).choose_spec).2 n
  · have ne : (line P i).ring ≠ C.whole := fun e => by
      obtain ⟨a, -, b⟩ := (B.ok.lines i hi).2
      simp only [es] at b
      rcases q with q | q
      · exact kinds.elim (B.sited.apart _ · e) fun z => by simp [z.2] at q
      · obtain ⟨n, z⟩ := b.2.2.1 (Option.isSome_iff_ne_none.1 q)
        exact B.sited.whole.2 n (e.symm.trans z)
    have := up (vals w m).choose_spec
    rwa [lanesIn, if_neg ne, show C.lanes = (ringOf C (line P i)).lanes by rw [ringOf, if_neg ne]; rfl] at this
theorem place_rows : PlaceRows := by
  intro W X aes A Al P setup seed k T x D o U O E S h c hc t ht u hu
  have F := (together_plan h).1
  obtain ⟨R', T', _, C, pt, slot, mk, B⟩ := ring_cases F hc ht
  refine (B.inRing _).2 fun i hi => ?_
  obtain ⟨hi, s, hs, rp, le, bk, sh, out⟩ := hu i hi
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  obtain ⟨y, d, st, le⟩ := steady_of W A Al h ⟨⟨_, _, O⟩, E⟩ hp le
  have ⟨ef, ed, ep, inner, er, ec, es, kind⟩ := rp
  simp only [es]
  refine row_lifts F hc ht B hi es er (fun w m => ?_) fun R _ L V Ty kit =>
    (own_zero F hp kit rp bk sh out (wired S st hp le)).imp_left fun q u hu => ⟨_, q u hu⟩
  have ⟨_, _, _, _, _, _, _, _, hd, _, pa, _, _, ou, _, ho, _⟩ := F.steps p hp
  obtain ⟨b1, b2, -⟩ := bk _ ef
  obtain ⟨⟨so, -, wires⟩, -⟩ := ho _ ef
  have one {a} (e : (node P w).ring = (step P p).ring) (q : SharedIn T P a w) : ∃ n, Values (step P p).ring n (T.values w) := ⟨_, e ▸ q.1⟩
  simp only [rowWires, reads, nats, List.mem_append, List.map_append, ed, ep] at m
  rcases m with (m | m) | (m | m) | m
  · exact one (wires w m).2.1 (b1 w (by simp [reads, m]))
  · obtain ⟨a, ha, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, w2, ⟨-, -, w1⟩ | ⟨-, -, -, w1⟩⟩ := so a (by simpa using ha) <;> rcases List.mem_pair.1 m with rfl | rfl <;>
      exact one (by first | exact w1.2.1 | exact w2.2.1) (b1 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨a, ha, m⟩)))))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    have : a ∈ (step P p).out := kind.elim (fun q => by simpa [q.2.1] using ha) fun q => by simp [q.2.1] at ha
    exact one (ou a this).2.1 (out a this)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact one (pa.2 a ha).2.2.2.2.1.2.1 (b2 _ m)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    obtain ⟨z, hz, ha⟩ := List.mem_flatMap.1 ha
    replace hz : (step P p).dot = some z := by simpa using hz
    obtain ⟨fits, -, -, right⟩ := hd z hz
    rcases List.mem_pair.1 ha with rfl | rfl
    exacts [one fits.2.2.2.2.2.1 (b1 _ (by simp [dotWires, hz])), one (right inner).2.1 (b1 _ (by simp [dotWires, hz, inner]))]

end Refine.SeedEngineFirm.Honest.Whole
