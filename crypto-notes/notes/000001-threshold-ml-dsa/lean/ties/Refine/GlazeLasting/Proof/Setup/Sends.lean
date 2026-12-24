import Refine.GlazeLasting.Proof.Setup.Replies
import Refine.GlazeLasting.Proof.Setup.Party
import Refine.GlazeLasting.Proof.Setup.Share.Folds
/-! # The lengths of a party's messages in rounds 10 to 18 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

theorem foldlM_sum {α β : Type} {f : β → α → Option β} (I : β → Prop) (size : β → ℕ) (g : α → ℕ) : ∀ (l : List α) b r,
    (∀ b, ∀ a ∈ l, ∀ b', I b → f b a = some b' → I b' ∧ size b' = size b + g a) → I b → l.foldlM f b = some r → size r = size b + (l.map g).sum
  | [], _, _, _, _, e => by cases e; simp
  | a :: l, b, r, step, h, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨b', e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i, s⟩ := step b a (.head _) b' h e1
    rw [foldlM_sum I size g l b' r (fun b a m => step b a (.tail _ m)) i e2, s, List.map_cons, List.sum_cons, add_assoc]
theorem foldlM_keeps' {β : Type} {f : β → ℕ → Option β} (I : ℕ → β → Prop) (n : ℕ) (b r : β) (h : I 0 b) (e : (List.range n).foldlM f b = some r)
    (step : ∀ k b b', k < n → I k b → f b k = some b' → I (k + 1) b') : I n r := by
  induction n generalizing r with
  | zero => cases e; exact h
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at e
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    exact step n u r (by omega) (ih u e1 fun k b b' hk => step k b b' (by omega)) (by simpa using e)
theorem mapM_get {α β : Type} [Inhabited β] {f : α → Option β} : ∀ {l : List α} {x}, l.mapM f = some x → x.length = l.length ∧ ∀ i (h : i < l.length), f l[i] = some x[i]!
  | [], _, e => by cases e; exact ⟨rfl, nofun⟩
  | a :: l, x, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨p, q⟩ := mapM_get e2
    exact ⟨by simp [p], fun i h => by cases i with
      | zero => simpa using e1
      | succ i => simpa using q i (by simpa using h)⟩
section
variable {a : Ask} {π : Pairs} {key dg : Bytes} (lt : π.place < a.N)
include lt
theorem handOver_exact {v y} (hv : v.map List.length = (List.range a.N).map a.handed) (e : handOver a π key dg v = some y) :
    y.1.length = ∑ k ∈ range (a.N - 1), (44 * a.handed (partner π.place k) + 7) / 8 := by
  unfold handOver at e
  obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
  have hx (h) (hh : h < a.N) : x[h]!.length = a.handed h := by
    have := (mapM_get e1).2 h (by simpa using hh)
    rw [List.getElem_range] at this
    have l : h < v.length := by have := congrArg List.length hv; simp at this; omega
    rw [padFor_length this, getElem!_pos v h l]
    have := List.getElem_of_eq hv (i := h) (by simpa using l)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this
  rw [foldlM_sum (fun _ => True) (fun b : Bytes × List Glaze.F => b.1.length) (fun h => (44 * a.handed h + 7) / 8) _ _ _ (fun b h m b' _ e => ⟨trivial, ?_⟩) trivial e,
    others_eq lt, List.map_map, List.length_nil, zero_add]
  · exact (List.sum_toFinset _ List.nodup_range).symm.trans (by rw [List.toFinset_range]; rfl)
  obtain ⟨u, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨w, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  simp only [List.length_append, packMod_length, List.length_zipWith, drawsP_length e2, min_self, hx h (mem_others.1 m).2, mul_comm]
theorem deal_exact {o w y} (e : deal a π dg o w = some y) :
    y.1.length = ∑ k ∈ range (a.N - 1), if a.Near π.place (partner π.place k) then 0 else (132 * w.length + 7) / 8 := by
  unfold deal at e
  obtain ⟨values, ev, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  let p (j : ℕ) : Bool := j = π.place ∨ ¬ a.Near π.place j
  have hv : values.length = ((List.range a.N).filter p).length ∧ ∀ u ∈ values, u.length = w.length := by
    unfold spread at ev
    obtain ⟨d, -, ev⟩ := Option.bind_eq_some_iff.1 ev
    cases ev
    exact ⟨by simp [p], fun u hu => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu; simp⟩
  have key := foldlM_keeps' (fun k (b : Bytes × List ZQ × ℕ) => b.2.2 = ((List.range k).filter p).length ∧
      b.1.length = ∑ j ∈ range k, if j ≠ π.place then (if a.Near π.place j then 0 else (132 * w.length + 7) / 8) else 0) a.N _ _ ⟨rfl, rfl⟩ e1 ?_
  · exact key.2.trans (sum_partner lt _)
  rintro j ⟨out, share, r⟩ b' hj ⟨i1, i2⟩ e
  dsimp only at i1 i2 e
  have last : ∀ (s : Option (List ZQ)) (g : List ZQ → List ZQ), (s >>= fun added => if j ≠ π.place ∧ ¬ a.Near π.place j then
        ((drawsQ (between π dg "glaze-lasting/deal-cover" π.place j) w.length).map fun c => packZ (List.zipWith (· + ·) values[r]! c)) >>= fun sent =>
          pure (out ++ sent, g added, if j = π.place ∨ ¬ a.Near π.place j then r + 1 else r)
        else (some [] : Option Bytes) >>= fun sent => pure (out ++ sent, g added, if j = π.place ∨ ¬ a.Near π.place j then r + 1 else r)) = some b' →
      b'.2.2 = ((List.range (j + 1)).filter p).length ∧
        b'.1.length = ∑ j ∈ range (j + 1), if j ≠ π.place then (if a.Near π.place j then 0 else (132 * w.length + 7) / 8) else 0 := fun s g e => by
    obtain ⟨added, -, e⟩ := Option.bind_eq_some_iff.1 e
    rw [Share.filter_succ, sum_range_succ, List.length_append, ← i1, ← i2]
    split at e
    · next c =>
      obtain ⟨sent, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
      cases e
      have lr : r < values.length := by rw [i1, hv.1]; exact Share.count_le p hj (by simp [p, c.2])
      have := hv.2 _ (List.getElem_mem lr)
      rw [← getElem!_pos values r lr] at this
      simp [p, c.1, c.2, this, drawsQ_length' e2, -List.getElem!_eq_getElem?_getD]
    · next c =>
      cases e
      by_cases d : j = π.place
      · simp [p, d]
      · have d' : a.Near π.place j := by by_contra n; exact c ⟨d, n⟩
        simp [p, d, d']
  split at e
  · exact last _ _ e
  · split at e <;> exact last _ _ e
end

section
variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] [S : Shares]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run' ε ω}
variable (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs' B c r) {n : moulin_mpc.channel.Channel} {M : moulin_mpc.channel.Landed} {l : Landed}
  (hn : ChannelIs n (r.ch.absorb calls l)) (hl : Heard r.ch (r.ask.fields En r.round) M l)
include w sg h hn hl in
theorem deal_sent (hr : r.round = 10) (y : Slice U8) : Runs (setup.Run.deal I { c with channel := n } c.request.shape M y)
    ({ r with ch := r.ch.absorb calls l }.deal G F l (bytes y.val)).run fun _ z => ∀ x, z = .ok x →
      x.1.length = ∑ k ∈ range (r.ask.N - 1), (if r.ask.Near r.π.place (partner r.π.place k) then 0 else (132 * (r.ask.dealtBy r.π.place).length + 7) / 8) +
        ∑ k ∈ range (r.ask.N - 1), linked 11 r.π.place (partner r.π.place k) := by
  obtain ⟨sid, dg, e⟩ := absorb_eq calls r.ch l
  rw [e] at hn ⊢
  have hs := h.request.1
  have big := big32
  have h4 : 4 ≤ r.ask.N := hs.2.2.2.2.2.1
  obtain ⟨r1, r2, r3⟩ := h.lifted
  obtain ⟨r3, r4⟩ := r3 hr
  have lr := r1.size_eq; have := handed_le hs r.π.place; have := dealtBy_length (a := r.ask) r.π.place
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  have lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
  rw [hr, show r.ask.fields En 10 = [.values 143360, commitments 2 .signers .signers] from rfl] at hl
  have old : ¬ r.ch.parties.IsNew r.ch.place := by rw [h.channel.2.2.2.1, ← h.pairs.2.1]; simp [Parties.IsNew, Ask.indices, lt]
  unfold setup.Run.deal Run'.deal
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (vector_values _) fun v hv => ?_)
  rw [show c.rest.len.val = r.rest.length by simpa using lr] at hv
  refine Glaze.Runs.step (spec_mono (fits_mod (f := .mod P r.rest.length) (by simp [formsOf, hv])
    (by simp only [Form.Fine, Form.mod, bitsOf_P]; exact ⟨by omega, by omega, by norm_num⟩) y) fun b hb => ?_)
  rw [check_eq]
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, from_same]
    rw [need_no fun q => by simpa using hb.2 q]
    exact Glaze.Runs.ok fun _ e => by cases e
  have fit := hb.1 rfl
  have ly : y.val.length = (r.rest.length * 44 + 7) / 8 := by have := fit.1; simpa [len, Form.len, Form.mod, bitsOf_P] using this
  simp only [if_true, bind_tc_ok, branch_ok]
  rw [need_ok fit]
  refine Glaze.Runs.step (spec_mono (tosses_keep w (i := 1#usize) h.tosses.1 hl rfl fun _ => .inl old) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (read_into_p y (v := []) rfl (by omega) (by simp)) fun v3 h3 => ?_)
  rw [List.nil_append] at h3
  have lv := (pack_read count_P fit).1
  refine Glaze.Runs.step (spec_mono (add_rest h3 r1 lv) fun v4 h4' => ?_)
  refine Glaze.Runs.step (spec_mono (values_of w hl (i := 0#usize) (n := 143360) (dst := .signers) rfl (fun _ => .inl old) (by omega)) fun v5 h5 => ?_)
  have lw : c.w.val.length = r.w.length := by rw [← r2, List.length_map]
  have D := S.deal n.digest v5.deref c.w.deref hs h.pairs.1 (by rw [deref_val]; exact h5.1) h5.2 (by simp [lw, r4])
  rw [deref_val, r2, show bytes n.digest.val = dg from hn.dg] at D
  refine Runs.drawn D ?_
  rintro ⟨out, share⟩ ⟨y1, y2⟩ hy ⟨p1, p2, p3⟩
  have lo := deal_length hs.2.2.2.2.2.2 (by omega) hy
  have lx := deal_exact lt hy
  dsimp only at p1 p2 p3 lo lx
  obtain ⟨a', b'⟩ | ⟨d, key, a', b', hd⟩ := rel_cases h.coins.2.2.2
  · simp only [a', b', core.option.Option.as_ref, due_none, bind_tc_ok, branch_err, from_engine, owed_none, Std.uncurry_apply_pair]
    exact Glaze.Runs.ok fun _ e => by cases e
  simp only [a', b', core.option.Option.as_ref, due_some, bind_tc_ok, branch_ok, owed_some, Std.uncurry_apply_pair]
  have hN := hs.2.2.1
  have sub : c.request.shape.parties - 1#usize ⦃ i => i.val = r.ask.N - 1 ⦄ := by step*
  refine Glaze.Runs.step (spec_mono sub fun i2 _ => Glaze.Runs.step (spec_mono sub fun i3 h3' => ?_))
  have Z := ends_runs G (f := c.request.shape.form) (t := c.request.shape.threshold) (p := c.request.shape.parties) hs hd n.sid (own := c.pairs.place) (pl ▸ lt) h3' h4'
    (by rw [List.length_zipWith, lv, min_self, r3, pl]) (v0 := alloc.vec.Vec.with_capacity _ i2) rfl (h.ends.2.2.2.1 (by omega)).1 (h.ends.2.2.2.1 (by omega)).2
  rw [pl, show bytes n.sid.val = sid from hn.sid] at Z
  refine Runs.drawn Z ?_
  rintro ⟨v8, v9, v10⟩ ends - ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k3 k4
  have le : ends.length = r.ask.N - 1 := by rw [← others_length lt]; simpa using congrArg List.length k2
  have none' {α β : Type} {R : α → β → Prop} : List.Forall₂ (Option.Rel R) ((ends.map fun _ => none).take (ends.map fun _ => (none : Option β)).length) (ends.map fun _ => none) := by
    rw [List.take_of_length_le (by simp), List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ => .none
  simp only [Std.uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono sub fun i4 h4'' => ?_)
  rw [← p1]
  refine Glaze.Runs.mono (each_toward' (c := { c with channel := n, draws := some d, tosses := t, rest := alloc.vec.Vec.new _, w := alloc.vec.Vec.new _, share, ends := v8, proving := v9, holding := v10 })
    ?_ w ?_ ?_ out ?_) ?_
  · exact ⟨h.pairs.1, ⟨hn.sid, hn.dg⟩, .some hd, h.share.2.2.2, k1, k3 ▸ none', k4 ▸ none', k2, (List.length_map _).trans le, (List.length_map _).trans le⟩
  · exact hs
  · exact h4''
  · have : out.val.length = y1.length := by rw [← p1, Glaze.text, bytes_length]
    simp only [alloc.vec.Vec.length]; omega
  rintro _ (_ | z) - q _ e <;> cases e
  rw [q.2, ← r4, ← lx, ← p1, Glaze.text, bytes_length]
end

theorem asked_eq (d : Desk) (i : ℕ) : d.asked i = ∑ k ∈ range (d.ask.N - 1), d.part i (partner i k) + ∑ k ∈ range (d.ask.N - 1), linked d.round i (partner i k) := by
  rw [Desk.asked, two_mul, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun k hk => ?_
  · exact if_pos (mem_range.1 hk)
  · rw [Desk.size, if_neg (by omega), Nat.add_sub_cancel_left]
theorem go_ok {α β : Type} {s : Go α} {g : α → Go β} {z} (h : (s >>= g).run = some (.ok z)) : ∃ x, s.run = some (.ok x) ∧ (g x).run = some (.ok z) := by
  cases e : s.run with
  | none => rw [show s = ExceptT.mk none from e] at h; cases h
  | some y => rw [show s = ExceptT.mk (some y) from e] at h; cases y; exacts [(by cases h), ⟨_, rfl, h⟩]
theorem need_of {p : Prop} {e x} (h : (tested (need p e)).run = some (.ok x)) : p := by
  by_contra n; rw [need, if_neg n] at h; cases h
theorem sent_of {ε ω : Type} {t : Go (Bytes × Run' ε ω)} {k m s} (h : ((fun x => (Step.send x.1, some { x.2 with round := k })) <$> t).run = some (.ok (.send m, s))) :
    ∃ z, t.run = some (.ok z) ∧ z.1 = m := by
  rw [← bind_pure_comp] at h
  obtain ⟨z, e, h⟩ := go_ok h
  cases h; exact ⟨z, e, rfl⟩

theorem asked_zero (d : Desk) (i : ℕ) (h : d.round < 10 ∨ 19 ≤ d.round) : d.asked i = 0 := by
  have (g : Prop) : d.round ≠ proves g := by unfold proves; split <;> omega
  have a : ¬ (11 ≤ d.round ∧ d.round < 18) := by omega
  simp [asked_eq, Desk.part, Ask.summed, linked, turnIn, this, a, show d.round ≠ 10 by omega, show d.round ≠ 11 by omega]
theorem opening : Opening := by
  intro _ ε ω O En ready μ a task count fresh m r d sz da dr e
  unfold Run'.start at e
  obtain ⟨-, e⟩ := need_ok' e
  obtain ⟨n, e⟩ := need_ok' e
  obtain ⟨-, e⟩ := need_ok' e
  obtain ⟨-, e⟩ := need_ok' e
  cases e
  rw [asked_zero d _ (by omega), Nat.add_zero]
  refine message_length (ch := a.channel ..) rfl (.cons (fun _ _ => ?_) .nil)
  have : μ.party < a.N := n.2 ▸ sz.2.2.2.2
  simp [plain, Field.sent, Field.entryOf, Ask.channel, Parties.places, Ask.indices, this, len, Form.len, Form.bytes, Stream.first]
theorem take_round [moulin_core.Ext] {ε ω : Type} {O} {En : Engine ε ω} {plan G F} {r s : Run' ε ω} {ready y m} (e : (r.take O En plan G F ready y).run = some (.ok (.send m, some s))) :
    s.round = r.round + 1 := by
  have one {t : Go (Bytes × Run' ε ω)} (h : ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> t).run = some (.ok (.send m, some s))) :
      s.round = r.round + 1 := by
    rw [← bind_pure_comp] at h
    obtain ⟨z, -, h⟩ := go_ok h
    cases h; rfl
  unfold Run'.take at e
  obtain ⟨_, -, e⟩ := go_ok e
  dsimp only at e
  split at e
  · exact one e
  obtain ⟨_, -, e⟩ := go_ok e
  split_ifs at e <;> try exact one e
  rw [← bind_pure_comp] at e
  obtain ⟨z, -, h⟩ := go_ok e
  cases h

theorem sends : Sends := by
  intro _ w64 G F _ _ _ _ _ _ _ E ε ω I En σ L B c r plan crs y m s d sg h st ready da dr e
  have w : Wide := by unfold Wide; rw [Usize.max_def, Usize.numBits_def, UScalarTy.numBits, show System.Platform.numBits = 64 from w64]
  have lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
  by_cases out : r.round < 9 ∨ 18 ≤ r.round
  · have := take_runs (G := G) (F := F) w sg h st crs ready y
    rw [e] at this
    obtain ⟨x, -, ⟨u, s', -, q, q0, q1, q2, q3⟩ | ⟨_, _, -, q, -⟩⟩ := spec_imp_exists this <;> cases q
    have rd := take_round e
    obtain ⟨i, -, hi⟩ := spec_imp_exists (Usize.add_spec (x := x.2.round) (y := 1#usize) (by have := big32; simp; omega))
    have h' := q3 i (by simpa using hi)
    have same : s'.ask = r.ask := by
      obtain ⟨⟨-, h1, h2, -⟩, h3⟩ := h.request; obtain ⟨⟨-, g1, g2, -⟩, g3⟩ := h'.request
      dsimp only at g1 g2 g3
      rw [q1] at g1 g2 g3
      cases e1 : s'.ask; cases e2 : r.ask; simp_all
    have pl : s'.ch.place = r.π.place := by
      rw [h.pairs.2.1]; exact (congrArg (·.place) h'.channel.2.2.1.1).trans (congrArg (·.place) h.channel.2.2.1.1).symm
    rw [q0 (by omega), asked_zero d _ (by omega), da, dr, same, rd, pl, h'.channel.2.2.2.1, h.channel.2.2.2.1, same]
    exact (Nat.add_zero _).symm
  have r9 : 9 ≤ r.round := by omega
  have r18 : r.round < 18 := by omega
  unfold Run'.take at e
  obtain ⟨_, fit, e⟩ := go_ok e
  replace fit := need_of fit
  dsimp only at e
  rw [asked_eq, da, dr]
  by_cases mid : 11 ≤ r.round ∧ r.round < 19
  · rw [if_pos mid] at e
    obtain ⟨z, e, em⟩ := sent_of e
    rw [← em]
    have none (k) (hk : 11 ≤ k ∧ k < 19) : r.ask.fields En k = [] := by
      rw [Ask.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk.2]
    have := links_sent (G := G) (F := F) w sg h mid y (by simpa [none _ mid] using fit)
    rw [e] at this
    obtain ⟨_, -, -, q⟩ := spec_imp_exists this
    rw [q z rfl r18, none _ (by omega), sum_eq_zero (f := fun k => d.part _ (partner _ k)) fun k _ => by rw [Desk.part, dr, if_neg (by omega), Ask.summed, if_neg (by omega), if_neg (by omega)]]
    simp
  rw [if_neg mid] at e
  obtain ⟨⟨l, ch⟩, got, e⟩ := go_ok e
  obtain ⟨hc, hp, -, ps, first⟩ := h.channel
  obtain ⟨wait, fields⟩ := h.waiting (by omega)
  generalize len ((r.ask.fields En r.round).flatMap (·.common r.ch.parties)) + _ = cut at *
  have top : y.val.length ≤ Usize.max := y.property
  obtain ⟨⟨o, n⟩, -, ho⟩ := spec_imp_exists (receive_spec w answers hc hp wait (fun t => by rw [fields, first t]; nofun) (Slice.from (y.val.take cut) (by simp)))
  replace got : r.ch.receive calls r.waiting ((bytes y.val).take cut) = .ok (l, ch) := by
    generalize r.ch.receive calls r.waiting _ = x at got; cases x <;> cases got; rfl
  rw [Slice.from_val, bytes_take, got] at ho
  obtain ⟨M, -, hM, f1, rfl, formed, hn⟩ := ho
  dsimp only at e
  rw [if_neg (by omega)] at e
  by_cases r9 : r.round = 9
  · rw [if_pos r9] at e
    obtain ⟨z, e, em⟩ := sent_of e
    rw [← em]
    unfold Run'.handOver at e
    obtain ⟨a, b⟩ | ⟨k, K, -, b, hk⟩ := rel_cases h.kept.1
    · rw [b, owed_none] at e; cases e
    rw [owed_of b] at e
    obtain ⟨key, -, e⟩ := go_ok e
    obtain ⟨⟨u, rest⟩, e1, e⟩ := go_ok e
    obtain ⟨⟨v, ws⟩, e2, e⟩ := go_ok e
    cases e
    have l1 := handOver_exact lt hk.2.2.2.2 (y := (u, rest)) (by simpa [drawn, ExceptT.run, ExceptT.mk] using e1)
    have l2 := (lift_length (y := (v, ws)) (by simpa [drawn, ExceptT.run, ExceptT.mk] using e2)).1
    have l3 := h.tosses.2.2.2.2 (by omega)
    obtain ⟨sid, dg, ea⟩ := absorb_eq calls r.ch l
    have mine : r.π.place ∈ r.ch.parties.places .signers := by rw [ps]; simp [Parties.places, Ask.indices, lt]
    rw [hk.2.1] at l2
    dsimp only at l1 l2
    rw [r9, sum_eq_zero (f := fun k => linked (9 + 1) _ _) fun k _ => by
      have (g : Prop) : 10 ≠ proves g := by unfold proves; split <;> omega
      simp [linked, turnIn, this]]
    simp only [Desk.part, dr, r9, da, Ask.summed, Run'.send, ea, List.length_append, l1, show r.ask.fields En (9 + 1) = [.values 143360, commitments 2 .signers .signers] from rfl]
    simp [Chan.message, Field.values, commitments, plain, Field.sent, Field.entryOf, ← h.pairs.2.1, mine, l2, l3, len, Form.len, Form.mod, Form.bytes, bitsOf_P]
  have r10 : r.round = 10 := by omega
  rw [if_neg r9, if_pos r10] at e
  obtain ⟨z, e, em⟩ := sent_of e
  rw [← em]
  have := deal_sent (G := G) (F := F) w sg h hn ⟨hM, formed, f1.trans fields⟩ r10 (Slice.from (y.val.drop cut) (by simp; omega))
  rw [Slice.from_val, bytes_drop, e] at this
  obtain ⟨_, -, q⟩ := spec_imp_exists this
  rw [q z rfl, r10, show r.ask.fields En (10 + 1) = [] from rfl]
  simp [Desk.part, dr, r10, da]

end Refine.GlazeLasting.Setup
