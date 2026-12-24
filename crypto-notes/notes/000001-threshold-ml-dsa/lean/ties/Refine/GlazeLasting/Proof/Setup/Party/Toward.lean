import Refine.GlazeLasting.Proof.Setup.Party.Base
import Refine.GlazeLasting.Proof.Use.SetupTransfers
/-! # One partner's turn on the links -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

section
variable {α β : Type} {R : α → β → Prop}
theorem rel_cases {a b} (h : Option.Rel R a b) : (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases h; exacts [.inr ⟨_, _, rfl, rfl, ‹_›⟩, .inl ⟨rfl, rfl⟩]
theorem all_set {l m} (h : List.Forall₂ R l m) {a b} (e : R a b) (i : ℕ) : List.Forall₂ R (l.set i a) (m.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons x y ih => cases i with
    | zero => exact .cons e y
    | succ i => exact .cons x (ih i)
theorem take_set {l m} (h : List.Forall₂ R (List.take (List.length m) l) m) {a b} (e : R a b) (i : ℕ) :
    List.Forall₂ R ((l.set i a).take (m.set i b).length) (m.set i b) := by rw [List.length_set, List.take_set]; exact all_set h e i
theorem take_le {l m} (h : List.Forall₂ R (List.take (List.length m) l) m) : m.length ≤ l.length := by
  have := h.length_eq; simp at this; omega
theorem all_get {l m} (h : List.Forall₂ R l m) {i} (hi : i < l.length) : ∃ y, m[i]? = some y ∧ R l[i] y :=
  ⟨_, List.getElem?_eq_getElem (h.length_eq ▸ hi), h.get hi (h.length_eq ▸ hi)⟩
end
theorem from_same {T} (e : error.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame error.Abort) (.Err e) =
    ok (.Err e) := by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem branch_ok {T E} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result T E) = ok (.Continue a) := rfl
theorem branch_err {T E} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl

theorem due_of {T} {x : Option T} {a} (h : x = some a) : moulin_mpc.error.due x = ok (.Ok a) := h ▸ rfl
theorem owed_of {β δ} {x : Option β} {a} (h : x = some a) (g : β → Go δ) : owed x >>= g = g a := h ▸ rfl
theorem at_mut {T} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ y => y.1 = v.val[i.val] ∧ ∀ x, (y.2 x).val = v.val.set i.val x ⦄ := by
  step as ⟨x, e, hb⟩
  simp [e, hb]

theorem at_mut' {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ y => y.1 = v.val[i.val] ∧ ∀ x, (y.2 x).val = v.val.set i.val x ⦄ := by simpa using at_mut v i hi
theorem two_get (a b : Usize) : (Array.make 2#usize [a, b]).val[0]! = a ∧ (Array.make 2#usize [a, b]).val[1]! = b := by simp [Array.make]

theorem step_keeps {O key t y out} {p q : End} (h : p.step O key t y = .ok (out, q)) : q.own = p.own ∧ q.partner = p.partner := by
  unfold End.step at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, End.grow] at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h
theorem turn_keeps (O key t y) (p : End) : (p.turn O key t y).2.own = p.own ∧ (p.turn O key t y).2.partner = p.partner := by
  unfold End.turn
  dsimp only
  split
  · next out q h =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    repeat' split at h
    all_goals first | (have k := step_keeps h; exact k) | (cases h; exact ⟨rfl, rfl⟩) | cases h
  · exact ⟨rfl, rfl⟩

/-- The bytes inside the message on the link from a to b. -/
def inner (round a b : ℕ) : ℕ := turnIn round (Grows a b) + if round = proves (Grows a b) then 25792 + 350889 else 0
theorem linked_eq (round a b : ℕ) : linked round a b = if 0 < inner round a b then inner round a b + 32 else 0 := rfl

variable [X : glaze_lasting.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E}
/-- What the steps on links read of a run. -/
structure Mid (c : setup.Run E) (r : Run' ε ω) : Prop where
  seats : Seats c.pairs r.π r.ask
  names : bytes c.channel.sid.val = r.ch.sid ∧ bytes c.channel.digest.val = r.ch.dg
  (key : Option.Rel DrawsIs c.draws r.key) (mine : Option.Rel OwnIs c.own r.mine) (ends : List.Forall₂ EndIs c.ends.val r.ends)
  proving : List.Forall₂ (Option.Rel ProverIs) (c.proving.val.take r.proving.length) r.proving
  holding : List.Forall₂ (Option.Rel VerifierIs) (c.holding.val.take r.holding.length) r.holding
  who : r.ends.map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·)
  counts : r.proving.length = r.ask.N - 1 ∧ r.holding.length = r.ask.N - 1
/-- They change the three lists by partner alone. -/
def Same (c c' : setup.Run E) (r r' : Run' ε ω) : Prop := c' = { c with ends := c'.ends, proving := c'.proving, holding := c'.holding } ∧
  r' = { r with ends := r'.ends, proving := r'.proving, holding := r'.holding }
theorem Same.trans {c c' c'' : setup.Run E} {r r' r'' : Run' ε ω} (h : Same c c' r r') (h' : Same c' c'' r' r'') : Same c c'' r r'' :=
  ⟨by rw [h'.1, h.1], by rw [h'.2, h.2]⟩
def Stepped (c : setup.Run E) (r : Run' ε ω) (n : ℕ) (x : core.result.Result (alloc.vec.Vec U8) error.Abort × setup.Run E) : Except error.Abort (Bytes × Run' ε ω) → Prop
  | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1 ∧ y.length ≤ 400000 ∧ y.val.length = n) ∧ Same c x.2 r z.2 ∧ Mid x.2 z.2
  | .error e => x.1 = .Err e

variable [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] {c : setup.Run E} {r : Run' ε ω} (h : Mid c r)
include h
theorem Mid.place : c.pairs.place.val = r.π.place ∧ r.π.place < r.ask.N ∧ r.π.set.length = r.ask.N := by
  have l : r.π.set.length = r.ask.N := by rw [h.seats.2, List.length_range]
  exact ⟨by rw [h.seats.1.1], l ▸ h.seats.1.2.2.2.2.1, l⟩
theorem Mid.end_at {k} (hk : k < r.ask.N - 1) : ∃ (lt : k < c.ends.val.length), ∃ e, r.ends[k]? = some e ∧ EndIs c.ends.val[k] e ∧
    e.own = r.π.place ∧ e.partner = partner r.π.place k := by
  have w := h.who
  rw [others_eq h.place.2.1, List.map_map] at w
  have l : r.ends.length = r.ask.N - 1 := by simpa using congrArg List.length w
  have lt : k < c.ends.val.length := by rw [h.ends.length_eq]; omega
  obtain ⟨e, e1, e2⟩ := all_get h.ends lt
  have := congrArg (·[k]?) w
  simp only [List.getElem?_map, e1, List.getElem?_range hk, Option.map_some, Function.comp, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨lt, e, e1, e2, this⟩
theorem Mid.who_set {k e e'} (he : r.ends[k]? = some e) (e1 : e'.own = e.own) (e2 : e'.partner = e.partner) :
    (r.ends.set k e').map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 he
  rw [List.map_set, e1, e2, ← h.who]
  exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_set]; split <;> simp_all

theorem toward_runs {s} (hs : ShapeIs s r.ask) (k round : Usize) (turn : Slice U8) (hk : k.val < r.ask.N - 1) (hr : 11 ≤ round.val ∧ round.val ≤ 18) :
    Runs (setup.Run.toward I c s k round turn) (r.toward G F k.val round.val (bytes turn.val)).run
      (Stepped c r (linked round.val r.π.place (partner r.π.place k.val))) := by
  obtain ⟨pl, lt, ls⟩ := h.place
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  obtain ⟨lk, e, e1, e2, e3, e4⟩ := h.end_at hk
  unfold setup.Run.toward Run'.toward
  obtain ⟨a, b⟩ | ⟨d, key, a, b, hd⟩ := rel_cases h.key
  · simp only [a, b, core.option.Option.as_ref, due_none, bind_tc_ok, branch_err, from_engine, owed_none]
    exact Glaze.Runs.ok rfl
  simp only [due_of a, owed_of b, core.option.Option.as_ref, bind_tc_ok, branch_ok, e1, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (partner_spec _ k (by omega)) fun j hj => Glaze.Runs.step (spec_mono (linked_spec hs round _ j) fun size hz => ?_))
  rw [pl] at hj hz
  have jl : j.val < r.π.set.length := by rw [hj, partner]; split <;> omega
  have fin (out : alloc.vec.Vec U8) (c' : setup.Run E) (r' : Run' ε ω) (ho : out.val.length ≤ 399968)
      (eo : out.val.length = inner round.val r.π.place (partner r.π.place k.val)) (same : Same c c' r r') (mid : Mid c' r') :
      (if size = 0#usize then ok (.Ok (alloc.vec.Vec.new U8), c') else do
        let v ← setup.links.seal c.pairs c.channel.sid c.channel.digest j (UScalar.cast .U8 round) out.deref
        ok (core.result.Result.Ok v, c')) ⦃ x => Stepped c r (linked round.val r.π.place (partner r.π.place k.val)) x (.ok (if linked round.val r.π.place (partner r.π.place k.val) = 0 then [] else
          sealed r.π r.ch.sid r.ch.dg (partner r.π.place k.val) round.val (text out), r')) ⦄ := by
    have le := linked_eq round.val r.π.place (partner r.π.place k.val)
    rw [← eo, ← hj, ← hz] at le
    rw [← hj, ← hz]
    split
    · next z => exact (spec_ok _).2 ⟨⟨_, rfl, by rw [if_pos (by rw [z]; rfl)]; rfl, by simp, by rw [z]; rfl⟩, same, mid⟩
    · next z =>
      refine spec_bind (Links.Laws.close _ _ j _ out.deref h.seats.1 jl (by simp only [Slice.length, deref_val]; omega)) fun v ⟨v1, v2⟩ => (spec_ok _).2 ⟨⟨v, rfl, ?_, ?_, ?_⟩, same, mid⟩
      · dsimp only
        rw [if_neg (show ¬ size.val = 0 from fun e => z (UScalar.eq_of_val_eq e)), text, v1, h.names.1, h.names.2, deref_val, show (UScalar.cast .U8 round).val = round.val by scalar_tac]; rfl
      · simp only [Slice.length, alloc.vec.Vec.length, deref_val] at v2 ⊢; omega
      · have : size.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
        simp only [Slice.length, alloc.vec.Vec.length, deref_val] at v2
        split at le <;> omega
  refine Glaze.Runs.step (spec_mono (at_mut c.ends k lk) ?_)
  rintro ⟨p, back⟩ ⟨rfl, hb⟩
  refine Glaze.Runs.step (spec_mono (Usize.sub_spec (x := round) (y := setup.shape.DEAL) (by simp; omega)) fun i hi => ?_)
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.turn (O := G) i turn e2 hd) ?_)
  rintro ⟨x, p1⟩ ⟨t1, t2, t3⟩
  simp only [show i.val = round.val - 11 by simpa using hi.1] at t1 t2 t3
  obtain ⟨k1, k2⟩ := turn_keeps G key (round.val - 11) (bytes turn.val) e
  generalize e.turn G key (round.val - 11) (bytes turn.val) = z at *
  rw [← t1]
  cases x with
  | Err x => simp only [outcome, branch_err, from_same, bind_tc_ok, tested_error, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  | Ok x =>
  have ex : x.val.length = turnIn round.val (Grows r.π.place (partner r.π.place k.val)) := by
    rw [← bytes_length, t3 _ t1.symm, e3, e4, turnIn]
    split
    · rfl
    · rw [show round.val - 11 = 7 by omega, turnBytes]; split <;> simp
  have lx : x.val.length ≤ 19620 := ex ▸ turnIn_le _ _
  simp only [outcome, branch_ok, bind_tc_ok, tested_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (extend_spec _ _ (by simp only [with_capacity_val, deref_val, List.length_nil]; omega)) fun v hv => Glaze.Runs.step (spec_mono (shape_grows _ j) fun g hg =>
    Glaze.Runs.step (spec_mono (proves_at g) fun q hq => ?_)))
  simp only [with_capacity_val, List.nil_append, deref_val] at hv
  rw [pl, hj] at hg
  replace hq : q.val = proves (Grows r.π.place (partner r.π.place k.val)) := by rw [hq, propext hg]
  have ends := all_set h.ends t2 k.val
  by_cases cq : round = q
  swap
  · rw [if_neg cq, if_neg (show ¬ round.val = _ from fun e => cq (UScalar.eq_of_val_eq (e.trans hq.symm)))]
    have := fin v { c with ends := back p1 } { r with ends := r.ends.set k.val z.2 } (by rw [hv]; omega)
      (by rw [hv, ex, inner, if_neg fun e => cq (UScalar.eq_of_val_eq (e.trans hq.symm))]; rfl) ⟨rfl, rfl⟩
      { h with ends := (hb p1).symm ▸ ends, who := h.who_set e1 k1 k2 }
    rw [text, hv] at this
    exact this
  rw [if_pos cq, if_pos (show round.val = _ by rw [cq, hq])]
  refine Glaze.Runs.step (spec_mono (at_mut (back p1) k (by simpa [hb] using lk)) ?_)
  rintro ⟨p2, back1⟩ ⟨e5, hb1⟩
  obtain rfl : p2 = p1 := by simpa [hb] using e5
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.sending (O := G) t2) ?_)
  rintro ⟨o, p3⟩ ⟨s1, s2⟩
  obtain ⟨a1, b1⟩ | ⟨u, strings, a1, b1, hu, lu⟩ := rel_cases s1
  · dsimp only at a1
    simp only [a1, b1, due_none, bind_tc_ok, branch_err, from_engine, owed_none, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  dsimp only at a1
  obtain ⟨a2, b2⟩ | ⟨m, mine, a2, b2, hm⟩ := rel_cases h.mine
  · simp only [a1, b1, a2, b2, due_some, due_none, bind_tc_ok, branch_ok, branch_err, from_engine, owed_none, owed_some, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  simp only [a1, b1, due_of a2, owed_of b2, due_some, bind_tc_ok, branch_ok, owed_some, pure_bind, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (Rows.commit (G := G) (O := F) c.channel.sid _ (alloc.vec.Vec.deref u) v hs hm hd
    (by rw [Slice.length, deref_val, ← bytes_length, hu, lu]) (by simp only [alloc.vec.Vec.length, hv]; omega)) ?_)
  rintro ⟨P, v7⟩ ⟨c1, c2, c3, c4⟩
  simp only [deref_val, hu, h.names.1, two_get, pl, hj] at c1 c2 c3 c4
  refine Glaze.Runs.step (spec_mono (at_mut c.proving k (by have := take_le h.proving; have := h.counts.1; omega)) ?_)
  rintro ⟨_, back2⟩ ⟨-, hb2⟩
  have e7 : v7.val.length = x.val.length + (25792 + 350889) := by have := congrArg List.length c3; simpa only [text, List.length_append, bytes_length, c4, hv] using this
  have := fin v7 { c with ends := back1 p3, proving := back2 (some P) }
    { r with ends := r.ends.set k.val { z.2 with sending := none }, proving := r.proving.set k.val (some (mine.commit key G F r.ch.sid r.π.place (partner r.π.place k.val) strings).1) }
    (by omega) (by rw [e7, ex, inner, if_pos (by rw [cq, hq])]) ⟨rfl, rfl⟩ { h with
      ends := by rw [show (back1 p3).val = c.ends.val.set k.val p3 by simp [hb1, hb]]; exact all_set h.ends s2 k.val
      proving := (hb2 _).symm ▸ take_set h.proving (.some ⟨c1, rfl, c2⟩) k.val
      who := h.who_set e1 k1 k2, counts := ⟨by simpa using h.counts.1, h.counts.2⟩ }
  rw [c3, text, hv] at this
  exact this
omit h in
/-- A loop on 0..n whose turns may refuse, and then end it. -/
theorem Runs.exit_loop {σ τ γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : τ → ℕ → Go τ) (R : ℕ → σ → τ → Prop)
    (post : γ → Except error.Abort τ → Prop) (b : Usize) (s : σ) (t : τ) (h0 : R 0 s t)
    (hs : ∀ (i : Usize) it it' s t, i.val < b.val → nextOf it = .ok (some i, it') → R i.val s t → Runs (body (it, s)) (g t i.val).run fun r z => match z with
      | .ok t' => ∃ s', r = .cont (it', s') ∧ R (i.val + 1) s' t' | .error e => ∃ y, r = .done y ∧ post y (.error e))
    (hd : ∀ it it' s t, nextOf it = .ok (none, it') → R b.val s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y (.ok t) ⦄) :
    Runs (loop body (⟨0#usize, b⟩, s)) ((List.range b.val).foldlM g t).run post := by
  have key : ∀ n (it : Span) s t, it.end = b → it.start.val + n = b.val → R it.start.val s t →
      Runs (loop body (it, s)) ((List.range' it.start.val n).foldlM g t).run post := by
    intro n
    induction n with
    | zero =>
      intro it s t h1 h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn]
      refine Glaze.Runs.step (spec_mono (hd it it' s t e (by rwa [← h3])) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Glaze.Runs.ok h
    | succ n ih =>
      intro it s t h1 h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn, List.range'_succ, List.foldlM_cons]
      refine Runs.go (hs _ it it' s t (by omega) e h4) ?_ ?_
      · rintro _ t' ⟨s', rfl, h⟩
        rw [← e1] at h ⊢
        exact ih it' s' t' (e2.trans h1) (by omega) h
      · rintro _ x ⟨y, rfl, h⟩
        exact (spec_ok _).2 h
  rw [List.range_eq_range']
  exact key _ ⟨0#usize, b⟩ s t rfl (by simp) h0
omit h in
theorem map_run {α β : Type} (f : α → β) (x : Go α) : f <$> x = x >>= fun a => pure (f a) := (bind_pure_comp f x).symm
/-- The first turn toward all partners, after the bytes out. -/
theorem each_toward' (w : Wide) {f T N} (hs : ShapeIs ⟨f, T, N⟩ r.ask) {n : Usize} (hn : n.val = r.ask.N - 1) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) :
    Runs (setup.Run.deal_loop2 I ⟨0#usize, n⟩ c f T N out) (r.each (text out) fun r k => r.toward G F k 11 []).run fun x z => match z with
      | .ok z => ((∃ y, x.1 = .Ok y ∧ text y = z.1) ∧ Same c x.2 r z.2 ∧ Mid x.2 z.2) ∧
          z.1.length = out.val.length + ∑ k ∈ Finset.range (r.ask.N - 1), linked 11 r.π.place (partner r.π.place k)
      | .error e => x.1 = .Err e := by
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  unfold setup.Run.deal_loop2 Run'.each
  rw [← hn]
  refine Runs.exit_loop _ _ (fun k (q : setup.Run E × alloc.vec.Vec U8) (z : Bytes × Run' ε ω) => text q.2 = z.1 ∧ q.2.val.length ≤ 2 ^ 40 + k * 400000 ∧
    Same c q.1 r z.2 ∧ Mid q.1 z.2 ∧ q.2.val.length = out.val.length + ∑ i ∈ Finset.range k, linked 11 r.π.place (partner r.π.place i)) _ _ _ _
    ⟨rfl, by simpa using ho.le, ⟨rfl, rfl⟩, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, o⟩ ⟨y, r1⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    have ask : r1.ask = r.ask := by have := h3.2; dsimp only at this; rw [this]
    have pi : r1.π = r.π := by have := h3.2; dsimp only at this; rw [this]
    simp only [setup.Run.deal_loop2.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, map_run]
    have := toward_runs (I := I) (G := G) (F := F) h4 (ask ▸ hs) k setup.shape.DEAL (Array.to_slice (Std.Array.empty U8)) (by rw [ask]; omega) (by simp)
    rw [deal_val] at this
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2⟩ ⟨z, r2⟩ ⟨⟨v, rfl, v1, v2, v3⟩, s1, s2⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      dsimp only at h1 h2 h5 v3
      rw [pi] at v3
      refine Glaze.Runs.step (spec_mono (extend_spec o _ (by rw [w, deref_val]; simp only [alloc.vec.Vec.length] at v2; omega)) fun o1 e1 => Glaze.Runs.ok ?_)
      rw [deref_val] at e1
      dsimp only at v1
      exact ⟨_, rfl, by rw [← h1, ← v1]; simp [text, e1], by simp only [e1, List.length_append, alloc.vec.Vec.length] at *; omega, h3.trans s1, s2,
        by rw [Finset.sum_range_succ]; simp only [e1, List.length_append, h5, v3, Nat.add_assoc]⟩
    · rintro ⟨_, c2⟩ x rfl
      simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨c1, o⟩ ⟨y, r1⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [setup.Run.deal_loop2.body, e, bind_tc_ok, uncurry_apply_pair, ct.open_slice]
    exact (spec_ok _).2 ⟨_, rfl, ⟨⟨_, rfl, h1⟩, h3, h4⟩, by rw [← h5]; exact (congrArg List.length h1).symm.trans (bytes_length _)⟩
theorem each_toward (w : Wide) {f T N} (hs : ShapeIs ⟨f, T, N⟩ r.ask) {n : Usize} (hn : n.val = r.ask.N - 1) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) :
    Runs (setup.Run.deal_loop2 I ⟨0#usize, n⟩ c f T N out) (r.each (text out) fun r k => r.toward G F k 11 []).run fun x z => match z with
      | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1) ∧ Same c x.2 r z.2 ∧ Mid x.2 z.2
      | .error e => x.1 = .Err e :=
  Glaze.Runs.mono (each_toward' h w hs hn out ho) fun _ z _ q => by cases z; exacts [q, q.1]

theorem answer_runs (w : Wide) {s} (hs : ShapeIs s r.ask) (k : Usize) (y : Slice U8) (out : alloc.vec.Vec U8) (hk : k.val < r.ask.N - 1) (rd : c.round.val = r.round)
    (hr : 11 ≤ r.round ∧ r.round ≤ 18) (hy : y.val.length = inner r.round (partner r.π.place k.val) r.π.place) (ho : out.val.length < 2 ^ 40) :
    Runs (setup.Run.answer I c s k y out) (r.answer G F k.val (bytes y.val)).run fun x z => match z with
      | .ok z => x.1 = .Ok () ∧ text x.2.2 = text out ++ z.1 ∧ z.1.length ≤ 400000 ∧ Same c x.2.1 r z.2 ∧ Mid x.2.1 z.2 ∧
          (r.round < 18 → z.1.length = linked (r.round + 1) r.π.place (partner r.π.place k.val))
      | .error e => x.1 = .Err e := by
  obtain ⟨pl, lt, ls⟩ := h.place
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  obtain ⟨lk, e, e1, e2, e3, e4⟩ := h.end_at hk
  unfold setup.Run.answer Run'.answer
  simp only [Std.lift, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
  refine Glaze.Runs.step (spec_mono (partner_spec _ k (by omega)) fun j hj => Glaze.Runs.step (spec_mono (shape_grows j _) fun g hg =>
    Glaze.Runs.step (spec_mono (turn_spec hs _ g) fun cut hc => Glaze.Runs.step (spec_mono (proves_at g) fun q hq => ?_))))
  rw [pl] at hj hg
  rw [hj] at hg
  rw [propext hg] at hc hq
  rw [rd] at hc
  rw [inner, ← hc, ← hq] at hy
  rw [← hc, ← hq]
  have last (c1 : setup.Run E) (r1 : Run' ε ω) (same : Same c c1 r r1) (mid : Mid c1 r1) : Runs (do
      let i2 ← c.round + 1#usize
      if i2 < setup.shape.TOSS then
        let i3 ← c.round + 1#usize
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) y { «end» := cut }
        let (r2, self1) ← setup.Run.toward I c1 s k i3 s3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue val2 =>
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out val2.deref
          ok (core.result.Result.Ok (), self1, out1)
        | .Break residual =>
          let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame error.Abort) residual
          ok (r3, self1, out)
      else ok (core.result.Result.Ok (), c1, out))
      (if r1.round < 18 then r1.toward G F k.val (r1.round + 1) ((bytes y.val).take cut.val) else pure ([], r1)).run fun x z => match z with
        | .ok z => x.1 = .Ok () ∧ text x.2.2 = text out ++ z.1 ∧ z.1.length ≤ 400000 ∧ Same c x.2.1 r z.2 ∧ Mid x.2.1 z.2 ∧
          (r.round < 18 → z.1.length = linked (r.round + 1) r.π.place (partner r.π.place k.val))
        | .error e => x.1 = .Err e := by
    have ask : r1.ask = r.ask ∧ r1.round = r.round ∧ r1.π = r.π := by rw [same.2]; exact ⟨rfl, rfl, rfl⟩
    have add : c.round + 1#usize ⦃ i => i.val = r.round + 1 ⦄ := by step*
    refine Glaze.Runs.step (spec_mono add fun i2 h2 => ?_)
    rw [ask.2.1]
    by_cases d : r.round < 18
    swap
    · rw [if_neg (by simp [h2]; omega), if_neg d]
      exact Glaze.Runs.ok ⟨rfl, by simp, by simp, same, mid, fun x => absurd x d⟩
    rw [if_pos (by simp [h2]; omega), if_pos d]
    refine Glaze.Runs.step (spec_mono add fun i3 h3 => Glaze.Runs.step ?_)
    step as ⟨s3, t1, t2⟩
    have := toward_runs (I := I) (G := G) (F := F) mid (ask.1 ▸ hs) k i3 s3 (by rw [ask.1]; omega) (by omega)
    rw [h3, ask.2.2, show bytes s3.val = (bytes y.val).take cut.val by rw [t1, ← bytes_take]; simp [List.slice]] at this
    rw [← bind_pure (r1.toward ..)]
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2⟩ ⟨z, r2⟩ ⟨⟨v, rfl, v1, v2, v3⟩, s1, s2⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine Glaze.Runs.step (spec_mono (extend_spec out _ (by rw [w, deref_val]; simp only [alloc.vec.Vec.length] at v2; omega)) fun o1 e1 => Glaze.Runs.ok ?_)
      rw [deref_val] at e1
      exact ⟨rfl, by rw [← v1]; simp [text, e1], by rw [← v1]; simpa [text] using v2, same.trans s1, s2, fun _ => by rw [← v1, ← v3, text, bytes_length]⟩
    · rintro ⟨_, c2⟩ x rfl
      simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
      exact (spec_ok _).2 rfl
  by_cases d : c.round = q
  swap
  · rw [if_neg d, if_neg fun e => d (UScalar.eq_of_val_eq (rd.trans e))]
    exact last c r ⟨rfl, rfl⟩ h
  have d' : r.round = q.val := by rw [← rd, d]
  rw [if_pos d'] at hy
  rw [if_pos d, if_pos d']
  refine Glaze.Runs.step (spec_mono (at_mut c.ends k lk) ?_)
  rintro ⟨p, back⟩ ⟨rfl, hb⟩
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.receiving (O := G) e2) ?_)
  rintro ⟨o, p1⟩ ⟨s1, s2⟩
  obtain ⟨a1, b1⟩ | ⟨⟨u, v⟩, P, a1, b1, u1, u2, u3, u4⟩ := rel_cases s1
  · dsimp only at a1
    simp only [e1, a1, b1, due_none, bind_tc_ok, branch_err, from_engine, owed_none, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  dsimp only at a1 u1 u2
  simp only [e1, a1, b1, due_some, bind_tc_ok, branch_ok, owed_some, uncurry_apply_pair, pure_bind]
  refine Glaze.Runs.step ?_
  step as ⟨m, m1, m2⟩
  refine Glaze.Runs.step (spec_mono (Tests.hold (G := G) (O := F) c.channel.sid _ (alloc.vec.Vec.deref u) (alloc.vec.Vec.deref v) m hs
    (by rw [Slice.length, deref_val, ← bytes_length, u1, u3]) (by rw [Slice.length, deref_val, ← bytes_length, u2, u4]) (by simp only [Slice.length] at *; omega)) fun x hx => ?_)
  simp only [deref_val, u1, u2, h.names.1, m1, bytes_drop, two_get, pl, hj] at hx
  have keys {V} (hV : hold G F r.ch.sid (partner r.π.place k.val) r.π.place P.choices P.strings ((bytes y.val).drop cut.val) = .ok V) : V.depth = 11 := by
    unfold hold at hV
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hV
    repeat' split at hV
    all_goals first | (cases hV; rfl) | cases hV
  generalize hold G F r.ch.sid (partner r.π.place k.val) r.π.place P.choices P.strings ((bytes y.val).drop cut.val) = z at *
  rcases x with x | x <;> rcases z with z | z <;> try exact False.elim hx
  · simp only [branch_ok, bind_tc_ok, tested_ok]
    refine Glaze.Runs.step (spec_mono (at_mut' c.holding k (by have := take_le h.holding; have := h.counts.2; omega)) ?_)
    rintro ⟨_, back1⟩ ⟨-, hb1⟩
    exact last { c with ends := back p1, holding := back1 (some x) } { r with ends := r.ends.set k.val { e with receiving := none }, holding := r.holding.set k.val (some z) }
      ⟨rfl, rfl⟩ { h with
        ends := (hb p1).symm ▸ all_set h.ends s2 k.val
        holding := (hb1 _).symm ▸ take_set h.holding (.some ⟨hx.1, keys rfl, hx.2⟩) k.val
        who := h.who_set e1 rfl rfl, counts := ⟨h.counts.1, by simpa using h.counts.2⟩ }
  · obtain rfl : x = z := hx
    simp only [branch_err, from_same, bind_tc_ok, tested_error]; exact Glaze.Runs.ok rfl

end Refine.GlazeLasting.Setup
