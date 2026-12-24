import Refine.GlazeLasting.Proof.Session.Gate
import Refine.GlazeLasting.Proof.Use.Trees
import Refine.GlazeProof.Proof.HashSponge
/-! # The early test: its weights and its messages -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64 cshake draws text)
open Mldsa (Gives)
open MoulinUnaided (secret_new secret_deref)
open MoulinUnaided.Engine (set_loop push_val)
open MoulinUnaided.Wire (coinOf calls)

theorem forall₂_at {α β : Type} [Inhabited β] {Q : α → β → Prop} {x : List α} {y : List β} (h : List.Forall₂ Q x y) {i} (hi : i < x.length) : Q x[i] y[i]! := by
  have := h.length_eq
  rw [getElem!_pos y i (by omega)]; exact h.get hi (by omega)
local instance freshDefault : Inhabited Trees.Fresh := ⟨⟨[], []⟩⟩

variable [X : glaze_lasting.Ext] {R : Ring.Fns} [Arith.Laws] [Code.Laws] {s : session.Session} {σ : Sess}
omit X in
/-- The sum that the early test opens, once the lasting part stands. -/
theorem opening_spec {w : Early} {c C a A t1 t F} (hc : IsZ c C) (ha : IsCols a A) (h1 : IsTable t1 (Code.encode w.chi)) (lc : w.chi.length = 48) (ht : IsTable t F)
    (rows : Usize) (hr : rows.val < F.length) (four : 4 ≤ F.length) {β} {k : _ → Result β} {post}
    (next : ∀ r, IsCols r (C • A + Code.dot (Code.encode w.chi) F 0 + F[rows.val]!) → k r ⦃ post ⦄) :
    (do let x ← code.dot t1 t 0#usize
        let r ← session.scaled c a x
        let y ← code.Table.row t rows
        let r1 ← session.scaled zq.Zq.ONE y r
        k r1) ⦃ post ⦄ :=
  spec_bind (Code.Laws.dot _ _ _ _ 0#usize h1 ht (by simp [lc]; omega) (by simp [lc])) fun _ hx => spec_bind (scaled_spec hc ha hx) fun _ h2 =>
    spec_bind (Code.Laws.row _ _ rows ht hr) fun _ hy => spec_bind (scaled_spec isZ_one hy h2) fun r h3 => next r (h3.congr (by rw [one_smul, add_comm]; rfl))
omit X [Arith.Laws] in
theorem dots_one {a : Std.Array code.Grouped 1#usize} {W t V} (ha : List.Forall₂ IsGrouped a.val [W]) (lw : W.length = 683) (ht : IsTable t V) (lv : V.length = 683) :
    code.dots (Array.to_slice a) t ⦃ v => ∃ h : 0 < v.val.length, IsCols v.val[0] (Code.dot W V 0) ⦄ := by
  refine spec_mono (Code.Laws.dots _ [W] t V 683 (by simpa using ha) (by simp) (by simpa using lw) ht (by omega) (by omega)) fun v hv => ?_
  have := hv.length_eq
  exact ⟨by simp at this; omega, by simpa using hv.get (i := 0) (by simp at this; omega) (by simp)⟩

omit X [Code.Laws] in
theorem chi_loop {f} (x : mldsa.keccak.Stream) (hx : Gives x f 0) :
    Runs (session.Session.weigh_loop0 ⟨0#usize, params.MASKS⟩ x (alloc.vec.Vec.new zq.Zq)) (draws (drawQ f) 48 0) fun v y => AreZ v.val y.1 ∧ y.1.length = 48 := by
  unfold session.Session.weigh_loop0
  rw [← masks_val]
  refine Runs.draws_loop _ _ (fun xs j (r : mldsa.keccak.Stream × alloc.vec.Vec zq.Zq) => Gives r.1 f j ∧ AreZ r.2.val xs) _ _ _ _ ⟨hx, .nil⟩ ?_ ?_
  · rintro k it it' ⟨a, v⟩ xs j hk e lx ⟨h1, h2⟩
    have := h2.length; have := masks_val
    simp only [session.Session.weigh_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [← Option.map_id' (x := drawQ f j)]
    exact Runs.map (Arith.Laws.draw a h1) fun ⟨z, b⟩ y _ ⟨g1, g2⟩ => spec_bind (push_val _ _ (by dsimp only at *; omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, g2, hu ▸ h2.push g1⟩
  · rintro it it' ⟨a, v⟩ xs j e lx h
    simp only [session.Session.weigh_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.2, lx⟩
omit X [Code.Laws] in
theorem neg_loop (v : alloc.vec.Vec zq.Zq) {V} (hv : AreZ v.val V) : session.Session.weigh_loop1 ⟨0#usize, v.len⟩ v ⦃ r => AreZ r.val (V.map (-·)) ⦄ := by
  have lv := hv.length
  unfold session.Session.weigh_loop1
  refine set_loop (fun v : alloc.vec.Vec zq.Zq => v.val) (fun k x => IsZ x (-V[k]!)) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' t hi e _ len same
    have hi : i.val < v.val.length := by simpa using hi
    have len : t.val.length = v.val.length := by simpa using len
    simp only [session.Session.weigh_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨z, ez⟩
    have hz : IsZ z V[i.val]! := by have := hv.get! hi; rwa [← same, getElem!_pos t.val i.val (by omega), ← ez] at this
    refine spec_bind (Arith.Laws.neg hz) fun y hy => ?_
    step as ⟨u, back, hu, hback⟩
    exact ⟨_, y, rfl, by simp [hback], hy⟩
  · intro it it' t e _ len all
    have len : t.val.length = v.val.length := by simpa using len
    simp only [session.Session.weigh_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, AreZ.of_get (by simp; omega) fun i hi => ?_⟩
    have := all i (by simp; omega)
    rwa [getElem!_pos (V.map _) i (by simp; omega), List.getElem_map, ← getElem!_pos V i (by omega)]

def message (σ : Sess) (l : Loaded) (w : Early) (C : ZQ) (dg : Common.Bytes) : ℕ × Trees.Fresh → Common.Bytes := fun (place, F) =>
  σ.pairs.hand place 5 dg (packZ ((List.ofFn (opening σ w C l.rows F.values)).take 23) ++
    Trees.sums dg σ.pairs.party σ.pairs.set[place]! [opening σ w C (l.prover σ.pairs.set[place]!).tags F.tags])
theorem messages_loop [Streams.Laws] [Trees.Laws] [Store.Laws] {L l} (hl : IsLoaded L l) (hp : PairsIs s.pairs σ.pairs) (f : σ.Fine)
    (hf : List.Forall₂ Trees.IsFresh s.fresh.val σ.fresh) (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party)
    (dg : Std.Array U8 64#usize) {e w} (he : EarlyIs e w) (lw : w.chi.length = 48 ∧ w.lasting.length = 683) (others : alloc.vec.Vec Usize) (ho : nats others.val = σ.others)
    (rows : Usize) (hr : rows.val = σ.plan.rows) {c C} (hc : IsZ c C) (last : alloc.vec.Vec (Std.Array zq.Zq 31#usize)) (h0 : 0 < last.val.length)
    (hlast : IsCols last.val[0] (Code.dot w.lasting l.rows 0)) :
    session.Session.impl.early_loop ⟨0#usize, others.len⟩ s.pairs.set s.pairs.place s.pairs.keys s.fresh L.store L.hat L.rows L.marks L.owed L.keys L.load dg
      e.lasting e.fresh others rows c (alloc.vec.Vec.new U8) last ⦃ out => bytes out.val = (σ.others.zip σ.fresh).flatMap (message σ l w C (bytes dg.val)) ⦄ := by
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have cn := others_count pl; have lo := nats_length ho; have lf := hf.length_eq; have fr := f.fresh
  have sm := f.plan.small; have sz := f.size; have := big_size; have q := PairsIs.at hp
  unfold session.Session.impl.early_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec U8) => out.val.length = 476 * k ∧ bytes out.val = ((σ.others.zip σ.fresh).take k).flatMap (message σ l w C (bytes dg.val))) _ _ _ _ (by simp)
    (by simp [bytes]) ?_ ?_
  · rintro i it it' out hi e' ⟨h1, h2⟩
    have hi : i.val < σ.others.length := by simpa [lo] using hi
    have at' := others_at pl hi; unfold Sess.size at at' cn fr sz
    simp only [session.Session.impl.early_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨F, eF⟩
    have hF : Trees.IsFresh F σ.fresh[i.val]! := eF ▸ forall₂_at hf _
    have lF := fr.2 σ.fresh[i.val]! (by rw [getElem!_pos σ.fresh _ (by omega)]; exact List.getElem_mem _)
    step as ⟨j, ej⟩
    have ej : j.val = σ.others[i.val]! := ej ▸ nats_get ho _
    step as ⟨p, ep⟩
    have ep : p.val = σ.pairs.set[σ.others[i.val]!]! := by rw [ep, PairsIs.get hp, ej]
    step as ⟨a, ea⟩
    refine opening_spec hc (ea ▸ hlast) he.2.2.2 lw.1 hF.1 rows (by omega) (by omega) fun r hr' => ?_
    refine spec_bind (toward_part hl hp inside own at'.1 at'.2 p ep) fun ⟨pr, vr⟩ ⟨g1, _, g3, _⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (dots_one he.2.2.1 lw.2 g1.tags g3) fun v ⟨v0, hv⟩ => ?_
    step as ⟨o, eo⟩; step as ⟨v', ev⟩
    obtain rfl : v' = v := ev.trans eo
    step as ⟨b, eb⟩
    refine opening_spec hc (eb ▸ hv) he.2.2.2 lw.1 hF.2 rows (by omega) (by omega) fun t ht => ?_
    step as ⟨n1, e1⟩; step as ⟨n2, e2⟩; step as ⟨n3, e3⟩; step as ⟨n4, e4⟩
    step as ⟨u, eu, lu⟩
    have hu : AreZ u.val ((List.ofFn (opening σ w C l.rows σ.fresh[i.val]!.values)).take 23) := by
      rw [eu, e4]; simpa [List.slice, opening, ← hr] using AreZ.take hr' 23
    have lu : u.val.length = 23 := by simpa using hu.length
    refine spec_bind (Arith.Laws.pack u _ hu (by simp [alloc.vec.Vec.with_capacity, lu]; omega)) fun m1 hm1 => spec_bind (Streams.Laws.own hp) fun me hme =>
      spec_bind (Trees.Laws.hash _ me p _ [opening σ w C (l.prover p.val).tags σ.fresh[i.val]!.tags] (by simp) (by simpa [opening, ← hr] using ht) (by simp)) fun hs hhs => ?_
    have l1 : m1.val.length = 380 := by rw [← bytes_length, hm1]; simp [alloc.vec.Vec.with_capacity, bytes]
    step as ⟨m2, hm2⟩
    step as ⟨j', ej'⟩
    have ej' : j'.val = σ.others[i.val]! := ej' ▸ nats_get ho _
    have l2 : m2.val.length = 444 := by simp [hm2, l1]
    refine spec_bind (Streams.Laws.hand j' _ _ _ out hp (by omega) (by simp) (by simp [l2]) (by simp; omega)) fun out' ho' =>
      spec_bind (cols_wipe t) fun _ _ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length ho'; simp [Glaze.text, hand_length, l2] at this; omega
    · rw [List.take_add_one, List.flatMap_append, ← h2, show (σ.others.zip σ.fresh)[i.val]? = some (σ.others[i.val]!, σ.fresh[i.val]!) by
        simp [hi, show i.val < σ.fresh.length by omega]]
      refine ho'.trans ?_
      simp only [Glaze.text, Option.toList_some, List.flatMap_singleton, message, deref_val, hm2, bytes_append, hm1, Array.val_to_slice] at hhs ⊢
      rw [hhs, hme, ep, ej', show session.EARLY.val = 5 by simp [session.EARLY]]
      rfl
  · rintro it it' out e' ⟨-, h2⟩
    simp only [session.Session.impl.early_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at h2⟩

theorem early_law [Streams.Laws] [Ring.Laws R] [Trees.Laws] [Store.Laws] [Matrix.Laws] {L l} (t) (dg : Std.Array U8 64#usize) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) :
    Runs (session.Session.impl.early s L t dg) (early R σ l (coinOf t) (bytes dg.val)).run fun r => Goes σ 5 (Sends σ .early) r.1 r.2 := by
  have f := h.fine; have n := f.plan.2.2.1; have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl; have q := PairsIs.at h.pairs
  unfold session.Session.impl.early early
  refine turn_gate h.numbers.2.1 4#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 4 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ ad _ => ?_
  obtain ⟨same, inside⟩ := admits_inside ad
  unfold session.Session.weigh
  simp only [ended, LawfulMonad.bind_assoc, MoulinUnaided.Wire.coin_stream t (i := 0#usize) (r := 0#usize) (by simp), bind_tc_ok, lift]
  refine Runs.step (spec_mono (MoulinUnaided.Wire.stream_bytes (MoulinUnaided.yields_opened _ (by simp) _) 64#usize) fun ⟨seed, _⟩ ⟨hs, _⟩ => ?_)
  simp only [Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine Runs.step (spec_mono (Glaze.Argument.labelled_after _ "glaze-lasting/early" (by decide) (by decide) (by simp)) fun x hx =>
    Runs.step (spec_mono (Glaze.Argument.after_absorb x _ hx) fun x1 hx1 => Runs.step (spec_mono (Glaze.Argument.after_finish x1 hx1) fun x2 hx2 => ?_)))
  rw [List.nil_append, Array.val_to_slice, hs] at hx2
  rw [go_opt]
  refine Runs.bind (chi_loop x2 hx2) fun chi ⟨Chi, _⟩ _ ⟨hc, lc⟩ => ?_
  dsimp only at hc lc ⊢
  simp only [core.option.Option.take, Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine gate (due_alike h.matrix) (fun e _ => by simp [residual_err, branch_err, stopped h.plan]) fun m G _ hm => Runs.some ?_
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair, branch_ok]
  have lB : (Matrix.back G σ.plan.n Chi).length = σ.plan.n := by simp [Matrix.back]
  refine spec_bind (Matrix.Laws.back _ hm (by simpa using hc) lc) fun b hb => spec_bind (Ring.Laws.adjoint _ _ _ _ _ h.vectors (by simpa using hb) (lB.trans f.vectors.symm))
    fun a ⟨ha, la⟩ => spec_bind (neg_loop a ha) fun a' ha' => ?_
  have lA : ((R.adjoint 32 σ.a (Matrix.back G σ.plan.n Chi)).map (-·)).length = 8192 := by rw [List.length_map, ← ha.length, la]
  refine spec_bind (Code.Laws.grouped _ _ (by simpa using ha') (by omega)) fun g hg => spec_bind (Code.Laws.encode _ _ (by simpa using hc) (by omega)) fun tb ht => ?_
  generalize hW : Early.mk Chi (Matrix.back G σ.plan.n Chi) (Code.encode _) = W
  have he : EarlyIs ⟨chi, b, Array.make 1#usize [g], tb⟩ W := hW ▸ ⟨hc, hb, by simpa using hg, ht⟩
  have lW : W.chi.length = 48 ∧ W.back.length = σ.plan.n ∧ W.lasting.length = 683 := hW ▸ ⟨lc, lB, by rw [Code.encode_length, lA]⟩
  refine spec_bind (others_spec (σ := σ) h.pairs) fun o ho => spec_bind (rows_spec (h.plan ▸ f.plan)) fun rows hr => ?_
  have := h.residues.1.length; have := f.lasting.1
  step as ⟨c, ec⟩
  have hc' : IsZ c σ.weights[σ.pairs.place]! := by rw [ec, ← q.2.1]; exact h.residues.1.get _
  refine spec_bind (dots_one he.2.2.1 lW.2.2 hl.rows.1 hl.rows.2) fun last ⟨l0, hlast⟩ =>
    spec_bind (messages_loop hl h.pairs f h.fresh inside (on same.symm) dg he ⟨lW.1, lW.2.2⟩ o ho rows (h.plan ▸ hr) hc' last l0 hlast) fun out hout =>
    spec_bind (vec_wipe _ cols_wipe _) fun _ _ => (spec_ok _).2 ?_
  refine went ⟨by rw [one_vec, hout]; rfl, fun ps hp => ?_⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, names := ⟨h.names.1, h.names.2.1, rfl⟩, matrix := .none, early := .some he, fine :=
      { f with keys := by simpa [st, Sess.size] using f.keys, phase := fun _ => by simpa [st] using f.phase, z := by simpa [st] using f.z
               early := by rintro _ ⟨⟩; exact lW
               verdict := fun _ => f.verdict (by omega), squares := nofun } } ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have := f.fresh.1
  rw [List.map_singleton, flat_length (n := 476) fun ⟨j, F⟩ _ => by simp [hand_length]]
  simp only [Plan.fields, List.map_singleton, sent_handed (hp ▸ pl), hp, List.length_zip]
  congr 2; omega

end Refine.GlazeLasting.Session
