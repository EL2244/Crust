import Refine.StatelessKeygen.Proof.PartyABase
import Refine.StatelessKeygen.Proof.SeedsTakeBase
import Refine.StatelessKeygen.Proof.KeyCircuit
import Refine.StatelessKeygen.Proof.Extension
/-! # Keeping parts, starting a view and serving a hello -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable {E : Setting} {x : keygen.Party} {p : Party}
theorem Holds.withParts (h : Holds E x p) (a run dn) (hr : Both (IsView E { p with disk.parts := toParts a }) run p.view)
    (hd : Both (IsFinal E { p.disk with parts := toParts a }) dn p.final) :
    Holds E { x with disk := { x.disk with parts := a }, run := run, done := dn } { p with disk.parts := toParts a } :=
  { purpose := h.purpose, own := h.own, served := h.served, view := hr, final := hd, last := h.last
    signed := h.signed
    disk := ⟨by rw [← h.disk.1]; rfl, ⟨h.disk.2.me, h.disk.2.named, h.disk.2.mark, h.disk.2.commits, h.disk.2.last⟩⟩ }
theorem toParts_at (a : Std.Array (Option keygen.seeds.Part) 4#usize) {i : ℕ} (hi : i < 4) :
    toParts a i = a.val[i]!.map toPart := by
  have : i < a.val.length := by simpa using hi
  simp [toParts, List.getElem?_eq_getElem this]
variable [Outside]
theorem take_parts_loop_spec (x : keygen.Party) (shown) :
    keygen.Party.take_parts_loop ⟨0#usize, params.PARTIES⟩ x shown false ⦃ y any => ∃ a,
      y = { x with disk := { x.disk with parts := a } } ∧ (any = false → a = x.disk.parts) ∧
      toParts a = (others x.me.val x.me.val).foldl (fun s i => (toParts shown i).elim s (s.keep i)) (toParts x.disk.parts) ⦄ := by
  unfold keygen.Party.take_parts_loop
  refine index_loop _ (fun k s => ∃ a, s.1 = { x with disk := { x.disk with parts := a } } ∧ (s.2 = false → a = x.disk.parts) ∧
    toParts a = (Take.othersTo x.me.val x.me.val k).foldl (fun s i => (toParts shown i).elim s (s.keep i)) (toParts x.disk.parts))
    _ _ _ _ (by simp [parties]) ⟨x.disk.parts, rfl, fun _ => rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨y, any⟩ hi e ⟨a, rfl, h1, h2⟩
    rw [parties] at hi
    simp only [keygen.Party.take_parts_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have ho : toParts shown i.val = o.map toPart := by rw [toParts_at _ hi, eo]; simp [hi]
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, a, rfl, h1, ?_⟩
      rw [Take.othersTo_succ, List.foldl_append, ← h2]; split <;> simp [ho]
    | some y =>
      dsimp only
      split
      · rename_i c
        have c' : i.val ≠ x.me.val := by simpa [UScalar.eq_equiv] using c
        step as ⟨b, s, es, eb⟩
        have : toParts s = (Take.othersTo x.me.val x.me.val (i.val + 1)).foldl
            (fun s i => (toParts shown i).elim s (s.keep i)) (toParts x.disk.parts) := by
          rw [Take.othersTo_succ, List.foldl_append, ← h2, if_pos ⟨c', c'⟩]; simp [ho, es]
        split
        · exact (spec_ok _).2 ⟨_, rfl, s, rfl, nofun, this⟩
        · rename_i d
          exact (spec_ok _).2 ⟨_, rfl, s, rfl, fun z => by rw [eb (by simpa using d)]; exact h1 z, this⟩
      · rename_i c
        have c' : i.val = x.me.val := by simpa [UScalar.eq_equiv] using c
        refine (spec_ok _).2 ⟨_, rfl, a, rfl, h1, ?_⟩
        rw [Take.othersTo_succ, if_neg (by simp [c']), List.append_nil, h2]
  · rintro it it' ⟨y, any⟩ e h
    simp only [keygen.Party.take_parts_loop.body, e, bind_tc_ok]
    rw [parties] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable (law : Laws E.toCalls)
include law
theorem take_parts_spec (h : Holds E x p) (shown) :
    keygen.Party.take_parts x shown ⦃ x' => Holds E x' (p.keep (toParts shown)) ⦄ := by
  unfold keygen.Party.take_parts
  obtain ⟨⟨y, any⟩, e, a, rfl, h1, h2⟩ := spec_imp_exists (take_parts_loop_spec x shown)
  have ep : p.keep (toParts shown) = { p with disk.parts := toParts a } := by rw [h2, Party.keep, h.me, h.parts]
  rw [ep]
  cases any
  · obtain rfl := h1 rfl
    simp only [e, bind_tc_ok, Bool.false_eq_true, if_false]
    rw [h.parts]; exact (spec_ok _).2 h
  · simp only [e, bind_tc_ok, if_true, core.option.Option.as_mut, Std.uncurry_apply_pair]
    have hv := h.view; have hf := h.final
    obtain ⟨o, eo, ho⟩ : ∃ o, (x.run = none ∧ o = none ∨ ∃ r w k, x.run = some r ∧ keygen.wipe_pair r.pair = ok w ∧
        keygen.seeds.pair_keys r.kd0 x.me x.disk.sigma a = ok k ∧ o = some { r with pair := k }) ∧
        Both (IsView E { p with disk.parts := toParts a }) o p.view := by
      cases er : x.run <;> cases ev : p.view <;> rw [er, ev] at hv <;> try exact hv.elim
      · exact ⟨none, .inl ⟨rfl, rfl⟩, trivial⟩
      · rename_i r v
        have hv : IsView E p r v := hv
        obtain ⟨w, ew, -⟩ := spec_imp_exists (wipe_pair_spec r.pair)
        obtain ⟨k, ek, hk⟩ := spec_imp_exists (pair_keys_spec law r.kd0 x.me x.disk.sigma a)
        refine ⟨_, .inr ⟨r, w, k, rfl, ew, ek, rfl⟩, show IsView _ _ _ _ from { hv with keys := ⟨hv.keys.1, ?_⟩ }⟩
        rw [hk, hv.names.2, h.sigma, h.me]; rfl
    have last : (match x.done with
        | none => ok { x with disk := { x.disk with parts := a }, run := o, done := none }
        | some dn => do
          let _ ← keygen.wipe_pair dn.pair
          let k ← keygen.signing_pairs { x.disk with parts := a } dn.kd0 dn.kd
          let n ← keygen.pair_names dn.kd0 x.me x.disk.sigma a
          ok { x with disk := { x.disk with parts := a }, run := o, done := some { dn with pair := k, names := n } }) ⦃ x' =>
        Holds E x' { p with disk.parts := toParts a } ⦄ := by
      cases ed : x.done <;> cases ef : p.final <;> rw [ed, ef] at hf <;> try exact hf.elim
      · exact (spec_ok _).2 (ef ▸ h.withParts a o none ho (by rw [ef]; trivial))
      · rename_i dn f
        have hf : IsFinal E p.disk _ _ := hf
        have ed : toDisk { x.disk with parts := a } = { p.disk with parts := toParts a } := by rw [← h.disk.1]; rfl
        step
        step with signing_pairs_spec law { x.disk with parts := a } dn.kd0 dn.kd f hf.names.2.1 hf.names.1 h.disk.2.me as ⟨k, ek⟩
        step with pair_names_spec law dn.kd0 x.me x.disk.sigma a { p.disk with parts := toParts a } f hf.names.2.1 h.me h.sigma
          rfl as ⟨n, en⟩
        exact ef ▸ h.withParts a o _ ho (by rw [ef]; exact { hf with pairs := ⟨ed ▸ ek, en⟩ })
    rcases eo with ⟨er, rfl⟩ | ⟨r, w, k, er, ew, ek, rfl⟩
    · simp only [er, bind_tc_ok, Std.uncurry_apply_pair]; revert last; cases x.done <;> exact id
    · simp only [er, ew, ek, bind_tc_ok, Std.uncurry_apply_pair]; revert last; cases x.done <;> exact id

theorem keep_spec (h : Holds E x p) {L j g f} (hg : IsFound E L j g f) : keygen.Party.keep x g ⦃ r x' =>
    Holds E x' (p.keep f.parts) ∧ match r with
      | .Ok a => a = g.held ∧ f.stop L j = none
      | .Err a => f.stop L j = some (toReply a) ∧ GoodReply a ⦄ := by
  unfold keygen.Party.keep
  step with take_parts_spec law h as ⟨y, hy⟩
  rw [hg.parts] at hy
  cases ec : g.complaint with
  | none =>
    have c : f.complaint = none := by rw [← hg.complaint.1, ec]; rfl
    dsimp only
    step as ⟨b, eb⟩
    split
    · rename_i d
      exact (spec_ok _).2 ⟨hy, rfl, hg.stop.2 ⟨ec, by simpa [d] using eb⟩⟩
    · rename_i d
      have ne : g.missing.val ≠ [] := by simpa [d] using eb
      refine (spec_ok _).2 ⟨hy, ?_, hg.missing.2⟩
      rw [Found.stop, c, ← hg.missing.1, if_neg (by simpa [toPairs] using ne)]; rfl
  | some c =>
    refine (spec_ok _).2 ⟨hy, ?_, hg.complaint.2 c ec⟩
    rw [Found.stop, ← hg.complaint.1, ec]; rfl
omit law in
theorem Holds.withView (h : Holds E x p) {r v} (hv : IsView E p r v) :
    Holds E { x with run := some r } { p with view := some v } :=
  { purpose := h.purpose, own := h.own, served := h.served, disk := h.disk, final := h.final, last := h.last
    signed := h.signed
    view := hv.frame rfl rfl rfl }
omit law in
theorem zeros_repeat : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by simp [zeros, bytes, Array.repeat]; rfl
/-- The view on which the party accepts a list. -/
def viewOn (E : Setting) (p : Party) (L : Listed) (b : Held) : View :=
  (p.view.filter fun v => E.lambda v.list = E.lambda L).getD
    ⟨L, b, none, [], zeros 64, zeros 64, zeros 64, [], none, [], [], [], [], []⟩
theorem take_list_spec (h : Holds E x p) (L held) (hL : (toList L).Fits) (hl : bytes held.list.val = E.lambda (toList L))
    (hb : GoodHeld held.bytes) : keygen.Party.take_list x L held ⦃ x' =>
      Holds E x' { p with view := some (viewOn E p (toList L) (toHeld held.bytes)) } ⦄ := by
  have fresh : (do
      let kd0 ← keygen.seeds.first_digest x.purpose held.list
      let pair ← keygen.seeds.pair_keys kd0 x.me x.disk.sigma x.disk.parts
      let seeds ← keygen.seeds.set_seeds kd0 L x.me held.bytes
      let v0 ← keygen.key.first_view kd0 0#u32
      let first ← keygen.key.squares seeds x.me v0
      let y ← lift (Std.Array.to_slice (Array.make 1#usize [first] : Std.Array engine.Product 1#usize))
      ok { x with run := some {
        list := L, lambda := held.list, held, kd0, seeds, pair, v0, products := alloc.slice.Slice.into_vec y
        o1 := .new U32, v1 := Array.repeat 64#usize 0#u8, o2 := .new U32, v2 := Array.repeat 64#usize 0#u8
        windows := .new _, ctx := Array.repeat 64#usize 0#u8, gamma := extension.Fq16.ZERO, proof := none
        provers := .new _, proofs := .new _, ends := .new _, vector := .new _, o3 := .new _
        v3 := Array.repeat 64#usize 0#u8, factors := none, rho := Array.repeat 32#usize 0#u8, t_vector := .new _ } }) ⦃ x' =>
      Holds E x' { p with view := some ⟨toList L, toHeld held.bytes, none, [], zeros 64, zeros 64, zeros 64, [], none,
        [], [], [], [], []⟩ } ⦄ := by
    step with first_digest_spec law x.purpose held.list h.purpose.2.1 as ⟨kd0, e0⟩
    step with pair_keys_spec law as ⟨pair, ep⟩
    step with set_seeds_spec law kd0 L x.me held.bytes hL hb as ⟨seeds, es⟩
    step with first_view_spec law kd0 0#u32 rfl as ⟨v0, ev⟩
    step with squares_spec law seeds x.me v0 h.me_lt es as ⟨sq, eq⟩
    step as ⟨y, ey⟩
    rw [hl] at e0
    rw [e0] at ep es ev
    rw [h.me] at es
    rw [ev, e0, h.me] at eq
    refine h.withView ⟨⟨rfl, hL, rfl, hb⟩, ⟨hl, e0⟩, ⟨es, by rw [ep, h.sigma, h.parts, h.me]; rfl⟩,
      ⟨ev, zeros_repeat, zeros_repeat, zeros_repeat, zeros_repeat⟩, ?_, nofun, ⟨rfl, ?_⟩, ⟨rfl, by simp [GoodWindows]⟩,
      ⟨rfl, rfl, by simp⟩, fun c => (c rfl).elim, fun c => (c rfl).elim, fun c => (c rfl).elim, fun c => (c rfl).elim,
      fun c => (c.elim (· rfl) (· rfl)).elim⟩
    · simp only [alloc.slice.Slice.into_vec, ey, if_true, first]
      exact .cons eq .nil
    · simp [GoodVector, Low]
  unfold keygen.Party.take_list viewOn
  have hv := h.view
  simp only [core.option.Option.as_ref, bind_tc_ok]
  cases er : x.run <;> cases ev : p.view <;> rw [er, ev] at hv <;> try exact hv.elim
  · exact fresh
  · rename_i r v
    have hv : IsView E p r v := hv
    simp only [array_eq, bind_tc_ok, decide_eq_true_eq]
    have e : r.lambda = held.list ↔ E.lambda v.list = E.lambda (toList L) := by
      rw [← hv.names.1, ← hl, bytes_inj, Array.eq_iff]
    split
    · rename_i c
      rw [Option.filter_some, if_pos (by simpa using e.1 c), Option.getD_some, ← ev]
      exact (spec_ok _).2 h
    · rename_i c
      rw [Option.filter_some, if_neg (by simpa using mt e.2 c)]
      exact fresh
theorem serve_spec (h : Holds E x p) (a) (ha : (toHello a).Fits) : keygen.Party.serve x a ⦃ b x' =>
    if b then ∃ p', E.serve p (toHello a) = some p' ∧ Holds E x' p' else E.serve p (toHello a) = none ∧ x' = x ⦄ := by
  unfold keygen.Party.serve
  have hi : a.from.val < 4 := ha.1
  have big := usize_big
  obtain ⟨es, ls⟩ := h.served _ hi
  step with hello_digest_spec law a ha as ⟨d, ed⟩
  step as ⟨l, back, el, eb⟩
  have el' : l = x.served.val[a.from.val]! := by rw [el]; simp [hi]
  rw [← el'] at es
  have same : back l = x.served := by
    rw [eb, el, Array.eq_iff]; simp
  have known : keygen.Party.serve_loop ⟨0#usize, l.len⟩ d l false ⦃ k => k = true ↔ d ∈ l.val ⦄ := by
    unfold keygen.Party.serve_loop
    refine index_loop _ (fun k s => s = true ↔ d ∈ l.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e hs
      have hi : i.val < l.val.length := by simpa using hi
      simp only [keygen.Party.serve_loop.body, e, bind_tc_ok]
      have st : l.val.take (i.val + 1) = l.val.take i.val ++ [l.val[i.val]] := by simp
      split
      · rename_i c; exact (spec_ok _).2 ⟨_, rfl, by rw [st, List.mem_append]; simp only [hs.1 c, true_or]⟩
      · rename_i c
        step as ⟨y, ey⟩
        simp only [array_eq, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by
          rw [st, List.mem_append, List.mem_singleton, ← ey, decide_eq_true_eq]; simp only [mt hs.2 c, false_or, eq_comm]⟩
    · rintro it it' s e hs
      simp only [keygen.Party.serve_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  step with known as ⟨k, ek⟩
  have mem : d ∈ l.val ↔ E.helloHash (toHello a) ∈ p.served (toHello a).src := by
    rw [show (toHello a).src = a.from.val from rfl, ← es, ← ed]
    simp [strings, ← Array.eq_iff]
  have len : l.val.length = (p.served (toHello a).src).length := by
    rw [show (toHello a).src = a.from.val from rfl, ← es]; simp [strings]
  unfold Setting.serve
  split
  · rename_i c
    exact (spec_ok _).2 ⟨p, if_pos (mem.1 (ek.1 c)), by rw [same]; exact h⟩
  · rename_i c
    rw [if_neg (mt mem.2 (mt ek.2 c)), draws]
    step as ⟨n, en⟩
    split
    · rename_i c2
      refine (spec_ok _).2 ⟨if_neg ?_, by rw [same]⟩
      rw [← len]; scalar_tac
    · rename_i c2
      have lt : l.val.length < 4 := by scalar_tac
      step as ⟨l1, e1⟩
      refine ⟨_, if_pos (len ▸ lt), { h with
        view := h.view.imp fun _ _ z => z.frame rfl rfl rfl, served := fun i hi' => ?_ }⟩
      by_cases c3 : i = a.from.val
      · subst c3
        have : (back l1).val[a.from.val]! = l1 := by rw [eb]; simp [hi]
        simp only [this, e1, show (toHello a).src = a.from.val from rfl, Function.update_self, ← es, ← ed]
        simp [strings]; omega
      · have : (back l1).val[i]! = x.served.val[i]! := by rw [eb]; simp [Ne.symm c3]
        simp only [this, show (toHello a).src = a.from.val from rfl, Function.update_of_ne c3]
        exact h.served i hi'

end Refine.StatelessKeygen
