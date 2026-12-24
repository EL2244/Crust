import Refine.GlazeLevers.Proof.Pool.Values
import Refine.GlazeLevers.Proof.Pool.Send
/-! # The programs take their sums -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting (error.Abort)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeLasting.Setup.Turns (vec_from slice_range slice_from slice_to)
open MoulinUnaided.Wire (slice_at)

theorem holding_cut {x : List U64} {v : List F} (h : Holding x v) (a n : ℕ) : Holding ((x.drop a).take n) ((v.drop a).take n) := by
  unfold Holding nats at *; rw [List.map_take, List.map_drop, h, List.map_take, List.map_drop]
theorem rel_set {α β : Type} {R : α → β → Prop} {u : List α} {v : List β} (h : List.Forall₂ R u v) (i : ℕ) {a b} (e : R a b) : List.Forall₂ R (u.set i a) (v.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons x t ih => cases i <;> simp [*]
theorem set_at' {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) : (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases c : i = j
  · subst c; by_cases d : i < l.length <;> simp [d]
  · simp [c]
theorem start_ok {L far b s p least x q} (h : Program.start L far b s p least x = .ok q) : q.L = L ∧ q.round = 0 := by
  unfold Program.start need at h
  split_ifs at h <;> cases h
  exact ⟨rfl, rfl⟩
/-- The programs after the blocks of the list l have begun. -/
def Begun (L : Layout) (v v' : List (Option Program)) (l : List ℕ) : Prop :=
  v'.length = v.length ∧ ∀ b, if b ∈ l then ∃ p ∈ v'[b]!, p.L = L ∧ p.round = 0 else v'[b]! = v[b]!
/-- The state after the blocks of the list l have taken their round. -/
def Stepped (ρ ρ' : Run) (l : List (ℕ × ℕ)) : Prop := ∃ programs ready, ρ' = { ρ with programs, ready } ∧ programs.length = ρ.programs.length ∧
  ready.length = ρ.ready.length ∧ (∀ b, b ∉ l.map (·.1) → programs[b]! = ρ.programs[b]!) ∧ (∀ b, (b, ρ.ask.L.rounds) ∉ l → ready[b]! = ρ.ready[b]!) ∧
  ∀ x ∈ l, if x.2 = ρ.ask.L.rounds then ready[x.1]! ≠ none else ∃ p ∈ programs[x.1]!, p.L = ρ.ask.L ∧ p.round = x.2 + 1

variable [Ext] (w : Words64) [Layout.Laws] [Program.Laws] [Session.Base] [Chain.Laws] {r : pool.Run} {ρ : Run} (h : Reads r ρ) {σ} (d : Due ρ σ)
  (sums : Slice U64) {x} (hx : Holding sums.val x) (lx : x.length = ρ.chain.values ρ.ask.L)
include w h d hx lx
theorem begin_all_spec : r.begin_all sums ⦃ y => Alike (fun (n : Usize) v => n.val = ρ.ask.L.per * ρ.ask.L.sources * ρ.chain.squared.length ∧
    Reads y.2 { ρ with programs := v } ∧ Begun ρ.ask.L ρ.programs v ρ.chain.squared) y.1 (ρ.begin σ x) ⦄ := by
  have big := w.max
  have hl := h.request.layout; have good := hl.good
  have most := d.chain.values_le good
  have ls := hx.size_eq
  obtain ⟨s, es, hs⟩ := rel_some (d.session ▸ h.session)
  unfold pool.Run.begin_all Run.begin
  refine spec_bind (Chain.Laws.lists h.chain).1 fun sq hsq => spec_bind (Layout.Laws.counts hl).2.1 fun i hi => ?_
  have l1 : sq.val.length = ρ.chain.squared.length := by rw [← hsq, nats_length]
  have := good.per_le; have := good.sources_le
  have : ρ.ask.L.per * ρ.ask.L.sources ≤ 65536 * 30 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by rw [hl.fields.1, hi]; omega)) fun m hm => ?_
  rw [hl.fields.1, hi] at hm
  rw [← hm]
  have := (d.chain.small good).1; have := Chain.squared_le (c := ρ.chain)
  have room : ρ.chain.squared.length * m.val ≤ x.length := by rw [lx, hm]; unfold Chain.values; omega
  let step (v : List (Option Program)) (y : ℕ × ℕ) : Except error.Abort (List (Option Program)) :=
    (v.set y.1 ∘ some) <$> Program.start ρ.ask.L ρ.ask.far y.1 σ.slots σ.products (ρ.place = 0) ((x.drop (m.val * y.2)).take m.val)
  let I (k : ℕ) (z : pool.Run × core.result.Result Unit error.Abort) := Alike (fun _ v => Reads z.1 { ρ with programs := v } ∧
    Begun ρ.ask.L ρ.programs v (ρ.chain.squared.take k)) z.2 ((ρ.chain.squared.take k).zipIdx.foldlM step ρ.programs)
  refine spec_bind (Pₘ := I ρ.chain.squared.length) ?_ ?_
  · unfold pool.Run.begin_all_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨h, rfl, fun _ => by simp⟩ ?_ ?_
    · rintro k it it' ⟨z, p⟩ hk e hI
      have lt : k.val < sq.val.length := by simpa using hk
      have ea : ρ.chain.squared[k.val]'(l1 ▸ lt) = sq.val[k.val]!.val := by simp [← hsq, nats, lt]
      have mem : sq.val[k.val]!.val ∈ ρ.chain.squared := ea ▸ List.getElem_mem _
      have fresh : sq.val[k.val]!.val ∉ ρ.chain.squared.take k.val := fun c => by
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem c
        simp only [List.length_take, List.getElem_take] at hj ej
        have := (List.Nodup.getElem_inj_iff Chain.squared_nodup).1 (ej.trans ea.symm); omega
      simp only [I, List.take_succ_eq_append_getElem (l1 ▸ lt), List.zipIdx_append, List.foldlM_append, ea, List.length_take, min_eq_left (l1 ▸ lt.le)] at hI ⊢
      simp only [pool.Run.begin_all_loop.body, e, plumb]
      rcases alike_either hI with ⟨_, v, rfl, ev, hz, b1, b2⟩ | ⟨a, rfl, ev⟩ <;> rw [ev]
      swap
      · simp only [core.result.Result.is_ok, plumb, Bool.false_eq_true, if_false]
        exact spec.ret ⟨_, rfl, rfl⟩
      have up : (k.val + 1) * m.val ≤ x.length := le_trans (Nat.mul_le_mul_right _ (by omega)) room
      rw [Nat.succ_mul, mul_comm] at up
      simp only [core.result.Result.is_ok, plumb, if_true, vec_at _ lt]
      refine spec_bind (Usize.mul_spec (by omega)) fun a ha => spec_bind (Usize.add_spec (by simp; omega)) fun k1 hk1 =>
        spec_bind (Usize.mul_spec (by simp at hk1; rw [hk1, Nat.mul_succ]; omega)) fun b hb => ?_
      have hb : b.val = m.val * k.val + m.val := by simp at hk1; rw [hb, hk1, Nat.mul_succ]
      refine spec_bind (slice_range sums a b ⟨by omega, by omega⟩) fun t ht => spec_bind (MoulinUnaided.Wire.to_vec_spec' _ (fun _ => rfl) t) fun u hu => ?_
      have part : Holding u.val ((x.drop (m.val * k.val)).take m.val) := by rw [hu, ht, ha, show b.val - m.val * k.val = m.val by omega]; exact holding_cut hx ..
      obtain ⟨s', es', hs'⟩ := rel_some ((show _ = some σ from d.session) ▸ hz.session)
      have lb := d.chain.squared_lt mem
      have lp : z.programs.val.length = ρ.ask.L.blocks := by rw [hz.programs.length_eq, b1, d.blocks]
      unfold pool.Run.begin
      simp only [es', LawfulMonad.bind_assoc]
      refine spec_bind (Session.Base.slots hs') fun s1 h1 => spec_bind (Session.Base.products hs') fun s2 h2 => ?_
      have run := Program.Laws.start z.request.far sq.val[k.val]! (decide (ρ.place = 0)) hz.request.layout
        (by rw [hz.request.far]; exact h.request.fits.2.2.2.2.2.1.trans (by norm_num)) lb h1 h2 d.holds part
      rw [hz.request.far] at run
      rw [show decide (z.place = 0#usize) = decide (ρ.place = 0) by rw [← show z.place.val = ρ.place from hz.numbers.2.1]; simp [UScalar.eq_equiv]]
      refine spec_bind run fun q hq => ?_
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, zero_add, MoulinUnaided.Wire.ok_bind, bind_pure, step]
      rcases alike_either hq with ⟨q, p, rfl, ep, hq⟩ | ⟨a, rfl, ep⟩ <;> rw [ep]
      · simp only [plumb, branch_ok, lend z.programs (show _ < _ from lp ▸ lb)]
        refine spec.ret ⟨_, rfl, { hz with session := es' ▸ hz.session, programs := by simpa using rel_set hz.programs _ (.some hq) }, by simpa using b1, fun c => ?_⟩
        have := b2 c
        simp only [Function.comp, set_at', List.mem_append, List.mem_singleton, b1, d.blocks, lb, and_true]
        by_cases z : c = sq.val[k.val]!.val
        · simp only [z, or_true, if_true]; exact ⟨p, rfl, start_ok ep⟩
        · simpa only [z, or_false, if_neg (Ne.symm z)] using this
      · simp only [plumb, branch_err, residual_err]
        exact spec.ret ⟨_, rfl, rfl⟩
    · rintro it it' z e hz
      simp only [pool.Run.begin_all_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [l1] using hz⟩
  rintro ⟨z, p⟩ hI
  simp only [I, List.take_length] at hI
  rcases alike_either hI with ⟨_, v, rfl, ev, hz⟩ | ⟨a, rfl, ev⟩ <;> rw [show List.foldlM _ _ _ = _ from ev]
  · simp only [plumb, branch_ok]
    exact spec_bind (Usize.mul_spec (by simp [l1]; rw [mul_comm]; omega)) fun n hn => spec.ret ⟨by simp [hn, l1], hz⟩
  · simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
theorem step_all_spec (ready : ρ.ready.length = ρ.ask.L.blocks) (n : Usize) (hn : n.val = ρ.ask.L.per * ρ.ask.L.sources * ρ.chain.squared.length) :
    r.step_all sums n ⦃ y => ∃ (i : Usize) (ρ' : Run), y.1 = .Ok i ∧ ρ.chain.running.foldlM (Run.step x) (ρ, n.val) = .ok (ρ', i.val) ∧ Reads y.2 ρ' ∧
      Stepped ρ ρ' ρ.chain.running ∧ i.val + (if ρ.chain.round = 1 then 5 * ρ.ask.L.groups else 0) = x.length ⦄ := by
  have big := w.max
  have hl := h.request.layout; have good := hl.good
  have most := d.chain.values_le good
  have ls := hx.size_eq
  unfold pool.Run.step_all
  refine spec_bind (Chain.Laws.lists h.chain).2 fun rs hrs => ?_
  have l2 : rs.val.length = ρ.chain.running.length := by rw [← hrs]; simp [twos]
  have total : n.val + (ρ.chain.running.map (ρ.ask.L.openings ·.2)).sum + (if ρ.chain.round = 1 then 5 * ρ.ask.L.groups else 0) = x.length := by
    rw [lx, hn, mul_comm]; rfl
  let I (k : ℕ) (z : pool.Run × Usize × Bool) := z.2.2 = true ∧ z.2.1.val = n.val + ((ρ.chain.running.take k).map (ρ.ask.L.openings ·.2)).sum ∧
    ∃ ρ', (ρ.chain.running.take k).foldlM (Run.step x) (ρ, n.val) = .ok (ρ', z.2.1.val) ∧ Reads z.1 ρ' ∧ Stepped ρ ρ' (ρ.chain.running.take k)
  refine spec_bind (Pₘ := I ρ.chain.running.length) ?_ ?_
  · unfold pool.Run.step_all_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, by simp, ρ, rfl, h, _, _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩ ?_ ?_
    · rintro k it it' ⟨z, i, _⟩ hk e ⟨rfl, hi, _, ef, hz, ps, rd, rfl, p1, p2, p3, p4, p5⟩
      have lt : k.val < rs.val.length := by simpa using hk
      have lt' : k.val < ρ.chain.running.length := l2 ▸ lt
      have ea : ρ.chain.running[k.val] = (rs.val[k.val]!.val[0]!.val, rs.val[k.val]!.val[1]!.val) := by rw [← twos_at lt, hrs, getElem!_pos]
      simp only [pool.Run.step_all_loop.body, e, plumb, vec_at _ lt, (two_at _).1, (two_at _).2]
      generalize rs.val[k.val]!.val[0]! = b, rs.val[k.val]!.val[1]! = q at ea ⊢
      have mem : (b.val, q.val) ∈ ρ.chain.running := ea ▸ List.getElem_mem _
      have fresh : b.val ∉ (ρ.chain.running.take k.val).map (·.1) := fun c => by
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem c
        simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take] at hj ej
        have := (List.Nodup.getElem_inj_iff (Chain.running_nodup (c := ρ.chain)) (i := j) (j := k.val) (hi := by simp; omega) (hj := by simpa using lt')).1
          (by simp [ej, ea])
        omega
      obtain ⟨lb, lq⟩ := d.chain.running_lt mem
      obtain ⟨p, ep, pL, pr⟩ := d.programs _ mem
      have ep : ps[b.val]! = some p := (p3 _ fresh).trans ep
      have rel := rel_at hz.programs b.val
      rw [show (_ : List _)[b.val]! = some p from ep] at rel
      obtain ⟨g, eg, hg⟩ := rel_some rel
      have part := List.sum_take_succ (ρ.chain.running.map (ρ.ask.L.openings ·.2)) k.val (by simpa using lt')
      have upto := List.Sublist.sum_le_sum (List.take_sublist (k.val + 1) (ρ.chain.running.map (ρ.ask.L.openings ·.2))) (by simp)
      simp only [List.getElem_map, ea, ← List.map_take] at part upto
      dsimp only at hi lb lq pr
      have lp : z.programs.val.length = ρ.ask.L.blocks := by rw [hz.programs.length_eq, p1, d.blocks]
      have lr : z.ready.val.length = ρ.ask.L.blocks := by rw [hz.ready.length_eq, p2, ready]
      refine spec_bind (Layout.Laws.openings hz.request.layout q) fun m hm => spec_bind (Usize.add_spec (by dsimp only at hm; omega)) fun j hj => ?_
      dsimp only at hm
      refine spec_bind (slice_range sums i j ⟨by omega, by omega⟩) fun t ht => ?_
      have cut : Holding t.val ((x.drop i.val).take (ρ.ask.L.openings q.val)) := by rw [ht, hj, hm, Nat.add_sub_cancel_left]; exact holding_cut hx ..
      unfold pool.Run.step
      simp only [lend z.programs (show _ < _ from lp ▸ lb), eg, core.option.Option.take, plumb, LawfulMonad.bind_assoc]
      refine spec_bind (Program.Laws.take hg (by rw [pL, pr]; exact lq) cut (by rw [pL, pr]; simp; omega)) fun g' hg' =>
        spec_bind (Layout.Laws.counts hz.request.layout).2.2.2.2.2.1 fun R hR => ?_
      dsimp only at hR
      have old (y) (m : y ∈ ρ.chain.running.take k.val) : b.val ≠ y.1 := fun c => fresh (c ▸ List.mem_map_of_mem m)
      simp only [I, List.take_succ_eq_append_getElem lt', ea, List.foldlM_append, ef, MoulinUnaided.Wire.ok_bind, List.foldlM_cons, List.foldlM_nil, Run.step, ep, due, Option.elim,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bind_pure]
      split <;> rename_i c
      · have c : q.val = ρ.ask.L.rounds := by rw [c, hR]
        simp only [LawfulMonad.bind_assoc]
        refine spec_bind (Program.Laws.record hg') fun rc hrc => ?_
        simp only [lend z.ready (show _ < _ from lr ▸ lb), plumb]
        refine spec_bind (Usize.add_spec (by omega)) fun j' hj' => spec.ret ⟨_, rfl, rfl, by dsimp only; omega,
          { ρ with programs := ps.set b.val none, ready := rd.set b.val (some ((p.take ((x.drop i.val).take (ρ.ask.L.openings q.val))).record, ρ.last)) },
          by rw [if_pos c, hj', hm]; rfl,
          { hz with programs := by simpa using rel_set hz.programs b.val .none
                    ready := by simpa using rel_set hz.ready b.val (a := some (rc, z.channel.digest)) (b := some (_, ρ.last)) (.some ⟨pL ▸ hrc, hz.channel.dg⟩) },
          _, _, rfl, by simpa using p1, by simpa using p2, fun a ha => ?_, fun a ha => ?_, fun y my => ?_⟩
        · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or] at ha
          rw [set_at', if_neg fun z => ha.2 z.1.symm]; exact p3 a ha.1
        · simp only [List.mem_append, List.mem_singleton, not_or, Prod.mk.injEq, c, and_true] at ha
          rw [set_at', if_neg fun z => ha.2 z.1.symm]; exact p4 a ha.1
        · rcases List.mem_append.1 my with m | m
          · simpa only [set_at', old y m, false_and, if_false] using p5 y m
          · rw [List.mem_singleton.1 m, if_pos c, set_at', if_pos ⟨rfl, by rw [p2, ready]; exact lb⟩]; nofun
      · have c : q.val ≠ ρ.ask.L.rounds := fun z => c (UScalar.eq_of_val_eq (z.trans hR.symm))
        simp only [LawfulMonad.bind_assoc, lend (z.programs.set b none) (show b.val < _ by simpa [lp] using lb), plumb]
        refine spec_bind (Usize.add_spec (by omega)) fun j' hj' => spec.ret ⟨_, rfl, rfl, by dsimp only; omega,
          { ρ with programs := ps.set b.val (some (p.take ((x.drop i.val).take (ρ.ask.L.openings q.val)))), ready := rd }, by rw [if_neg c, hj', hm]; rfl,
          { hz with programs := by simpa using rel_set hz.programs _ (.some hg') },
          _, _, rfl, by simpa using p1, p2, fun a ha => ?_, fun a ha => p4 a fun m => ha (List.mem_append_left _ m), fun y my => ?_⟩
        · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or] at ha
          rw [set_at', if_neg fun z => ha.2 z.1.symm]; exact p3 a ha.1
        · rcases List.mem_append.1 my with m | m
          · simpa only [set_at', old y m, false_and, if_false] using p5 y m
          · rw [List.mem_singleton.1 m, if_neg c, set_at', if_pos ⟨rfl, by rw [p1, d.blocks]; exact lb⟩]
            exact ⟨_, rfl, pL, congrArg (· + 1) pr⟩
    · rintro it it' z e hz
      simp only [pool.Run.step_all_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [l2] using hz⟩
  rintro ⟨z, i, _⟩ ⟨rfl, hi, ρ', ef, hz, st⟩
  simp only [List.take_length] at hi ef st
  simp only [plumb, GlazeLasting.Pool.check_eq, if_true, branch_ok]
  exact spec.ret ⟨i, ρ', rfl, ef, hz, st, by rw [← total, hi]⟩
end Refine.GlazeLevers.Pool
