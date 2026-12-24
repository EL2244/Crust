import Refine.GlazeLevers.Proof.Pool.Fill
import Refine.GlazeLasting.Proof.Setup.Transfers.Base
import Refine.GlazeJoined.Proof.Pool.List
/-! # The values of a round of the chain -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeJoined.Pooled.Sn (runs_each)
open GlazeLasting.Setup.Turns (vec_from vec_from_mut slice_range slice_from slice_to)
open MoulinUnaided.Wire (Prep slice_at holding_append)

theorem at_index {α β : Type} [Inhabited α] (f : α → Option β) (l : List α) : l.mapM f = (List.range' 0 l.length).mapM fun i => f l[i]! := by
  conv_lhs => rw [show l = (List.range' 0 l.length).map (l[·]!) from List.ext_getElem (by simp) fun i a _ => by simp [a]]
  rw [List.mapM_map]; rfl
theorem all_ok {α β ε : Type} {f : α → Except ε β} {g : α → β} {l : List α} (h : ∀ x ∈ l, f x = .ok (g x)) : l.mapM f = .ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, h x (by simp), ih fun y m => h y (by simp [m])]; rfl
theorem grow [Ext] {u : alloc.vec.Vec U64} {x : Slice U64} {a b : List F} (w : Words64) (hu : Holding u.val a) (hx : Holding x.val b) (few : a.length + b.length ≤ 2 ^ 40) :
    moulin_core.secret.SecretVec.extend_from_slice moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes u x ⦃ r => Holding r.val (a ++ b) ⦄ := by
  have := w.max; have := hu.size_eq; have := hx.size_eq
  refine spec_mono (MoulinUnaided.secret_extend _ (fun _ => rfl) u x (by omega)) fun r hr => ?_
  rw [hr]; exact holding_append hu hx
theorem twos_at {v : List (Std.Array Usize 2#usize)} {i} (h : i < v.length) : (twos v)[i]! = (v[i]!.val[0]!.val, v[i]!.val[1]!.val) := by simp [twos, h]
theorem two_at (a : Std.Array Usize 2#usize) : a.index_usize 0#usize = ok a.val[0]! ∧ a.index_usize 1#usize = ok a.val[1]! := by
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  simp [Array.index_usize, e]
theorem rel_at {α β : Type} {R : α → β → Prop} {u : List (Option α)} {v : List (Option β)} (h : List.Forall₂ (Option.Rel R) u v) (i : ℕ) : Option.Rel R u[i]! v[i]! := by
  by_cases c : i < u.length
  · rw [getElem!_pos u i c, getElem!_pos v i (h.length_eq ▸ c)]; exact List.Forall₂.get h c (h.length_eq ▸ c)
  · rw [getElem!_neg u i c, getElem!_neg v i (h.length_eq ▸ c)]; exact .none
theorem places_length (L : Layout) (b) : (L.squarePlaces b).length = L.per * L.sources := by simp [Layout.squarePlaces]
/-- The shares that the program of a block opens next. -/
def nextOf' (v : List (Option Program)) (x : ℕ × ℕ) : List F := (v[x.1]! >>= (·.next)).getD []
theorem next_some {v : List (Option Program)} {x : ℕ × ℕ} {p} (e : v[x.1]! = some p) (h : p.round ≤ p.L.rounds) : p.next = some (nextOf' v x) := by
  rw [nextOf', e]; simp [Program.next, not_lt.2 h]

variable [Ext] (w : Words64) [Program.Laws] [Streams.Laws] [Session.Base] [Chain.Laws] {l L s σ} (hl : LayoutIs l L) (hs : SessionIs s σ) (holds : L.Holds σ.slots σ.products)
include w hl hs holds
theorem squares_runs (dg : Std.Array U8 64#usize) (b : Usize) (hb : b.val < L.blocks) {u a} (hu : Holding u.val a) (few : a.length ≤ 2 ^ 39) :
    Runs (pool.add_squares l s dg b u) (σ.pairs.padP "glaze-levers/square" [le 4 b.val, bytes dg.val] ((L.squarePlaces b.val).map (σ.products[·]!)))
      fun r y => Holding r.val (a ++ y) ∧ y.length = L.per * L.sources := by
  have := hl.good.per_le; have := hl.good.sources_le
  have : L.per * L.sources ≤ 65536 * 30 := Nat.mul_le_mul (by omega) (by omega)
  unfold pool.add_squares
  refine Runs.step (spec_mono (Session.Base.products hs) fun p hp => Runs.step (spec_mono (Program.Laws.squares b hl hb hp
    (le_trans (Nat.mul_le_mul_left _ L.samples_le) holds.2)) fun q hq => ?_))
  simp only [plumb]
  have run := Streams.Laws.add_zero_p (s := Rust.toStr "glaze-levers/square") (l := "glaze-levers/square") (Array.make 2#usize [(core.num.U32.to_le_bytes (UScalar.cast .U32 b)).to_slice, dg.to_slice]).to_slice q.slice hs.pairs
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ ⟨by simp, by simp⟩ hq
  rw [show parts (Array.make 2#usize [(core.num.U32.to_le_bytes (UScalar.cast .U32 b)).to_slice, dg.to_slice]).to_slice.val = [le 4 b.val, bytes dg.val] by
    simp [parts, GlazeJoined.four_bytes]] at run
  rw [← Option.map_id' (x := Pairs.padP ..)]
  refine Runs.map run fun r x _ h => ?_
  have lx : x.length = L.per * L.sources := by rw [h.2, List.length_map, places_length]
  exact spec_mono (grow w hu (b := x) (by simpa using h.1) (by omega)) fun _ e => ⟨e, lx⟩
theorem all_squares_runs (dg : Std.Array U8 64#usize) (bs : Slice Usize) (hb : ∀ b ∈ nats bs.val, b < L.blocks) (few : bs.val.length ≤ 2 ^ 14) {u} (hu : u.val = []) :
    Runs (pool.all_squares l s dg bs u) ((nats bs.val).mapM fun b => σ.pairs.padP "glaze-levers/square" [le 4 b, bytes dg.val] ((L.squarePlaces b).map (σ.products[·]!)))
      fun r y => Holding r.val y.flatten ∧ y.flatten.length = bs.val.length * (L.per * L.sources) := by
  have := hl.good.per_le; have := hl.good.sources_le
  have most : L.per * L.sources ≤ 65536 * 30 := Nat.mul_le_mul (by omega) (by omega)
  unfold pool.all_squares pool.all_squares_loop
  rw [at_index, nats_length]
  refine runs_each _ _ (fun (v : alloc.vec.Vec U64) t => Holding v.val t.flatten ∧ t.flatten.length = t.length * (L.per * L.sources)) _ 0#usize _ _ (by simp) _
    ⟨by rw [hu]; rfl, by simp⟩ (fun i it it' v t hi ht e ⟨p1, p2⟩ => ?_) fun it it' v t e ht p => ?_
  · have lt : i.val < bs.val.length := by simp at hi; omega
    have ea : (nats bs.val)[i.val]! = bs.val[i.val]!.val := by simp [nats, lt]
    have := Nat.mul_le_mul (le_trans ht.le few) most
    simp only [pool.all_squares_loop.body, e, plumb, slice_at bs lt, ea]
    rw [← bind_pure (Pairs.padP ..)]
    refine Runs.bind (squares_runs w hl hs holds dg _ (hb _ (by rw [← ea, getElem!_pos _ _ (by simpa using lt)]; exact List.getElem_mem _)) p1 (by omega))
      fun v' y _ ⟨q1, q2⟩ => Runs.some (spec.ret ⟨_, rfl, by simpa using q1, by simp [p2, q2, Nat.succ_mul]⟩)
  · simp only [pool.all_squares_loop.body, e, plumb]
    exact spec.ret ⟨_, rfl, p.1, by rw [p.2, ht]⟩
omit hs holds in
theorem all_openings_spec (ps : Slice (Option program.Program)) {v} (hp : List.Forall₂ (Option.Rel ProgramIs) ps.val v) (rs : Slice (Std.Array Usize 2#usize))
    (run : ∀ x ∈ twos rs.val, x.1 < v.length ∧ x.2 ≤ L.rounds ∧ ∃ p ∈ v[x.1]!, p.L = L ∧ p.round = x.2) (few : rs.val.length ≤ 2 ^ 14) {u a} (hu : Holding u.val a)
    (la : a.length ≤ 2 ^ 38) : pool.all_openings ps rs u ⦃ b r => b = true ∧ Holding r.val (a ++ ((twos rs.val).map (nextOf' v)).flatten) ∧
      ((twos rs.val).map (nextOf' v)).flatten.length = ((twos rs.val).map (L.openings ·.2)).sum ⦄ := by
  have := hl.good.per_le
  have lr : (twos rs.val).length = rs.val.length := by simp [twos]
  unfold pool.all_openings pool.all_openings_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U64 × Bool) => z.2 = true ∧ Holding z.1.val (a ++ (((twos rs.val).take k).map (nextOf' v)).flatten) ∧
    (((twos rs.val).take k).map (nextOf' v)).flatten.length = (((twos rs.val).take k).map (L.openings ·.2)).sum ∧
    (((twos rs.val).take k).map (L.openings ·.2)).sum ≤ k * 2 ^ 22) _ _ _ _ (by simp) ⟨rfl, by simpa using hu, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨z, b⟩ hk e ⟨rfl, p1, p2, p3⟩
    have lt : k.val < rs.val.length := by simpa using hk
    have ea := twos_at lt
    obtain ⟨c1, c2, p, ep, pL, pr⟩ := run (twos rs.val)[k.val]! (by rw [getElem!_pos _ _ (lr ▸ lt)]; exact List.getElem_mem _)
    have rel := rel_at hp (twos rs.val)[k.val]!.1
    rw [show v[(twos rs.val)[k.val]!.1]! = some p from ep] at rel
    obtain ⟨q, eq, hq⟩ := rel_some rel
    have e0 : (twos rs.val)[k.val]!.1 = rs.val[k.val]!.val[0]!.val := by rw [ea]
    have op := Chain.openings_le hl.good p.round
    simp only [pool.all_openings_loop.body, e, plumb, slice_at rs lt, (two_at _).1, slice_at ps (show _ < _ by rw [← e0, hp.length_eq]; exact c1), ← e0, eq, pool.add_openings,
      LawfulMonad.bind_assoc]
    refine spec_bind (Program.Laws.next hq) fun o ho => ?_
    rw [next_some ep (by rw [pL, pr]; exact c2)] at ho
    obtain ⟨y, rfl, hy, ly⟩ := rel_some ho
    rw [pL] at ly
    have : k.val * 2 ^ 22 ≤ 2 ^ 14 * 2 ^ 22 := Nat.mul_le_mul_right _ (by omega)
    simp only [plumb, LawfulMonad.bind_assoc]
    refine spec_bind (grow w p1 (x := y.deref) (deref_val y ▸ hy) (by rw [List.length_append]; omega)) fun z' hz => spec.ret ⟨_, rfl, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (lr ▸ lt), ← getElem!_pos (twos rs.val) _ (lr ▸ lt)]
    simp only [List.map_append, List.flatten_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.sum_cons, List.sum_nil, ← List.append_assoc, ← pr]
    exact ⟨hz, by omega, by omega⟩
  · rintro it it' ⟨z, b⟩ e ⟨rfl, p1, p2, -⟩
    simp only [pool.all_openings_loop.body, e, plumb]
    rw [List.take_of_length_le (by simp [lr])] at p1 p2
    exact spec.ret ⟨_, rfl, rfl, p1, p2⟩
omit hl hs holds
/-- What the values of a round need of the state. -/
structure Due (ρ : Run) (σ : Sess) : Prop where
  (session : ρ.session = some σ) (holds : ρ.ask.L.Holds σ.slots σ.products) (chain : ρ.chain.Fits ρ.ask.L) (blocks : ρ.programs.length = ρ.ask.L.blocks)
  (programs : ∀ x ∈ ρ.chain.running, ∃ p ∈ ρ.programs[x.1]!, p.L = ρ.ask.L ∧ p.round = x.2)
theorem values_runs {r ρ σ} (h : Reads r ρ) (d : Due ρ σ) : Runs r.values ρ.values.run (Alike fun v y => text v = y ∧ y.length ≤ 2 ^ 30) := by
  have big := w.max
  have hl := h.request.layout; have good := hl.good
  obtain ⟨s, es, hs⟩ := rel_some (d.session ▸ h.session)
  have small := d.chain.small good; have most := d.chain.values_le good
  have n1 := Chain.squared_le (c := ρ.chain); have n2 := Chain.running_le (c := ρ.chain)
  unfold pool.Run.values Run.values
  simp only [es, d.session, due, Option.elim, lift_ok]
  refine Runs.step (spec_mono (Chain.Laws.lists h.chain).1 fun sq hsq => Runs.step (spec_mono (Chain.Laws.lists h.chain).2 fun rs hrs =>
    Runs.step (spec_mono (Chain.Laws.values h.chain hl (by omega)) fun n _ => ?_)))
  have l1 : sq.val.length = ρ.chain.squared.length := by rw [← hsq, nats_length]
  have l2 : rs.val.length = ρ.chain.running.length := by rw [← hrs]; simp [twos]
  simp only [plumb]
  have run := all_squares_runs w hl hs d.holds r.channel.digest sq.deref (by simpa [hsq] using fun b m => d.chain.squared_lt m) (by simp; omega)
    (u := alloc.vec.Vec.with_capacity U64 n) rfl
  rw [deref_val, hsq, show bytes r.channel.digest.val = ρ.last from h.channel.dg] at run
  refine go_option run fun u a _ ⟨hu, la⟩ => ?_
  unfold Chain.values at most
  rw [l1] at la
  have each : ∀ x ∈ ρ.chain.running, x.1 < ρ.programs.length ∧ x.2 ≤ ρ.ask.L.rounds ∧ ∃ p ∈ ρ.programs[x.1]!, p.L = ρ.ask.L ∧ p.round = x.2 := fun x m =>
    ⟨d.blocks ▸ (d.chain.running_lt m).1, (d.chain.running_lt m).2, d.programs x m⟩
  refine Runs.step (spec_mono (all_openings_spec w hl r.programs.deref (by simpa using h.programs) rs.deref (by simpa only [deref_val, hrs] using each) (by simp; omega) hu
    (by omega)) ?_)
  rintro ⟨b, v⟩ ⟨rfl, hv, lv⟩
  rw [deref_val, hrs] at hv lv
  rw [all_ok (g := nextOf' ρ.programs) fun x m => by
    obtain ⟨-, c, p, ep, pL, pr⟩ := each x m
    rw [show ρ.programs[x.1]! = some p from ep]; exact congrArg due (next_some ep (by rw [pL, pr]; exact c))]
  simp only [lift_ok, GlazeLasting.Pool.check_eq, plumb, if_true, branch_ok]
  refine go_pure (spec_bind (Chain.Laws.tests h.chain).2.1 fun now hnow => ?_)
  generalize ey : (if ρ.chain.round = 1 then ρ.ask.L.spareSums σ.slots σ.products else []) = y
  have ly : y.length = if ρ.chain.round = 1 then 5 * ρ.ask.L.groups else 0 := by rw [← ey]; split <;> simp [Layout.spareSums]
  generalize (ρ.chain.running.map (nextOf' ρ.programs)).flatten = x at hv lv
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 => Holding z.val (a.flatten ++ (x ++ y))) ?_ fun z hz => ?_
  · unfold pool.add_spare
    split <;> rename_i c
    · refine spec_bind (Session.Base.slots hs) fun s1 h1 => spec_bind (Session.Base.products hs) fun s2 h2 =>
        spec_bind (Program.Laws.spare hl h1 h2 d.holds) fun s3 h3 => ?_
      rw [if_pos (hnow.1 c)] at ey
      simp only [plumb]
      exact List.append_assoc .. ▸ grow w hv (x := s3.deref) (by simpa [ey] using h3) (by rw [List.length_append]; omega)
    · rw [if_neg (mt hnow.2 c)] at ey
      exact spec.ret (by simpa [← ey] using hv)
  have lz := hz.size_eq; have lu := hu.size_eq
  simp only [List.length_append] at lz
  refine spec_bind (vec_from_mut z u.len (by simp; omega)) fun ⟨t, back⟩ ⟨ht, hback⟩ => ?_
  have front : z.val.take u.val.length = u.val := by
    have : nats (z.val.take u.val.length) = nats u.val := by
      rw [nats, List.map_take, ← nats, hz, hu, List.map_append, lu, List.take_left' (List.length_map ..)]
    exact (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq) this
  have rest : Holding t.val (x ++ y) := by
    show nats t.val = _
    rw [ht, nats, List.map_drop, ← nats, hz, List.map_append, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lu, List.drop_left' (List.length_map ..)]
  simp only [plumb]
  refine spec_bind (chan_pad (wide w) h.channel rest (by rw [List.length_append]; omega)) fun t' ht' => ?_
  have lp : (Prep.pending calls ρ.ch (x ++ y)).length = (x ++ y).length := by simp [Prep.pending, Chan.pad]
  have lt := ht'.size_eq
  rw [lp, List.length_append] at lt
  have all : Holding (back t').deref.val (a.flatten ++ Prep.pending calls ρ.ch (x ++ y)) := by
    rw [deref_val, hback, List.setSlice!, alloc.vec.Vec.len_val, alloc.vec.Vec.length, front, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
    exact holding_append hu ht'
  refine spec_bind (MoulinUnaided.Wire.write_values_p all (by rw [List.length_append, lp, List.length_append]; omega)) fun m hm => spec.ret ⟨hm, ?_⟩
  rw [MoulinUnaided.Wire.packed_length, List.length_append, lp, List.length_append, show MoulinUnaided.Wire.bitsOf Moulin.P = 44 from MoulinUnaided.Wire.clog_p]; omega
end Refine.GlazeLevers.Pool
