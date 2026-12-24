import Refine.OutsideTables.Statement.Met
import Refine.OutsideTables.Statement.Fitting
import Refine.OutsideTables.Proof.Coordinator
import Refine.OutsideTables.Proof.Joined.Ends
import Refine.OutsideTables.Witness.Keys
import Refine.Frazil.Witness.Coordinator
/-! # Coordinators that meet the premises -/
noncomputable section
namespace Refine.OutsideTables.Desk.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Refine.OutsideTables.Proof Classical
open Refine.OutsideTables.Desk.Proof
open Refine.Frazil.Witness (filled filled_val)
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open Common (Bytes)
open Refine.Frazil (Chosen IsChosen residues chunk)

/-! ## Values of zeros -/
theorem holds_zero {ty : UScalarTy} {m : ℕ} (n : ℕ) (z : UScalar ty) (hz : z.val = 0) (h : n < 2 ^ 20) : Holds n (filled n z h).val (0 : ℕ → ZMod m) := by
  simp [Holds, residues, filled_val, nats, hz]
theorem both_zero (l : Lens) (h : l.1 < 2 ^ 20 ∧ l.2 < 2 ^ 20) : ∃ x, Has l x 0 :=
  ⟨⟨filled l.1 0#u64 h.1, filled l.2 seed_engine.k.K.ZERO h.2⟩, holds_zero _ _ rfl h.1,
    by simp only [elsK, filled_val, List.map_replicate, elK_zero]; exact List.ext_getElem (by simp) (by simp)⟩
theorem vec_bytes (b : Bytes) (h : b.length < 2 ^ 20) : ∃ v : alloc.vec.Vec U8, bytes v.val = b :=
  ⟨.from (unbytes b) (by have := @usize_big; rw [unbytes_length]; omega), by simp⟩
def noPick : Chosen := ⟨0, ⟨0, List.replicate 48 0, 0⟩, 0⟩
theorem pick_zero : ∃ x, IsChosen x noPick ∧ Picked x.pick noPick := by
  have m : Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0) = 0 := by funext i; simp [Common.Negacyclic.mul]
  have z : IntsAre (Array.repeat 256#usize 0#i64).val (0 : Fin 256 → ℤ) := by
    rw [IntsAre, Array.repeat_val, show (0 : Fin 256 → ℤ) = fun _ => 0 from rfl, List.ofFn_const, ints, List.map_replicate]; rfl
  have pk : Frazil.IsPick ⟨0#usize, filled 1536 0#u8 (by omega), Array.repeat 48#usize 0#u8, Array.repeat 256#usize 0#i64, Array.repeat 256#usize 0#i64⟩ noPick :=
    ⟨rfl, Frazil.Desk.Witness.zeros 1536 0#u8 rfl (by omega), by decide, z, by rw [show noPick.pick.c = 0 from rfl, m]; exact z⟩
  refine ⟨⟨filled 1280 0#u32 (by omega), _⟩, ⟨Frazil.Desk.Witness.zeros 1280 0#u32 rfl (by omega), pk⟩, pk, ?_, by simp [noPick], by simp [noPick]⟩
  show MoulinCores.sideSquares (Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0)) ≤ 1250
  simp [m, MoulinCores.sideSquares]

/-! ## A board with one attempt, one kit and one coin -/
def it (kind : ℕ) : Item := ⟨List.replicate 64 0, kind, 0⟩
def nm (kind : U8) : view.Name := ⟨Array.repeat 64#usize 0#u8, kind, 0#usize⟩
theorem item_nm (kind : U8) : item (nm kind) = it kind.val := by simp only [item, nm, it]; congr 1
theorem zb : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by decide
def plan : Schedule := ⟨1#usize, false, 1#usize, 1#usize⟩
def handed (p : Profile) (shown : Bytes) : Handed := ⟨[⟨0, 0, 0, 0, 0, shown⟩], List.replicate (slots p) (0, 0), [List.replicate (64 * keepers p) 0], []⟩
def board (p : Profile) (o : Order) (shown : Bytes) (run : Option Live) : Board where
  schedule := plan
  pools := [⟨o.signers.val, ⟨0, 0, 0⟩, run.elim [it 0] fun _ => [], run.elim [it 1] fun _ => [], run.elim [it 2] fun _ => [], []⟩]
  batches := [⟨List.replicate 64 0, o, handed p shown, 3⟩]
  message := run.map fun _ => (0, List.replicate 64 0)
  run := run
/-- The list that waits for the answers to an entry of this kind. -/
def live (p : Profile) (kind : ℕ) : Live where
  pool := 0
  coin := it 2
  positions := [(it 0, it 1)]
  first := List.replicate 64 0
  seeds := if kind = 0 then [] else List.replicate (32 * keepers p) 0
  picks := if kind = 0 then [] else [noPick]
  numbers := if kind < 3 then [] else [0]
  checks := if kind < 4 then [] else [0]
  opened := if kind < 3 then 0 else 1
  answered := if kind < 4 then 0 else 1
  pass := if kind < 5 then none else some 0
  owed := []
  last := [(kind, 0)]
variable {p : Profile} {o : Order}
theorem live_fit (hp : Row p) {kind} (k : kind ∈ [0, 2, 3, 4, 5]) : FitLive p (live p kind) := by
  have := sizes hp
  have ne : keepers p ≠ 0 := by omega
  have : 0 < P := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by simp [live], by simp [live, *], by simp [live], ?_⟩ <;> simp [live, ne]
theorem board_fit (hp : Row p) (f : Fits p o) (c : count o 0 = 1 ∧ count o 1 = slots p ∧ count o 2 = 1) (shown) (run : Option Live)
    (hr : ∀ f ∈ run, ∃ kind ∈ [0, 2, 3, 4, 5], f = live p kind) : FitBoard p (board p o shown run) := by
  have := sizes hp
  have u : ((board p o shown run).unspent).Perm [(0, it 0), (0, it 1), (0, it 2)] := by
    rcases run with _ | f
    · simp [Board.unspent, board]
    · obtain ⟨_, -, rfl⟩ := hr f rfl
      simp only [Board.unspent, board, live, Option.elim]
      exact (List.perm_append_comm (l₁ := [(0, it 2)]) (l₂ := [(0, it 0), (0, it 1)]))
  refine fit_iff.2 ⟨⟨⟨by simp [board, plan, Suits], by show 0 < _; omega, rfl, (fun _ h => nomatch h)⟩, ⟨by simp [Proof.sets, board], fun x hx => ?_⟩, Ledger.perm ?_ u.symm, ?_⟩, fun f hf => ?_⟩
  · obtain rfl := List.mem_singleton.1 hx
    cases run <;> exact ⟨f.2.2.2.2.2.2, by simp, by simp [it], by simp [it], by simp [it]⟩
  · exact ⟨⟨by simp [board], by simp [board, it, handed, f, c]⟩, by simp [it], by simp [board, Proof.sets, it, c]; omega⟩
  · cases run <;> simp [board]
  · obtain ⟨k, hk, rfl⟩ := hr f hf
    cases hf
    exact ⟨live_fit hp hk, ⟨_, rfl⟩, rfl, by simp [live, it]⟩
theorem run_met (hp : Row p) {kind} (k : kind ∈ [0, 2, 3, 4, 5]) : ∃ r, IsLive p r (live p kind) := by
  have := sizes hp
  obtain ⟨pk, hk⟩ := pick_zero
  obtain ⟨ck, hc⟩ := both_zero (4, 1) (by simp)
  obtain ⟨ps, hs⟩ := both_zero (6 * keepers p, 2 * keepers p) (by dsimp only; omega)
  obtain ⟨sd, hd⟩ := vec_bytes (live p kind).seeds (by simp only [live]; split <;> simp; omega)
  have mk (kd : U8) (u v : Usize) (n₁ n₂ n₃ : ℕ) (h : n₁ < 2 ∧ n₂ < 2 ∧ n₃ < 2) (q : Option Both) : ∃ r : coordinator.Run,
      r = ⟨0#usize, nm 2#u8, filled 1 (Array.make 2#usize [nm 0#u8, nm 1#u8]) (by omega), Array.repeat 64#usize 0#u8, sd, filled n₁ pk (by omega),
        filled n₂ 0#u64 (by omega), filled n₃ ck (by omega), Array.make 2#usize [u, v], q, .new _, .new _, filled 1 (kd, 0#usize) (by omega)⟩ := ⟨_, rfl⟩
  have names : ∀ kind, (0#usize).val = (live p kind).pool ∧ item (nm 2#u8) = (live p kind).coin ∧
      (filled 1 (Array.make 2#usize [nm 0#u8, nm 1#u8]) (by omega)).val.map (·.val.map item) = (live p kind).positions.map fun x => [x.1, x.2] :=
    fun _ => ⟨rfl, item_nm _, by simp [filled_val, Array.make, item_nm, live]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := mk 0#u8 0#usize 0#usize 0 0 0 (by simp) none
    exact ⟨r, hr ▸ ⟨names _, ⟨zb, hd, rfl⟩, by simp [filled_val, live], by simp [filled_val, live, nats], rfl, by simp [filled_val, live]⟩⟩
  · obtain ⟨r, hr⟩ := mk 2#u8 0#usize 0#usize 1 0 0 (by simp) none
    exact ⟨r, hr ▸ ⟨names _, ⟨zb, hd, rfl⟩, by simp [filled_val, live, hk], by simp [filled_val, live, nats], rfl, by simp [filled_val, live]⟩⟩
  · obtain ⟨r, hr⟩ := mk 3#u8 1#usize 0#usize 1 1 0 (by simp) none
    exact ⟨r, hr ▸ ⟨names _, ⟨zb, hd, rfl⟩, by simp [filled_val, live, hk], by simp [filled_val, live, nats], rfl, by simp [filled_val, live]⟩⟩
  · obtain ⟨r, hr⟩ := mk 4#u8 1#usize 1#usize 1 1 1 (by simp) none
    exact ⟨r, hr ▸ ⟨names _, ⟨zb, hd, rfl⟩, by simp [filled_val, live, hk], by simp [filled_val, live, nats, hc], rfl, by simp [filled_val, live]⟩⟩
  · obtain ⟨r, hr⟩ := mk 5#u8 1#usize 1#usize 1 1 1 (by simp) (some ps)
    exact ⟨r, hr ▸ ⟨names _, ⟨zb, hd, rfl⟩, by simp [filled_val, live, hk], by simp [filled_val, live, nats, hc, hs], rfl, by simp [filled_val, live]⟩⟩
theorem board_met {c : Coordinator} (h : At c { schedule := plan }) (f : Fits c.record.profile o)
    (n : count o 0 = 1 ∧ count o 1 = slots c.record.profile ∧ count o 2 = 1) (shown) (l : shown.length = 64 * keepers c.record.profile) (run : Option Live)
    (hr : ∀ f ∈ run, ∃ kind ∈ [0, 2, 3, 4, 5], f = live c.record.profile kind) : ∃ c', At c' (board c.record.profile o shown run) ∧ c'.record = c.record := by
  have hp := h.core.row
  have := sizes hp
  obtain ⟨w, hw⟩ := both_zero (132, 1) (by simp)
  obtain ⟨y, hy⟩ := both_zero (512, 0) (by simp)
  obtain ⟨a, ha⟩ := both_zero (0, 2 * keepers c.record.profile) (by dsimp only; omega)
  obtain ⟨k0, h0⟩ := both_zero (wireLens c.record.profile) (by simp only [wireLens]; omega)
  obtain ⟨k1, h1⟩ := both_zero (productLens c.record.profile) (by simp only [productLens]; omega)
  obtain ⟨sh, hsh⟩ := vec_bytes shown (by omega)
  obtain ⟨cn, hcn⟩ := vec_bytes (List.replicate (64 * keepers c.record.profile) 0) (by simp; omega)
  obtain ⟨r, hr'⟩ : ∃ r, Option.Rel (IsLive c.record.profile) r run := by
    rcases run with _ | f
    · exact ⟨none, .none⟩
    · obtain ⟨_, k, rfl⟩ := hr f rfl
      exact let ⟨r, h⟩ := run_met hp k; ⟨some r, .some h⟩
  let free (kind : U8) : alloc.vec.Vec view.Name := filled (run.elim 1 fun _ => 0) (nm kind) (by cases run <;> simp)
  let kept : hand.Kept := ⟨filled 1280 0#u32 (by omega), filled 1536 0#u16 (by omega),
    Array.make 2#usize [filled 256 0#u64 (by omega), filled 1024 0#u64 (by omega)], a, sh⟩
  have ⟨p1, p2, p3, p4, _⟩ := h.plain
  refine ⟨{ c with
    pools := filled 1 ⟨o.signers, ⟨filled 1280 0#u32 (by omega), w, y⟩, Array.make 3#usize [free 0#u8, free 1#u8, free 2#u8], .new _⟩ (by omega)
    batches := filled 1 ⟨Array.repeat 64#usize 0#u8, o, ⟨filled 1 kept (by omega), filled (slots c.record.profile) (Array.make 2#usize [k0, k1]) (by omega),
      filled 1 cn (by omega), .new _⟩, 3#usize⟩ (by omega)
    message := run.map fun _ => (0#usize, Array.repeat 64#usize 0#u8), run := r },
    ⟨h.fixed, ⟨p1, p2, p3, p4, by cases run; exacts [rfl, congrArg (fun x => some (0, x)) zb.symm]⟩, ?_, ?_, hr', board_fit hp f n shown run hr⟩, rfl⟩
  · rw [filled_val]
    exact .cons ⟨rfl, ⟨holds_zero _ _ rfl (by omega), hw, hy⟩, by cases run <;> simp [free, items, Array.make, filled_val, item_nm], rfl⟩ .nil
  · rw [filled_val]
    refine .cons ⟨zb, rfl, ⟨?_, ?_, by simp [owned, filled_val, hcn, handed], rfl⟩, rfl⟩ .nil
    · rw [filled_val]
      exact .cons ⟨holds_zero _ _ rfl (by omega), Frazil.Desk.Witness.zeros 1536 0#u16 rfl (by omega),
        ⟨_, _, rfl, holds_zero _ _ rfl (by omega), holds_zero _ _ rfl (by omega)⟩, ha, hsh, l⟩ .nil
    · rw [filled_val, handed]
      exact List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using ⟨k0, k1, rfl, h0, h1⟩⟩

/-! ## Rounds -/
variable {g : Record} {b : Board} {f : Live}
theorem next_ok {μ out x i ν y} (m : b.message = some (i, ν)) (r : b.run = none) (hx : b.pools[i]? = some y) (h : b.next g f μ out = some x) :
    ∃ t, x.1 = .ok t := by
  have res : ∀ (n : Tally) K, ∃ t, ((Board.ends g { b with counts := n } f K).resume g).1 = .ok t := fun n K => by
    obtain ⟨z, hz⟩ : ∃ z, (Board.ends g { b with counts := n } f K).pools[i]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Board.ends, Board.sweep, Board.inPool] using (List.getElem?_eq_some_iff.1 hx).1)⟩
    unfold Board.resume
    rw [show (Board.ends g { b with counts := n } f K).message = some (i, ν) from m, show (Board.ends g { b with counts := n } f K).run = none from r]
    simp only [hz, Option.elim]
    split <;> exact ⟨_, rfl⟩
  unfold Board.next at h
  split at h
  · obtain ⟨sig, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases sig
    exacts [res .., ⟨_, rfl⟩]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    split
    exacts [⟨_, rfl⟩, res ..]
theorem next_step (μ out) (h : (5, f.answered - 1) ∉ f.last) (m : (Board.asked f b.schedule).2 = 0) (op : f.answered < f.positions.length ∨ f.pass ≠ none) :
    ∃ t b' f', b.next g f μ out = some (.ok (.step t), b') ∧ b'.run = some f' ∧ f'.pass = (Board.asked f b.schedule).1.pass := by
  unfold Board.next
  rw [Option.filter_eq_none_iff.2 fun _ _ => by simp [h]]
  simp only [m, add_zero, Nat.sub_eq_zero_of_le (min_le_right ..), List.range'_zero, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨op, by simp⟩]
  exact ⟨_, _, _, rfl, rfl, rfl⟩
/-- An answer that holds zeros. -/
def zeroAnswer (g : Record) (kind : ℕ) : Bytes := if kind = 5 then pack 23 (List.replicate 1280 0) else valBytes (Board.lens g kind) 0
theorem zero_term (g : Record) (kind : ℕ) : ∃ t, termOf kind (Board.lens g kind) 0 (Board.answerLen g kind) True (zeroAnswer g kind) = some t := by
  have l : (zeroAnswer g kind).length = Board.answerLen g kind := by
    unfold zeroAnswer Board.answerLen
    split
    · rw [pack, le_length, List.length_replicate]
    · exact valBytes_len ..
  rw [termOf, if_pos (by simp [l]), piece, List.drop_zero, ← l, List.take_length, zeroAnswer]
  split
  · have := Batch.Proof.Codes.unpackQ_pack (l := List.replicate 1280 0) fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
    rw [List.length_replicate] at this
    exact ⟨_, by rw [this]; rfl⟩
  · obtain ⟨w, hw, -⟩ := read_written (Board.lens g kind) 0
    exact ⟨_, by rw [show readVals _ _ = some w from hw]; rfl⟩
theorem read_one {kind} (e : f.last = [(kind, 0)]) : ∃ t : Vals × (ℕ → Fq), ∀ b : Board, b.read g f (List.replicate g.profile.t.val (zeroAnswer g kind)) =
    match noted g b ⟨Board.answerLen g kind, f, [], 0⟩ kind 0 (b.own g f kind 0 + t.1) t.2 with
    | .ok r => (none, r)
    | .error why => (some why, ⟨0, f, [], 0⟩) := by
  obtain ⟨t, ht⟩ := zero_term g kind
  refine ⟨((List.replicate g.profile.t.val (zeroAnswer g kind)).map fun _ => t).sum, fun b => ?_⟩
  unfold Board.read
  rw [if_neg (by simp), e]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, ne_eq, not_true, if_false, List.length_singleton, zero_add, readEntry_eq]
  rw [total_of (g := fun _ => t) fun a ha => by rw [List.eq_of_mem_replicate ha, ← ht]]
  rfl
theorem pairs_chunk {α : Type} (l : List α) (u : α → Bytes) (hu : ∀ a, (u a).length = 32) {k : ℕ} (hk : k < l.length) :
    chunk 32 (l.flatMap fun a => List.replicate 32 0 ++ u a) (2 * k + 1) = u l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    rcases k with _ | k
    · simp only [chunk, List.flatMap_cons, List.append_assoc, List.getElem_cons_zero]
      rw [List.drop_left' (by simp), List.take_left' (hu a)]
    · rw [List.getElem_cons_succ, ← ih (by simpa using hk), chunk, chunk, List.flatMap_cons, show 32 * (2 * (k + 1) + 1) = 64 + 32 * (2 * k + 1) by ring,
        ← List.drop_drop, List.drop_left' (by simp [hu])]

end Refine.OutsideTables.Desk.Witness

namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Desk Desk.Proof Desk.Witness

theorem crewMet_holds : CrewMet := fun W p hp S => by
  obtain ⟨shares, -⟩ := (keysMet_holds W).2.2 p hp
  have z := sizes hp
  obtain ⟨sh, -, -, fit, -, -, -, -, rfl, -⟩ := shares 0 (by omega)
  refine ⟨fun a => { sh with me := ⟨.ofNat _ a⟩ }, fun _ => [], hp, fun a ha => ?_, fun _ _ _ _ => by simp⟩
  have v : (⟨.ofNat _ a⟩ : Usize).val = a := Met.word_val (n := a) (by omega)
  exact ⟨⟨fit.record, by rw [v]; exact ha, fit.key, fit.ring, fit.locks⟩, rfl, v, rfl⟩
theorem deskMet_holds [outside_tables.Ext] : DeskMet := fun aes hX rich p hp => by
  have W := hX.words
  have z := sizes hp
  obtain ⟨shares, -, ⟨o₀, f₀, -⟩, -⟩ := (keysMet_holds W).2.2 p hp
  obtain ⟨sh, k, -, fit, -, -, -, sv, rfl, -⟩ := shares 0 (by omega)
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((fields_holds aes hX).1 sh.record k.terms plan fit.record)
  rcases r with c | e
  swap
  · exact absurd ⟨sv, by simp [Suits, plan]⟩ hr.2
  obtain ⟨h, ec, -⟩ := hr
  have ep : pro sh = c.record.profile := by rw [ec]
  rw [ep] at hp z f₀ ⊢
  obtain ⟨κ, -, hκ⟩ := spec_imp_exists (slots_spec W hp)
  let o : order.Order := ⟨Array.make 3#usize [1#usize, κ, 1#usize], false, 0#usize, o₀.signers⟩
  have n : count o 0 = 1 ∧ count o 1 = slots c.record.profile ∧ count o 2 = 1 := ⟨rfl, hκ, rfl⟩
  have f : Fits c.record.profile o := ⟨by omega, by omega, by omega, by omega, n.2.1 ▸ dvd_rfl, by show 0 < _; omega, f₀.2.2.2.2.2.2⟩
  have small : ∀ shown run, Small (board c.record.profile o shown run) := fun _ run => by cases run <;> simp [Desk.Small, board]
  refine ⟨?_, fun kind hk => ?_⟩
  · obtain ⟨c', a, e⟩ := board_met h f n (List.replicate _ 0) (List.length_replicate ..) none nofun
    exact ⟨c', _, o.signers.val, _, _, a, small .., by rw [e], by
      simp only [Board.begin, board, Board.poolOf, List.findIdx?_cons, decide_true, if_true, List.length_nil, Board.resume, Option.elim]
      rfl⟩
  obtain ⟨t, ht⟩ := read_one (g := c.record) (f := live c.record.profile kind) rfl
  let O := keepersOf c.record.profile 0 0
  let b₀ := board c.record.profile o [] (some (live c.record.profile kind))
  let sum := b₀.own c.record (live c.record.profile kind) kind 0 + t.1
  let κ : Vals := sum + (0, 0 + (O.zipIdx.map fun a => drawK (wrapTape (bytes c.record.kid.val) (it 0) a.1 fun j => sum.1 (6 * a.2 + j)) 0).sum)
  let shown := O.zipIdx.flatMap fun a => List.replicate 32 0 ++ showing (bytes c.record.kid.val) (it 0) a.1 1 (κ.2 (2 * a.2 + 1))
  have l32 : ∀ a : ℕ × ℕ, (showing (bytes c.record.kid.val) (it 0) a.1 1 (κ.2 (2 * a.2 + 1))).length = 32 := fun _ => by simp [showing, Mldsa.read]
  obtain ⟨c', a, e⟩ := board_met h f n shown (by
    simp only [shown, List.length_flatMap, List.length_append, List.length_replicate, l32, List.map_const', List.sum_replicate, List.length_zipIdx, O, keepersOf,
      arc_length, smul_eq_mul]; omega) (some (live c.record.profile kind))
    fun _ e => ⟨kind, hk, (Option.some.inj e).symm⟩
  set b := board c.record.profile o shown (some (live c.record.profile kind)) with hb
  refine ⟨c', b, _, 0, a, small .., by rw [e], rfl, rfl, ⟨_, by
    rw [e]; unfold Board.round
    simp only [show b.run = some _ from rfl, show b.message = some _ from rfl,
      show b.read c.record (live c.record.profile kind) [] = _ from if_pos (by simp; omega)]
    rfl⟩,
    List.replicate c.record.profile.t.val (zeroAnswer c.record kind), ?_⟩
  rw [e]
  have vd : b.verdict c.record (it 0) sum = .ok (1, κ) := by
    refine if_pos fun y hy => ?_
    obtain ⟨lt, ey⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (show y ∈ O.zipIdx from hy))
    have := pairs_chunk O.zipIdx _ l32 (k := y.2) (by simpa using lt)
    rw [List.getElem_zipIdx, ey, zero_add] at this
    exact this.symm
  obtain ⟨r, er, kinds⟩ : ∃ r, noted c.record b ⟨Board.answerLen c.record kind, live c.record.profile kind, [], 0⟩ kind 0 sum t.2 = .ok r ∧
      (kind ∈ [2, 3, 4] → (5, r.live.answered - 1) ∉ r.live.last ∧ (Board.asked r.live plan).2 = 0 ∧ (r.live.answered < r.live.positions.length ∨ r.live.pass ≠ none) ∧
        (kind = 4 → (Board.asked r.live plan).1.pass ≠ none)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, fun _ => by simp [live, Board.asked, plan]⟩
    · exact ⟨_, rfl, fun _ => by simp [live, Board.asked, plan]⟩
    · refine ⟨_, by simp only [noted]; rw [show (((live c.record.profile 4).positions[0]?.map (·.1)).getD _) = it 0 from rfl, vd]; rfl, fun _ => ?_⟩
      simp [live, Board.asked]
    · exact ⟨_, by simp only [noted, if_true]; rfl, by simp⟩
  have eR : b.read c.record (live c.record.profile kind) (List.replicate c.record.profile.t.val (zeroAnswer c.record kind)) = (none, r) := by
    rw [ht b, show b.own c.record (live c.record.profile kind) kind 0 + t.1 = sum from rfl, er]
  have round : b.round c.record (List.replicate c.record.profile.t.val (zeroAnswer c.record kind)) =
      Board.next c.record (plus { b with run := none } r.tested) r.live (List.replicate 64 0) r.out := by
    unfold Board.round
    simp only [show b.run = some _ from rfl, show b.message = some _ from rfl, eR]
    rfl
  by_cases k : kind ∈ [2, 3, 4]
  · obtain ⟨k1, k2, k3, k4⟩ := kinds k
    obtain ⟨u, b', f', e1, e2, e3⟩ := next_step (g := c.record) (b := plus { b with run := none } r.tested) (List.replicate 64 0) r.out k1 k2 k3
    exact ⟨_, b', round.trans e1, fun _ => ⟨u, rfl⟩, fun q => ⟨f', e2, e3 ▸ k4 q⟩⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((ends_holds rich).2.2 c.record b (List.replicate c.record.profile.t.val (zeroAnswer c.record kind)) (e ▸ a.fit))
    obtain ⟨y, ey⟩ := next_ok (i := 0) rfl rfl rfl (round.symm.trans hx)
    exact ⟨y, x.2, by rw [hx, ← ey], fun q => absurd q k, fun q => absurd (by simp [q]) k⟩

end Refine.OutsideTables.Proof
