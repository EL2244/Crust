import Refine.FrazilRobust.Proof.Ahead.Passes
import Refine.FrazilRobust.Proof.Ahead.Give
/-! # The last reply of the batch, and the start of the run for u -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_vec passed_on)

theorem sends_rule {γ β σ : Type} [Ext] {code : Result γ} {Q} {f : Bytes × Run → Acts σ β} {r k} {s : σ}
    (ho : ∀ out r', Run.send r k = ok (.Ok out, r') → Follows code Q (f (bytes out.val, r')) s)
    (he : ∀ e r', Run.send r k = ok (.Err e, r') → code ⦃ y => Q y (.error e, s) ⦄) : Follows code Q (sends r k >>= f) s := by
  unfold sends
  refine .assoc (.ask fun ⟨x, r'⟩ e => .assoc (.clear (fun out u => .value ?_) fun err u => ?_)) <;> cases x <;> cases u
  exacts [ho _ _ e, he _ _ e]
theorem batch_append {m : Shelf} {g : Bytes} {x : stock.Held} (h : m.batch (g.take 8) = none) (e : bytes x.digest.val = g) : Shelf.held (m ++ [x]) g = some x := by
  have none : m.batch g = none := List.findIdx?_eq_none_iff.2 fun a ha => by
    simpa using fun c => (by simpa using List.findIdx?_eq_none_iff.1 h a ha : ¬ _) ((List.take_prefix 8 g).trans c)
  have : Shelf.batch (m ++ [x]) g = some m.length := by
    rw [Shelf.batch, List.findIdx?_append, show List.findIdx? _ m = _ from none]; simp [e]
  simp [Shelf.held, this]
theorem fit_append {g} {m : Shelf} {x : stock.Held} (h : FitShelf g m) (l : m.length < 64) (f : FitHeld g x) (n : m.batch ((bytes x.digest.val).take 8) = none)
    (s : ∀ a ∈ m, a.source.rid = x.source.rid → a.source = x.source) : FitShelf g (m ++ [x]) := by
  refine ⟨by simpa using l, fun a ha => ?_, ?_, fun a ha b hb e => ?_⟩
  · obtain c | c := List.mem_append.1 ha
    exacts [h.2.1 a c, List.mem_singleton.1 c ▸ f]
  · rw [List.map_append, List.map_singleton, List.nodup_append_comm, List.singleton_append, List.nodup_cons]
    refine ⟨fun c => ?_, h.2.2.1⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.1 c
    exact (by simpa using List.findIdx?_eq_none_iff.1 n a ha : ¬ _) (e ▸ List.take_prefix 8 _)
  · simp only [List.mem_append, List.mem_singleton] at ha hb
    obtain c | rfl := ha <;> obtain d | rfl := hb
    exacts [h.2.2.2 a c b d e, s a c e, (s b d e.symm).symm, rfl]

variable [X : Ext] [L : Laws]
theorem open_loop_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (F : b.AllFormed) (A : Ahead)
    (eA : A.source = b.work.source ∧ A.nonces = b.work.nonces) (z) (O : Opening) (hO : O.rows.val.length = min b.work.source.slots.val b.work.source.order.attempts.val)
    (r : Run) (lays : Lays b.work.source r.plan O) : let h := b.holder
    Tracks (Ahead.open_loop ⟨0#usize, O.rows.len⟩ A.source.birth A.source.order A.source.rid A.source.slots A.stage A.digest A.last A.nonces A.kits A.audited
      A.late A.single A.proved h.share h.keys.terms h.keys.me h.keys.name h.keys.pairs h.keys.sets h.keys.seeds h.keys.crews h.keys.covers h.keys.tag h.keys.origin
      h.keys.salt h.keys.seal z h.roster h.crew h.layer h.table h.without O.rows r) (fun r' x => x = .ok r')
      (giveRows Run.give_wide b.work.source b.degree O (fun y => (heldNonce b.work y).elim [] (nats ·.x.val.val))
        (fun y => (heldNonce b.work y).elim [] fun n => negWide (nats n.drawn.r.val)) (keyPlanes b.holder.share) r) := by
  unfold giveRows Ahead.open_loop
  refine .fold _ _ _ (fun _ c x => x = .ok c ∧ c.plan = r.plan) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ (by rintro _ _ _ _ _ _ _ ⟨⟨⟩, -⟩) ?_
  · rintro i it it' c _ hi en ⟨⟨⟩, p⟩
    have hi : i.val < O.rows.val.length := by simpa using hi
    simp only [Ahead.open_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ i hi, List.getElem_zipIdx, Nat.zero_add]
    exact .last (give_spec W H C F A eA { b.holder with signer := z } ⟨rfl, rfl⟩ c _ i (hO ▸ hi)
      (p ▸ lays (_, i.val) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)))) fun y _ h => (spec_ok _).2 ⟨_, rfl, h.1, h.2.trans p⟩
  · rintro it it' c _ en ⟨rfl, -⟩
    simp only [Ahead.open_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

theorem ready_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (st : stock.Stock) (hs : st.val = b.shelf) (r : Run) {Y}
    (S : Shaped b.work.source Y) (room : b.shelf.length < 64) (F : b.work.nonces.val ≠ [] → b.AllFormed) (reply) :
    Follows (Ahead.ready (off b).work b.holder st (r, Y) reply) (fun y => After b.holder y.1 y.2.1 y.2.2.1 y.2.2.2.1) (ready r Y reply) b := by
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  obtain ⟨rule, er⟩ := rule_new
  unfold ready Ahead.ready
  refine .ask fun ⟨x, r'⟩ e => .clear (fun g u => ?_) fun err u => ?_ <;> cases x <;> cases u <;>
    simp only [uncurry_apply_pair, e, bind_tc_ok, go_on, stop_at, passed_on, er, holds_eq, if_true]
  swap; · exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩
  refine .get (.step (P := fun s : Slice U8 => s.val = g.val.take 8) (by step; simp [*, List.slice]) fun s es => ?_)
  refine .step ((L.stocks.2.2.2.2.2 st).1 s (by simp [es])) fun o ho => ?_
  rw [hs, es, bytes_take] at ho
  refine .test (fun c => ?_) fun c => ?_
  swap
  · rw [if_pos (by rw [← ho] at c; cases o <;> simp at c ⊢)]; exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩
  rw [if_neg (by rw [← ho] at c; cases o <;> simp at c ⊢)]
  refine .demand fun ⟨lk, d1, d2, d3, d4⟩ => .becomes (.step (hold_spec W H C st hs r' S ⟨d1, d3, d4⟩ lk g .Over) ?_)
  rintro ⟨_, st'⟩ ⟨rfl, hs', fit⟩
  generalize eb : ({ b with work := { b.work with digest := g, kits := ⟨vec []⟩ }, shelf := b.shelf ++ [_] } : Bench) = b'
  have hs' : st'.val = b'.shelf := eb ▸ hs'
  have C' : Core b' := eb ▸ ⟨fit_append C.shelf room fit c d2, ⟨I, recalls_to C.source.2 rfl⟩, C.nonces, by simp [off, vec_nil], C.audited, trivial⟩
  have eh : b'.holder = b.holder := eb ▸ rfl
  have eA : ({ b.work with digest := g, stage := .Over, kits := ⟨vec []⟩ } : Ahead) = (off b').work := eb ▸ rfl
  have held : b'.shelf.held (bytes g.val) = some (entered b r' Y g) := eb ▸ batch_append c rfl
  unfold Ahead.open
  simp only [uncurry_apply_pair, empty_eq, bind_tc_ok, decide_eq_true_eq]
  by_cases n : b.work.nonces.val = []
  · rw [if_pos n, if_pos n, bind_assoc, eA]
    refine .modify (.pure (spec_bind (end_spec (off b') st' hs') ?_))
    rintro ⟨_, u⟩ ⟨rfl, hu⟩
    simp only [uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, eh.symm, hu, rfl, rfl, ended_fit C'⟩
  rw [if_neg n, if_neg n]
  refine .call (fun ⟨O, G⟩ e => ?_) fun err e => ?_ <;> simp only [e, bind_tc_ok, go_on, stop_at, passed_on, uncurry_apply_pair, group_eq, bind_assoc]
  swap; · exact (spec_ok _).2 ⟨rfl, eh.symm, hs', rfl, eA, C'⟩
  have rows := (L.programs W _ _ _ R.robust I).2.2.2.1 O G e
  refine .step ((L.programs W _ b.holder.keys.terms _ R.robust I).2.2.2.2 g) fun nm en => holder_coins fun coins z ec => ?_
  rw [eh] at ec
  simp only [ec, bind_tc_ok, uncurry_apply_pair, wrap_eq, unwrap_eq, lift_eq, one_slice,
    show digestOf (runName b.group b.work.source (bytes g.val)) = nm from digestOf_of en]
  have C'' : Core { b' with holder.signer := z } := ⟨C'.shelf, C'.source, C'.nonces, C'.kits, C'.audited, trivial⟩
  refine .call (fun run e => .demand fun lays => ?_) fun err e => ?_ <;> simp only [e, bind_tc_ok, go_on, stop_at, passed_on, uncurry_apply_pair, bind_assoc]
  swap; · exact (spec_ok _).2 ⟨rfl, by rw [eh], hs', rfl, eA, C''⟩
  have gives := open_loop_spec W H C (F n) { b.work with digest := g, stage := .Over, kits := ⟨vec []⟩ } ⟨rfl, rfl⟩ z O rows run lays
  refine .inside (fun run' e => .step (gives _ e) ?_) fun err e => by obtain ⟨_, -, ⟨⟩⟩ := spec_imp_exists (gives _ e)
  rintro _ ⟨⟩
  refine sends_rule (fun out r2 e => .modify (.pure ?_)) fun err r2 e => ?_ <;> simp only [e, bind_tc_ok, go_on, stop_at, passed_on, uncurry_apply_pair]
  swap; · exact (spec_ok _).2 ⟨rfl, by rw [eh], hs', rfl, eA, C''⟩
  have len : b.work.nonces.val.length = b.work.source.order.attempts.val := C.nonces.1.resolve_left n
  subst eb
  refine (spec_ok _).2 ⟨rfl, rfl, hs', rfl, rfl, C'.shelf, ⟨I, recalls_to C.source.2 rfl⟩, C'.nonces, C'.kits, C'.audited, F n, fun x hx => ?_,
    len ▸ List.length_pos_iff.2 n, fun x hx a ha => ?_, rows⟩ <;> obtain rfl := Option.some.inj (held.symm.trans hx)
  · rfl
  · rw [entered, toVec_val (by have := (counts_of W R.robust I).attempts; simp; omega)] at ha
    exact List.eq_of_mem_replicate ha

end Refine.FrazilRobust.Proof.Ahead
