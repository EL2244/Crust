import Refine.FrazilRobust.Proof.Coordinator.Reply
import Refine.SeedEngine.Proof.Hash
/-! # The start of a dispute -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem Low.bump {s : Score} (h : Low a s) {s' : Score} {n} (e : s'.spent = s.spent) (k : List.Forall₂ (fun x y => x ≤ y + n)
    [s'.lists, s'.masked, s'.bodies, s'.tested, s'.passed, s'.refused, s'.disputes, s'.trials, s'.events, s'.lost]
    [s.lists, s.masked, s.bodies, s.tested, s.passed, s.refused, s.disputes, s.trials, s.events, s.lost]) : Low (a + n) s' := by
  refine ⟨fun x m => ?_, e ▸ (h.mono (Nat.le_add_right ..)).spent⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have := (List.forall₂_iff_get.1 k).2 i hi hi
  have := h.plain _ (List.getElem_mem (l := [s.lists, s.masked, s.bodies, s.tested, s.passed, s.refused, s.disputes, s.trials, s.events, s.lost]) hi)
  simp only [List.get_eq_getElem] at *
  omega
theorem St.counter (h : St g t B R a β C O E) : let k := C.counts
    ∀ x ∈ [k.lists, k.masked, k.bodies, k.tested, k.passed, k.refused, k.disputes, k.trials, k.events, k.lost], x.val < 2 ^ 60 + a := by
  have := h.inv.score.plain
  rw [← h.fields.score] at this
  simpa [scoreIn] using this
theorem body_at (W : Words64) (x : Name) (i : Usize) (s : Slice U8) (h : s.val.length < 2 ^ 59) :
    coordinator.body x (Array.make 1#usize [UScalar.cast .U8 i]).to_slice s (Std.Array.empty U8).to_slice ⦃ b =>
      bytes b.val = nameBytes 8 (ident x) ++ le 1 i.val ++ bytes s.val ∧ b.val.length ≤ 11 + s.val.length ⦄ :=
  spec_mono (body_spec W _ _ _ _ (by simp [Std.Array.empty]; omega)) fun b hb =>
    ⟨by rw [hb.1]; simp [← low_byte, Std.Array.empty], hb.2.trans (by simp [Std.Array.empty])⟩
theorem call_spec (W : Words64) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : x.height.val = c.opened) (j : Usize) (hj : j.val < c.voices.length) :
    coordinator.after.call r x j ⦃ b => b.val.length < 2 ^ 8 ∧ bytes b.val =
      nameBytes 8 c.coin ++ le 1 c.opened ++ bytes x.dl.val ++ if 0 < c.opened then c.voices[j.val]!.terms[c.opened - 1]!.2 else [] ⦄ := by
  unfold coordinator.after.call
  simp only [Std.lift, bind_tc_ok]
  split
  · have pos : 0 < c.opened := by rw [← hx]; scalar_tac
    have jr : j.val < r.signers.val.length := hr.2.1.length_eq ▸ hj
    step as ⟨s, hs⟩
    have : (1#usize).val ≤ x.height.val := by simp; omega
    step as ⟨i, hi⟩
    have k := (rel_at hr.2.1 _ jr).says.terms
    have : i.val < s.terms.val.length := by have := (hc.1.voice (get_mem hj)).1; rw [← k, List.length_map, ← hs] at this; omega
    step as ⟨u, a, ha⟩
    refine spec_mono (body_spec W _ _ _ _ (by simp)) fun b hb => ⟨by have := hb.2; simp at this; omega, ?_⟩
    rw [hb.1, if_pos pos, hr.reads.coin, ← hx, ← show i.val = x.height.val - 1 by simpa using hi, ← map_at! k _ (hs ▸ this)]
    simp [← low_byte, ← hs, ← ha]
  · have z : c.opened = 0 := by rw [← hx]; scalar_tac
    refine spec_mono (body_spec W _ _ _ _ (by simp [Std.Array.empty])) fun b hb => ⟨hb.2.trans_lt (by simp [Std.Array.empty]), ?_⟩
    rw [hb.1, z, hr.reads.coin]; simp [Std.Array.empty]; rfl
theorem dispute_spec (h : St g t B R a none C O (tags c)) (ha : a < 2 ^ 56) (hr : IsCourse r c) (hc : Ended g c) :
    coordinator.after.Coordinator.dispute C r ⦃ Gave g t B R (O.dispute g c) ⦄ := by
  unfold coordinator.after.Coordinator.dispute Office.dispute
  have G := h.ground; have sz := hc.1.sizes; have gs := G.sizes; have M := G.max; have lv := hr.2.1.length_eq; have := hc.2
  have lp : r.positions.len.val = c.positions.length := by simp [← hr.reads.positions, Desk.pairs]
  dsimp only
  step with opened_spec hr (by omega) as ⟨n, hn⟩
  rw [h.group]
  step with (((tales_holds G.words).2.2 r.story).2.2.1 (by rw [hr.reads.tale]; omega) n).2 g G.robust as ⟨z, hz⟩
  rw [hr.reads.tale, hn] at hz
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => bytes o.val = c.voices.flatMap fun v => (c.elements g c.opened v).bytes) ?_ fun o ho => ?_
  · unfold coordinator.after.Coordinator.dispute_loop0
    refine over_loop c.voices _ (fun l (o : alloc.vec.Vec U8) => o.val.length ≤ 2 ^ 18 * l.length ∧ bytes o.val = l.flatMap fun v => (c.elements g c.opened v).bytes)
      _ _ _ (by simpa using lv) (by simp) ?_ ?_
    · rintro j it it' o hj e ⟨k1, k2⟩
      simp only [coordinator.after.Coordinator.dispute_loop0.body, e, bind_tc_ok]
      step with open_spec G hr hc z.deref (by rwa [deref_val]) j hj as ⟨y, y1, y2⟩
      rw [getElem!_pos c.voices _ hj] at y1 y2
      rw [List.length_take] at k1
      step with ((opens_holds G.words).2.2.2.1 y _ y1 (by omega)).1 o (by omega) as ⟨o1, e1⟩
      have := congrArg List.length e1
      simp only [Both.bytes, bytes_length, List.length_append, List.length_flatMap, SeedEngine.Batch.Proof.Terms.kBytes_length, Large.sixBytes_length,
        List.map_const', List.sum_replicate, smul_eq_mul] at this
      exact ⟨_, rfl, by simp only [List.length_append, List.length_take, List.length_singleton]; omega, by rw [e1, k2, List.flatMap_append, List.flatMap_singleton]⟩
    · rintro it it' o e ⟨-, k⟩
      simp only [coordinator.after.Coordinator.dispute_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, k⟩
  step with ((tales_holds G.words).2.2 r.story).1 as ⟨d, hd⟩
  rw [hr.reads.tale] at hd
  simp only [Std.lift, bind_tc_ok]
  step with SeedEngine.Proof.digest_spec "frazil-robust/open" _ (by unfold Label; decide +kernel) as ⟨dl, hdl⟩
  replace hdl : bytes dl.val = digest "frazil-robust/open" (c.voices.flatMap fun v => (c.elements g c.opened v).bytes) := by simpa [joined, parts, ho] using hdl
  refine spec_bind (Pₘ := fun b : Strings => (∀ x ∈ b.val, x.val.length < 2 ^ 8) ∧ owned b.val = c.voices.map fun v : Voice =>
    nameBytes 8 c.coin ++ le 1 c.opened ++ bytes dl.val ++ if 0 < c.opened then v.terms[c.opened - 1]!.2 else []) ?_ fun b hb => ?_
  · unfold coordinator.after.Coordinator.dispute_loop1
    refine over_loop c.voices _ (fun l (b : Strings) => (∀ x ∈ b.val, x.val.length < 2 ^ 8) ∧ owned b.val = l.map fun v : Voice =>
      nameBytes 8 c.coin ++ le 1 c.opened ++ bytes dl.val ++ if 0 < c.opened then v.terms[c.opened - 1]!.2 else []) _ _ _ (by simpa using lv) (by simp [owned]) ?_ ?_
    · rintro j it it' b hj e ⟨k1, k2⟩
      simp only [coordinator.after.Coordinator.dispute_loop1.body, e, bind_tc_ok]
      step with call_spec G.words hr hc ⟨d, n, dl⟩ hn j hj as ⟨y, y1, y2⟩
      have : b.val.length < Usize.max := by have := congrArg List.length k2; simp [owned] at this; omega
      step as ⟨b1, e1⟩
      rw [getElem!_pos c.voices _ hj] at y2
      exact ⟨_, rfl, by rw [e1]; simpa [or_imp, forall_and] using ⟨k1, y1⟩, by rw [e1, owned, List.map_append, List.map_append, ← k2, List.map_singleton, List.map_singleton, y2]; rfl⟩
    · rintro it it' b e k
      simp only [coordinator.after.Coordinator.dispute_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, k⟩
  step with end_spec (E := []) (by simpa using h) (by omega) hr.ends (by omega) r.positions.len as ⟨C1, h1⟩
  rw [lp] at h1
  have : C1.counts.disputes.val + (1#u64).val ≤ U64.max := by have := h1.counter C1.counts.disputes (by simp); simp [U64.max_eq]; omega
  step as ⟨k, hk⟩
  have h2 := h1.counts { C1.counts with disputes := k } (s := { (O.finish c c.positions.length).score with disputes := (O.finish c c.positions.length).score.disputes + 1 })
    (by rw [← h1.fields.score]; simp only [scoreIn, hk]) (h1.inv.score.bump (n := 1) rfl (by simp)) (by omega)
  have := send_spec (w := .dispute c ⟨c.tale.d, c.opened, bytes dl.val⟩) h2 (by omega) (.After r (.Dispute ⟨d, n, dl⟩)) r.story.signers letter.DISPUTE b.deref
    ⟨hr, by rw [feud, hd, hn]⟩ ⟨hc, ⟨rfl, hr.reads.d_length, by simp⟩, nofun⟩ (hr.reads.signers ▸ hc.1.signers_lt) (by simp [letter.DISPUTE, Answered])
    ⟨.inr (by rw [deref_val, hb.2, hr.reads.signers, List.length_map]; exact (show c.all.length ≤ _ by omega)), fun x m => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
      have := hb.1 y (deref_val b ▸ my); rw [bytes_length]; omega⟩
  rwa [deref_val, hb.2, hdl, hr.reads.signers, show letter.DISPUTE.val = 15 by simp [letter.DISPUTE]] at this

end Refine.FrazilRobust.Proof.Bureau
