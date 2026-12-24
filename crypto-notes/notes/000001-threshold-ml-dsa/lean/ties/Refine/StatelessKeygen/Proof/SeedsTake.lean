import Refine.StatelessKeygen.Proof.SeedsTakeJudge
/-! # Algorithm 24 of specs/nunatak-stateless.md -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow

variable [Outside] {E : Setting} (law : Laws E.toCalls)

/-- What gather gave is the specification's f on the list L at party j. -/
structure IsFound (E : Setting) (L : Listed) (j : ℕ) (g : keygen.seeds.Gathered) (f : Found) : Prop where
  list : bytes g.held.list.val = E.lambda L
  held : toHeld g.held.bytes = f.held ∧ GoodHeld g.held.bytes
  parts : toParts g.held.parts = f.parts
  complaint : g.complaint.map toComplaint = f.complaint ∧ ∀ c ∈ g.complaint, GoodComplaint c
  missing : toPairs g.missing.val = lacking L j f.held ∧ g.missing.val.length ≤ 12 ∧
    ∀ x ∈ g.missing.val, x.1.val < 4 ∧ x.2.val < 4

omit [Outside] in
@[step] theorem gathered_ready_spec (g : keygen.seeds.Gathered) :
    keygen.seeds.Gathered.ready g ⦃ r => r = true ↔ g.complaint = none ∧ g.missing.val = [] ⦄ := by
  unfold keygen.seeds.Gathered.ready
  cases g.complaint
  · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    step as ⟨r, e⟩
    simp [e]
  · simp [core.option.Option.is_none]
omit [Outside] in
theorem IsFound.stop {L j g f} (h : IsFound E L j g f) :
    f.stop L j = none ↔ g.complaint = none ∧ g.missing.val = [] := by
  rw [Found.stop, ← h.complaint.1, ← h.missing.1]
  cases g.complaint <;> simp [toPairs]

namespace Take
/-- What is held so far, with the first complaint. -/
def Running (held : keygen.seeds.Held) (c : Option keygen.seeds.Complaint) (f : Found) : Prop :=
  toHeld held.bytes = f.held ∧ GoodHeld held.bytes ∧ toParts held.parts = f.parts ∧ c.map toComplaint = f.complaint ∧
    ∀ x ∈ c, GoodComplaint x
include law
theorem take_deal_spec (own : keygen.seeds.Own) (list header item held c f) (hi : owned own.ids.val = E.ids)
    (hp : bytes own.purpose.val = E.π) (hme : own.me.val < 4) (hL : (toList list).Pairwise (·.src < ·.src))
    (hh : (toHeader header).Fits) (hx : (toItem item).Fits) (run : Running held c f) :
    keygen.seeds.take_deal own list header item held ⦃ d held' => held'.list = held.list ∧ Running held' (c.or d)
      (E.takeDeal (bytes own.sigma.val) own.me.val own.draw.val (toList list) f (toHeader header, toItem item)) ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := run
  have lt : header.from.val < 4 := hh.1
  unfold keygen.seeds.take_deal
  step with under_spec list header as ⟨b, _, eb⟩
  cases b
  · have nu : ¬ Under (toList list) (toHeader header) := fun x => by simpa using (eb hL).2 x
    simp only [Bool.false_eq_true, if_false]
    step with open_body_spec law own.me own.draw own.sigma own.purpose own.ids header item hi hp hx as ⟨o, eo⟩
    cases o with
    | False => exact eo.elim
    | Ignored => exact (spec_ok _).2 ⟨rfl, by simp only [Setting.takeDeal, eo, Option.or_none]; exact ⟨r1, r2, r3, r4, r5⟩⟩
    | Good body =>
      dsimp only
      step with take_part_spec body.deref header held lt as ⟨h1, e1, e2, e3⟩
      rw [Stateless.vec_wipe]
      refine (spec_ok _).2 ⟨e1, ?_⟩
      simp only [Setting.takeDeal, eo.1, Option.or_none, if_pos nu]
      rw [deref_val, r3] at e3
      split_ifs at e3 ⊢ <;> exact ⟨e2 ▸ r1, e2 ▸ r2, e3, r4, r5⟩
  have un := (eb hL).1 rfl
  simp only [if_true]
  step with open_deal_spec law own.me own.draw own.sigma own.purpose own.ids header item hi hp lt hx as ⟨o, eo⟩
  cases o with
  | Ignored => exact (spec_ok _).2 ⟨rfl, by simp only [Setting.takeDeal, eo, Option.or_none]; exact ⟨r1, r2, r3, r4, r5⟩⟩
  | Good body =>
    dsimp only
    have len : body.val.length = 96 := by simpa using eo.2.1
    step with take_part_spec body.deref header held lt as ⟨h1, e1, e2, e3⟩
    step with take_dealt_spec body.deref header.from own.me h1.bytes lt (by simpa using len) (e2 ▸ r2) as ⟨b1, e4, g4⟩
    rw [Stateless.vec_wipe]
    refine (spec_ok _).2 ⟨e1, ?_⟩
    rw [deref_val, r3, if_pos eo.2.1] at e3
    simp only [Setting.takeDeal, eo.1, Option.or_none, not_not.2 un, if_false, if_pos eo.2, if_pos eo.2.1]
    exact ⟨by rw [e4, e2, r1, deref_val]; rfl, g4, e3, r4, r5⟩
  | False =>
    obtain ⟨b, e1, e2⟩ := eo
    simp only [header_copy, item_copy, bind_tc_ok]
    step with kem_seed_spec law own.sigma header.from own.draw as ⟨a, ea⟩
    simp only [Setting.takeDeal, e1, not_not.2 un, if_false, if_neg e2, true_and]
    refine ⟨r1, r2, r3, ?_, ?_⟩
    · rw [← r4]; cases c <;> simp [toComplaint, ea, toHeader]
    · intro x hx'
      cases c with
      | none => obtain rfl := Option.some.inj hx'; exact ⟨hme, lt, hx, hh⟩
      | some y => exact r5 x hx'
theorem take_forward_spec (own : keygen.seeds.Own) (list fwd held c f) (hi : owned own.ids.val = E.ids)
    (hp : bytes own.purpose.val = E.π) (hme : own.me.val < 4) (hf : (toList list).Fits)
    (hL : (toList list).Pairwise (·.src < ·.src)) (hw : (toForward fwd).Fits) (run : Running held c f) :
    keygen.seeds.take_forward own list fwd held ⦃ d held' => held'.list = held.list ∧ Running held' (c.or d)
      (E.takeForward (bytes own.sigma.val) own.me.val own.draw.val (toList list) f (toForward fwd)) ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := run
  unfold keygen.seeds.take_forward
  step with open_forward_spec law own.me own.draw own.sigma own.purpose own.ids list fwd hi hp hf hL hw as ⟨o, eo⟩
  cases o with
  | Ignored => exact (spec_ok _).2 ⟨rfl, by simp only [Setting.takeForward, eo, Option.or_none]; exact ⟨r1, r2, r3, r4, r5⟩⟩
  | Good body =>
    dsimp only
    step with shared_spec list fwd.from own.me (by simpa [toList] using hf.1) as ⟨keys, ek, lk⟩
    have len : body.val.length = 32 * keys.val.length := by
      have := eo.2.1; rw [← ek] at this; simpa [toPairs] using this
    step with take_forwarded_spec body.deref keys.deref held.bytes (fun x hx => Take.shared_lt hf (by simpa [ek] using hx))
      (by simpa using lk) (by simpa using len) r2 as ⟨b1, e4, g4⟩
    rw [Stateless.vec_wipe]
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    have t : E.TrueForward (toList list) (toForward fwd).src own.me.val (bytes body.val) := eo.2
    simp only [Setting.takeForward, eo.1, Option.or_none, if_pos t]
    exact ⟨by rw [e4, r1, deref_val, deref_val, ek]; rfl, g4, r3, r4, r5⟩
  | False =>
    obtain ⟨b, e1, e2⟩ := eo
    simp only [vec_clone, item_copy, bind_tc_ok]
    step with kem_seed_spec law own.sigma fwd.from own.draw as ⟨a, ea⟩
    have t : ¬ E.TrueForward (toList list) (toForward fwd).src own.me.val b := e2
    simp only [Setting.takeForward, e1, if_neg t, true_and]
    refine ⟨r1, r2, r3, ?_, ?_⟩
    · rw [← r4]; cases c <;> simp [toComplaint, ea, toForward]
    · intro x hx'
      cases c with
      | none => obtain rfl := Option.some.inj hx'; exact ⟨hme, hw.1, hw.2.1, by simpa [toForward] using hw.2.2⟩
      | some y => exact r5 x hx'
theorem take_deals_spec (me draw sigma purpose ids list) (deals : Slice _) (held f) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hme : me.val < 4) (hL : (toList list).Pairwise (·.src < ·.src))
    (hd : ∀ x ∈ deals.val, (toHeader x.1).Fits ∧ (toItem x.2).Fits) (run : Running held none f) :
    keygen.seeds.take_deals me draw sigma purpose ids list deals held ⦃ c held' => held'.list = held.list ∧
      Running held' c ((toDeals deals.val).foldl (E.takeDeal (bytes sigma.val) me.val draw.val (toList list)) f) ⦄ := by
  unfold keygen.seeds.take_deals keygen.seeds.take_deals_loop
  refine index_loop _ (fun k (x : keygen.seeds.Held × Option keygen.seeds.Complaint) => x.1.list = held.list ∧ Running x.1 x.2
      (((toDeals deals.val).take k).foldl (E.takeDeal (bytes sigma.val) me.val draw.val (toList list)) f))
    _ 0#usize deals.len (held, none) (by simp) ⟨rfl, by simpa using run⟩ ?_ ?_
  · rintro k it it' ⟨x, c⟩ hk e ⟨h1, h2⟩
    have hk' : k.val < deals.val.length := by simpa using hk
    simp only [keygen.seeds.take_deals_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨h, i', eh⟩
    step as ⟨h', i, ei⟩
    have e1 : h = (deals.val[k.val]).1 := by rw [← eh]
    have e2 : i = (deals.val[k.val]).2 := by rw [← ei]
    have fit := hd _ (List.getElem_mem hk')
    step with take_deal_spec law ⟨me, draw, sigma, purpose, ids⟩ list h i x c _ hi hp hme hL (e1 ▸ fit.1) (e2 ▸ fit.2) h2
      as ⟨d, y, e3, e4⟩
    rw [List.take_add_one, List.foldl_append]
    simp only [toDeals, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.toList_some, List.foldl_cons,
      List.foldl_nil, ← e1, ← e2]
    cases c <;> exact (spec_ok _).2 ⟨_, rfl, e3.trans h1, e4⟩
  · rintro it it' ⟨x, c⟩ e ⟨h1, h2⟩
    simp only [keygen.seeds.take_deals_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [toDeals])] at h2⟩
theorem take_forwards_spec (me draw sigma purpose ids list) (fwds : Slice _) (held c f) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hme : me.val < 4) (hf : (toList list).Fits) (hL : (toList list).Pairwise (·.src < ·.src))
    (hw : ∀ w ∈ fwds.val, (toForward w).Fits) (run : Running held c f) :
    keygen.seeds.take_forwards me draw sigma purpose ids list fwds held c ⦃ c' held' => held'.list = held.list ∧
      Running held' c' ((fwds.val.map toForward).foldl (E.takeForward (bytes sigma.val) me.val draw.val (toList list)) f) ⦄ := by
  unfold keygen.seeds.take_forwards keygen.seeds.take_forwards_loop
  refine index_loop _ (fun k (x : keygen.seeds.Held × Option keygen.seeds.Complaint) => x.1.list = held.list ∧ Running x.1 x.2
      (((fwds.val.map toForward).take k).foldl (E.takeForward (bytes sigma.val) me.val draw.val (toList list)) f))
    _ 0#usize fwds.len (held, c) (by simp) ⟨rfl, by simpa using run⟩ ?_ ?_
  · rintro k it it' ⟨x, c⟩ hk e ⟨h1, h2⟩
    have hk' : k.val < fwds.val.length := by simpa using hk
    simp only [keygen.seeds.take_forwards_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w, ew⟩
    step with take_forward_spec law ⟨me, draw, sigma, purpose, ids⟩ list w x c _ hi hp hme hf hL
      (ew ▸ hw _ (List.getElem_mem hk')) h2 as ⟨d, y, e3, e4⟩
    rw [List.take_add_one, List.foldl_append]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.toList_some, List.foldl_cons,
      List.foldl_nil, ← ew]
    cases c <;> exact (spec_ok _).2 ⟨_, rfl, e3.trans h1, e4⟩
  · rintro it it' ⟨x, c⟩ e ⟨h1, h2⟩
    simp only [keygen.seeds.take_forwards_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp)] at h2⟩
end Take

include law
theorem open_body_spec (me : Usize) (draw : U8) (sigma purpose ids header item) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (_hh : (toHeader header).Fits) (hx : (toItem item).Fits) :
    keygen.seeds.open_body me draw sigma purpose ids header item ⦃ r => match r with
      | .Good b => E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item) = some (bytes b.val) ∧
        header.from.val ≠ me.val ∧ b.val.length ≤ 256
      | .Ignored => E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item) = none
      | .False => False ⦄ := Take.open_body_spec law me draw sigma purpose ids header item hi hp hx
theorem gather_spec (own : keygen.seeds.Own) (list) (deals : Slice _) (fwds : Slice _) (prior : Slice _)
    (hi : owned own.ids.val = E.ids) (hp : bytes own.purpose.val = E.π) (hme : own.me.val < 4)
    (hf : (toList list).Fits) (hL : E.ValidList (toList list))
    (hd : ∀ x ∈ deals.val, (toHeader x.1).Fits ∧ (toItem x.2).Fits) (hw : ∀ w ∈ fwds.val, (toForward w).Fits) :
    keygen.seeds.gather own list deals fwds prior ⦃ g => IsFound E (toList list) own.me.val g
      (E.gather (bytes own.sigma.val) own.me.val own.draw.val (toList list) (toDeals deals.val) (fwds.val.map toForward)
        (prior.val.map toHeld)) ⦄ := by
  have up := hL.2.2.2
  unfold keygen.seeds.gather
  step with list_digest_spec law own.purpose list hp (by simpa [toList] using hf.1) as ⟨a, ea⟩
  step with bytes_default_spec as ⟨b, eb, gb⟩
  step with Take.take_own_spec law own.sigma own.purpose list own.me b hp hme up gb eb as ⟨b1, eb1, gb1⟩
  step with Take.take_priors_spec law own.purpose list own.me prior b1 hp hf up gb1 as ⟨b2, eb2, gb2⟩
  step with Take.take_deals_spec law own.me own.draw own.sigma own.purpose own.ids list deals
    ⟨a, b2, Array.repeat 4#usize none⟩ ⟨_, fun _ => none, none⟩ hi hp hme up hd
    ⟨eb2, gb2, by funext i; rcases i with _ | _ | _ | _ | i <;> simp [toParts], rfl, nofun⟩ as ⟨c, h, e1, r1⟩
  step with Take.take_forwards_spec law own.me own.draw own.sigma own.purpose own.ids list fwds h c _ hi hp hme hf up hw r1
    as ⟨c1, h1, e2, r2⟩
  step with Take.lacking_spec list own.me h1.bytes hf as ⟨m, em⟩
  have box : keygen.seeds.boxed c1 = ok c1 := by cases c1 <;> rfl
  rw [box, bind_tc_ok]
  rw [eb1] at r2
  obtain ⟨r1, r2, r3, r4, r5⟩ := r2
  have sub : ∀ x ∈ toPairs m.val, x ∈ needed (toList list) own.me.val := fun x hx => (List.mem_filter.1 (em ▸ hx)).1
  refine (spec_ok _).2 ⟨by rw [e2, e1, ea], ⟨r1, r2⟩, r3, ⟨r4, r5⟩, by rw [em, r1]; rfl, ?_, fun x hx =>
    Take.needed_lt hf (sub _ (List.mem_map.2 ⟨x, hx, rfl⟩))⟩
  have := (List.length_filter_le (fun x => toHeld h1.bytes x.1 x.2 = none) (needed (toList list) own.me.val)).trans
    (Take.needed_length hf own.me.val)
  rw [← lacking, ← em] at this
  simpa [toPairs] using this
theorem holds_spec (purpose list) (me : Usize) (stored) (hp : bytes purpose.val = E.π) (hf : (toList list).Fits)
    (hL : E.ValidList (toList list)) : keygen.seeds.holds purpose list me stored ⦃ r => r = true ↔
      ∀ x ∈ needed (toList list) me.val, ∃ y ∈ toHeld stored x.1 x.2, E.Meets (toList list) x y ⦄ :=
  Take.holds_spec law purpose list me stored hp hf hL.2.2.2
theorem judge_spec (π ids h L c) (hi : owned ids.val = E.ids) (hp : bytes π.val = E.π) (hh : (toHello h).Fits)
    (hL : (toList L).Fits) (hc : GoodComplaint c) : keygen.seeds.judge π ids h L c ⦃ r =>
      r = true ↔ E.Proves (toHello h) (toList L) (toComplaint c) ⦄ := Take.judge_spec law π ids h L c hi hp hh hL hc

end Refine.StatelessKeygen
