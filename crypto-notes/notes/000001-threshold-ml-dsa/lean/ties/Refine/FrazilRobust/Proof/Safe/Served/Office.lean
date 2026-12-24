import Refine.FrazilRobust.Proof.Safe.Served.Accounts
import Refine.FrazilRobust.Proof.Safe.Served.Watch
/-! # Each job takes its answers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
variable [X : Ext] {aes : Cipher} {g : Group} {t : Terms} {B : Board} {R : seed_engine.firm.claims.Roster} {O : Office}

omit X in
theorem kept_some {α β : Type} {P : α → β → Prop} {l : List α} {made : List (Option β)} (h : List.Forall₂ (fun a o => ∀ x ∈ o, P a x) l made) :
    ∃ m, m.Sublist l ∧ List.Forall₂ P m made.reduceOption := by
  induction h with
  | nil => exact ⟨[], .slnil, .nil⟩
  | @cons a o _ _ k _ ih =>
    obtain ⟨m, s, f⟩ := ih
    cases o
    exacts [⟨m, s.cons _, f⟩, ⟨a :: m, s.cons_cons _, .cons (k _ rfl) f⟩]
theorem live_on {U ask made l} (hU : U < 2 ^ 32) (s : l.Sublist (rising U)) (h : List.Forall₂ (fun j x => Shadowed t j x.2) l made) :
    LiveInquiry (inquiryOn U ask made) := by
  have := (s.length_le.trans (rising_le U)).trans_eq' h.length_eq
  refine ⟨t, l, ?_, by rwa [inquiryOn, set_val hU]⟩
  rw [inquiryOn, toVec_val (by simp; omega)]
  exact List.forall₂_map_right_iff.2 h
omit X in
theorem elim_ends {α β : Type} {o : Option α} {x : Calling β} {f Q} (h : Ends x Q) (k : ∀ a, Ends (f a) Q) : Ends (o.elim x f) Q := by
  cases o; exacts [h, k _]
omit X in
theorem firsts {α β : Type} (l : List α) (r : List β) : ((l.zip r).map (·.1)).Sublist l := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r <;> simp [ih]
variable (out : Outside aes) (hg : FirmGroup g) (ht : Valid t) (idle : O.work = .none)
include out hg ht idle
theorem summed_ends (c z got) : Ends (O.summed g t c z got) fun y => LiveWork g y.1.work := by
  refine .ite (fun _ => (tested_ends idle out.2.2.2.1 out.2.2.1 ..).mono fun _ => Quiet.live) fun _ =>
    (Ends.each _ fun j m => (lanes_ends out hg ht (rising_32 m) ..).unless').bind fun made h => .pure ?_
  obtain ⟨m, s, f⟩ := kept_some h
  exact live_on (those_lt (fun _ => rising_32) _) s f
theorem sketched_ends (hR : IsRoster R B) {c x} (hc : Ended g c) (got) : Ends (O.sketched g t R c x got) fun y => LiveWork g y.1.work := by
  have n32 : g.profile.n.val ≤ 32 := by have := hg.row.numbers; omega
  have lt := hc.1.tale.2.2.2
  refine (Ends.each (R := fun a o => ∀ y ∈ o, Shadowed t a.1 y.2.2) _ fun a m => ?_).bind fun made h => ?_
  · refine elim_ends (.pure nofun) fun y => .map ((dispute_ends out ht (rising_32 (List.of_mem_zip m).1) hc.1.tale.1.toSized ..).unless'.mono fun o k => ?_)
    rintro _ m
    obtain ⟨y, e, rfl⟩ := Option.mem_map.1 m
    exact k y e
  obtain ⟨m, s, f⟩ := kept_some h
  have sub := (s.map (·.1)).trans (firsts ..)
  have I := live_on (ask := []) (lt.trans_le (Nat.pow_le_pow_right (by omega) n32)) sub
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 f))
  refine .ite (fun _ => proved_ends out hR hg idle I (set_lt lt) ..) fun _ => (Ends.each (R := fun _ z => z.2.any < 2 ^ g.profile.n.val) _ fun a k => ?_).bind
    fun cut k => (Ends.demand ?_).bind fun _ _ => .pure (Quiet.live ?_)
  · obtain ⟨u, mu, q⟩ := from_left f (List.mem_reverse.1 k)
    exact (summary_ends out hR q (rising_lt lt (sub.subset (List.mem_map_of_mem mu))) n32 ..).mono fun _ => And.right
  · have all : ∀ z ∈ cut, z.2.named < 2 ^ g.profile.n.val := fun z m => Nat.left_le_or.trans_lt (from_left k m).choose_spec.2
    suffices ∀ U < 2 ^ g.profile.n.val, cut.foldl (· ||| ·.2.named) U < 2 ^ g.profile.n.val from this 0 (Nat.two_pow_pos _)
    clear k
    induction cut with
    | nil => exact fun _ k => k
    | cons a l ih => exact fun U k => ih (fun z m => all z (by simp [m])) _ (Nat.or_lt_two_pow k (all a (by simp)))
  · cases Option.filter .. with
    | none => exact next_quiet
    | some _ => trivial
omit idle in
theorem request_ends (hs : Frazil.Serves t g.profile) {o : items.Order} (ho : o.attempts.val ≤ 128) (U got) :
    Ends (O.request g t o U got) fun y => LiveWork g y.1.work := by
  refine .ite (fun _ => (requests_ends out hg ht hs _ _ ?_ o ho ..).unless'.bind fun made h => .pure ?_) fun _ => by
    rw [pure_bind]; exact .pure next_quiet.live
  · have := (List.length_filter_le (fun b : Bytes => b.length = 64) ((rising U).map got.at)).trans (by simpa using rising_le U)
    rw [sliceOf_val, toVec_val (by simp only [List.length_map]; omega)]
    simpa using this
  · cases made
    exacts [next_quiet.live, h _ rfl]
omit out hg ht idle in
theorem follow_ends {w next y} (h : Followed g w next y) (hw : w.terms = t) (hs : IsSource g w.source)
    (same : ∀ b ∈ O.batches, b.1.source.rid = w.source.rid → b.1.source = w.source)
    (last : (w.stage = .Passed ∨ ∃ v, w.stage = .Sums v) → bytes w.digest.val ≠ zeros 64) : Ends (O.follow g t y next) fun z => LiveWork g z.1.work := by
  obtain ⟨e1, e2, h⟩ := h
  rw [← e1] at h hs same
  refine .ite (fun _ => .pure next_quiet.live) fun _ => ?_
  cases next with
  | Send => exact (Ends.demand ⟨h.1, e2.trans hw⟩).bind fun _ _ => .pure h.2
  | After => exact (Ends.demand ⟨h.1.1, e2.trans hw, h.1.2⟩).bind fun _ _ => .pure h.2
  | Accounts => exact (Ends.demand ⟨h.1.1, hs, h.1.2⟩).bind fun _ _ => .pure h.2
  | End => exact (Ends.demand h).bind fun _ _ => .pure next_quiet.live
  | Done => exact (Ends.demand ⟨h.1.1 ▸ last h.1.2, h.2.1, h.2.2, same⟩).bind fun _ _ => .pure next_quiet.live
/-- **The job in work takes all answers.** -/
theorem go_ends (hs : Frazil.Serves t g.profile) (hR : IsRoster R B) {w U β} (fit : FitWork g t U β w) (live : LiveWork g w)
    (salts : ∀ o V, w = .salts o V → o.attempts.val ≤ 128) (apart : Office.Unclashed { O with work := w }) {got : Got}
    (len : got.length = g.profile.n.val) (small : ∀ a, some a ∈ got → a.length < 2 ^ 40) : Ends (O.go g t B R w got) fun y => LiveWork g y.1.work := by
  have S := out.2.2.2.1
  have D := out.2.2.1
  cases w with
  | none => exact .pure (quiet_of idle).live
  | salts o V => exact request_ends out hg ht hs (salts o V rfl) ..
  | batch y =>
    obtain ⟨next, z, e, k⟩ := watch_goes out hg hR fit.1 live (set_lt (ldiff_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos) O.named)) len small
    refine (Ends.asked e rfl (Q := (· = (.ok next, z)))).bind ?_
    rintro _ rfl
    refine (Ends.rich ⟨next, rfl, rfl⟩ (Q := (· = next))).bind ?_
    rintro _ rfl
    exact follow_ends k fit.2.1 fit.1.source.1 (apart y rfl).1 (apart y rfl).2
  | list c => exact (step_ends idle S ..).mono fun _ => Quiet.live
  | lanes c z => exact summed_ends out hg ht idle ..
  | places c b => exact .pure (placed_quiet idle ..).live
  | dispute c x => exact sketched_ends out hg ht idle hR fit.1 _
  | signs => exact .pure (signedBy_quiet ..).live
  | pair => exact (paired_ends D ..).mono fun _ => Quiet.live
  | trial I a b e =>
    cases a with
    | none => exact proved_ends out hR hg idle live fit.2.1 ..
    | some l =>
      obtain ⟨sub, brief⟩ := fit.2.2.2.2.1 l rfl
      exact answered_ends out hg idle ht hs (fun a m => ⟨rising_lt fit.2.1 (sub.subset (List.mem_map_of_mem m)), brief a m⟩) ..
  | exhibit x => exact (sealed_ends D ..).mono fun _ => Quiet.live

end Refine.FrazilRobust.Proof.Served
