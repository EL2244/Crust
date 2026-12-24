import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.Frazil.Witness.Keys
import Refine.FrazilRobust.Proof.Safe.Served.Shadows
import Refine.FrazilRobust.Proof.Safe.Served.Check
import Refine.FrazilRobust.Proof.Safe.Served.Tails
import Refine.FrazilRobust.Proof.Safe.Served.Quiet
import Refine.FrazilRobust.Proof.Watch
/-! # Accounts return -/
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
open seed_engine.firm.account.prover (Account)
variable [X : Ext] {aes : Cipher} {g : Group} {t : Terms} {B : Board} {R : seed_engine.firm.claims.Roster} {O : Office} {j : ℕ}

/-! ## Summaries -/
omit X in
/-- What the answers to an account read. -/
def Brief (a : Account) : Prop := 4627 ≤ a.tail.val.length ∧ a.tail.val.length < 2 ^ 24 ∧ a.rings.val ≠ [] ∧ a.rings.val.Sublist accountRings
omit X in
theorem none_lt {n} : ({} : Blamed).any < 2 ^ n := Nat.two_pow_pos n
omit X in
theorem join_lt {a b : Blamed} {n} (h : a.any < 2 ^ n) (k : b.any < 2 ^ n) : (a.join b).any < 2 ^ n := by
  have l {u v : ℕ} (h : u ||| v < 2 ^ n) : u < 2 ^ n ∧ v < 2 ^ n := ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (l h).1 (l k).1) (Nat.or_lt_two_pow (l h).2 (l k).2)
variable (out : Outside aes) (hR : IsRoster R B)
include out hR
theorem summary_ends {n rows} (h : Shadowed t j rows) (hj : j < n) (hn : n ≤ 32) (I x) :
    Ends (Office.summary g R I rows x) fun z => (∀ a ∈ z.1, a.j.val = j ∧ Brief a) ∧ z.2.any < 2 ^ n := by
  obtain ⟨p, hp, room, rfl, -⟩ := h
  obtain ⟨key, -⟩ := SeedEngine.Witness.fits _ room.1 0#usize (by have := room.1.2.1; simp; omega)
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (SeedEngineFirm.Proof.total_holds (coined out.2.2.1) aes B key (bytes g.kid.val)
    (bytes (sliceOf I.case).val) (bytes (sliceOf (bytesOf x)).val) p p).2.1
  have k := summarized_facts out.1.words hp room e
  have one : (Build.set (2 ^ p.j)).val < 2 ^ n := (Nat.mod_le ..).trans_lt (Nat.pow_lt_pow_right (by omega) hj)
  refine (Ends.ask ((SeedEngineFirm.Proof.summaries_holds out.1.words R B g.kid _ _ hR).1 rows p y hp room (by omega) e)).bind fun z hz => ?_
  rcases z with a | f <;> rcases y with f' | v <;> try exact hz.elim
  · subst hz
    refine .pure ⟨fun _ m => ?_, none_lt⟩
    cases m
    simpa [accountIn, Brief] using k
  · subst hz
    rcases k with rfl | rfl | rfl
    exacts [.pure ⟨nofun, none_lt⟩, .pure ⟨nofun, by simpa [Blamed.any] using one⟩, .pure ⟨nofun, by simpa [Blamed.any] using one⟩]
omit out hR in
/-- The state of a call for accounts, when the provers d have been taken from the end of all. -/
def Taken (all d : List ℕ) (I : Inquiry) (l : List Account) : Prop := match I.run with
  | none => ∃ t m, List.Forall₂ (Shadowed t) m I.shadows.val ∧ (m ++ l.map (·.j.val)).Sublist all
  | some x => Checking d.length x.2 ∧ (l.map (·.j.val)).Sublist d.reverse
omit out hR in
theorem Taken.sub {all I l} (h : Taken all all.reverse I l) : (l.map (·.j.val)).Sublist all := by
  unfold Taken at h
  split at h
  · exact (List.sublist_append_right ..).trans h.choose_spec.choose_spec.2
  · simpa using h.2
omit hR in
theorem last_ends (hg : FirmGroup g) {all d I l} (h : Taken all d I l) (hd : d.length < 32) (hj : j < 32) (m : j ∈ all) :
    Ends (ask (Inquiry.last I (word j))) fun y => Taken all (d ++ [j]) y.2 l ∧ ∀ rows, y.1 = .Ok rows →
      ∃ t, ∃ k ∈ all, Shadowed t k rows ∧ ∀ a : Account, a.j.val = k → Taken all (d ++ [j]) y.2 (a :: l) := by
  rw [(watches_holds aes out.1 g hg).2.1]
  unfold Taken at h
  split at h <;> rename_i e <;> simp only [e]
  · obtain ⟨t, u, hu, sub⟩ := h
    have lt : I.shadows.val.dropLast.length ≤ Usize.max := (List.dropLast_sublist _).length_le.trans I.shadows.property
    have cut : List.Forall₂ (Shadowed t) u.dropLast (vec I.shadows.val.dropLast).val := by
      rw [toVec_le lt, List.dropLast_eq_take, List.dropLast_eq_take, hu.length_eq]; exact List.forall₂_take _ hu
    refine .asked rfl ⟨⟨t, _, cut, ((List.dropLast_sublist _).append_right _).trans sub⟩, fun rows c => ?_⟩
    rcases List.eq_nil_or_concat' u with rfl | ⟨u, k, rfl⟩
    · rw [List.forall₂_nil_left_iff.1 hu] at c; cases c
    obtain ⟨r, s, q, -, es⟩ := List.forall₂_cons_left_iff.1 (List.reverse_concat ▸ List.rel_reverse hu)
    rw [← List.head?_reverse, es] at c
    cases c
    exact ⟨t, k, sub.subset (by simp), q, fun a c => ⟨t, _, cut, by simpa [c] using sub⟩⟩
  · obtain ⟨x, ex, a, b⟩ := spec_imp_exists (rows_spec out h.1 (by omega) hj _)
    refine .asked (b := (x.1, { I with run := some (_, x.2) })) (by rw [ex]; exact bind_tc_ok ..)
      ⟨⟨by simpa using b, h.2.trans (by simp)⟩, fun rows c => ⟨_, j, m, a rows c, fun _ c => ?_⟩⟩
    exact ⟨by simpa using b, by simpa [c] using h.2⟩
variable (hg : FirmGroup g) (idle : O.work = .none)
include hg idle
theorem proved_ends {I} (h : LiveInquiry I) (hI : I.provers.val < 2 ^ g.profile.n.val) (e got) :
    Ends (O.proved g t R I e got) fun y => LiveWork g y.1.work := by
  have n32 : g.profile.n.val ≤ 32 := by have := hg.row.numbers; omega
  refine .ite (fun _ => (judged_ends (by exact idle) out.2.2.2.1 out.2.2.1 ..).mono fun _ => Quiet.live) fun _ => ?_
  refine (Ends.fold (fun d s => s.2.2.any < 2 ^ g.profile.n.val ∧ (∀ a ∈ s.2.1, Brief a) ∧ Taken (rising I.provers.val) d s.1 s.2.1) _
    ⟨none_lt, by simp, ?_⟩ fun d j r s ed k => ?_).bind fun x ⟨k1, k2, k3⟩ => (Ends.demand ⟨k1, k3.sub, k2⟩).bind fun _ _ => ?_
  · unfold LiveInquiry at h
    unfold Taken
    generalize I.run = o at h
    cases o <;> simpa using h
  · have m : j ∈ rising I.provers.val := List.mem_reverse.1 (ed ▸ by simp)
    have := congrArg List.length ed
    have := rising_le I.provers.val
    simp only [List.length_reverse, List.length_append, List.length_cons] at *
    refine (last_ends out hg k.2.2 (by omega) (rising_32 m) m).bind fun y ⟨y1, y2⟩ => ?_
    split
    · rw [pure_bind]
      exact .pure ⟨join_lt k.1 (by simpa [Blamed.any] using Nat.pow_lt_pow_right (by omega) (rising_lt hI m)), k.2.1, y1⟩
    · obtain ⟨_, u, mu, q, w⟩ := y2 _ ‹_›
      refine (summary_ends out hR q (rising_lt hI mu) n32 ..).bind fun z c => .pure ⟨join_lt k.1 c.2, ?_⟩
      rcases z with ⟨_ | a, _⟩
      exacts [⟨k.2.1, y1⟩, ⟨List.forall_mem_cons.2 ⟨(c.1 a rfl).2, k.2.1⟩, w a (c.1 a rfl).1⟩]
    · rw [pure_bind]
      exact .pure ⟨join_lt k.1 none_lt, k.2.1, y1⟩
  · exact .ite (fun _ => (judged_ends (by exact idle) out.2.2.2.1 out.2.2.1 ..).mono fun _ => Quiet.live) fun _ => .pure trivial
omit hR in
theorem answered_ends (ht : Valid t) (hs : Frazil.Serves t g.profile) {l : List Account} (h : ∀ a ∈ l, a.j.val < g.profile.n.val ∧ Brief a)
    (I b e got) : Ends (O.answered g t I l b e got) fun y => LiveWork g y.1.work := by
  have n := hg.row.numbers
  refine (Ends.fold (fun _ s => s.1.work = .none ∧ s.2.1 < 2 ^ g.profile.n.val) _ ⟨idle, Nat.two_pow_pos _⟩ fun d a r s ed k => ?_).bind
    fun x k => (Ends.demand k.2).bind fun _ _ => (judged_ends k.1 out.2.2.2.1 out.2.2.1 ..).mono fun _ => Quiet.live
  obtain ⟨a1, -, -, a2, a3⟩ := h a (List.mem_reverse.1 (ed ▸ by simp))
  rw [← hs.1] at a1
  refine (Ends.ask (SeedEngineFirm.Proof.decides_holds out.1.words t a _ ht (by rw [hs.1, hs.2.1]; omega) a1 a2 a3)).bind fun x c => .pure ⟨k.1, ?_⟩
  exact Nat.or_lt_two_pow k.2 (hs.1 ▸ (congrArg Prod.snd c).trans_lt (decided_lt a1))

end Refine.FrazilRobust.Proof.Served
