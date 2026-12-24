import Refine.FrazilRobust.Proof.Safe.Served.Search
import Refine.FrazilRobust.Proof.Safe.Served.Relay
import Refine.FrazilRobust.Proof.Safe.Served.Check
/-! # A round of the batch and of the run for u -/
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
open Watching
variable [X : Ext] {aes : Cipher} {g : Group} {w₀ w : Watch}

theorem ends_followed (e : w.source = w₀.source ∧ w.terms = w₀.terms) {a b} (ha : a < 2 ^ g.profile.n.val) (hb : b < 2 ^ g.profile.n.val) :
    Followed g w₀ (ends a b) w := ⟨e.1, e.2, Nat.or_lt_two_pow (set_lt ha) (set_lt hb)⟩
omit X in
theorem all_lt (h : IsSource g w.source) : ∀ j ∈ all w, j < g.profile.n.val := fun _ m => rising_lt h.crew.1 m
omit X in
theorem zip_lt (h : IsSource g w.source) {α : Type} (l : List α) (f) : setOf ((((all w).zip l).filter f).map (·.1)) < 2 ^ g.profile.n.val :=
  setOf_lt fun _ m => by obtain ⟨x, k, rfl⟩ := List.mem_map.1 m; exact all_lt h _ (List.of_mem_zip (List.mem_filter.1 k).1).1
omit X in
/-- The replies of a round, one for each preparer. -/
theorem bodies_of {P x m y} {l : Strings} {s : items.Source} (h : FirmOk P) (S : Stepped P x m (l.val.map (bytes ·.val)) y)
    (e : P.parties.preparers = s.birth.preparers) (hs : (P.steps.val.map Batch.size).sum < 2 ^ 30) : Bodies (crew s) l := by
  have len : l.val.length = card (crew s) := by
    rw [← List.length_map (bytes ·.val), S.replies.1, SeedEngineFirm.Proof.Desk.ranks_card h, preparers, e]; exact (Batch.Proof.listed_length _).symm
  refine ⟨.inr len.ge, ?_⟩
  rw [List.length_flatten]
  refine (List.sum_le_card_nsmul _ (2 ^ 30 + 2 ^ 18) fun n k => ?_).trans_lt (by have := rising_le (crew s); simp [card] at len ⊢; omega)
  obtain ⟨b, mb, rfl⟩ := List.mem_map.1 k
  have := S.replies.2 b mb
  omega
variable (O : Outside aes) (hg : FirmGroup g) {v : Watch} (fit : IsSource g v.source ∧ Valid v.terms ∧ Frazil.Serves v.terms g.profile)
  (e₀ : v.source = w₀.source ∧ v.terms = w₀.terms)
include O hg fit e₀
theorem batch_passes {r L locked} (sh : Shaped v.source L) (live : LiveWatch g { v with stage := .Batch r L locked }) (messages) :
    Passes (inBatch' g r L locked messages) v (Followed g w₀) := by
  have W := O.1.words
  obtain ⟨hu, ht, hs⟩ := fit
  obtain ⟨x, B, K, F, lock⟩ := live
  have n : r.plan.terms.n = g.profile.n := B.ok.2.2.1 ▸ hs.1
  have zero := Nat.two_pow_pos g.profile.n.val
  refine .get ?_
  extract_lets s len bad whole w
  have e : w.source = v.source ∧ w.terms = v.terms := by unfold w; split <;> exact ⟨rfl, rfl⟩
  have hb : bad < 2 ^ g.profile.n.val := by unfold bad; split; exacts [zip_lt hu .., zero]
  clear_value w bad
  refine .inside (.ask (firm_spec W B.ok.1 K F _)) ?_
  rintro ⟨_ | _ | _ | _, c⟩ T
  rotate_left
  · exact .pure (ends_followed e₀ (Nat.or_lt_two_pow (n ▸ T) hb) zero)
  · exact T.elim
  · exact .pure (by split; exacts [ends_followed e₀ hb zero, ⟨e₀.1, e₀.2, zero⟩])
  rename_i replies
  obtain ⟨ep, y, K', S⟩ := T
  generalize List.map _ _ = m at S
  rw [← ep] at B K' S lock
  dsimp only at B K' S lock ⊢
  have h := B.ok.1
  have e' : w.source = w₀.source ∧ w.terms = w₀.terms := ⟨e.1.trans e₀.1, e.2.trans e₀.2⟩
  have lv : c.desk.views.val.length = y.views.length := by simpa using congrArg List.length K'.desk.1
  have bodies := bodies_of h S B.ok.2.2.2.1 B.sizes.2
  have asks : Asks g 2#u8 w.source.birth.preparers.val replies := e.1 ▸ ⟨by simp, by simp [Answered], hu.crew.1, bodies⟩
  obtain ⟨k, ek, -, -, ec, -⟩ := (h.batch B.ok.2.1).tally
  have two := (SeedEngineFirm.Proof.Bridge.batch_tally h B.ok.2.1).2.2.1
  have there := all_there h S.filled B.replies
  refine .ite (fun _ => .pure (ends_followed e₀ hb zero)) fun _ =>
    .inside (.ask ((SeedEngineFirm.Proof.desksServe_holds W _ c y h K').2.1)) ?_
  rintro _ rfl
  refine .ite (fun f => ?_) fun _ => .ite (fun _ => .becomes (.pure ⟨e'.1, e'.2, asks, y, e.1 ▸ e.2 ▸ B, K', S.filled, fun q => ?_⟩)) fun q => ?_
  · have go {A} (N : Search.new c g.setup ⦃ z => z.1.plan = c.plan ∧ Nexts c.plan z.1 A z.2 ⦄) : Passes (do
        let z ← inside (ask (Search.new c g.setup))
        becomes w
        searching z.1 A z.2 0#u32 (vec [(2#u8, replies)])) v (Followed g w₀) :=
      .inside (.ask N) fun z k => .becomes (searching_passes O (e.1 ▸ e.2 ▸ ⟨hu, hs⟩) e' (e.1 ▸ e.2 ▸ B) k.1 k.2
        (by rw [toVec_val (l := [_]) (by simp), e.1]; exact ⟨le_rfl, by simpa using bodies⟩) zero)
    rcases S.passed _ f with ⟨-, one, el, lm, sz⟩ | ⟨em, R⟩
    · refine .inside (.demand (.inl (lv.trans one))) fun _ _ => ?_
      obtain ⟨a, ea, q⟩ := List.map_eq_singleton_iff.1 (K'.desk.2.1.trans el)
      exact go (join_spec O h _ (K'.desk.2.2.2.1.trans f) B.ok.2.1 ea
        (by rw [← SeedEngineFirm.Proof.Desk.ranks_card h, ← lm, ← q, List.length_map])
        fun b k => by have := sz _ (q ▸ List.mem_map_of_mem k); simp at this; omega)
    · have last := reveal_last h ek ec R
      have all := there (by omega)
      refine .inside (.demand (.inr (replied_of K'.engine.publics B all).1)) fun _ _ => ?_
      rw [last] at em R
      simp only [lv, show y.views.length ≠ 1 by omega, if_false]
      exact go (new_spec O B sh hg hu K' S.filled (by omega) f em R all _)
  · obtain ⟨a, b⟩ := of_decide_eq_true q
    rcases S.passed _ a with ⟨-, one, -⟩ | ⟨-, R⟩
    · omega
    · have := reveal_last h ek ec R; omega
  have R := replied_of K'.engine.publics B (there ((lock (by simpa using q)).trans_le S.views.1))
  refine .inside (.demand ⟨R.1, fun y _ => R.2 y⟩) fun _ _ => .ite (fun _ => .bind (P := fun a t => a = .Passed ∧ t = v) (.pure ⟨rfl, rfl⟩) ?_) fun z => ?_
  · rintro _ _ ⟨rfl, rfl⟩
    exact .becomes (.pure ⟨e'.1, e'.2, asks, trivial⟩)
  obtain ⟨Q, G, eq, B'⟩ := opened W hg ht hs hu (Nat.pos_of_ne_zero (e.1 ▸ z))
  refine .inside (P := (· = .Ok (Q, G))) (.ask (by rw [e.2, eq]; simp)) ?_
  rintro _ rfl
  refine .bind (P := fun a t => t = v ∧ ∃ r x, a = .Run r Q ∧ r.plan = G ∧ SeedEngineFirm.Keeps G r x ∧ Filled G x) (.map (.last (.ask
    (spec_mono (((SeedEngineFirm.Proof.desksStart_holds W G B'.ok.1).1 _).2 B'.ok.2.1) fun r k =>
      ⟨rfl, r, _, rfl, k.engine.plan, k, filled_new _ (by simp [B'.ok.2.1])⟩)))) ?_
  rintro _ _ ⟨rfl, r, x, rfl, rfl, k, f⟩
  exact .becomes (.pure ⟨e'.1, e'.2, asks, x, e.1 ▸ e.2 ▸ B', e.1 ▸ e.2 ▸ eq, k, f⟩)
theorem run_passes {r Q} (size : (audited v).length ≤ min 8 (count v - 1)) (texts : (owned v.described.val).flatten.length < 2 ^ 24)
    (live : LiveWatch g { v with stage := .Run r Q }) (messages) : Passes (inRun' r Q messages) v (Followed g w₀) := by
  have W := O.1.words
  have drawn : ∃ a, drawnAt r v = some { v with audited := a } := by
    unfold drawnAt
    split
    swap; · exact ⟨_, rfl⟩
    have : count v ≤ 128 := fit.1.body.1.1
    obtain ⟨S, e⟩ : ∃ S, audit' (prf (bytes v.coins.val.val) "frazil-robust/audited" (bytes v.source.rid.val)) (count v) (audited v).length = some S := by
      by_cases z : (audited v).length = 0
      · rw [z, audit', dif_pos ⟨0, by simp⟩]; exact ⟨_, rfl⟩
      · exact Option.isSome_iff_exists.1 (O.2.2.2.2 _ _ _ _ (by omega) (by omega) (by omega))
    exact ⟨_, by rw [e]; rfl⟩
  obtain ⟨a, ea⟩ := drawn
  refine .get ?_
  rw [ea, rich_some]
  refine .inside (P := (· = { v with audited := a })) (.pure rfl) ?_
  rintro u eu
  replace fit : IsSource g u.source ∧ Valid u.terms ∧ Frazil.Serves u.terms g.profile := eu ▸ fit
  replace e₀ : u.source = w₀.source ∧ u.terms = w₀.terms := eu ▸ e₀
  replace texts : (owned u.described.val).flatten.length < 2 ^ 24 := eu ▸ texts
  replace live : LiveWatch g { u with stage := .Run r Q } := eu ▸ live
  refine .becomes ?_
  clear eu ea a size
  rename' u => v
  obtain ⟨hu, ht, hs⟩ := fit
  obtain ⟨x, B, eq, K, F⟩ := live
  have n : r.plan.terms.n = g.profile.n := B.ok.2.2.1 ▸ hs.1
  have zero := Nat.two_pow_pos g.profile.n.val
  extract_lets s m
  refine .inside (P := fun z => ∃ x l, Took r.plan x l z.1 z.2) (.ask ?_) ?_
  · split
    · exact spec_mono (with_spec W B.ok.1 K F _ _ (by
        have : count v ≤ 128 := hu.body.1.1
        exact (sliceOf_val _ ▸ bytesOf_le _).trans (by simp [setBytes]; omega))) fun _ k => ⟨_, _, k⟩
    · exact spec_mono (firm_spec W B.ok.1 K F _) fun _ k => ⟨_, _, k⟩
  rintro ⟨_ | f, c⟩ ⟨x, l, T⟩
  swap
  · exact .pure ⟨e₀.1, e₀.2, by cases f <;> simp only [Took, n] at T <;> simp [endOf, T]⟩
  rename_i replies
  obtain ⟨ep, y, K', S⟩ := T
  rw [← ep] at B K' S eq
  dsimp only at B K' S eq ⊢
  have h := B.ok.1
  have lv : c.desk.views.val.length = y.views.length := by simpa using congrArg List.length K'.desk.1
  have bodies := bodies_of h S B.ok.2.2.2.1 B.sizes.2.2.2.1
  have asks : Asks g 2#u8 v.source.birth.preparers.val replies := ⟨by simp, by simp [Answered], hu.crew.1, bodies⟩
  obtain ⟨k, ek, ec⟩ := B.check.2
  have there (b) (q : y.passed = some b) : ∀ u < c.plan.publics.val.length, (y.publics u).There := all_there h S.filled B.replies.1 (by
    rcases S.passed _ q with ⟨run, -⟩ | ⟨-, R⟩
    · cases run.symm.trans B.ok.2.1
    · have := reveal_last h ek ec R; have := S.views.2.1; omega)
  refine .inside (.ask ((SeedEngineFirm.Proof.desksServe_holds W _ c y h K').2.1)) ?_
  rintro _ rfl
  refine .ite (fun f => .ending (check_ends O hg ht hs hu eq h K' (fun u hu => ⟨there _ f u hu, S.filled.values u⟩) (by simp) _)
    (fun _ => .pure (ends_followed e₀ zero zero)) fun z k => .pure ⟨e₀.1, e₀.2, ⟨?_, e₀.1 ▸ rfl, fun a m => ?_⟩, k.2⟩) fun _ => .ite
    (fun f => .inside (.demand ⟨List.ne_nil_of_length_pos (lv ▸ S.views.2.1), fun a m => ?_⟩) fun _ _ => .becomes (.pure ⟨e₀.1, e₀.2, asks, trivial⟩))
    fun _ => .becomes (.pure ⟨e₀.1, e₀.2, asks, y, B, eq, K', S.filled⟩)
  · rw [toVec_val (l := [_]) (by simp), ← e₀.1]; exact ⟨le_rfl, by simpa using bodies⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> refine (bytesOf_le _).trans_lt ?_
    exacts [by simp, k.1.trans (by norm_num), texts]
  · have q := (B.rows a m).2.2.2
    exact wide_of K'.engine.publics q (there _ f _ q.1)

end Refine.FrazilRobust.Proof.Served
