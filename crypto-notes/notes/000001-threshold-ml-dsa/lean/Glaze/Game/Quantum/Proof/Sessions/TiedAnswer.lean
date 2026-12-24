import Glaze.Game.Quantum.Proof.Sessions.TiedAnswerMasks
/-! # Answer keeps the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {ct ct' : Dig}

theorem shown_iff (z : Sess.Pools Γ) (id x) : Sess.Shown z id x ↔ pv z (id, x) ≠ none := by
  unfold Sess.Shown pv; cases z id <;> simp
/-- A response short of its masks. -/
def unmasked (V : Vault Γ) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (c : Chal) : Response :=
  modq ((V.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (V.key.share S i)
/-- The signed sum of masks. -/
def maskTotal (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (a : Party Γ.ρ → Response) : Response := ∑ l ∈ S.erase i, if i < l then a l else -a l
theorem left_respond (F : Ctx Γ) (i id S n ct c os) (u : LSt Γ) : leftOp F i (.respond id S n ct c os) u =
    (lawWith (deskLaw F) (forMembers (S.erase i) 0 fun l => if l ∈ F.U.1 then desk (.look (.mask ((u.1.vault i).pair l) ct n))
      else desk (.pair i l ct n)) u.2).map fun r => (unmasked (u.1.vault i) i id S n c + maskTotal i S r.1, u.1, r.2) := by
  simp only [leftOp, leftIn, under, parties, masks, bind_pure_comp, lawWith_map, PMF.map_comp]; rfl
theorem right_respond (F : Ctx Γ) (i id S n ct c os) (v : RSt Γ) : rightOp F i (.respond id S n ct c os) v =
    (lawWith (ro Ora.law) (forMembers (M := Prog (Ora Γ) Ora.Ans) (S.erase i) 0 fun l => call (Ora.mask ((v.1.1.vault i).pair l) ct n))
      v.2).map fun r => (unmasked (v.1.1.vault i) i id S n c + maskTotal i S r.1, v.1, r.2) := by
  have e : masks (fun l => ora (.mask ((v.1.1.vault i).pair l) ct n)) S i =
      (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask ((v.1.1.vault i).pair l) ct n)) S i).via ora := by
    simp only [masks, forMembers, via_bind, via_each, via_ite, via_call, via_pure]
  simp only [rightOp, rightIn, under, watched, Sess.real, operate, e, bind_pure_comp, serve_map, lawWith_map, Sess.linked_ora, PMF.map_comp]
  simp only [masks, bind_pure_comp, lawWith_map, PMF.map_comp]
  congr 1; funext r; simp only [comp_apply, update_eq_self]; rfl
theorem maskTotal_swap {i : Party Γ.ρ} {S U : Finset (Party Γ.ρ)} {a a' m m' : Party Γ.ρ → Response}
    (off : ∀ l ∈ S.erase i, l ∉ U → a l = a' l) (inU : ∀ l ∈ (S ∩ U).erase i, m l = a l ∧ m' l = a' l) (x : Response) :
    x + maskTotal i S a' - maskTotal i (S ∩ U) m' + maskTotal i (S ∩ U) m = x + maskTotal i S a := by
  have e : maskTotal i (S ∩ U) a - maskTotal i (S ∩ U) a' = maskTotal i S a - maskTotal i S a' := by
    simp only [maskTotal, ← sum_sub_distrib]
    refine sum_subset (erase_subset_erase _ inter_subset_left) fun l hl k => ?_
    rw [off l hl fun j => k (mem_erase.2 ⟨ne_of_mem_erase hl, mem_inter.2 ⟨mem_of_mem_erase hl, j⟩⟩), sub_self]
  have e1 : maskTotal i (S ∩ U) m = maskTotal i (S ∩ U) a := sum_congr rfl fun l hl => by rw [(inU l hl).1]
  have e2 : maskTotal i (S ∩ U) m' = maskTotal i (S ∩ U) a' := sum_congr rfl fun l hl => by rw [(inU l hl).2]
  rw [e1, e2, eq_add_of_sub_eq e]; abel
/-- Answer uses a proved block up, whatever the check says. -/
theorem answer_used (G : (x : Op Γ) → x.Ans) (k i run id b) {l : Ledger Γ} {p ct n c os} (hp : l.pools id = some p)
    (st : p.stage b = .proved ct n c os) : ∀ e ∈ (fixed G (control k i run (.inr (.answer id b)) l)).support, e.2 = l.staged id p b .used := by
  refine mem_fixed (ok := fun _ => True) ?_ G
  simp only [control, hp, st]
  exact (Runs.all _).bind fun _ _ => Runs.ite (fun _ => (Runs.all _).bind fun _ _ => rfl) fun _ => rfl
/-- The translator's part after a response. -/
theorem Good.after_answer (H : Good F N led u v) {i id b p k c os} (run) (hp : (N.ledger i).pools id = some p) (st : p.stage b = .proved ct k c os)
    (tw : N.twin (id, b, i) = some (ct, ct')) {a a' : Party Γ.ρ → Response}
    (at' : ∀ l ∈ p.set.erase i, MaskAt F i ct ct' (number b k) v.2 l (a l) (a' l)) (x : Response) :
    ∀ y ∈ (lawWith (side F) (N.after F.U.1 i run (.answer id b) (.answer id b) (.response (x + maskTotal i p.set a'))) v).support,
      y.2.1.2.stop ≠ none ∨ y.1 = (.response (x + maskTotal i p.set a), N) ∧ Good F N led u y.2 := by
  intro y hy
  have hs : N.stage i id b = some (p, .proved ct k c os) := by simp only [Notes.stage, hp, Option.map_some, st]
  have sub {l} (hl : l ∈ (p.set ∩ F.U.1).erase i) : l ∈ p.set.erase i ∧ l ∈ F.U.1 :=
    ⟨erase_subset_erase _ inter_subset_left hl, (mem_inter.1 (mem_of_mem_erase hl)).2⟩
  have key {l} (hl : l ∈ (p.set ∩ F.U.1).erase i) : N.pair l i = F.K (min i l) (max i l) := by
    rw [H.pair l (sub hl).2, min_comm, max_comm]
  have inU {l} (hl : l ∈ (p.set ∩ F.U.1).erase i) := (if_pos (sub hl).2).mp (at' l (sub hl).1)
  have own (w : RSt Γ) : lawWith (side F) (forMembers ((p.set ∩ F.U.1).erase i) 0 fun l => mine (.mask (N.pair l i) ct (number b k))) w =
      .pure (fun l => if l ∈ (p.set ∩ F.U.1).erase i then F.M (.mask (N.pair l i) ct (number b k)) else 0, w) :=
    Sess.lawWith_each_pure fun l => by split_ifs; exacts [side_mine .., rfl]
  simp only [Notes.after, hs, tw, Game.masks] at hy
  obtain ⟨r₀, hr₀, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨r, hr, hr₀⟩ := mem_lawWith_seq.1 hr₀
  obtain rfl := mem_lawWith_pure.1 hr₀
  obtain ⟨s₀, hs₀, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨s, hs, hs₀⟩ := mem_lawWith_seq.1 hs₀
  obtain rfl := mem_lawWith_pure.1 hs₀
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((own r.2) ▸ hs)
  rw [mem_lawWith_pure.1 hy]
  refine (H.remask _ (N.pair · i) _ a' (fun l hl => by rw [key hl]; exact (inU hl).2) r hr).imp_right fun h => ⟨?_, h.1⟩
  refine congrArg (fun z => (Said.response z, N)) (maskTotal_swap (fun l hl k => (if_neg k).mp (at' l hl)) (fun l hl => ⟨?_, h.2 l hl⟩) x)
  exact (if_pos hl).trans (by rw [key hl]; exact (inU hl).1.symm)

theorem stepOk_answer (F : Ctx Γ) (id b) : StepOk F (.answer id b) := by
  intro N led u v i run H r hr
  by_cases c : ∃ p ct k c os, (N.ledger i).pools id = some p ∧ p.stage b = .proved ct k c os
  swap
  · have no : ∀ p ∈ (N.ledger i).pools id, ∀ ct n c os, p.stage b ≠ .proved ct n c os := fun p hp ct n ch os e => c ⟨p, ct, n, ch, os, hp, e⟩
    have no' : ∀ p ∈ (led i).pools id, ∀ ct n c os, p.stage b ≠ .proved ct n c os := fun q hq ct n ch os e => by
      rcases hp : (N.ledger i).pools id with _ | p
      · cases ((H.ledger i).absent id hp).1.symm.trans hq
      · obtain ⟨stage, e1, e2⟩ := (H.ledger i).held id p hp
        cases e1.symm.trans hq
        have := e2 b
        rw [show stage b = _ from e] at this
        generalize hs : p.stage b = s at this
        cases this; exact no p hp _ _ _ _ hs
    have e : N.before F.U.1 i run (.answer id b) = pure (some (.answer id b), N) := by
      simp only [Notes.before]
      split
      · rename_i p _ _ _ _ _ hs _
        obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hs
        cases (Prod.mk.inj e).1; exact absurd (Prod.mk.inj e).2 (no _ hq _ _ _ _)
      · rfl
    rw [e] at hr; rw [mem_lawWith_pure.1 hr]
    refine .inr ⟨fun _ => H, fun _ => ?_⟩
    dsimp only
    rw [Sess.answer_refused _ _ _ _ _ no, Sess.answer_refused _ _ _ _ _ no']
    refine Coupled.pure (.inr fun y hy => .inr ?_)
    rw [(mem_lawWith_pure (a := (Said.refused, N))).1 hy]
    refine ⟨rfl, fun e he => ?_, H.same i⟩
    rw [Sess.answer_refused _ _ _ _ _ no, fixed_pure, PMF.mem_support_pure_iff] at he; rw [he]
  obtain ⟨p, ct, k, c, os, hp, st⟩ := c
  obtain ⟨stage, hp', rel⟩ := (H.ledger i).held id p hp
  obtain ⟨ct', tw, st'⟩ : ∃ ct', N.twin (id, b, i) = some (ct, ct') ∧ stage b = .proved ct' k c os := by
    have := rel b
    rw [st] at this
    generalize stage b = s at this
    cases this; exact ⟨_, ‹_›, rfl⟩
  have T : Tw N.twin ct ct' := ⟨_, tw⟩
  have hs : N.stage i id b = some (p, .proved ct k c os) := by simp only [Notes.stage, hp, Option.map_some, st]
  simp only [Notes.before, hs, tw] at hr
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨G, again⟩ := H.again_all T p.set id (number b k) c os w hw
  rw [mem_lawWith_pure.1 hr]
  refine .inr ⟨fun _ => G, fun hi => ?_⟩
  dsimp only
  rw [Sess.answer_run (z := u.1.pools) (fun id x => by simp only [shown_iff]; exact left_check F i id x u) _ _ _ _ _ hp st,
    Sess.answer_run (z := w.2.1.1.pools) (fun id x => by simp only [shown_iff]; exact right_check F i id x w.2) _ _ _ _ _ hp' st']
  have same : (∀ l ∈ p.set.erase i, Sess.Shown u.1.pools id (number b k, l, ct, c, os l)) ↔
      ∀ l ∈ p.set.erase i, Sess.Shown w.2.1.1.pools id (number b k, l, ct', c, os l) := forall₂_congr fun l hl => by
    rw [shown_iff, shown_iff]; exact G.verdict T fun h => again l (mem_inter.2 ⟨mem_of_mem_erase hl, h⟩)
  simp only [← same]
  split_ifs
  · have key : (u.1.vault i).pair = fun l => F.K (min i l) (max i l) := by rw [G.vault]; exact G.keys i
    rw [left_respond, right_respond, PMF.map_comp, PMF.map_comp, key, G.keys]
    refine Coupled.map ((mask_loop G T hi p.set (number b k)).mono (fun y y' h => .inr fun z hz => ?_) le_rfl le_rfl)
    refine (h.1.after_answer run hp st tw h.2 _ z hz).imp_right fun e => ⟨?_, answer_used _ _ _ _ _ _ hp st, ?_⟩
    · rw [e.1, G.vault]; rfl
    · rw [e.1]; exact e.2.restage hp hp' .used
  · refine Coupled.pure (.inr fun y hy => .inr ?_)
    rw [(mem_lawWith_pure (a := (Said.refused, N))).1 hy]
    exact ⟨rfl, answer_used _ _ _ _ _ _ hp st, G.restage hp hp' .used⟩

end Glaze.Game.Quantum.Sessions.Pairing
