import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Proof.Honest.Desk
import Refine.SeedEngineFirm.Proof.Honest.Rows.Kept
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeLogs
/-! # The coordinator holds the messages, replies and records of a party of a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Joins
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step)
open Refine.SeedEngineFirm.Proof.Safe (Good now_eq online_of)
open Refine.SeedEngineFirm.Proof.Desk (keptOf bodyOf firstOf)
open Refine.SeedEngineFirm.Honest.Pair (seen entered InRound loop_keeps)
variable {aes : Cipher} {k : keys.Keys} {x y : Member} {P : Plan} {D D' : Desk} {m replies : List Bytes} {out : Bytes} {r : ℕ}

/-! ## A round adds its message to the own log -/
theorem prepare_log {a} (e : x.prepare = .ok a) : a.2.sent = x.sent := by
  unfold Member.prepare at e
  obtain ⟨b, -, e⟩ := halts_bind.1 e
  dsimp only at e
  split at e
  · rw [← halts_pure.1 e]
  obtain ⟨z, e2, e⟩ := halts_bind.1 e
  obtain ⟨m, -, e⟩ := halts_bind.1 e
  rw [← halts_pure.1 e]
  exact loop_keeps (·.sent = x.sent) (fun _ _ _ e i => loop_keeps (·.sent = x.sent) (fun _ _ _ e i => by rw [weigh_keeps e]; exact i) _ e i) _ e2 rfl
theorem tail_log {w a} (e : x.tail aes k r w = .ok a) : a.2.sent = x.sent := by
  simp only [Member.tail] at e
  obtain ⟨b, e1, e⟩ := halts_bind.1 e
  have : b.2.sent = x.sent := by
    cases q : commitIn x.plan r <;> rw [q] at e1
    · rw [← halts_pure.1 e1]
    · obtain ⟨s, e2, e1⟩ := halts_bind.1 e1
      rw [← halts_pure.1 e1]
      exact congrArg (·.sent) (sums_keeps e2)
  rw [← halts_pure.1 e]
  split
  exacts [(congrArg (·.sent) reveal_keeps).trans this, this]
theorem round_log (e : x.round aes k = .ok (.ok out, y)) : y.sent = x.sent ++ [out] := by
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases e
  rw [ite_bind] at e
  obtain ⟨⟨_ | u, a⟩, e1, e⟩ := halts_bind.1 e
  · cases e
  obtain ⟨⟨_ | vec, b⟩, e2, e⟩ := halts_bind.1 e
  · cases e
  obtain ⟨⟨_ | rest, c⟩, e3, e⟩ := halts_bind.1 e
  · cases e
  have a1 : a.sent = x.sent := by
    split at e1
    exacts [by rw [← (Prod.mk.inj (halts_pure.1 e1)).2], prepare_log e1]
  have a2 : b.sent = a.sent := by obtain ⟨-, -, _, _, q⟩ := Rows.vectors_run e2; rw [q]
  have := congrArg (· ++ [vec ++ rest]) ((tail_log e3).trans (a2.trans a1))
  obtain ⟨eo, ez⟩ := Prod.mk.inj (halts_pure.1 e)
  rw [← ez, ← Except.ok.inj eo]
  split
  · rcases Rows.close_eq _ with q | q <;> rw [q] <;> exact this
  · exact this

/-! ## The replies that the desk keeps -/
section
variable (F : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {p : ℕ} (hp : p < P.steps.val.length) {u : Public} (hu : u ∈ (step P p).public) {v v' : ℕ → Vec}
include F h1 h2 hp hu
theorem kept_old (n : (step P p).round.val ≠ r) : keptOf P r m (places P r) v u.val = v u.val := Pair.kept_off fun q hq c => by
  obtain ⟨a, b⟩ := (F.toFramed.mem_places h1 h2).1 hq
  exact n ((F.fresh p hp u hu).2 q a c ▸ b)
theorem kept_same (e : (step P p).round.val ≠ r → v u.val = v' u.val) : keptOf P r m (places P r) v u.val = keptOf P r m (places P r) v' u.val := by
  by_cases c : (step P p).round.val = r
  swap
  · rw [kept_old F h1 h2 hp hu c, kept_old F h1 h2 hp hu c, e c]
  have mem := (F.toFramed.mem_places h1 h2).2 ⟨hp, c⟩
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (Pair.shown_reads (m := m) F h1 h2 mem)
  have one (v) := Pair.kept_at (y := v) ((F.toFramed.places_sorted h1 h2).imp Nat.ne_of_lt) mem hu
    (fun q hq => (F.fresh p hp u hu).2 q ((F.toFramed.mem_places h1 h2).1 hq).1) ey
  rw [one, one]
end

/-! ## The invariant -/
/-- The log of the desk, with the empty entry of step 0. -/
def filed (D : Desk) : List (List Bytes) := if D.views = [] then D.log ++ [[]] else D.log
/-- The desk holds all messages but the one on its way, the replies and the digests of the party. -/
structure Match (x : Member) (D : Desk) (o : Option Bytes) : Prop where
  log : (filed D).map (·.getD (rank x) []) ++ o.toList = x.sent
  publics : ∀ p < x.plan.steps.val.length, (step x.plan p).round.val ≤ x.done → ∀ u ∈ (step x.plan p).public, D.publics u.val = x.mem.publics u.val
  views : x.views <+: seen D ∧ (0 < x.done → D.views ≠ [])
theorem round_desk (C : Safe.Core x.toParty) (h : InRound x D out) (e : coordinateFirm x.plan D m = (.ok replies, D')) : let r := x.done + 1
    Desk.Good x.plan r m ∧ D'.log = filed D ++ [m] ∧ (∃ g, D'.views = x.views ++ [g]) ∧ D'.publics = keptOf x.plan r m (places x.plan r) D.publics ∧
      ∃ rest, replies[rank x]! = bodyOf x.plan r m (places x.plan r) (rank x) ++ rest := by
  obtain ⟨-, D0, n, s, rfl, -⟩ := Pair.step_ok h.even.1 e
  rw [Pair.stepOf, if_neg (by omega), if_pos (Nat.succ_le_of_lt h.round)] at s
  have el : (entered D).log = filed D ∧ (entered D).views = x.views ∧ (entered D).publics = D.publics := by
    rw [← h.even.2.2]; unfold entered filed seen; split <;> exact ⟨rfl, rfl, rfl⟩
  generalize entered D = z at s el
  obtain ⟨_, c⟩ | ⟨good, -, c⟩ := Desk.round_cases (P := x.plan) (x := z) (m := m) (r := x.done + 1) <;> rw [c] at s
  · cases s
  obtain ⟨_, c⟩ | ⟨o, b, c, eo⟩ := Desk.ending_cases (P := x.plan) (x := z) (m := m) (r := x.done + 1) <;> rw [c] at s <;> cases s
  refine ⟨good, el.1 ▸ rfl, ⟨_, congrArg (· ++ _) el.2.1⟩, el.2.2 ▸ rfl, ?_⟩
  rw [eo, getElem!_pos _ _ (by simpa [ranks] using (Pair.rank_mem C).1)]
  simp only [ranks, List.getElem_map, List.getElem_range, firstOf, List.append_assoc]
  exact ⟨_, rfl⟩
theorem match_reply (G : Good x) {c} (R : Acts c x) (N : Pair.OwnNotes x.plan) (fit : x.On k) (run : x.plan.run = true) (h : InRound x D out)
    (M : Match x D (some out)) (em : m[rank x]! = out) (e : coordinateFirm x.plan D m = (.ok replies, D')) {a}
    (t : x.take aes k replies[rank x]! = .ok a) (ns : a.2.now ≠ .Stopped) : Match a.2 D' none := by
  have F := G.1.1
  have B : Rows.Base k x := ⟨F, run, ⟨Option.eq_none_iff_forall_not_mem.2 fun y hy => by simpa [(online_of F run).unlinked.1] using (R.link.2 y hy).1,
    Option.eq_none_iff_forall_not_mem.2 fun y hy => by simpa [run] using (R.crew y hy).2, G.1.2.2.2⟩, fit.1.symm, fit.2.2.1, G.1.2.1⟩
  obtain ⟨good, e1, ⟨g, e2⟩, e3, rest, er⟩ := round_desk G.1 h e
  have ne : D'.views ≠ [] := by simp [e2]
  have log : (filed D').map (·.getD (rank x) []) ++ [] = x.sent := by
    rw [← M.log, ← em, filed, if_neg ne, e1]; simp [List.getElem!_eq_getElem?_getD, default]
  rcases Rows.take_run B (by have := h.phase.2; split at this; exacts [.inr this, .inl this]) t ns with q | ⟨ph, st, -, -, _, _, _, _, _, _, q, -⟩
  · rw [q]
    refine ⟨log, fun p hp le u hu => ?_, by rw [seen, if_neg ne, e2]; exact List.prefix_append .., fun _ => ne⟩
    rw [e3, kept_old F (by omega) h.round hp hu (by omega), M.publics p hp le u hu]
  have v := (((h.reply (aes := aes) G.1 (Pair.logs_of R) N em e).2 fit (by simp [Member.now, st, ph]) a t)).2.1.1
  refine ⟨q ▸ log, ?_, by rw [seen, if_neg ne, v], fun _ => ne⟩
  rw [q, e3]
  refine fun p hp le u hu => Eq.trans ?_ (Pair.after_publics (m := m) rfl (er ▸ Pair.reads_shown G.1 h em good rest)).symm
  exact kept_same F (by omega) h.round hp hu fun n => M.publics p hp (Nat.le_of_lt_succ (lt_of_le_of_ne le n)) u hu
theorem beside_match (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Either k) {o} (h : Beside aes k x D o)
    (run : x.plan.run = true) (ns : x.now ≠ .Stopped) : Match x D o := by
  have inv {x D o} := Pair.beside_inv (x := x) (D := D) (o := o) W below safeFirm_holds A L K
  have acts {x D o} (h : Beside aes k x D o) := (safeFirm_holds W X aes A L x (inv h).1).2.1
  have batch {x : Member} {D o} (h : Beside aes k x D o) (run : x.plan.run = true) : x.now ≠ .Joining ∧ x.now ≠ .Locked := by
    refine ⟨fun c => ?_, fun c => ?_⟩ <;> obtain ⟨a, b⟩ := now_eq c nofun <;> obtain ⟨j, l, -⟩ := (Bridge.beside_good h).2 a
    exacts [(nomatch run.symm.trans (j b).2.1), (nomatch run.symm.trans (l b).1)]
  induction h with
  | start c s q held P coins x out h _ _ e =>
    unfold Member.start at e
    split at e <;> cases e
    rename_i a
    exact nomatch run.symm.trans a.2.2.2.2.2.2.1
  | «open» id coins names P x h e =>
    obtain ⟨-, -, -, z, e1, -, -, -, -, -, -, -, -, -, rfl⟩ := Rows.open_run e
    refine ⟨rfl, fun p hp le => ?_, List.prefix_rfl, fun c => absurd c (e1.trans_le (Nat.zero_le 0)).not_gt⟩
    have := (Safe.round_in (h.steps p hp)).1
    exact absurd (this.trans (le.trans_eq e1)) (by omega)
  | send x D out y h e ih =>
    have G := Bridge.beside_good h
    have b := batch h (Bridge.send_plan G e ▸ run :)
    unfold Member.send at e
    split at e
    · cases e
    rw [if_neg fun c => b.2 c.1, if_neg b.1] at e
    split at e
    swap
    · cases e
    obtain ⟨a, ea, e⟩ := halts_map.1 e
    rw [Pair.ends_ok e] at ea
    obtain ⟨a1, a2, -, -, a5, a6, -, -, -, a10⟩ := (Pair.round_sent W below A K G (acts h).choose_spec (not_not.1 ‹_›) ‹_› ea).same
    have M := ih (a1 ▸ run) (by simp [*])
    exact ⟨by rw [round_log ea, ← M.log, rank, a1, a2]; simp [rank], a1 ▸ a5 ▸ a10 ▸ M.publics, a5 ▸ a6 ▸ M.views⟩
  | reply x D out m b replies D' a h em ea e ih =>
    rw [Pair.take_plan e] at run
    obtain ⟨-, N, fit, po⟩ := inv h
    obtain ⟨c, ea⟩ := Pair.answer_ok ea
    cases po.change (u := D.publics) (b := c) id with
    | commit _ n => exact absurd n (batch h run).1
    | reveal n => exact absurd n (batch h run).1
    | lock n => exact absurd n (batch h run).2
    | round I =>
      have M := ih run fun c => by have := I.phase.2; unfold Member.now at c; split at this <;> simp [I.phase.1, this] at c
      exact match_reply (Bridge.beside_good h) (acts h).choose_spec N fit run I ⟨M.log, M.publics, M.views⟩ em ea e ns
  | grow x D P y h F e ih =>
    obtain ⟨ph, st, E, rfl⟩ := Rows.grow_run e
    have M := ih E.runs.2.1 (by simp [Member.now, ph, st])
    refine ⟨Eq.trans (by simp only [rank, preparers, Online.room, E.runs.2.2.2.1]; rfl) M.log, fun p hp le u hu => ?_, M.views⟩
    have old := Safe.step_new E hp le
    replace hu : u ∈ (step x.plan p).public := Safe.step_old E old ▸ hu
    have lt := ((Rows.place_wires (Bridge.beside_good h).1.1.toFramed old).2.2 u hu).1
    refine ((if_pos lt).trans (M.publics p old (Safe.step_old E old ▸ le) u hu)).trans (Eq.symm ?_)
    exact List.foldlRecOn (motive := fun a : Mem => a.publics u.val = x.mem.publics u.val) _ _ (if_pos lt) fun _ h _ _ => h
  | settle x D _ ih =>
    unfold Member.settle at run ns ⊢
    split at ns
    swap
    · exact absurd (if_pos rfl) ns
    rw [if_pos ‹_›] at run ⊢
    have M := ih run ns
    exact ⟨M.log, fun p hp le u hu => (M.publics p hp le u hu).trans (congrFun (Safe.form_publics _) _).symm, M.views⟩
  | gift x D y h g _ ih =>
    have F := (Bridge.beside_good h).1.1
    have u := (Bridge.gift_keeps F g).2.2
    obtain ⟨m, e, -⟩ := Bridge.gift_grows F g
    rw [e] at run ns u ⊢
    have M := ih run ns
    exact ⟨M.log, fun p hp le a ha => (M.publics p hp le a ha).trans (u _ (by simp [(F.fresh p hp a ha).1])).symm, M.views⟩
  | pour x D t Q s u y h _ _ e ih =>
    have d : x.done ≤ 0 := by_contra fun c => by rw [Member.pour, if_neg fun t => c t.1.2] at e; cases e
    rw [Rows.pour_run e] at run ns ⊢
    have M := ih run ns
    refine ⟨M.log, fun p hp le => ?_, M.views⟩
    exact absurd ((Safe.round_in ((Bridge.beside_good h).1.1.steps p hp)).1.trans (le.trans d)) (by omega)
  | given x D o i v h g ih =>
    have M := ih run ns
    refine ⟨M.log, fun p hp le u hu => (update_of_ne (fun e => ?_) ..).trans (M.publics p hp le u hu), M.views⟩
    simp [← e, ((Bridge.beside_good h).1.1.fresh p hp u hu).1] at g

theorem desk_matches : DeskMatches := fun W X aes A L k x D K h run ns => by
  have M := beside_match W A L K h run ns
  have len := (Pair.logs_of (safeFirm_holds W X aes A L x (Pair.beside_inv W below safeFirm_holds A L K h).1).2.1.choose_spec).1
  refine ⟨fun r => ?_, fun s hs => ?_, fun pos d hd => ?_⟩
  · rw [← M.log, Option.toList_none, List.append_nil]
    refine Eq.trans ?_ (List.getD_map (·.getD (rank x) []) (l := filed D) (d := []) (n := r)).symm
    unfold filed
    split
    · by_cases c : r < D.log.length
      · rw [List.getD_append _ _ _ _ c]
      · rw [List.getD_append_right _ _ _ _ (not_lt.1 c), List.getD_eq_default _ _ (not_lt.1 c)]
        cases r - D.log.length <;> rfl
    · rfl
  · obtain ⟨p, hp, rfl⟩ := exists_step hs
    exact M.publics p hp
  obtain ⟨l, e⟩ := M.views.1
  rw [seen, if_neg (M.views.2 pos)] at e
  have same : ((opensBy x.plan d).flatMap fun a => (step x.plan a.2).public.elim [] fun p => encode 2 (step x.plan a.2).ring (D.publics p.val)) =
      (opensBy x.plan d).flatMap fun a => (step x.plan a.2).public.elim [] fun p => encode 2 (step x.plan a.2).ring (x.mem.publics p.val) := by
    refine List.flatMap_congr fun a ha => ?_
    rcases hu : (step x.plan a.2).public with _ | u
    · rfl
    refine congrArg (encode 2 _) (M.publics a.2 (by_contra fun c => ?_) ?_ u hu)
    · rw [step, getElem!_neg x.plan.steps.val _ c] at hu
      cases hu
    · simp only [opensBy, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
      obtain ⟨_, -, _, -, p, ⟨-, le⟩, rfl⟩ := ha
      exact le.trans hd
  simp only [logAt, same, ← e, List.take_append_of_le_length (show d + 1 ≤ x.views.length by omega), List.length_append, len,
    show d < x.done + 1 + l.length by omega, show d < x.done + 1 by omega]

end Refine.SeedEngineFirm.Honest.Joins
