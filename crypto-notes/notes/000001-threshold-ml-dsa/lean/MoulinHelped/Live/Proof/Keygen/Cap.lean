import MoulinHelped.Live.Proof.Completes.Count
import MoulinHelped.Live.Proof.Keygen.Plan
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

theorem makes_le_cnt (ok : G.Ok) {w : World G} (hw : w.Sane Task.plan) :
    (w.committed.map (·.1)).countP (fun I => I.1 matches .keygen _) ≤ cnt 0 w := by
  let P : PrepRun G → Prop := fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 0
  let T : Finset (SessionId G) := ((w.committed.map (·.1)).filter fun I => I.1 matches .keygen _).toFinset
  let S : Finset (PrepRun G) := (w.runs.filter fun b => decide (P b)).toFinset
  have key : ∀ I ∈ T, ∃ b ∈ w.runs, b.transcript.sid = some I ∧ P b := by
    intro I hI
    simp only [T, List.mem_toFinset, List.mem_filter] at hI
    obtain ⟨hm, hk⟩ := hI
    obtain ⟨a, ha, hr, hκ⟩ := (hw.passed.2 I).1 hm
    obtain ⟨κ, hκ'⟩ := Option.isSome_iff_exists.1 hκ
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨-, hs⟩ := (hw.runs c a hc).task
    have ht := Key.SW.rid_task hr
    obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = .keygen ρ := by
      revert hk; cases I.1 <;> simp
    rw [ht] at hρ
    have hne : (a.transcript.task.parties \ G.corrupt).Nonempty := ⟨a.party, by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hs ⊢
      refine ⟨hs.1.resolve_right ?_, hs.2⟩
      rw [hρ]; simp [Task.receivers]⟩
    obtain ⟨h, hh⟩ := Finset.min_of_nonempty hne
    have hmem : h ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := by
      have := Finset.mem_of_min hh
      simp only [Finset.mem_sdiff, Finset.mem_union] at this ⊢
      exact ⟨.inl this.1, this.2⟩
    obtain ⟨b, hb, -⟩ := passed G Task.plan w ok (planned G ok) hw a ha κ hκ' h hmem
    obtain ⟨hbr, hbs, -, hbd⟩ := mate_spec hb
    have hbt := mate_task hb
    refine ⟨b, hbr, hbd.trans hr, ?_, ?_⟩
    · show (b.transcript.task.holders \ G.corrupt).min = some b.party
      rw [hbt, hbs, Task.holders_plain (Task.plain_of_make hρ)]; exact hh
    · rw [hbt, hρ]; rfl
  have sub : T.image some ⊆ S.image fun b => b.transcript.sid := by
    intro o ho
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨b, hb, hr, hp⟩ := key I hI
    exact Finset.mem_image.2 ⟨b, List.mem_toFinset.2 (List.mem_filter.2 ⟨hb, decide_eq_true hp⟩), hr⟩
  have nd : ((w.committed.map (·.1)).filter fun I => I.1 matches .keygen _).Nodup := hw.passed.1.filter _
  calc (w.committed.map (·.1)).countP (fun I => I.1 matches .keygen _)
      = T.card := by rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup nd]
    _ = (T.image some).card := (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (S.image fun b => b.transcript.sid).card := Finset.card_le_card sub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ (w.runs.filter fun b => decide (P b)).length := List.toFinset_card_le _
    _ = w.runs.countP fun b => decide (P b) := (List.countP_eq_length_filter ..).symm
    _ = cnt 0 w := List.countP_congr fun b _ => by simp [P]
theorem first_index {g : Oracles} {w₀ w : World G} {s : State G} {ds a κ I} (hG : G.Ok) (W : Well w₀ g s ds) (ps : w₀.Passing s.takes w a κ I)
    (hn : w₀.committed.lookup I = none) : ∃ n ∈ w.index a.transcript, n < G.maxRuns := by
  have sane := ps.sane
  rw [hn, if_neg (by simp)] at sane
  have owes : w.Owes ds := by
    unfold World.Owes; rw [ps.grows.passed]
    exact W.owes.imp fun D y h => ⟨h.1, ps.grows.pays D h.2⟩
  exact (firsts_holds G w ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2).2.2.1
theorem cnt_moves {w : World G} {x : Move G} {y : x.Reply × World G} (mv : Moves Task.plan w x y) : cnt 0 y.2 ≤ cnt 0 w + (opensKey x).toNat := by
  have same {w' : World G} (h : w'.runs.map mark = w.runs.map mark) : cnt 0 w' ≤ cnt 0 w + (opensKey x).toNat := by
    have := congrArg (List.countP fun y : Party G × Task G => y.2.IsLeader y.1 ∧ y.2.cap.1 = 0) h
    rw [List.countP_map, List.countP_map] at this
    exact this.le.trans (Nat.le_add_right ..)
  cases x with
  | look => obtain ⟨μ, rfl⟩ := mv; exact same rfl
  | online x => obtain ⟨μ, rfl⟩ := mv; exact same rfl
  | start j t =>
    rcases start_cases mv with ⟨-, rfl⟩ | rfl
    · simp only [cnt, World.begun, List.countP_append, List.countP_singleton, opensKey]; split_ifs <;> simp_all
    · exact same rfl
  | abort c =>
    obtain ⟨μ, rfl⟩ := mv
    rw [answer_stop]
    rcases e : w.runs[c]? with _ | a
    exacts [same rfl, same (mark_set e rfl)]
  | reply c r p =>
    refine same ?_
    rcases hh : w.hears c r p with _ | u
    · obtain ⟨μ, rfl⟩ := mv
      rw [answer_reply_none _ μ _ hh]; rfl
    rcases ha : w.runs[c]? with _ | a
    · simp [World.hears, ha] at hh
    rcases u with u | q
    · obtain ⟨μ, rfl⟩ := mv
      rw [answer_reply_word _ μ _ ha hh]
      exact mark_set ha rfl
    obtain ⟨μ, w₁, v, e, -, -, -, -, rfl⟩ := reply_goes mv ha hh
    rw [← e] at ha ⊢
    cases q with
    | done κ => exact (congrArg _ (pass_runs ..)).trans (mark_set ha rfl)
    | fail => exact mark_set ha rfl
    | send f k => exact mark_set ha rfl
    | ask x k => exact x.elim

def Opens' (p : Coordinator G α) (k : ℕ) : Prop := ∀ m, Law.Calls (Sum.elim opensKey fun _ => false) (p m) k
theorem calls_plus {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Calls o p n)
    (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p.bind f) (n + m) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right ..) fun a _ e => Law.calls_mono (hf a) (by omega))
namespace Opens'
variable {p p' : Coordinator G α} {n m : ℕ}
theorem le (h : Opens' p n) (l : n ≤ m) : Opens' p m := fun s => Law.calls_mono (h s) l
theorem pure (a : α) : Opens' (Pure.pure a : Coordinator G α) n := fun _ => trivial
theorem bind {f : α → Coordinator G β} (h : Opens' p n) (hf : ∀ a, Opens' (f a) m) : Opens' (p >>= f) (n + m) := fun s =>
  calls_plus (h s) fun a => hf a.1 a.2
theorem then' {f : α → Coordinator G β} (h : Opens' p n) (hf : ∀ a, Opens' (f a) 0) : Opens' (p >>= f) n := h.bind hf
theorem first {f : α → Coordinator G β} (h : Opens' p 0) (hf : ∀ a, Opens' (f a) n) : Opens' (p >>= f) n := (h.bind hf).le (by omega)
theorem map (f : α → β) (h : Opens' p n) : Opens' (f <$> p) n := fun s => Law.calls_map.2 (h s)
theorem ite {c : Prop} [Decidable c] (h : Opens' p n) (h' : Opens' p' n) : Opens' (if c then p else p') n := by split_ifs; exacts [h, h']
theorem move (x : Move G) : Opens' (MoulinHelped.move x) (opensKey x).toNat := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem hear (v : View G) : Opens' (askCorrupt v) 0 := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem drawn (p : PMF α) : Opens' (MoulinHelped.drawn p : Coordinator G α) 0 := fun _ _ _ => trivial
theorem oracles (p : X α) : Opens' (MoulinHelped.oracles p : Coordinator G α) 0 := fun _ =>
  Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (h := fun z => call (Sum.inl (Move.online (.ora z))))
    (fun _ => And.intro le_rfl fun _ => trivial) p)
theorem each {n : ℕ} {f : Fin n → Coordinator G α} {k : Fin n → ℕ} (h : ∀ j, Opens' (f j) (k j)) : Opens' (Common.each n f) (∑ j, k j) := by
  induction n with
  | zero => exact pure _
  | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun j => h j.succ).then' fun _ => pure _
theorem visit {x : Coordinator G (Response G)} (h : Opens' x n) : Opens' (MoulinHelped.visit x) n :=
  first (move .look) fun _ => first (move (.online .look)) fun _ => then' h fun _ => first (move .look) fun _ =>
    first (move (.online .look)) fun _ => then' (fun _ => trivial) fun _ => pure _
variable {t : Task G}
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} {k : Party G → ℕ} (h : ∀ j, Opens' (x j) (k j)) : Opens' (MoulinHelped.gather t v opens x) (∑ j, k j) :=
  then' (p := visits t x) (each fun j => ite (h j).visit (pure _)) fun _ => then' (hear _) fun _ => then' (fun _ => trivial) fun _ => pure _
theorem gather0 {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Opens' (x j) 0) : Opens' (MoulinHelped.gather t v opens x) 0 :=
  (gather h).le (by simp)
theorem ending (h : RoundLog G) (c) : Opens' (h.discloseAndReplay t c) 0 := by rw [ending_eq]; exact (gather0 fun j => move (.abort _)).then' fun _ => pure _
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c,
    Opens' (coordBeforeCommit t key p h v c) (if h.rounds = [] then ∑ j, (opensKey (.start j t)).toNat else 0) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure _
  | fail => exact fun h _ c => ((ending h c).map _).le (Nat.zero_le _)
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine then' ?_ fun y => ite (pure _) (then' (ite (drawn _) (pure _)) fun h₁ => then' (ite ((oracles _).map _) (ite (pure _) ?_)) fun r =>
      ite (pure _) (ite ((ending _ _).map _) ((ih _ _ _ _ _).le (by simp [RoundLog.push]))))
    · by_cases e : h.rounds = []
      · rw [if_pos e]; exact gather fun j => by rw [RoundLog.hand, if_pos (by simp [e])]; exact move _
      · rw [if_neg e]; exact gather0 fun j => by rw [RoundLog.hand, if_neg (by simpa using e)]; exact move (.reply ..)
    · rcases h.rounds.length with _ | _ | _ | _ | n
      exacts [pure _, pure _, drawn _, (oracles _).map _, pure _]
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Opens' (x j) 0) → Opens' (coordAfterCommitWith keep t i S p v x new opens c due) 0 := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommitWith]; exact (oracles _).then' fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [lateD_done]; exact (gather0 h).then' fun _ => pure _
  | fail => intro v x new opens c due h; rw [lateD_fail]; exact (gather0 h).then' fun _ => pure _
  | send f k ih =>
    intro v x new opens c due h
    rw [lateD_fly]
    refine (gather0 h).then' fun y => ite (pure _) (ite (pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact pure _
    · exact ite (pure _) (ih _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..)))
theorem fast (i S) (p : PostCommit G β) : ∀ v x new c, (∀ j, Opens' (x j) 0) → Opens' (fastSession t i S p v x new c) 0 := by
  induction p with
  | ask y k ih => intro v x new c h; rw [fastSession]; exact (oracles _).then' fun _ => ih _ _ _ _ _ h
  | done b => intro v x new c h; rw [fastSession]; exacts [(gather0 h).then' fun _ => pure _, nofun, nofun]
  | fail => intro v x new c h; rw [fastSession]; exacts [(gather0 h).then' fun _ => pure _, nofun, nofun]
  | send f k ih =>
    intro v x new c h
    rw [fastSession]
    exact (gather0 h).then' fun y => ite (pure _) (ite (pure _) (ih _ _ _ _ _ _ fun _ => move (.online (.fastNext ..))))
theorem one (t : Task G) : ∑ j, (opensKey (.start j t)).toNat ≤ 1 := by
  rcases e : (t.holders \ G.corrupt).min with _ | h
  · exact (sum_eq_zero fun j _ => by simp [opensKey, Task.IsLeader, e]).le.trans zero_le_one
  · rw [sum_eq_single h (fun j _ ne => by
      have : ¬ t.IsLeader j := fun h' => ne (WithTop.coe_injective (h'.symm.trans e))
      simp [opensKey, this]) (by simp)]
    exact Bool.toNat_le _
theorem making (D : Driver G) (i) : Opens' (coordKeygen D i) 1 := by
  rw [coordKeygen]
  refine then' ((early _ _ _ _ _).le (one _)) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine (gather0 fun _ => move (.reply ..)).then' fun y => ite (pure _) (then' (lateD _ _ _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..))) fun r => ?_)
  rcases r with r | ⟨_ | b, c⟩
  exacts [pure _, pure _, (move (.online .look)).then' fun _ => (gather0 fun _ => move (.online (.next ..))).then' fun _ => pure _]
end Opens'
theorem opens_serve (D : Driver G) {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} :
    ∀ {k s}, Law.Calls (Sum.elim opensKey fun _ => false) p k → Law.Calls opensKey
      (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => FaithfulState.answer D s x.2) s) k := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    intro k s h
    rcases x with x | x
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact Law.calls_mono (calls_plus (calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x)))
        (fun _ => And.intro le_rfl fun _ => trivial) _) fun r => ih r.1 (h.2 r.1)) (by simp)
theorem opens_keyed (D : Driver G) (i) : ∀ (k : ℕ) (s : FaithfulState G), Law.Calls opensKey (FaithfulState.keygenRuns D i k s) k
  | 0, _ => trivial
  | k + 1, s => by
    rw [FaithfulState.keygenRuns]
    refine Law.calls_mono (calls_plus (m := k) (opens_serve D (Opens'.making D i {})) fun y => ?_) (by omega)
    cases y.1.1
    exacts [opens_keyed D i k _, trivial]
end MoulinHelped.Live
