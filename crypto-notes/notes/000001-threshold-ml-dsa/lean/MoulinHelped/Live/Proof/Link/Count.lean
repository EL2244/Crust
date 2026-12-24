import MoulinHelped.Live.Proof.Completes.Top
import MoulinHelped.Live.Proof.Link.AfterCommit
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {α β σ : Type} {g : Oracles}

def leads : Move G → Bool | .start j t => decide (t.IsLeader j ∧ t.cap.1 = 1) | _ => false
def leadsH : Move G ⊕ CoordRuns G × View G → Bool | .inl x => leads x | .inr _ => false
def Starts (p : Coordinator G α) (k : ℕ) : Prop := ∀ m, Law.Calls leadsH (p m) k
theorem calls_add {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Calls o p n)
    (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p.bind f) (n + m) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right ..) fun a _ e => Law.calls_mono (hf a) (by omega))
namespace Starts
variable {p p' : Coordinator G α} {n m : ℕ}
theorem le (h : Starts p n) (l : n ≤ m) : Starts p m := fun s => Law.calls_mono (h s) l
theorem pure (a : α) : Starts (Pure.pure a : Coordinator G α) n := fun _ => trivial
theorem bind {f : α → Coordinator G β} (h : Starts p n) (hf : ∀ a, Starts (f a) m) : Starts (p >>= f) (n + m) := fun s =>
  calls_add (h s) fun a => hf a.1 a.2
theorem then' {f : α → Coordinator G β} (h : Starts p n) (hf : ∀ a, Starts (f a) 0) : Starts (p >>= f) n := h.bind hf
theorem first {f : α → Coordinator G β} (h : Starts p 0) (hf : ∀ a, Starts (f a) n) : Starts (p >>= f) n := (h.bind hf).le (by omega)
theorem map (f : α → β) (h : Starts p n) : Starts (f <$> p) n := fun s => Law.calls_map.2 (h s)
theorem of_map {f : α → β} (h : Starts (f <$> p) n) : Starts p n := fun s => Law.calls_map.1 (h s)
theorem ite {c : Prop} [Decidable c] (h : Starts p n) (h' : Starts p' n) : Starts (if c then p else p') n := by split_ifs; exacts [h, h']
theorem move (x : Move G) : Starts (MoulinHelped.move x) (leads x).toNat := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem hear (v : View G) : Starts (askCorrupt v) 0 := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem drawn (p : PMF α) : Starts (MoulinHelped.drawn p : Coordinator G α) 0 := fun _ _ _ => trivial
theorem oracles (p : X α) : Starts (MoulinHelped.oracles p : Coordinator G α) 0 := fun _ =>
  Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (h := fun z => call (Sum.inl (Move.online (.ora z))))
    (fun _ => And.intro le_rfl fun _ => trivial) p)
theorem each {n : ℕ} {f : Fin n → Coordinator G α} {k : Fin n → ℕ} (h : ∀ j, Starts (f j) (k j)) : Starts (Common.each n f) (∑ j, k j) := by
  induction n with
  | zero => exact pure _
  | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun j => h j.succ).then' fun _ => pure _
theorem visit {x : Coordinator G (Response G)} (h : Starts x n) : Starts (MoulinHelped.visit x) n :=
  first (move .look) fun _ => first (move (.online .look)) fun _ => then' h fun _ => first (move .look) fun _ =>
    first (move (.online .look)) fun _ => then' (fun _ => trivial) fun _ => pure _
variable {t : Task G}
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} {k : Party G → ℕ} (h : ∀ j, Starts (x j) (k j)) : Starts (MoulinHelped.gather t v opens x) (∑ j, k j) :=
  then' (p := visits t x) (each fun j => ite (h j).visit (pure _)) fun _ => then' (hear _) fun _ => then' (fun _ => trivial) fun _ => pure _
theorem gather0 {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Starts (x j) 0) : Starts (MoulinHelped.gather t v opens x) 0 :=
  (gather h).le (by simp)
theorem ending (h : RoundLog G) (c) : Starts (h.discloseAndReplay t c) 0 := by rw [ending_eq]; exact (gather0 fun j => move (.abort _)).then' fun _ => pure _
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c,
    Starts (coordBeforeCommit t key p h v c) (if h.rounds = [] then ∑ j, (leads (.start j t)).toNat else 0) := by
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
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Starts (x j) 0) → Starts (coordAfterCommitWith keep t i S p v x new opens c due) 0 := by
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
theorem late {i S} {p : PostCommit G β} {v x new opens c due} (h : ∀ j, Starts (x j) 0) : Starts (coordAfterCommit t i S p v x new opens c due) 0 := by
  rw [late_eq_lateD]; exact lateD _ _ _ _ _ _ _ _ _ _ h
theorem fast (i S) (p : PostCommit G β) : ∀ v x new c, (∀ j, Starts (x j) 0) → Starts (fastSession t i S p v x new c) 0 := by
  induction p with
  | ask y k ih => exact fun v x new c h => by rw [fastSession]; exact (oracles _).then' fun _ => ih _ _ _ _ _ h
  | send f k ih =>
    intro v x new c h
    rw [fastSession]; exact (gather0 h).then' fun _ => ite (pure _) (ite (pure _) (ih _ _ _ _ _ _ fun _ => move (.online (.fastNext ..))))
  | _ => exact fun v x new c h => by rw [fastSession]; exacts [(gather0 h).then' fun _ => pure _, nofun, nofun]
theorem waves (i S c) (n : ℕ) : ∀ p signed, Starts (signingSessions t i S c n p signed) 0 := by
  induction n with
  | zero => exact fun _ _ => pure _
  | succ n ih =>
    intro p signed
    rw [signingSessions]
    refine (hear _).then' fun a => ?_
    split
    · refine then' (ite ((fast _ _ _ _ _ _ _ fun _ => move (.online (.fastSign ..))).map _) (late fun _ => move (.online (.sign ..)))) fun y => ?_
      cases y
      exacts [pure _, (hear _).then' fun _ => ih _ _]
    · exact pure _
theorem one (t : Task G) : ∑ j, (leads (.start j t)).toNat ≤ 1 := by
  rcases e : (t.holders \ G.corrupt).min with _ | h
  · exact (sum_eq_zero fun j _ => by simp [leads, Task.IsLeader, e]).le.trans zero_le_one
  · rw [sum_eq_single h (fun j _ ne => by
      have : ¬ t.IsLeader j := fun h' => ne (WithTop.coe_injective (h'.symm.trans e))
      simp [leads, this]) (by simp)]
    exact Bool.toNat_le _
theorem batch (S : List (Party G)) (i key K n) : Starts (MoulinHelped.batch S i key K n) 1 := by
  rw [MoulinHelped.batch]
  refine then' ((early _ _ _ _ _).le (one _)) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine then' (late fun _ => move (.reply ..)) fun y => ?_
  rcases y with y | ⟨_ | p, c⟩
  exacts [pure _, pure _, waves _ _ _ _ _ _]
theorem life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Starts (forgetCommands (firstBatches key K n p)) n := by
  induction n with
  | zero => exact fun _ => pure _
  | succ n ih =>
    intro p
    rw [firstBatches, drop_bind, drop_hearS]
    refine (hear _).first fun a => ?_
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact pure _
    · exact pure _
    simp only [drop_bind, drop_pure]
    exact (bind (of_map (drop_batch _ _ _ _ _ ▸ batch _ _ _ _ _)) fun _ => (ih _).then' fun _ => pure _).le (by omega)
theorem making (D : Driver G) (i) : Starts (coordKeygen D i) 0 := by
  rw [coordKeygen]
  refine then' ((early _ _ _ _ _).le (by simp [leads, Task.cap])) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine (gather0 fun _ => move (.reply ..)).then' fun y => ite (pure _) (then' (lateD _ _ _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..))) fun r => ?_)
  rcases r with r | ⟨_ | b, c⟩
  exacts [pure _, pure _, (move (.online .look)).then' fun _ => (gather0 fun _ => move (.online (.next ..))).then' fun _ => pure _]
end Starts
theorem starts_serve {H : (x : Move G ⊕ CoordRuns G × View G) → σ → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × σ)}
    (hl : ∀ x s, H (.inl x) s = (·, s) <$> call x) (hr : ∀ x s, Law.Calls leads (H (.inr x) s) 0)
    {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} : ∀ {k s}, Law.Calls leadsH p k → Law.Calls leads (p.serve H s) k := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    intro k s h
    rcases x with x | x
    · rw [Prog.serve, hl]; exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact Law.calls_mono (calls_add (hr x s) fun r => ih r.1 (h.2 r.1)) (by simp [leadsH])
theorem starts_ora (p : X α) : Law.Calls leads (p.via fun x => call (R := Move.Reply) (Move.online (G := G) (.ora x))) 0 :=
  calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x))) (fun _ => And.intro le_rfl fun _ => trivial) p
theorem starts_keyed (D : Driver G) (i) : ∀ (k : ℕ) (s : FaithfulState G), Law.Calls leads (FaithfulState.keygenRuns D i k s) 0
  | 0, _ => trivial
  | k + 1, s => by
    rw [FaithfulState.keygenRuns]
    refine calls_add (m := 0) (starts_serve (fun _ _ => rfl) (fun _ _ => starts_ora _) (Starts.making D i {})) fun y => ?_
    cases y.1.1
    exacts [starts_keyed D i k _, trivial]
theorem starts_faithful (D : Driver G) (n : ℕ) (x s) : Law.Calls leads ((faithful D n).act x s) 0 := by
  dsimp only [faithful]
  split_ifs
  swap
  · exact starts_ora _
  refine Law.calls_map.2 ?_
  cases ((G.members D.committee).sort (· ≤ ·)).head? with
  | none => trivial
  | some i => exact starts_keyed D i _ _

variable {z : St (Mid G g)} (hG : G.Ok)
include hG
theorem cnt_step {x : Move G} {r} (hr : r ∈ (step Task.plan (midMode g) x z).support) : cnt 1 r.2.1 ≤ cnt 1 z.1 + (leads x).toNat := by
  have same {w : World G} (h : w.runs.map mark = z.1.runs.map mark) : cnt 1 w ≤ cnt 1 z.1 + (leads x).toNat := by
    have := congrArg (List.countP fun y : Party G × Task G => y.2.IsLeader y.1 ∧ y.2.cap.1 = 1) h
    rw [List.countP_map, List.countP_map] at this
    exact this.le.trans (Nat.le_add_right ..)
  have mv := moves_of hG (planned G hG) hr
  cases x with
  | look => rw [step_look, PMF.mem_support_pure_iff] at hr; subst hr; exact same rfl
  | online y => obtain ⟨u, -, rfl⟩ := late_memM hr; exact same rfl
  | start j t =>
    rcases start_cases mv with h | h
    · rw [(Prod.mk.inj h.2).2]; simp only [cnt, World.begun, List.countP_append, List.countP_singleton, leads]; split_ifs <;> simp_all
    · rw [(Prod.mk.inj h).2]; exact same rfl
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop, name_laws_pure] at hr
    rcases e : z.1.runs[c]? with _ | a <;> rw [e] at hr <;> cases hr
    exacts [same rfl, same (mark_set e rfl)]
  | reply c r' p =>
    refine same ?_
    rcases hh : z.1.hears c r' p with _ | u
    · obtain ⟨μ, h⟩ := mv
      rw [← (Prod.mk.inj ((answer_reply_none _ μ _ hh).symm.trans h)).2]
    rcases ha : z.1.runs[c]? with _ | a
    · simp [World.hears, ha] at hh
    rcases u with u | q
    · obtain ⟨μ, h⟩ := mv
      rw [← (Prod.mk.inj ((answer_reply_word _ μ _ ha hh).symm.trans h)).2]
      exact mark_set ha rfl
    obtain ⟨μ, w₁, v, e, -, -, -, -, h'⟩ := reply_goes mv ha hh
    rw [show r.2.1 = _ from congrArg Prod.snd h', ← e]
    rw [← e] at ha
    cases q with
    | done κ => exact (congrArg _ (pass_runs ..)).trans (mark_set ha rfl)
    | fail => exact mark_set ha rfl
    | send f k => exact mark_set ha rfl
    | ask x k => exact x.elim
theorem cnt_law (p : Prog (Move G) Move.Reply α) : ∀ {k} {z : St (Mid G g)}, Law.Calls leads p k →
    ∀ r ∈ (lawWith (step Task.plan (midMode g)) p z).support, cnt 1 r.2.1 ≤ cnt 1 z.1 + k := by
  induction p with
  | ret a => intro k z _ r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact Nat.le_add_right ..
  | draw p f ih =>
    intro k z h r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) r hr
  | ask x f ih =>
    intro k z h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := ih y.1 (h.2 y.1) r hr
    have := cnt_step hG hy
    have := h.1
    omega
theorem cnt_network (D : Driver G) (n k : ℕ) : ∀ r ∈ (lawWith (step Task.plan (midMode g)) ((faithful D k).lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, cnt 1 r.2.1 ≤ n := fun r hr => by
  have := cnt_law hG _ (k := n) (by
    rw [besideT_drop]
    refine Law.calls_map.2 (starts_serve (fun _ _ => rfl) (starts_faithful D k) ?_)
    simp only [drop_bind, drop_hearS, drop_pure]
    exact (Starts.hear _).first (fun _ => (Starts.life _ _ n _).then' fun _ => .pure _) {}) r hr
  simpa [cnt, World.empty] using this
end MoulinHelped.Live
