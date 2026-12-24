import Moulin.Proof.Chain.EndAll
import MoulinHelped.Live.Network
import MoulinHelped.Live.Proof.CoordinatorSame
import MoulinHelped.Live.Proof.Depth
import MoulinHelped.Live.Proof.NoFinding.Join
import MoulinHelped.Proof.TopCallsHost
/-! # Liveness of helped Moulin: the number of moves of the network -/
open MoulinMajority
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def Cost : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw p k, n, P => ∀ b ∈ p.support, Cost (k b) n P
  | .ask _ k, n, P => 0 < n ∧ ∀ r, Cost (k r) (n - 1) P
namespace Cost
variable {p : Prog Q R α} {n m : ℕ} {P P' : α → Prop}
theorem mono (h : Cost p n P) (l : n ≤ m) (i : ∀ a, P a → P' a) : Cost p m P' := by
  induction p generalizing n m with
  | ret a => exact i _ h
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans_le l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l 1)⟩
theorem le (h : Cost p n P) (l : n ≤ m) : Cost p m P := h.mono l fun _ => id
theorem bind {f : α → Prog Q R β} {P' : β → Prop} (h : Cost p n P) (hf : ∀ a, P a → Cost (f a) m P') : Cost (p >>= f) (n + m) P' := by
  induction p generalizing n with
  | ret a => exact (hf a h).le (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r)).le (by have := h.1; omega)⟩
theorem map {f : α → β} {P' : β → Prop} (h : Cost p n fun a => P' (f a)) : Cost (f <$> p) n P' := h.bind (m := 0) fun _ => id
theorem of (h : Law.Calls (fun _ => true) p n) : Cost p n fun _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls (h : Cost p n P) : Law.Calls (fun _ => true) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem via (f : (x : Q) → Q') (e : ∀ x, R' (f x) → R x) (h : Cost p n P) : Cost (p.via fun x => Prog.ask (R := R') (f x) fun y => .ret (e x y)) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem each {k : ℕ} {f : Fin k → Prog Q R α} {P : Fin k → α → Prop} (h : ∀ i, Cost (f i) n (P i)) :
    Cost (Common.each k f) (k * n) fun y => ∀ i, P i (y i) := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    refine le (bind (m := k * n + 0) (h 0) fun a ha => bind (ih fun i => h i.succ) fun v hv => ?_) (by ring_nf; omega)
    exact fun i => Fin.cases ha hv i
theorem mapM {ι : Type} {f : ι → Prog Q R α} : ∀ {l : List ι}, (∀ i ∈ l, Cost (f i) n fun _ => True) → Cost (l.mapM f) (l.length * n) fun _ => True
  | [], _ => by simp only [List.mapM_nil]; trivial
  | i :: l, h => by
    rw [List.mapM_cons]
    exact le (bind (m := l.length * n + 0) (h i List.mem_cons_self) fun _ _ => bind (mapM fun j hj => h j (List.mem_cons_of_mem _ hj)) fun _ _ => trivial)
      (by simp only [List.length_cons]; ring_nf; omega)
theorem serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} {b : ℕ} (hH : ∀ x s, I s → Cost (H x s) b fun y => I y.2)
    (h : Cost p n P) : ∀ s, I s → Cost (p.serve H s) (n * b) fun y => P y.1 ∧ I y.2 := by
  induction p generalizing n with
  | ret a => exact fun s hs => ⟨h, hs⟩
  | draw p k ih => exact fun s hs b hb => ih b (h b hb) s hs
  | ask x k ih =>
    intro s hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel h.1).symm⟩
    exact ((hH x s hs).bind fun y hy => ih y.1 (h.2 _) y.2 hy).le (by simp only [Nat.add_sub_cancel]; ring_nf; omega)
end Cost

def Few (p : Coordinator G α) (n : ℕ) : Prop := ∀ m, Cost (p m) n fun _ => True
namespace Few
variable {p p' : Coordinator G α} {n m : ℕ}
theorem le (h : Few p n) (l : n ≤ m) : Few p m := fun s => (h s).le l
theorem pure (a : α) (n) : Few (Pure.pure a : Coordinator G α) n := fun _ => trivial
theorem bind {f : α → Coordinator G β} (h : Few p n) (hf : ∀ a, Few (f a) m) : Few (p >>= f) (n + m) := fun s => (h s).bind fun a _ => hf a.1 a.2
theorem then' {f : α → Coordinator G β} (h : Few p n) (hf : ∀ a, Few (f a) 0) : Few (p >>= f) n := h.bind hf
theorem map (f : α → β) (h : Few p n) : Few (f <$> p) n := fun s => (h s).bind (m := 0) fun _ _ => trivial
theorem ite {c : Prop} [Decidable c] (h : Few p n) (h' : Few p' n) : Few (if c then p else p') n := by split_ifs; exacts [h, h']
theorem move (x : Move G) : Few (MoulinHelped.move x) 1 := fun _ => ⟨one_pos, fun _ => trivial⟩
theorem hear (v : View G) : Few (askCorrupt v) 1 := fun _ => ⟨one_pos, fun _ => trivial⟩
theorem drawn (p : PMF α) : Few (MoulinHelped.drawn p : Coordinator G α) 0 := fun _ _ _ => trivial
theorem oracles {p : X α} (h : Law.Calls (fun _ => true) p n) : Few (MoulinHelped.oracles p : Coordinator G α) n := fun _ =>
  Cost.map (Cost.via (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (fun z => Sum.inl (Move.online (.ora z))) (fun _ => id) (.of h))
theorem each {k : ℕ} {f : Fin k → Coordinator G α} (h : ∀ j, Few (f j) n) : Few (Common.each k f) (k * n) := by
  induction k with
  | zero => exact pure _ _
  | succ k ih => exact ((h 0).bind fun _ => (ih fun j => h j.succ).then' fun _ => pure _ _).le (by ring_nf; omega)
theorem visit {x : Coordinator G (Response G)} (h : Few x 1) : Few (MoulinHelped.visit x) 5 :=
  bind (n := 1) (m := 4) (move _) fun _ => bind (n := 1) (m := 3) (move _) fun _ => bind (n := 1) (m := 2) h fun _ =>
    bind (n := 1) (m := 1) (move _) fun _ => then' (move _) fun _ => then' (fun _ => trivial) fun _ => pure _ _
variable {t : Task G}
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Few (x j) 1) : Few (MoulinHelped.gather t v opens x) (G.n * 5 + 1) :=
  bind (p := visits t x) (each fun j => ite (h j).visit (pure _ _)) fun _ => then' (hear _) fun _ => then' (fun _ => trivial) fun _ => pure _ _
theorem ending (h : RoundLog G) (c) : Few (h.discloseAndReplay t c) (G.n * 5 + 1) := by rw [ending_eq]; exact (gather fun _ => move _).then' fun _ => pure _ _
theorem further (h : RoundLog G) (key v c b n) : Few (h.further t key v c b n) 1 := by
  unfold RoundLog.further
  refine ite (map _ (oracles (calls_one _))) (ite (pure _ _) ?_)
  rcases n with _ | _ | _ | _ | n
  exacts [pure _ _, pure _ _, (drawn _).le (by omega), map _ (oracles (calls_one _)), pure _ _]
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ d h v c, Deep p d → Few (coordBeforeCommit t key p h v c) (d * (G.n * 5 + 2) + (G.n * 5 + 1)) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ _ _ => pure _ _
  | fail => exact fun _ h _ c _ => ((ending h c).map _).le (Nat.le_add_left ..)
  | send f k ih =>
    intro d h v c hd
    obtain ⟨d, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd.1).symm⟩
    rw [early_fly_eq]
    refine le (bind (m := 1 + (d * (G.n * 5 + 2) + (G.n * 5 + 1))) (gather fun _ => ite (move _) (move _)) fun y => ite (pure _ _)
      (le (bind (n := 0) (by unfold RoundLog.bound; exact ite (drawn _) (pure _ _)) fun h₁ => bind (further _ _ _ _ _ _) fun r => ite (pure _ _)
        (ite (((ending _ _).map _).le (Nat.le_add_left ..)) (ih _ _ d _ _ _ (hd.2 _ _)))) (Nat.zero_add _).le)) (by ring_nf; omega)
theorem lateD (keep i S) (p : PostCommit G β) : ∀ k d v x new opens c due, Fine p k (fun _ _ => True) → Deep p d → (∀ j, Few (x j) 1) →
    Few (coordAfterCommitWith keep t i S p v x new opens c due) (k + d * (G.n * 5 + 1025) + (G.n * 5 + 1)) := by
  induction p with
  | ask y f ih =>
    intro k d v x new opens c due hf hd h
    rw [coordAfterCommitWith]
    exact (bind (oracles (calls_serve ..)) fun _ => ih _ _ _ _ _ _ _ _ _ (hf.2 _) (hd _) h).le (by have := hf.1; omega)
  | done b => intro k d v x new opens c due _ _ h; rw [lateD_done]; exact ((gather h).then' fun _ => pure _ _).le (by omega)
  | fail => intro k d v x new opens c due _ _ h; rw [lateD_fail]; exact ((gather h).then' fun _ => pure _ _).le (by omega)
  | send f k ih =>
    intro n d v x new opens c due hf hd h
    obtain ⟨d, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd.1).symm⟩
    rw [lateD_fly]
    refine le (bind (m := 1024 + d * (G.n * 5 + 1025) + (G.n * 5 + 1)) (gather h) fun y => ite (pure _ _) (ite (pure _ _) ?_)) (by ring_nf; omega)
    cases tested t f (bodies y.2.1)
    · exact pure _ _
    · exact ite (pure _ _) (ih _ _ _ d _ _ _ _ _ _ (hf _ _) (hd.2 _ _) fun _ => move _)
theorem late {i S} {p : PostCommit G β} {d v x new opens c due} (hf : Tame p) (hd : Deep p d) (h : ∀ j, Few (x j) 1) :
    Few (coordAfterCommit t i S p v x new opens c due) (1024 + d * (G.n * 5 + 1025) + (G.n * 5 + 1)) := by
  rw [late_eq_lateD]; exact lateD _ _ _ _ _ _ _ _ _ _ _ _ hf hd h
theorem fast (i S) (p : PostCommit G β) : ∀ k d v x new c, Fine p k (fun _ _ => True) → Deep p d → (∀ j, Few (x j) 1) →
    Few (fastSession t i S p v x new c) (k + d * (G.n * 5 + 1025) + (G.n * 5 + 1)) := by
  induction p with
  | ask y f ih =>
    intro k d v x new c hf hd h
    rw [fastSession]
    exact (bind (oracles (calls_serve ..)) fun _ => ih _ _ _ _ _ _ _ (hf.2 _) (hd _) h).le (by have := hf.1; omega)
  | done b => intro k d v x new c _ _ h; simp only [fastSession]; exact ((gather h).then' fun _ => pure _ _).le (by omega)
  | fail => intro k d v x new c _ _ h; simp only [fastSession]; exact ((gather h).then' fun _ => pure _ _).le (by omega)
  | send f k ih =>
    intro n d v x new c hf hd h
    obtain ⟨d, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd.1).symm⟩
    simp only [fastSession]
    exact le (bind (m := 1024 + d * (G.n * 5 + 1025) + (G.n * 5 + 1)) (gather h) fun y => ite (pure _ _)
      (ite (pure _ _) (ih _ _ _ d _ _ _ _ (hf _ _) (hd.2 _ _) fun _ => move _))) (by ring_nf; omega)
theorem making (D : Driver G) (i) : Few (coordKeygen D i) (170 * G.n + 8250) := by
  rw [coordKeygen]
  refine le (bind (m := 50 * G.n + 8203) (early _ _ _ _ _ _ (Deep.member _ _)) fun y => ?_) (by omega)
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _ _
  refine le (bind (m := 45 * G.n + 8202) (gather fun _ => move _) fun y => ite (pure _ _) ?_) (by omega)
  refine le (bind (m := 5 * G.n + 2) (lateD _ _ _ _ 1024 7 _ _ _ _ _ _ ?_ (Deep.keyTests _ _ _ _) fun _ => move _) fun y => ?_) (by omega)
  · unfold keyTests
    refine fine_bind (fine_opened _ _ _ _ fun v => ?_)
    refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun A => ?_)
    refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun g => ?_)
    exact fine_bind (fine_spread _ _ _ _ _ _ fun y => fine_bind (fine_require _ (fine_bind (fine_require _ (Fast.Top.fine_tagTest _ _ _ _ _ _ _ trivial)))))
  rcases y with y | ⟨_ | b, c⟩
  exacts [pure _ _, pure _ _, le (bind (move _) fun _ => then' (gather fun _ => move _) fun _ => pure _ _) (by omega)]
end Few

theorem cost_drop {p : Prog (Move G ⊕ Question G) (Two Move.Reply fun _ => CorruptReply G) α} {n P} (h : Cost (p.via dropQ) n P) : Cost p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
def FewS (p : Recording G α) (n : ℕ) (P : α → Prop) : Prop := ∀ m, Cost (p m) n fun r => P r.1
theorem FewS.of {p : Recording G α} {f : α → β} {q : Coordinator G β} {n} (e : f <$> forgetCommands p = q) (h : Few q n) : FewS p n fun _ => True := fun m =>
  cost_drop (.of (Law.calls_map.1 (show Law.Calls _ ((fun r : α × CoordRuns G => (f r.1, r.2)) <$> forgetCommands p m) n from (e ▸ h : Few (f <$> forgetCommands p) n) m |>.calls)))
theorem FewS.bind {p : Recording G α} {f : α → Recording G β} {n m P P'} (h : FewS p n P) (hf : ∀ a, P a → FewS (f a) m P') : FewS (p >>= f) (n + m) P' :=
  fun s => (h s).bind fun a ha => hf a.1 ha a.2
theorem FewS.then' {p : Recording G α} {f : α → Recording G β} {n P P'} (h : FewS p n P) (hf : ∀ a, P a → FewS (f a) 0 P') : FewS (p >>= f) n P' :=
  h.bind hf
theorem FewS.pure {a : α} {n} {P : α → Prop} (h : P a) : FewS (Pure.pure a : Recording G α) n P := fun _ => h
theorem FewS.map {p : Recording G α} {f : α → β} {n} {P : β → Prop} (h : FewS p n fun a => P (f a)) : FewS (f <$> p) n P :=
  fun s => (h s).bind (m := 0) fun _ h => h
theorem FewS.le {p : Recording G α} {n m P} (h : FewS p n P) (l : n ≤ m) : FewS p m P := fun s => (h s).le l
theorem FewS.hear (v : View G) (c) : FewS (Recording.askCorrupt v c) 1 fun _ => True := fun _ => ⟨one_pos, fun _ => trivial⟩
def Tidy (k : ℕ) (l : List (SessionRecord G)) : Prop := l.length ≤ k ∧ ∀ w ∈ l, w.attempts.Pairwise (· < ·)
theorem few_waves (t : Task G) (br i S c) (n : ℕ) : ∀ p signed, FewS (Recording.sessions t br i S c n p signed) (n * (35 * G.n + 7177)) fun y => Tidy n y.2 := by
  induction n with
  | zero => exact fun _ _ _ => ⟨le_rfl, nofun⟩
  | succ n ih =>
    intro p signed
    rw [Recording.sessions]
    refine .le (.bind (m := (35 * G.n + 7176) + n * (35 * G.n + 7177)) (.hear _ _) fun a _ => ?_) (by ring_nf; omega)
    split
    swap
    · exact fun _ => ⟨Nat.zero_le _, nofun⟩
    rename_i ts m e
    have sorted := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.1
    refine .le (.bind (m := 1 + n * (35 * G.n + 7177)) (.of (drop_either t i S _ _ _ _ _ _) (.ite (.map _ (Few.fast _ _ _ 1024 6 _ _ _ _ (Fast.Top.calm_short _ _ _ _ _)
      ((Deep.fastSigning _ _ _ _ _).mono (by omega)) fun _ => .move _)) (Few.late (calm_signing _ _ _ _ _) (Deep.signing _ _ _ _ _) fun _ => .move _))) fun y _ => ?_) (by omega)
    rcases y with y | r
    · exact fun _ => ⟨Nat.zero_le _, nofun⟩
    · refine FewS.bind (.hear _ _) fun s _ => FewS.then' (ih _ _) fun q hq => FewS.pure ?_
      exact ⟨Nat.succ_le_succ hq.1, fun w hw => (List.mem_cons.1 hw).elim (fun e => by rw [e]; exact sorted) (hq.2 w)⟩
theorem few_batch (S : List (Party G)) (i key K n) :
    FewS (Recording.batch S i key K n) (135 * G.n + 3122 + n * (35 * G.n + 7177)) fun y => Tidy n y.2 := by
  rw [Recording.batch]
  refine .le (.bind (m := 15 * G.n + 3075 + n * (35 * G.n + 7177)) (.of (f := id) ((LawfulFunctor.id_map _).trans (drop_early _ _ _ _ _ _))
    (Few.early _ _ _ _ _ _ (Deep.member _ _))) fun y _ => ?_) (by omega)
  rcases y with y | ⟨κ, h, c⟩
  · exact fun _ => ⟨Nat.zero_le _, nofun⟩
  refine .le (.bind (m := n * (35 * G.n + 7177)) (.of (drop_late _ i _ _ _ _ _ _ _ _ _ _ fun j => drop_reply' ..)
    (Few.late (calm_loading _ _ _ _ _) (Deep.loading _ _ _ _ _) fun _ => .move _)) fun y _ => ?_) (by omega)
  rcases y with y | ⟨_ | p, c', l⟩
  exacts [fun _ => ⟨Nat.zero_le _, nofun⟩, fun _ => ⟨Nat.zero_le _, nofun⟩, few_waves _ _ _ _ _ _ _ _]
theorem few_life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G,
    FewS (firstBatches key K n p) (n * n * (170 * G.n + 10300)) fun y => Tidy (n * n) y.2 := by
  induction n with
  | zero => exact fun _ _ => ⟨le_rfl, nofun⟩
  | succ n ih =>
    intro p
    rw [firstBatches]
    refine .le (.bind (m := 135 * G.n + 3122 + (n + 1) * (35 * G.n + 7177) + n * n * (170 * G.n + 10300)) (.hear _ _) fun a _ => ?_) (by nlinarith)
    split
    swap
    · exact fun _ => ⟨Nat.zero_le _, nofun⟩
    refine FewS.bind (few_batch _ _ _ _ _) fun y hy => FewS.then' (ih _) fun r hr => FewS.pure ?_
    exact ⟨by have := hy.1; have := hr.1; simp only [List.length_append]; nlinarith, fun w hw => (List.mem_append.1 hw).elim (hy.2 w) (hr.2 w)⟩

theorem cost_settle (j : Party G) (o : OutputShares) (p : PostCommit G β) : ∀ y n, Fine p n (fun _ _ => True) → Cost (answerCalls j o p y) n fun r => Tame r.1 := by
  induction p with
  | ask x k ih =>
    intro y n h
    rw [answerCalls]
    exact ((Cost.of (calls_serve ..)).bind fun r _ => ih _ _ _ (h.2 _)).le (by have := h.1; omega)
  | send f k => exact fun _ _ h => h
  | _ => exact fun _ _ _ => trivial
theorem tame_taking (v : View G) (j) {p : PostCommit G β} (h : Tame p) : Tame (afterReply v j p) := by
  cases p with
  | send f k => exact h _ _
  | _ => exact h
def FaithfulState.Calm (s : FaithfulState G) : Prop := s.phase ≠ .first ∧ Tame s.lead ∧ ∀ j, Tame (s.steps j)
theorem cost_goOn (s : FaithfulState G) (i) {p lead} (h : ∀ j, Tame (p j)) (hl : Tame lead) :
    Cost (s.advance i p lead) (1024 * (G.n + 1)) fun u => Tame u.lead ∧ ∀ j, Tame (u.steps j) := by
  unfold FaithfulState.advance
  refine Cost.le (Cost.bind (m := 1024 + 0) (Cost.each fun j => cost_settle j _ _ _ _ (h j)) fun _ hy =>
    Cost.bind (cost_settle _ _ _ _ _ hl) fun _ hl => ?_) (by omega)
  exact ⟨hl, hy⟩
theorem tame_enter (s : FaithfulState G) (l j) : Tame (s.commit l j).2 := by
  unfold FaithfulState.commit
  split
  · dsimp only
    split
    exacts [calm_map (calm_loading _ _ _ _ _) _, calm_map (calm_keying _ _ _ _ _) _]
  · trivial
theorem toAsk_same (s : FaithfulState G) (i) : (s.awaitRequest i).lead = s.lead ∧ (s.awaitRequest i).steps = s.steps := by
  unfold FaithfulState.awaitRequest; split_ifs <;> exact ⟨rfl, rfl⟩
theorem loaded_calm {s : FaithfulState G} (i) (h : Tame s.lead ∧ ∀ j, Tame (s.steps j)) : (s.afterOpeningRound i).Calm := by
  refine ⟨loaded_on i, ?_⟩
  have : (s.afterOpeningRound i).lead = s.lead ∧ (s.afterOpeningRound i).steps = s.steps := by
    unfold FaithfulState.afterOpeningRound
    split_ifs
    · exact ⟨rfl, rfl⟩
    split
    · split_ifs <;> exact ⟨rfl, rfl⟩
    · exact toAsk_same ..
    · exact ⟨rfl, rfl⟩
  rwa [this.1, this.2]
theorem waved_calm {s : FaithfulState G} (i) (h : Tame s.lead ∧ ∀ j, Tame (s.steps j)) : (s.afterSessionRound i).Calm := by
  refine ⟨waved_on i, ?_⟩
  unfold FaithfulState.afterSessionRound
  split <;> exact h
theorem briefed_calm {s : FaithfulState G} (i) (h : Tame s.lead ∧ ∀ j, Tame (s.steps j)) : (s.afterShortRound i).Calm := by
  unfold FaithfulState.afterShortRound
  split
  · exact ⟨by dsimp only; split_ifs <;> nofun, h⟩
  · exact ⟨nofun, h⟩
variable (D : Driver G)
theorem cost_step {s : FaithfulState G} (h : s.Calm) (v) : Cost (s.step D v) (1024 * (G.n + 1)) fun y => y.2.Calm := by
  unfold FaithfulState.step
  split
  · exact h
  · show FaithfulState.Calm _
    split
    exacts [⟨nofun, h.2⟩, h]
  · split
    · exact Cost.map fun _ _ => h
    · split_ifs
      · exact ⟨nofun, h.2⟩
      · dsimp only
        split_ifs
        · exact Cost.map ((cost_goOn _ _ (fun j => tame_enter _ _ _) (tame_enter _ _ _)).mono le_rfl fun _ => loaded_calm _)
        · exact h
  · exact Cost.map ((cost_goOn _ _ (fun j => tame_taking _ _ (h.2.2 j)) (tame_taking _ _ h.2.1)).mono le_rfl fun u => loaded_calm (s := u.noted _) _)
  · show FaithfulState.Calm _
    cases s.pool
    · exact h
    · dsimp only [Option.elim]
      split <;> exact ⟨nofun, h.2⟩
  · cases s.pool
    · exact h
    · dsimp only [Option.elim]
      split_ifs
      · exact Cost.map ((cost_goOn _ _ (fun j => calm_map (Fast.Top.calm_short _ _ _ _ _) _) (calm_map (Fast.Top.calm_short _ _ _ _ _) _)).mono le_rfl fun _ => briefed_calm _)
      · exact Cost.map ((cost_goOn _ _ (fun j => calm_map (calm_signing _ _ _ _ _) _) (calm_map (calm_signing _ _ _ _ _) _)).mono le_rfl fun _ => waved_calm _)
  · exact Cost.map ((cost_goOn _ _ (fun j => tame_taking _ _ (h.2.2 j)) (tame_taking _ _ h.2.1)).mono le_rfl fun _ => waved_calm _)
  · exact Cost.map ((cost_goOn _ _ (fun j => tame_taking _ _ (h.2.2 j)) (tame_taking _ _ h.2.1)).mono le_rfl fun _ => briefed_calm _)
  · show FaithfulState.Calm _
    exact ⟨toAsk_on _, by rw [(toAsk_same ..).1, (toAsk_same ..).2]; exact h.2⟩
theorem cost_answer {s : FaithfulState G} (h : s.Calm) (v) : Cost (s.answer D v) (1024 * (G.n + 1)) fun y => y.2.Calm :=
  Cost.via (R' := Move.Reply) (fun z => Move.online (.ora z)) (fun _ => id) (Cost.map (cost_step D h v))
theorem cost_keyed (i) (n : ℕ) : ∀ s : FaithfulState G, (Tame s.lead ∧ ∀ j, Tame (s.steps j)) →
    Cost (FaithfulState.keygenRuns D i n s) (n * ((170 * G.n + 8250) * (1024 * (G.n + 1)))) fun u => Tame u.lead ∧ ∀ j, Tame (u.steps j) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s h
    rw [FaithfulState.keygenRuns]
    refine (Cost.bind (m := n * ((170 * G.n + 8250) * (1024 * (G.n + 1)))) (Cost.serve (I := FaithfulState.Calm) (b := 1024 * (G.n + 1))
      (fun x s hs => ?_) (Few.making D i {}) { s with phase := .early i, t := .keygen D.committee, views := none } ⟨nofun, h⟩)
      fun y hy => ?_).le (by ring_nf; omega)
    · rcases x with x | x
      exacts [⟨by omega, fun _ => hs⟩, cost_answer D hs _]
    · cases y.1.1
      exacts [ih _ hy.2.2, hy.2.2]

theorem cost_outcomes (w : SessionRecord G) (h : w.attempts.Pairwise (· < ·)) : Cost w.outcomes 1155 fun _ => True := by
  unfold SessionRecord.outcomes
  refine Cost.bind (n := 1) (m := 1154) (.of (calls_one _)) fun A _ => Cost.bind (n := 2) (m := 1152) (.of (Chain.calls_digest calls_hash ..))
    fun mu _ => Cost.bind (n := 32 * 32) (m := 128) (.of (calls_each fun τ => ?_)) fun l _ => Cost.bind (n := 128) (m := 0)
      ((Cost.mapM (n := 4) fun τ _ => ?_).le ?_) fun _ _ => trivial
  · cases (w.phase 0).digits A τ
    exacts [trivial, Chain.calls_steer calls_hash ..]
  · split
    · exact Cost.bind (m := 0) (.of (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ =>
        calls_add (m := 0) (calls_hash _) fun _ => trivial) fun _ => trivial)) fun _ _ => trivial
    · trivial
  · refine Nat.mul_le_mul_right 4 (m := 32) ((List.length_filter_le ..).trans ?_)
    rw [show (w.phase 0).attempts = w.attempts by unfold SessionRecord.phase; split_ifs <;> rfl]
    refine (List.Subperm.length_le (List.subperm_of_subset ((h.imp ne_of_lt).filter _) fun τ hτ => ?_)).trans (List.length_range (n := 32)).le
    have := of_decide_eq_true (List.mem_filter.1 hτ).2
    exact List.mem_range.2 (by_contra fun n => this (dif_neg n))
variable (G) in
/-- A bound on the moves of the network, oracle calls included. -/
def moves (D : Driver G) (n : ℕ) : ℕ := 2 ^ 24 * (G.n + 1) ^ 2 * (D.runs + n ^ 2)
/-- The network makes at most 2^24 (n + 1)^2 (r + N^2) moves, for n parties, r runs of key generation and N batches. -/
theorem few_moves (N : ℕ) : Law.Calls (fun _ => true) (network D N ()) (moves G D N) := by
  have top : Cost (Cheaters.withFirstBatches (faithful D (N + 1)).lift N ()) (D.runs * ((170 * G.n + 8250) * (1024 * (G.n + 1))) +
      N * N * (170 * G.n + 10300) * (1024 * (G.n + 1))) fun y => Tidy (N * N) y.2 := by
    refine Cost.map ?_
    change Cost (Prog.serve _ (.ask (.inr ({}, {}, none)) fun a => ((fun l => (a.key, l)) <$> firstBatches a.key
      (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) N (startFrom (G := G) a)) {}) _) _ _
    rw [Prog.serve]
    have life (a : CorruptReply G) : FewS ((fun l => (a.key, l)) <$> firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) N (startFrom (G := G) a))
        (N * N * (170 * G.n + 10300)) fun y => Tidy (N * N) y.2.2 := FewS.map (few_life a.key _ N _)
    refine Cost.bind (P := fun y => FaithfulState.Calm y.2) ?_ fun y hy => (Cost.serve (I := FaithfulState.Calm) (b := 1024 * (G.n + 1))
      (fun x s hs => ?_) (life y.1 {}) y.2 hy).mono le_rfl fun _ h => h.1
    · dsimp only [Cheaters.lift, faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Cost.map ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      · exact ⟨nofun, trivial, fun _ => trivial⟩
      · exact (cost_keyed D _ _ { left := N + 1 } ⟨trivial, fun _ => trivial⟩).mono le_rfl fun _ h => ⟨nofun, h⟩
    · rcases x with x | x
      · exact ⟨by omega, fun _ => hs⟩
      · dsimp only [Cheaters.lift, faithful]
        rw [if_neg fun e => hs.1 (by rcases e' : s.phase <;> simp [e'] at e ⊢)]
        exact cost_answer D hs _
  have outs (ws : List (SessionRecord G)) (h : Tidy (N * N) ws) : Cost (ws.mapM fun w => w.outcomes.via fun z =>
      call (R := Move.Reply) (Move.online (G := G) (.ora z))) (N * N * 1155) fun _ => True :=
    (Cost.mapM fun w hw => Cost.via (R' := Move.Reply) (fun z => Move.online (.ora z)) (fun _ => id) (cost_outcomes w (h.2 w hw))).le
      (Nat.mul_le_mul_right _ h.1)
  unfold network Cheaters.withRecords
  refine Cost.calls (P := fun _ => True) (Cost.le (Cost.bind (m := N * N * 1155 + 0) top fun y h => ?_) ?_)
  · obtain ⟨tale, ws⟩ := y
    exact Cost.bind (outs ws h) fun _ _ => trivial
  rw [Nat.add_zero]
  have a : (170 * G.n + 8250) * (1024 * (G.n + 1)) ≤ 2 ^ 24 * (G.n + 1) ^ 2 := by nlinarith
  have b : (170 * G.n + 10300) * (1024 * (G.n + 1)) + 1155 ≤ 2 ^ 24 * (G.n + 1) ^ 2 := by nlinarith
  calc _ = D.runs * ((170 * G.n + 8250) * (1024 * (G.n + 1))) + N * N * ((170 * G.n + 10300) * (1024 * (G.n + 1)) + 1155) := by ring
    _ ≤ D.runs * (2 ^ 24 * (G.n + 1) ^ 2) + N * N * (2 ^ 24 * (G.n + 1) ^ 2) := by gcongr
    _ = _ := by rw [moves]; ring
end MoulinHelped.Live
