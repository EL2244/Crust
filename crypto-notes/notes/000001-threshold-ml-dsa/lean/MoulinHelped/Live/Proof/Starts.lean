import MoulinHelped.Live.Proof.Keygen.Cap
import MoulinHelped.Live.Proof.Moves
import MoulinHelped.Live.Proof.OtherDithers
/-! # The number of runs that the network starts -/
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (o : Move G → Bool)

def Counted (p : Coordinator G α) (k : ℕ) : Prop := ∀ m, Law.Calls (Sum.elim o fun _ => false) (p m) k
def CountedS (p : Recording G α) (k : ℕ) : Prop := ∀ m, Law.Calls (Sum.elim o fun _ => false) (p m) k
variable {o} (ho : ∀ x, startsRun x = false → o x = false)
namespace Counted
variable {p p' : Coordinator G α} {n m : ℕ}
theorem le (h : Counted o p n) (l : n ≤ m) : Counted o p m := fun s => Law.calls_mono (h s) l
theorem pure (a : α) : Counted o (Pure.pure a : Coordinator G α) n := fun _ => trivial
theorem bind {f : α → Coordinator G β} (h : Counted o p n) (hf : ∀ a, Counted o (f a) m) : Counted o (p >>= f) (n + m) := fun s =>
  calls_plus (h s) fun a => hf a.1 a.2
theorem then' {f : α → Coordinator G β} (h : Counted o p n) (hf : ∀ a, Counted o (f a) 0) : Counted o (p >>= f) n := h.bind hf
theorem first {f : α → Coordinator G β} (h : Counted o p 0) (hf : ∀ a, Counted o (f a) n) : Counted o (p >>= f) n := (h.bind hf).le (by omega)
theorem map (f : α → β) (h : Counted o p n) : Counted o (f <$> p) n := fun s => Law.calls_map.2 (h s)
theorem ite {c : Prop} [Decidable c] (h : Counted o p n) (h' : Counted o p' n) : Counted o (if c then p else p') n := by split_ifs; exacts [h, h']
theorem move (x : Move G) : Counted o (MoulinHelped.move x) (o x).toNat := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem hear (v : View G) : Counted o (askCorrupt v) 0 := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem drawn (p : PMF α) : Counted o (MoulinHelped.drawn p : Coordinator G α) 0 := fun _ _ _ => trivial
theorem each {n : ℕ} {f : Fin n → Coordinator G α} {k : Fin n → ℕ} (h : ∀ j, Counted o (f j) (k j)) : Counted o (Common.each n f) (∑ j, k j) := by
  induction n with
  | zero => exact pure _
  | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun j => h j.succ).then' fun _ => pure _
include ho
theorem other (x : Move G) (h : startsRun x = false) : Counted o (MoulinHelped.move x) 0 := (move x).le (by rw [ho x h]; rfl)
theorem oracles (p : X α) : Counted o (MoulinHelped.oracles p : Coordinator G α) 0 := fun _ =>
  Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (h := fun z => call (Sum.inl (Move.online (.ora z))))
    (fun z => And.intro (by show (o (.online (.ora z))).toNat ≤ 0; rw [ho _ rfl]; rfl) fun _ => trivial) p)
theorem visit {x : Coordinator G (Response G)} (h : Counted o x n) : Counted o (MoulinHelped.visit x) n :=
  first (other ho .look rfl) fun _ => first (other ho (.online .look) rfl) fun _ => then' h fun _ => first (other ho .look rfl) fun _ =>
    first (other ho (.online .look) rfl) fun _ => then' (fun _ => trivial) fun _ => pure _
variable {t : Task G}
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} {k : Party G → ℕ} (h : ∀ j, Counted o (x j) (k j)) : Counted o (MoulinHelped.gather t v opens x) (∑ j, k j) :=
  then' (p := visits t x) (each fun j => ite ((h j).visit ho) (pure _)) fun _ => then' (hear _) fun _ => then' (fun _ => trivial) fun _ => pure _
theorem gather0 {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Counted o (x j) 0) : Counted o (MoulinHelped.gather t v opens x) 0 :=
  (gather ho h).le (by simp)
theorem ending (h : RoundLog G) (c) : Counted o (h.discloseAndReplay t c) 0 := by
  rw [ending_eq]; exact (gather0 ho fun j => other ho (.abort _) rfl).then' fun _ => pure _
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c,
    Counted o (coordBeforeCommit t key p h v c) (if h.rounds = [] then ∑ j, (o (.start j t)).toNat else 0) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure _
  | fail => exact fun h _ c => ((ending ho h c).map _).le (Nat.zero_le _)
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine then' ?_ fun y => ite (pure _) (then' (ite (drawn _) (pure _)) fun h₁ => then' (ite ((oracles ho _).map _) (ite (pure _) ?_)) fun r =>
      ite (pure _) (ite ((ending ho _ _).map _) ((ih _ _ _ _ _).le (by simp [RoundLog.push]))))
    · by_cases e : h.rounds = []
      · rw [if_pos e]; exact gather ho fun j => by rw [RoundLog.hand, if_pos (by simp [e])]; exact move _
      · rw [if_neg e]; exact gather0 ho fun j => by rw [RoundLog.hand, if_neg (by simpa using e)]; exact other ho (.reply ..) rfl
    · rcases h.rounds.length with _ | _ | _ | _ | n
      exacts [pure _, pure _, drawn _, (oracles ho _).map _, pure _]
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Counted o (x j) 0) → Counted o (coordAfterCommitWith keep t i S p v x new opens c due) 0 := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommitWith]; exact (oracles ho _).then' fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [lateD_done]; exact (gather0 ho h).then' fun _ => pure _
  | fail => intro v x new opens c due h; rw [lateD_fail]; exact (gather0 ho h).then' fun _ => pure _
  | send f k ih =>
    intro v x new opens c due h
    rw [lateD_fly]
    refine (gather0 ho h).then' fun y => ite (pure _) (ite (pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact pure _
    · exact ite (pure _) (ih _ _ _ _ _ _ _ _ fun _ => other ho (.online (.next ..)) rfl)
theorem late {i S} {p : PostCommit G β} {v x new opens c due} (h : ∀ j, Counted o (x j) 0) : Counted o (coordAfterCommit t i S p v x new opens c due) 0 := by
  rw [late_eq_lateD]; exact lateD ho _ _ _ _ _ _ _ _ _ _ h
theorem fast (i S) (p : PostCommit G β) : ∀ v x new c, (∀ j, Counted o (x j) 0) → Counted o (fastSession t i S p v x new c) 0 := by
  induction p with
  | ask y k ih => intro v x new c h; rw [fastSession]; exact (oracles ho _).then' fun _ => ih _ _ _ _ _ h
  | done b => intro v x new c h; simp only [fastSession]; exact (gather0 ho h).then' fun _ => pure _
  | fail => intro v x new c h; simp only [fastSession]; exact (gather0 ho h).then' fun _ => pure _
  | send f k ih =>
    intro v x new c h
    simp only [fastSession]
    exact (gather0 ho h).then' fun y => ite (pure _) (ite (pure _) (ih _ _ _ _ _ _ fun _ => other ho (.online (.fastNext ..)) rfl))
theorem making (D : Driver G) (i) : Counted o (coordKeygen D i) (∑ j, (o (.start j (.keygen D.committee))).toNat) := by
  rw [coordKeygen]
  refine then' (early ho _ _ _ _ _) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine (gather0 ho fun _ => other ho (.reply ..) rfl).then' fun y => ite (pure _)
    (then' (lateD ho _ _ _ _ _ _ _ _ _ _ fun _ => other ho (.online (.next ..)) rfl) fun r => ?_)
  rcases r with r | ⟨_ | b, c⟩
  exacts [pure _, pure _, (other ho (.online .look) rfl).then' fun _ => (gather0 ho fun _ => other ho (.online (.next ..)) rfl).then' fun _ => pure _]
end Counted

theorem calls_drop {p : Prog (Move G ⊕ Question G) (Two Move.Reply fun _ => CorruptReply G) α} : ∀ {n},
    Law.Calls (Sum.elim o fun _ => false) (p.via dropQ) n → Law.Calls (Sum.elim o fun _ => false) p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => intro n h; rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
namespace CountedS
variable {p : Recording G α} {n m : ℕ}
theorem of {f : α → β} {q : Coordinator G β} (e : f <$> forgetCommands p = q) (h : Counted o q n) : CountedS o p n := fun m =>
  calls_drop (Law.calls_map.1 (show Law.Calls _ ((fun r : α × CoordRuns G => (f r.1, r.2)) <$> forgetCommands p m) n from (e ▸ h : Counted o (f <$> forgetCommands p) n) m))
theorem le (h : CountedS o p n) (l : n ≤ m) : CountedS o p m := fun s => Law.calls_mono (h s) l
theorem bind {f : α → Recording G β} (h : CountedS o p n) (hf : ∀ a, CountedS o (f a) m) : CountedS o (p >>= f) (n + m) := fun s =>
  calls_plus (h s) fun a => hf a.1 a.2
theorem then' {f : α → Recording G β} (h : CountedS o p n) (hf : ∀ a, CountedS o (f a) 0) : CountedS o (p >>= f) n := h.bind hf
theorem first {f : α → Recording G β} (h : CountedS o p 0) (hf : ∀ a, CountedS o (f a) n) : CountedS o (p >>= f) n := (h.bind hf).le (by omega)
theorem map (f : α → β) (h : CountedS o p n) : CountedS o (f <$> p) n := fun s => Law.calls_map.2 (h s)
theorem hear (v : View G) (c) : CountedS o (Recording.askCorrupt v c) 0 := fun _ => ⟨le_rfl, fun _ => trivial⟩
include ho
theorem waves (t : Task G) (br i S c) (n : ℕ) : ∀ p signed, CountedS o (Recording.sessions t br i S c n p signed) 0 := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
    intro p signed
    rw [Recording.sessions]
    refine then' (hear _ _) fun a => ?_
    split
    swap
    · exact fun _ => trivial
    refine then' (of (drop_either t i S _ _ _ _ _ _) (.ite (.map _ (.fast ho _ _ _ _ _ _ _ fun _ => .other ho (.online (.fastSign ..)) rfl))
      (.late ho fun _ => .other ho (.online (.sign ..)) rfl))) fun y => ?_
    rcases y with y | r
    · exact fun _ => trivial
    · exact then' (hear _ _) fun s => then' (ih _ _) fun q _ => trivial
theorem batch (S : List (Party G)) (i key K n) : CountedS o (Recording.batch S i key K n) (∑ j, (o (.start j (.batch S.toFinset key K))).toNat) := by
  rw [Recording.batch]
  refine then' (of (f := id) ((LawfulFunctor.id_map _).trans (drop_early _ _ _ _ _ _)) (.early ho _ _ _ _ _)) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact fun _ => trivial
  refine then' (of (drop_late _ i _ _ _ _ _ _ _ _ _ _ fun j => drop_reply' ..) (.late ho fun _ => .other ho (.reply ..) rfl)) fun y => ?_
  rcases y with y | ⟨_ | p, c', l⟩
  exacts [fun _ => trivial, fun _ => trivial, waves ho _ _ _ _ _ _ _ _]
theorem life {b : ℕ} (hb : ∀ S key K, ∑ j, (o (.start j (.batch S key K))).toNat ≤ b) (key : KeyInfo) (K n : ℕ) :
    ∀ p : Selector G, CountedS o (firstBatches key K n p) (n * b) := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro p
    rw [firstBatches]
    refine first (hear _ _) fun a => ?_
    split
    swap
    · exact fun _ => trivial
    refine le (bind (m := n * b) ((batch ho _ _ _ _ _).le (hb _ _ _)) fun y => ?_) (by ring_nf; omega)
    exact then' (ih _) fun r _ => trivial
end CountedS

theorem calls_given {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {m : ℕ}
    (hf : ∀ a, P a → Law.Calls c (f a) m) : ∀ {b n}, Cost p b P → Law.Calls c p n → Law.Calls c (p.bind f) (n + m) := by
  induction p with
  | ret a => exact fun h _ => Law.calls_mono (hf a h) (Nat.le_add_left ..)
  | draw p k ih => exact fun h h' b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    intro b n h h'
    exact ⟨h'.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) (by have := h'.1; omega)⟩
include ho
theorem via_zero (p : X α) : Law.Calls o (p.via fun z => call (R := Move.Reply) (Move.online (G := G) (.ora z))) 0 :=
  calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x)))
    (fun z => And.intro (by show (o (.online (.ora z))).toNat ≤ 0; rw [ho _ rfl]; rfl) fun _ => trivial) p
theorem counted_serve (D : Driver G) {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} :
    ∀ {k s}, Law.Calls (Sum.elim o fun _ => false) p k → Law.Calls o
      (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => FaithfulState.answer D s x.2) s) k := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    intro k s h
    rcases x with x | x
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact Law.calls_mono (calls_plus (via_zero ho _) fun r => ih r.1 (h.2 r.1)) (by simp)
theorem counted_keyed (D : Driver G) (i) {b : ℕ} (hb : ∑ j, (o (.start j (.keygen D.committee))).toNat ≤ b) :
    ∀ (k : ℕ) (s : FaithfulState G), Law.Calls o (FaithfulState.keygenRuns D i k s) (k * b)
  | 0, _ => trivial
  | k + 1, s => by
    rw [FaithfulState.keygenRuns]
    refine Law.calls_mono (calls_plus (m := k * b) (counted_serve ho D ((Counted.making ho D i).le hb {})) fun y => ?_) (by ring_nf; omega)
    cases y.1.1
    exacts [counted_keyed D i hb k _, trivial]
theorem counted_calm (D : Driver G) (N : ℕ) {H : (x : Move G ⊕ Question G) → FaithfulState G → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × FaithfulState G)}
    (h1 : ∀ x s, H (.inl x) s = (·, s) <$> call x) (h2 : ∀ x s, H (.inr x) s = (faithful D N).lift.act x s)
    {p : Prog (Move G ⊕ Question G) (Two Move.Reply fun _ => CorruptReply G) α} :
    ∀ {k} {s : FaithfulState G}, s.Calm → Law.Calls (Sum.elim o fun _ => false) p k → Law.Calls o (p.serve H s) k := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw p f ih => exact fun hs h b hb => ih b hs (h b hb)
  | ask x f ih =>
    intro k s hs h
    rw [Prog.serve]
    rcases x with x | x
    · rw [h1]; exact ⟨h.1, fun r => ih r hs (h.2 r)⟩
    · have e : (faithful D N).lift.act x s = s.answer D x.2.1 := by
        dsimp only [Cheaters.lift, faithful]
        rw [if_neg fun e => hs.1 (by rcases e' : s.phase <;> simp [e'] at e ⊢)]
      rw [h2, e]
      exact Law.calls_mono (calls_given (fun y hy => ih y.1 hy (h.2 y.1)) (cost_answer D hs _) (via_zero ho _)) (by simp)
theorem network_counts (D : Driver G) (N : ℕ) {bm bb : ℕ} (hm : ∑ j, (o (.start j (.keygen D.committee))).toNat ≤ bm)
    (hb : ∀ S key K, ∑ j, (o (.start j (.batch S key K))).toNat ≤ bb) : Law.Calls o (network D N ()) (D.runs * bm + N * bb) := by
  have top : Law.Calls o (Cheaters.withFirstBatches (faithful D (N + 1)).lift N ()) (D.runs * bm + N * bb) := by
    refine Law.calls_map.2 ?_
    change Law.Calls o (Prog.serve _ (.ask (.inr ({}, {}, none)) fun a => ((fun l => (a.key, l)) <$> firstBatches a.key
      (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) N (startFrom (G := G) a)) {}) _) _
    rw [Prog.serve]
    refine calls_given (P := fun y : CorruptReply G × FaithfulState G => FaithfulState.Calm y.2) (b := D.runs * ((170 * G.n + 8250) * (1024 * (G.n + 1))))
      (fun y hy => ?_) ?_ ?_
    · exact counted_calm ho D (N + 1) (fun _ _ => rfl) (fun _ _ => rfl) hy ((CountedS.life ho hb y.1.key _ N _).map _ {})
    · dsimp only [Cheaters.lift, faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Cost.map ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      · exact ⟨nofun, trivial, fun _ => trivial⟩
      · exact (cost_keyed D _ _ { left := N + 1 } ⟨trivial, fun _ => trivial⟩).mono le_rfl fun _ h => ⟨nofun, h⟩
    · dsimp only [Cheaters.lift, faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Law.calls_map.2 ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      · trivial
      · exact counted_keyed ho D _ hm _ _
  have outs : ∀ ws : List (SessionRecord G), Law.Calls o (ws.mapM fun w => w.outcomes.via fun z =>
      call (R := Move.Reply) (Move.online (G := G) (.ora z))) 0 := fun ws => by
    induction ws with
    | nil => simp only [List.mapM_nil]; trivial
    | cons w ws ih => rw [List.mapM_cons]; exact calls_plus (m := 0) (via_zero ho _) fun _ => calls_plus (m := 0) ih fun _ => trivial
  unfold network Cheaters.withRecords
  exact calls_plus (m := 0) top fun ⟨_, ws⟩ => calls_plus (m := 0) (outs ws) fun _ => trivial
omit ho
theorem network_starts (D : Driver G) (n : ℕ) : Law.Calls startsRun (network D n ()) ((D.runs + n) * G.n) := by
  have all (t : Task G) : ∑ j : Party G, (startsRun (.start j t)).toNat ≤ G.n := by simp [startsRun]
  rw [add_mul]
  exact network_counts (fun _ h => h) D n (all _) fun _ _ _ => all _
end MoulinHelped.Live
