import MoulinHelped.Counted.Proof.Coordinator.HubRep
import MoulinHelped.Counted.Proof.Programs.GameTab
open Common Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.OnBytes (Log)
variable {G : Setup} {Q α γ σ Q' : Type} {R : Q → Type} {R' : Q' → Type}

def Always (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Always P (k b) | .ask _ k => ∀ r, Always P (k r)
variable {P : α → Prop} {P' : γ → Prop}
theorem Always.bind {p : Prog Q R α} {f : α → Prog Q R γ} (h : Always P p) (e : ∀ a, P a → Always P' (f a)) : Always P' (p >>= f) := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem always_true (p : Prog Q R α) : Always (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem always_then {p : Prog Q R α} {f : α → Prog Q R γ} (e : ∀ a, Always P' (f a)) : Always P' (p >>= f) := (always_true p).bind fun a _ => e a
theorem always_map {p : Prog Q R α} {f : α → γ} (e : ∀ a, P' (f a)) : Always P' (f <$> p) := always_then e
theorem always_ite {c : Prop} {d : Decidable c} {p q : Prog Q R α} (h : Always P p) (h' : Always P q) : Always P (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem Always.serve {p : Prog Q R α} (h : Always P p) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) : ∀ s, Always (fun y => P y.1) (p.serve g s) := by
  induction p with
  | ret a => exact fun _ => h
  | draw l k ih => exact fun s b => ih b (h b) s
  | ask x k ih => exact fun s => always_then fun r => ih r.1 (h r.1) r.2
theorem Always.kept {p : Prog Q R α} (h : Always P p) (d : α) : p = (fun a => if P a then a else d) <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (if_pos h).symm
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg _ (funext fun r => ih r (h r))

def After.past : After G → ByteBlame.RoundLog G | .early _ _ _ h _ _ | .ending h => h | _ => []
def After.spend : After G → ℕ | .early .. => 0 | .ending h => h.length + 1 | _ => 1
def Stage.past : Stage G → ByteBlame.RoundLog G | .gathered _ _ _ _ _ o => o.past | _ => []
def Stage.spend : Stage G → ℕ | .gathered _ _ _ _ _ o => o.spend | _ => 1
def replayFee (π : ℕ) : ℕ := Ending.flightFee.a + Ending.flightFee.p * π
theorem replay_eq (β π : ℕ) : Ending.flightFee.pure β π = replayFee π := by simp [Poly.pure, replayFee]
theorem at_add (P Q : Programs.Poly) (β π φ) : (P.add Q).at β π φ = P.at β π φ + Q.at β π φ := by simp only [Poly.at, Poly.pure, Poly.add]; ring
theorem paid_with {P Q : Programs.Poly} {β π φ x n} (d : ℕ) (g : (P.add ⟨d, 0, 0, 0, 0, 0, 0, 0⟩).le Q) (e : n ≤ P.at β π φ + d + x) : n ≤ Q.at β π φ + x := by
  have := Poly.mono (β := β) (π := π) (φ := φ) g; rw [at_add, at_const] at this; omega
theorem paid_by {P Q : Programs.Poly} {β π φ x n} (d : ℕ) (g : (P.add ⟨d, 0, 0, 0, 0, 0, 0, 0⟩).le (Q.add Ending.flightFee))
    (e : n ≤ P.at β π φ + d + x * replayFee π) : n ≤ Q.at β π φ + (x + 1) * replayFee π := by
  have := paid_with d g e
  rw [at_add, show Ending.flightFee.at β π φ = replayFee π from by simp [Poly.at, replay_eq]] at this; rw [Nat.succ_mul]; omega
def Entry.owed : Entry G → ℕ | .early _ _ _ _ h .. | .ending _ _ h _ => h.length | _ => 0
def Next.owed : Next G → ℕ | .stop s => s.past.length | .gather _ _ _ _ _ o => o.past.length
def Paid (s s' : Stage G) : Prop := s'.past.length + s.spend ≤ s.past.length + 1
theorem post_owed (b : Turn G) (rid o y) : (Post.entry b rid o y).owed = 0 := by
  rcases o with _ | _ <;> rcases y with _ | ⟨_ | _ | _, _⟩ <;> rfl
theorem step_owed (a : ByteBlame.CorruptReply G) (s : Stage G) : Always (fun e => e.owed + s.spend ≤ s.past.length + 1) (s.step a) := by
  cases s with
  | pick c n p =>
    simp only [Stage.step]
    rcases p.pick c.a.key.committee a.search with ⟨q, _ | _ | _⟩
    exacts [le_rfl, le_rfl, always_map fun _ => le_rfl]
  | wave b rid l c n p s =>
    simp only [Stage.step]
    cases a.request.filter (Opens p ·)
    exacts [le_rfl, always_map fun _ => le_rfl]
  | gathered b l v opens y o =>
    cases o with
    | early d s k h r c =>
      have e {x} : (h ++ [x]).length + 0 ≤ h.length + 1 := by simp
      exact always_ite (Nat.zero_le _) (always_then fun _ => always_then fun _ => always_ite e <| always_ite (always_then fun _ =>
        always_ite (Nat.zero_le _) (always_map fun _ => by split_ifs <;> exact e)) e)
    | ending h => exact always_map fun _ => (Nat.zero_add _).le
    | flight rid o s k new c due =>
      refine always_ite (by
        change Entry.owed (shortStep ..) + 1 ≤ 1; unfold shortStep; split_ifs <;> first | rw [post_owed] | exact le_rfl)
        (always_ite ((congrArg (· + 1) (post_owed ..)).le) ?_)
      cases tested' l s.spread s.lists (s.echo = ∅) _ due
      exacts [(congrArg (· + 1) (post_owed ..)).le, always_ite ((congrArg (· + 1) (post_owed ..)).le)
        (always_map fun _ => le_rfl)]
    | last rid o z c => exact (congrArg (· + 1) (post_owed ..)).le
  | sums b rid o s k l c => exact always_map fun _ => le_rfl
  | _ => exact le_rfl
theorem lifeAt_past (c : Life G) (n p) : (lifeAt c n p).past = [] := by cases n <;> rfl
theorem lateAt_owed (b : Turn G) (rid o l v x new c due) (p : PostCommit G (Option ReadyBatch)) :
    Always (fun y => y.owed = 0) (lateAt b rid o l v x new c due p) := by
  induction p with
  | ask z k ih => exact always_then ih
  | _ => rfl
theorem enter_owed (e : Entry G) : Always (fun x => x.owed ≤ e.owed) e.enter := by
  have late (b : Turn G) (rid o l v x new c due p n) : Always (fun y => y.owed ≤ n) (lateAt b rid o l v x new c due p) :=
    bind_pure (lateAt b rid o l v x new c due p) ▸ (lateAt_owed ..).bind fun _ g => g.trans_le (Nat.zero_le _)
  cases e with
  | shut b y s r => exact (congrArg List.length (lifeAt_past ..)).le
  | early b d p l h v r c => cases p; exacts [late .., le_rfl, le_rfl, le_rfl]
  | late b rid o p l v x new c due => exact late ..
  | life c n p => exact (congrArg List.length (lifeAt_past ..)).le
  | waves b rid l c n p s => cases n; exacts [(congrArg List.length (lifeAt_past ..)).le, le_rfl]
  | _ => exact le_rfl
theorem runOn_paid (k : Kit G) (a : ByteBlame.CorruptReply G) (z : Now G) : Always (fun y => Paid z.1 y.1) (runOn k a z) :=
  (Always.serve (P := fun x : Next G => x.owed + z.1.spend ≤ z.1.past.length + 1) ((step_owed a z.1).bind fun e g =>
    bind_pure e.enter ▸ (enter_owed e).bind fun _ g' => le_trans (Nat.add_le_add_right g' _) g) _ _).bind fun r g => by
      obtain ⟨_ | _, s⟩ := r
      exacts [g, always_map fun _ => g]

variable {E : Library} {β j : ℕ} {v w : Val} {c : Code} {m : ℕ}
abbrev afterPart : Code := .comp (.comp .snd (.comp .snd .snd)) (.comp .snd (.comp .snd .snd))
abbrev idle : Code := .pair (.num 1) (.num 0)
theorem flights_made : Made 160 fun c => ∀ (G : Setup) E β j (s : Stage G) w, stage β j s w →
    Ev E w s (fun s u => many any 32 s.past u.snd ∧ (u.fst = num 0 ∧ s.spend = 0 ∨ u.fst = num 1 ∧ s.spend = s.past.length + 1)) c 128 := by
  refine ⟨Cost.pick .fst [idle, idle, .comp (Cost.pick .fst [.pair (.num 0) (placeCode 3), .id, idle, idle] 0) afterPart,
    idle, idle, idle, idle] 0, fun G E β j s w h => ?_, by decide +kernel⟩
  have tag {w : Val} (i : ℕ) (e : w.fst = num i) : run E .fst w = pure (num i, 1) := e ▸ rfl
  have none {w : Val} {s : Stage G} (e : s.past = []) (e' : s.spend = 1) : Ev E w s (fun s u => many any 32 s.past u.snd ∧
      (u.fst = num 0 ∧ s.spend = 0 ∨ u.fst = num 1 ∧ s.spend = s.past.length + 1)) idle 4 :=
    ⟨_, _, rfl, ⟨by rw [e]; exact many_nil.2 rfl, .inr ⟨rfl, by rw [e, e']; rfl⟩⟩, le_rfl⟩
  cases s
  case gathered b l y opens z o =>
    have g := h.2.2.2.2.2.2
    have A : Ev E w () (same w.snd.snd.snd.snd.snd.snd) afterPart 11 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine (Ev.pick (tag 2 h.1) rfl (A.comp (m' := 60) ?_)).le (by decide)
    rintro _ rfl
    cases o
    · exact (Ev.pick (tag 0 g.1) rfl (n := 9) ⟨_, _, rfl, ⟨many_mono (fun _ _ _ => trivial) g.2.1.2.2.1.1 g.2.1.2.2.1.1.1, .inl ⟨rfl, rfl⟩⟩, le_rfl⟩).le (by decide)
    · exact (Ev.pick (tag 1 g.1) rfl (n := 1) ⟨_, _, rfl, ⟨many_mono (fun _ _ _ => trivial) g.2.1 g.2.1.1, .inr ⟨g.1, rfl⟩⟩, le_rfl⟩).le (by decide)
    · exact (Ev.pick (tag 2 g.1) rfl (none rfl rfl)).le (by decide)
    · exact (Ev.pick (tag 3 g.1) rfl (none rfl rfl)).le (by decide)
  all_goals exact (Ev.pick (tag _ h.1) rfl (none rfl rfl)).le (by decide)
theorem paid_made : Made 512 fun c => ∀ (G : Setup) E β i j (s s' : Stage G) u w, stage β i s u → stage β j s' w →
    Ev E (pair u w) (Paid s s') (sized 2) c (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β i j s s' u w h h' => ?_, ?_⟩
  · apply Ev.le
    · have F : Ev E (pair u w) s (stage β i) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
      apply use2 (Ev.comp F (flights_made.spec G E β i s))
        (Ev.comp (ev_snd h') (flights_made.spec G E β j s'))
      intro x y p q
      have A : Ev E (pair x y) s.past (many any 32) (.comp .snd .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
      have B : Ev E (pair x y) s'.past (many any 32) (.comp .snd .snd) 3 := ⟨_, _, rfl, q.1, le_rfl⟩
      exact Ev.branch (p := x.fst ≠ num 0) (t := ()) (rt := same x.fst) (c := .comp .fst .fst) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩
        (by rintro _ rfl; simp) (fun e => Ev.test (p := s'.past.length = 0) Ev.wantCode (by
          have := (p.2.resolve_left fun g => e g.1).2; unfold Paid; omega))
        fun e => Ev.test (p := s'.past.length ≤ s.past.length + 1) Ev.wantCode (by
          have := (p.2.resolve_right fun g => e (by rw [g.1]; simp)).2; unfold Paid; omega)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
