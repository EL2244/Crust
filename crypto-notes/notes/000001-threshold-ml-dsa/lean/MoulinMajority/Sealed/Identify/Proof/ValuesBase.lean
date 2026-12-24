import MoulinMajority.Sealed.Identify.Values
import MoulinMajority.Sealed.Identify.Proof.SureTop
/-! # Rules for cheaters that never name party j, and a frame for invariants -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
/-- No new order to party j in run 0. -/
def Calm (j : Party G) (z z' : St D) : Prop := ∀ x a n, .step j 0 (.inr x) a n ∈ z'.1.log.events → .step j 0 (.inr x) a n ∈ z.1.log.events
theorem calm_does {o : Table G} {x} (hx : ¬ ∃ y, x = .step j 0 (.inr y)) : Calm j z (does o x z).2 := by
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z <;> rw [e]
  · exact fun _ _ _ u => u
  · exact fun _ _ _ u => (List.mem_cons.1 u).resolve_left fun c => by cases c; exact hx ⟨_, rfl⟩
theorem calm_of_calls {o : Table G} {p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α} (hp : Law.Calls (fun x => decide (∃ y, x = .step j 0 (.inr y))) p 0) :
    ∀ r ∈ (fixed o (p.serve (model D).answer z.1)).support, Calm j z (r.2, z.2) := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ _ u => u
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hr
    have hx : ¬ ∃ y, x = .step j 0 (.inr y) := fun e => by simpa [e] using hp.1
    exact fun y a n u => calm_does hx y a n (ih (does o x z).1 (z := (does o x z).2) (by simpa using hp.2 _) r hr y a n u)
def Wn (o : Table G) (j : Party G) : Code D α → St D → (α → St D → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, Wn o j (k b) z Q
  | .ask (.inl x) k, z, Q => Wn o j (k (does o x z).1) (does o x z).2 Q
  | .ask (.inr x) k, z, Q => ∀ a z', j ∉ a.mute → Free o x.1 z z' → Calm j z z' → Wn o j (k a) (noted x z') Q
def Gn (o : Table G) (j : Party G) (p : Coordinator D α) (m : Held G) (z : St D) (Q : α → Held G → St D → Prop) : Prop := Wn o j (p m) z fun r => Q r.1 r.2
section
variable {o : Table G} {p : Code D α} {Q Q' : α → St D → Prop}
theorem Wn.mix (h : Wn o j p z Q) (h' : Wp o p z Q') {R : α → St D → Prop} (u : ∀ a z', Q a z' → Q' a z' → R a z') : Wn o j p z R := by
  induction p generalizing z with
  | ret a => exact u _ _ h h'
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h h'
    · exact fun a z' n hf c => ih _ (h a z' n hf c) (h' a z' hf)
theorem Wn.and (h : Wn o j p z Q) (h' : Wn o j p z Q') : Wn o j p z fun a z' => Q a z' ∧ Q' a z' := by
  induction p generalizing z with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h h'
    · exact fun a z' n hf c => ih _ (h a z' n hf c) (h' a z' n hf c)
theorem Wn.trivial : Wn o j p z fun _ _ => True := by
  induction p generalizing z with
  | ret a => exact True.intro
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with x | x; exacts [ih _, fun _ _ _ _ _ => ih _]
theorem Wn.bind {f : α → Code D β} {Q : β → St D → Prop} (h : Wn o j p z fun a z' => Wn o j (f a) z' Q) : Wn o j (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h
    · exact fun a z' n hf c => ih _ (h a z' n hf c)
theorem leaves_end {Q σ : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (f : (x : Q) → σ → Prog (Oracle G) (Oracle.Ans G) (R x × σ)) (s : σ) :
    ∀ r ∈ (fixed o (p.serve f s)).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact u
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (u b) s r hr
  | ask x k ih => intro r hr; obtain ⟨y, -, hr⟩ := mem_bind (p := f x s) hr; exact ih y.1 (u _) y.2 r hr
theorem Wn.sound (B : Cheaters D) (spare : B.Spare j) (h : Wn o j p z Q) (σ : B.σ) :
    ∀ r ∈ (fixed o ((p.serve (cheat B) σ).serve (model D).answer z.1)).support, ∃ tr, Q r.1.1 (r.2, tr) := by
  induction p generalizing z σ with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z.2, h⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [cheat, Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact ih _ (z := (does o x z).2) h σ r hr
    · rw [cheat, serve_then, Hop.fixed_bind] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have f := free_of_calls (B.apart x σ) u hu
      have n := leaves_end (spare x σ).1 _ _ u hu
      have e : y.2 = u.2 ∧ y.1.1.mute = u.1.1.mute := by
        cases hs : x.2.salt <;> rw [hs] at hy
        · cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, rfl⟩
        · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, rfl⟩
      exact ih y.1.1 (z := noted x (u.2, z.2)) (h y.1.1 _ (e.2 ▸ n) f (calm_of_calls (spare x σ).2 u hu)) y.1.2 r (by rw [e.1] at hr; exact hr)
end
section
variable {o : Table G} {p : Coordinator D α} {Q Q' : α → Held G → St D → Prop}
theorem Gn.mix (h : Gn o j p m z Q) (h' : Gives o p m z Q') {R : α → Held G → St D → Prop} (u : ∀ a m' z', Q a m' z' → Q' a m' z' → R a m' z') : Gn o j p m z R :=
  Wn.mix h h' fun _ _ => u _ _ _
theorem Gn.mono (h : Gn o j p m z Q) (u : ∀ a m' z', Q a m' z' → Q' a m' z') : Gn o j p m z Q' := Wn.mix h Wp.trivial fun _ _ a _ => u _ _ _ a
theorem Gives.toN (h : Gives o p m z Q) : Gn o j p m z Q := Wn.mix Wn.trivial h fun _ _ _ a => a
theorem Gn.and (h : Gn o j p m z Q) (h' : Gn o j p m z Q') : Gn o j p m z fun a m' z' => Q a m' z' ∧ Q' a m' z' := Wn.and h h'
theorem Gn.bind {f : α → Coordinator D β} {Q : β → Held G → St D → Prop} (h : Gn o j p m z fun a m' z' => Gn o j (f a) m' z' Q) : Gn o j (p >>= f) m z Q := Wn.bind h
theorem Gn.hear {v : Seen G V} {Q : Answer G → Held G → St D → Prop} (h : ∀ a z', j ∉ a.mute → Free o m z z' → Calm j z z' → Q a m (noted (m, v) z')) : Gn o j (askCorrupt v) m z Q := h
end

/-! ## A frame -/
/-- The code keeps I. -/
def Stays (o : Table G) (j : Party G) (I : Held G → St D → Prop) (p : Coordinator D α) : Prop := ∀ m z, I m z → Gn o j p m z fun _ => I
/-- I reads no log of the coordinator, stands while the cheaters move, and stands when mild inputs are given. -/
structure Frame (o : Table G) (j : Party G) (c : Party G → ℕ) (I : Held G → St D → Prop) (Mild : Input G V → Prop) : Prop where
  ghost : ∀ m m' z, m'.procs = m.procs → m'.missed = m.missed → I m z → I m' z
  ask : ∀ m z z' v, I m z → Free o m z z' → Calm j z z' → I m (noted (m, v) z')
  give : ∀ T x, (∀ i, Mild (x i)) → Stays o j I (give (D := D) T false c x)
  (reply : ∀ r a b s l, Mild (.reply r a b s l)) (handed : ∀ x, Mild (.handed x)) (stop : Mild .stop)
variable {o : Table G} {I : Held G → St D → Prop} {Mild : Input G V → Prop}
theorem Stays.pure (a : α) : Stays o j I (Pure.pure a : Coordinator D α) := fun _ _ b => b
theorem Stays.bind {p : Coordinator D α} {f : α → Coordinator D β} (u : Stays o j I p) (u' : ∀ a, Stays o j I (f a)) : Stays o j I (p >>= f) :=
  fun m z b => Gn.bind ((u m z b).mono fun a m₁ z₁ b₁ => u' a m₁ z₁ b₁)
theorem Stays.then {p : Coordinator D α} {f : α → Coordinator D β} {P : α → Prop} (u : Stays o j I p) (hP : ∀ m z, Gives o p m z fun a _ _ => P a)
    (u' : ∀ a, P a → Stays o j I (f a)) : Stays o j I (p >>= f) := fun m z b => Gn.bind ((u m z b).mix (hP m z) fun a m₁ z₁ b₁ k => u' a k m₁ z₁ b₁)
theorem Stays.map {p : Coordinator D α} (f : α → β) (u : Stays o j I p) : Stays o j I (f <$> p) := fun m z b => Wn.bind (u m z b)
theorem Stays.point (x : Point G) : Stays o j I (point x : Coordinator D _) := fun _ _ b => b
theorem Stays.expand (u rid salt i k) : Stays o j I (expand u rid salt i k : Coordinator D _) := .map _ (.point _)
theorem Stays.drawn (p : PMF α) : Stays o j I (drawn p : Coordinator D _) := fun _ _ b _ _ => b
theorem Stays.oracles (p : X α) : Stays o j I (oracles p : Coordinator D _) := fun m z b => by
  refine Wn.bind (p := p.via _) ?_
  induction p with
  | ret a => exact b
  | draw p k ih => exact fun a _ => ih a
  | ask x k ih => exact ih _
theorem Stays.each {n : ℕ} {f : Fin n → Coordinator D α} (u : ∀ k, Stays o j I (f k)) : Stays o j I (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (u 0).bind fun _ => (ih fun k => u k.succ).bind fun _ => .pure _
theorem Stays.mapM {γ : Type} {f : γ → Coordinator D α} (u : ∀ k, Stays o j I (f k)) (l : List γ) : Stays o j I (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (u a).bind fun _ => ih.bind fun _ => .pure _
theorem Stays.filterMapM {γ : Type} {f : γ → Coordinator D (Option α)} (u : ∀ k, Stays o j I (f k)) (l : List γ) : Stays o j I (l.filterMapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.filterMapM_cons]
    refine (u a).bind fun y => ?_
    cases y
    exacts [ih, ih.bind fun _ => .pure _]
theorem Stays.ite {P : Prop} {_ : Decidable P} {p p' : Coordinator D α} (u : Stays o j I p) (u' : Stays o j I p') : Stays o j I (if P then p else p') := by
  split <;> assumption
theorem Stays.elim {γ : Type} (y : Option γ) {p : Coordinator D α} {f : γ → Coordinator D α} (u : Stays o j I p) (u' : ∀ a, Stays o j I (f a)) :
    Stays o j I (y.elim p f) := by cases y; exacts [u, u' _]
variable (F : Frame o j c I Mild)
include F
theorem Frame.modify {f : Held G → Held G} (u : ∀ m, (f m).procs = m.procs ∧ (f m).missed = m.missed) : Stays o j I (modify f : Coordinator D _) :=
  fun m z b => F.ghost m _ z (u m).1 (u m).2 b
theorem Frame.hear (v : Seen G V) : Stays o j I (askCorrupt v : Coordinator D _) := fun m z b => Gn.hear fun _ z' _ f k => F.ask m z z' v b f k
theorem Frame.unwrapped {l v T S last x} : Stays o j I (unwrapped (D := D) l v T S last c x) := by
  unfold Identify.unwrapped
  refine .ite (.pure _) (.bind (F.modify fun m => ⟨rfl, rfl⟩) fun _ => ?_)
  refine .bind (.each fun _ => .ite (.map _ (.point _)) (.pure _)) fun y => ?_
  refine .bind (.each fun _ => .ite (.filterMapM (fun _ => .map _ (.point _)) _) (.pure _)) fun _ => .ite (.pure _) (.ite (.pure _) ?_)
  exact .bind (F.give _ _ fun _ => F.handed _) fun _ => .pure _
theorem Frame.opened {T last x} : Stays o j I (h.opened (D := D) dec t T last c x) := by
  unfold Record.opened
  refine .bind F.unwrapped fun y => ?_
  split
  · exact .ite (.pure _) (.map _ (.each fun _ => .bind (.each fun _ => .elim _ (.pure _) fun _ => .map _ (.expand _ _ _ _ _)) fun _ => .pure _))
  · exact .pure _
theorem Frame.disclose : Stays o j I (h.disclose (D := D) t c) := by
  unfold Record.disclose
  refine .bind (F.give _ _ fun _ => F.stop) fun _ => .bind F.unwrapped fun y => ?_
  split
  · refine .ite (.pure _) (.bind (.each fun _ => .ite (.bind (.mapM (fun _ => by exact .point _) _) fun _ =>
      .bind (.mapM (fun _ => by exact .point _) _) fun _ => .pure _) (.pure _)) fun _ => ?_)
    refine .ite (.pure _) (.bind (F.modify fun m => ⟨rfl, rfl⟩) fun _ => .bind (.each fun _ => .ite ?_ (.pure _)) fun _ => .pure _)
    exact .bind (.each fun _ => .ite (.bind (by exact .point _) fun _ => .bind (by exact .point _) fun _ => .pure _) (.pure _)) fun _ =>
      .bind (.each fun _ => .ite (.expand _ _ _ _ _) (.pure _)) fun _ => .pure _
  · exact .pure _
omit F in
theorem stays_wrap {T x v} : Stays o j I (h.wrap (D := D) T x v) :=
  .bind (.each fun _ => .ite (.point _) (.pure _)) fun _ => .bind (.point _) fun _ => .pure _
theorem Frame.wrapped {T x v} : ∀ m (z : St D), Gives o (h.wrap (D := D) T x v) m z fun y _ _ => ∀ i, Mild (y.2 i) := fun m z =>
  Gives.bind ((show Gives o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ => Gives.bind (Gives.point (Gives.pure fun _ => F.reply ..)))
omit F in
theorem stays_unbound {a x} : Stays o j I (h.unbound (D := D) t a x) :=
  .bind (.each fun _ => .ite (.each fun _ => .ite (.elim _ (.pure _) fun _ => .map _ (by exact .point _)) (.pure _)) (.pure _)) fun _ => .pure _
theorem Frame.salted {x} : Stays o j I (salted (D := D) x) := fun m z b =>
  (Stays.bind (p := askCorrupt { salt := some { x with h.no := m.salts } }) (F.hear _) fun a =>
    .bind (F.modify (f := fun s => { s with salts := m.salts + 1 }) fun m => ⟨rfl, rfl⟩) fun _ => .pure { x.h with no := m.salts, salt := a.salt }) m z b
theorem Frame.early {key} (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x, (∀ i, Mild (x i)) → Stays o j I (early (D := D) dec t key c p h x) := by
  induction p with
  | done κ => exact fun _ _ _ => .pure _
  | fail => exact fun _ _ _ => .map _ F.disclose
  | ask z => exact z.elim
  | send s k ih =>
    intro h x mild
    rw [Identify.early]
    refine .bind (F.give _ _ mild) fun y => ?_
    extract_lets jp
    have u (r) : Stays o j I (jp r) := by
      unfold jp
      split
      · extract_lets b jp₁
        have u₁ (r) : Stays o j I (jp₁ r) := by
          unfold jp₁
          extract_lets v v' jp₂
          have u₂ (r) : Stays o j I (jp₂ r) := .ite (.pure _) (Stays.then stays_wrap F.wrapped fun u e => .ite (.map _ F.disclose) (ih _ _ _ _ e))
          exact .ite (.bind stays_unbound u₂) (.bind (.pure _) u₂)
        refine .ite (.bind (.map _ (.oracles _)) u₁) (.ite (.bind (.pure _) u₁) ?_)
        split
        exacts [.bind (.pure _) u₁, .bind (.drawn _) u₁, .bind (.map _ (.oracles _)) u₁, .bind (.pure _) u₁]
      · exact .pure _
    split
    · refine .bind ?_ u
      cases Record.dealt t h y; exacts [.pure _, .map _ F.salted]
    · exact .bind (.map _ F.opened) u
/-- After the first input of the load or of a phase, I holds. -/
theorem Frame.late {i phase} (on' : ∀ k ∈ phase, ∀ l y, Mild (.online k l y)) (p : PostCommit G β) : ∀ (h : Record G) x opens due m z,
    (opens = false ∨ ∃ s k, p.run (fun z => o (.inl z)) = .send s k) → Gn o j (Identify.give (D := D) t.signers opens c x) m z (fun _ => I) →
    Gn o j (late (D := D) dec t i c phase p h x opens due) m z fun _ => I := by
  induction p with
  | done b => rintro _ _ _ _ _ _ (rfl | ⟨_, _, e⟩) u; exacts [Gn.bind (u.mono fun _ _ _ a => a), nomatch e]
  | fail => rintro _ _ _ _ _ _ (rfl | ⟨_, _, e⟩) u; exacts [Gn.bind (u.mono fun _ _ _ a => a), nomatch e]
  | ask y k ih =>
    intro h x opens due m z first u
    rw [Identify.late]
    refine Gn.bind (Gives.toN (Gives.oracles (eval_answered (fun z => o (.inl z)) y).1 ?_))
    rw [(eval_answered (fun z => o (.inl z)) y).2]
    exact ih _ _ _ _ _ _ _ first u
  | send s k ih =>
    intro h x opens due m z _ u
    rw [late_send]
    refine Gn.bind (u.mono fun y m₁ z₁ => (?_ : Stays o j I _) m₁ z₁)
    refine .bind (.ite F.opened (.pure _)) fun r => ?_
    rcases r with f | f
    · exact .pure _
    refine .ite (.pure _) (.elim _ (.pure _) fun g => .ite (.pure _) ?_)
    refine Stays.then (P := fun y => ∀ i, Mild (y.2 i)) (.elim _ stays_wrap fun _ => .pure _) ?_ fun y e m z b => ih _ _ _ _ _ _ m z (.inl rfl) (F.give _ _ e m z b)
    cases phase
    exacts [F.wrapped, fun _ _ => Gives.pure fun _ => on' _ rfl ..]
end MoulinMajority.Sealed.Identify.Sure
