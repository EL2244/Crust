import AllLive.Proof.Sessions.FlatCell
/-! # Code that reads no mask of an honest pair and does not read the record of responses -/
noncomputable section
namespace AllLive.Proof.Mk
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {α β : Type}

def isMk : Low G → Bool | .mk .. => true | _ => false
/-- All cells but the masks of honest pairs have the values of `g`. -/
def pin (g : Tbl G) : (z : Low G) → Prog (At G) (fun _ => Vec 5 Fq) z.Ans
  | .mk i j lb k => call (i, j, lb, k)
  | z => pure (g z)
def run (g : Tbl G) (p : L G α) (T : Tb G) : PMF (α × Tb G) := lazyT (fun _ => unif _) (p.via (pin g)) T
variable (g : Tbl G)
theorem run_bind (p : L G α) (f : α → L G β) (T) : run g (p >>= f) T = (run g p T).bind fun r => run g (f r.1) r.2 := by
  rw [run, Common.via_bind, lazyT_bind]; rfl
theorem run_map (f : α → β) (p : L G α) (T) : run g (f <$> p) T = (run g p T).map fun r => (f r.1, r.2) := by
  rw [run, Common.via_map, lazyT_map]; rfl
theorem run_quiet {p : L G α} (h : Law.Calls isMk p 0) (T) : run g p T = (fixed g p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw q k ih => exact (bind_congr_on fun b hb => ih b (h b hb)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have hk : Law.Calls isMk (k (g z)) 0 := by simpa using h.2 (g z)
    cases z <;> first | exact ih _ hk | exact absurd h.1 (by simp [isMk])
def _root_.AllLive.Proof.Kept.put (K : Kept G) (σ : Sent G) : Kept G := { K with sent := σ }
structure Calm (p : LK G α) : Prop where
  calls : ∀ K, Law.Calls isMk (p K) 0
  frame : ∀ K σ, p (K.put σ) = (fun r => (r.1, r.2.put σ)) <$> p K
namespace Calm
theorem pure (a : α) : Calm (pure a : LK G α) := ⟨fun _ => trivial, fun _ _ => rfl⟩
theorem bind {p : LK G α} {f : α → LK G β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  ⟨fun K => calls_add (p := p K) (m := 0) (h.calls K) fun r => (h' r.1).calls r.2, fun K σ => by
    show p (K.put σ) >>= _ = _ <$> (p K >>= _)
    rw [h.frame, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => (h' r.1).frame r.2 σ)⟩
theorem map {p : LK G α} (f : α → β) (h : Calm p) : Calm (f <$> p) := h.bind fun _ => pure _
theorem of {p : Kept G → L G β} {φ : Kept G → β → α × Kept G} (h : ∀ K, Law.Calls isMk (p K) 0) (e : ∀ K σ, p (K.put σ) = p K)
    (e' : ∀ K σ y, φ (K.put σ) y = ((φ K y).1, (φ K y).2.put σ)) : Calm (fun K => φ K <$> p K : LK G α) :=
  ⟨fun K => Law.calls_map.2 (h K), fun K σ => by rw [e, Functor.map_map]; exact congrArg (· <$> p K) (funext (e' K σ))⟩
theorem up {p : L G α} (h : Law.Calls isMk p 0) : Calm (up p : LK G α) := of (p := fun _ => p) (fun _ => h) (fun _ _ => rfl) fun _ _ _ => rfl
theorem modify {f : Kept G → Kept G} (h : ∀ K σ, f (K.put σ) = (f K).put σ) : Calm (modify f : LK G Unit) :=
  ⟨fun _ => trivial, fun K σ => congrArg (fun K => Prog.ret ((), K)) (h K σ)⟩
theorem ite {c : Prop} {_ : Decidable c} {p q : LK G α} (h : Calm p) (h' : Calm q) : Calm (if c then p else q) := by
  split_ifs <;> assumption
theorem elim {o : Option β} {p : LK G α} {f : β → LK G α} (h : Calm p) (h' : ∀ b, Calm (f b)) : Calm (o.elim p f) := by
  cases o <;> [exact h; exact h' _]
theorem each {n : ℕ} {f : Fin n → LK G α} (h : ∀ j, Calm (f j)) : Calm (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
end Calm
variable (μ : Masking G) (b : Fixed G)
theorem quiet_call {z : Low G} (h : isMk z = false) : Law.Calls isMk (call z : L G z.Ans) 0 := calls_call _ (by simp [h])
theorem quiet_h (w x) : Law.Calls isMk ((masked μ).h b w x) 0 := by
  show Law.Calls isMk (reads true b w x) 0
  cases x <;> try exact quiet_call rfl
  · exact calls_ite trivial (quiet_call rfl)
  · simp only [reads]; cases w _; exacts [quiet_call rfl, trivial]
  · simp only [reads]; cases w _
    exacts [calls_add (m := 0) (quiet_call rfl) fun _ => Law.calls_map.2 (quiet_call rfl), trivial]
theorem calm_ask (x) : Calm (ask (masked μ) b x) := .of (p := fun K => (masked μ).h b K.written x) (fun _ => quiet_h μ b _ x)
  (fun _ _ => rfl) fun _ _ _ => rfl
theorem calm_noted (x d) : Calm (noted (masked μ) b x d) := .of (p := fun K => (masked μ).h b K.written x) (fun _ => quiet_h μ b _ x)
  (fun _ _ => rfl) fun _ _ _ => rfl
theorem calm_opens (gid j sd) : Calm (opens (masked μ) b gid j sd) :=
  .of (p := fun K => (masked μ).h b K.written (.commit gid j sd)) (fun _ => quiet_h μ b _ _) (fun _ _ => rfl) fun K σ y => by
    show (y, if (K.written _).isSome then _ else _) = _
    split_ifs <;> rfl
theorem calm_onF (p : P α) : Calm (onF (masked μ) p) := by
  induction p with
  | ret a => exact .pure a
  | draw q k ih => exact ⟨fun K y _ => (ih y).calls K, fun K σ => congrArg (Prog.draw q) (funext fun y => (ih y).frame K σ)⟩
  | ask y k ih =>
    exact Calm.bind (p := fun K => (fun o => (o, K.note (.f y) (head o))) <$> (masked μ).f y) (f := fun o => onF (masked μ) (k o))
      (.of (p := fun _ => (masked μ).f y) (fun _ => quiet_call rfl) (fun _ _ => rfl) fun _ _ _ => rfl) ih
theorem calm_known (i lb k) : Calm (known (masked μ) b i lb k) :=
  .bind (.each fun _ => .ite (.map _ (calm_ask μ b _)) (.pure _)) fun _ => .pure _
theorem quiet_steer (A t mu w) : Law.Calls isMk (G.r.steer (masked μ).f A t mu w) 0 :=
  have h (y) : Law.Calls isMk ((masked μ).f y) 0 := quiet_call rfl
  calls_add (m := 0) (Law.calls_mono (calls_each (n := 0) fun _ => Law.calls_map.2 (h _)) (by omega)) fun _ =>
    calls_add (m := 0) (Law.calls_mono (calls_each (n := 0) fun _ => Law.calls_map.2 (h _)) (by omega)) fun _ => trivial
/-- The request is no Respond that passes its checks. -/
def Plain (x : Req G) (s : Front G) : Prop := ∀ n want i gid a e lb picks bits, x = .respond n want →
  s.states[n]? = some (i, gid, .flagged a e lb picks bits) → ¬ Wanted bits want
theorem calm_step {x s} (h : Plain x s) : Calm (step (masked μ) b x s) ∧ ∀ μ', step (masked μ') b x s = step (masked μ) b x s := by
  cases x with
  | deal ek =>
    refine ⟨?_, fun _ => rfl⟩
    rw [step]; refine .ite (.pure _) (.ite (.map _ (.bind (.each fun _ => .bind (.up (calls_sample _)) fun _ =>
      .ite (.bind (calm_ask μ b _) fun _ => .bind (calm_ask μ b _) fun _ => .pure _) (.map _ (.up (calls_sample _)))) fun _ =>
        .bind (.each fun _ => ?_) fun _ => .pure _)) (.pure _))
    exact calm_ask μ b _
  | load i p =>
    refine ⟨?_, fun _ => rfl⟩
    rw [step]; split
    · exact .ite (.map _ (calm_ask μ b _)) (.pure _)
    · exact .pure _
  | commit i =>
    refine ⟨?_, fun _ => rfl⟩
    rw [step]; split
    · refine .ite (.bind (.up fun ok _ => ?_) fun _ => .elim (.pure _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .pure _) (.pure _)
      cases ok
      exacts [trivial, ⟨le_rfl, fun _ _ _ => trivial⟩]
    · exact .pure _
  | reveal n ctx msg cms sum =>
    refine ⟨?_, fun _ => rfl⟩
    rw [step]; split
    · exact .ite (.ite (.bind (calm_onF μ _) fun _ => .bind (calm_noted μ b _ _) fun _ => .bind (.up fun _ _ _ _ => trivial) fun _ =>
        .bind (.modify fun _ _ => rfl) fun _ => .pure _) (.pure _)) (.pure _)
    · exact .pure _
  | flag n sds =>
    refine ⟨?_, fun _ => rfl⟩
    rw [step]; split
    · refine .bind (.each fun _ => calm_opens μ b _ _ _) fun _ => .ite (.bind (.each fun _ => .each fun _ => ?_) fun _ =>
        .bind (.each fun _ => .up (quiet_steer μ ..)) fun _ => .bind (calm_noted μ b _ _) fun _ => .bind (.up fun ok _ => ?_) fun _ =>
          .elim (.pure _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .pure _) (.pure _)
      · exact calm_ask μ b _
      · cases ok
        exacts [trivial, fun _ _ => trivial]
    · exact .pure _
  | respond n want =>
    rcases e : s.states[n]? with _ | ⟨i, gid, _ | _ | ⟨a, c, lb, picks, bits⟩ | _⟩
    case some.flagged =>
      have w := h n want i gid a c lb picks bits rfl e
      exact ⟨by simp only [step, e, w, if_false]; exact .pure _, fun _ => by simp only [step, e, w, if_false]⟩
    all_goals exact ⟨by simp only [step, e]; exact .pure _, fun _ => by simp only [step, e]⟩
end AllLive.Proof.Mk
