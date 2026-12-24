import Freshet.Proof.Late.Plan
import ShortLived.Proof.Ahead
/-! # The value of the guessed slot may be drawn at its binding

A slot that shows a uniform image and never answers leaves its challenge and its hint unread. So the value that it sets at
its point is independent of all that was drawn ahead, and may be drawn when the slot is bound. -/
noncomputable section
namespace Freshet.Core.Late.Unsetting
open Common Common.Ladder ShortLived ShortLived.Steps ShortLived.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type}

/-- Reads of `H` may move at one place whose answer nothing uses. -/
theorem oddsAt_each_moved {β : Type} (φ : Out → β) : ∀ (N : ℕ) (z z' : Fin N → Bytes) (i : Fin N) (G : (Fin N → β) → P Prop),
    (∀ k, k ≠ i → z k = z' k) → (∀ v c T, oddsAt (G (update v i c)) T = oddsAt (G v) T) → ∀ T,
    oddsAt ((each N fun k => φ <$> (call (z k) : P Out)) >>= G) T = oddsAt ((each N fun k => φ <$> (call (z' k) : P Out)) >>= G) T
  | 0, _, _, i, _, _, _, _ => i.elim0
  | N + 1, z, z', i, G, e, h, T => by
    simp only [Common.each_succ, LawfulMonad.bind_assoc, pure_bind]
    refine Fin.cases (motive := fun i => (∀ k, k ≠ i → z k = z' k) →
      (∀ v c T, oddsAt (G (update v i c)) T = oddsAt (G v) T) → _) (fun e h => ?_) (fun j e h => ?_) i e h
    · have tail : ∀ k : Fin N, z k.succ = z' k.succ := fun k => e _ (Fin.succ_ne_zero k)
      have drop : ∀ (x : Bytes) (w : Fin N → Bytes), oddsAt ((φ <$> (call x : P Out)) >>= fun b =>
          (each N fun k => φ <$> (call (w k) : P Out)) >>= fun v => G (Fin.cons b v)) T =
          oddsAt ((each N fun k => φ <$> (call (w k) : P Out)) >>= fun v => G (Fin.cons (φ 0) v)) T := fun x w => by
        refine Eq.trans ?_ (oddsAt_unread (φ <$> (call x : P Out)) _ T)
        rw [oddsAt_seq, oddsAt_seq (φ <$> (call x : P Out))]
        refine congrArg _ (funext fun r => ?_)
        rw [oddsAt_seq, oddsAt_seq]
        refine congrArg _ (funext fun u => ?_)
        rw [← h (Fin.cons r.1 u.1) (φ 0), Fin.update_cons_zero]
      rw [drop (z 0) fun k => z k.succ, drop (z' 0) fun k => z' k.succ]
      simp only [tail]
    · rw [e 0 (Fin.succ_ne_zero j).symm, oddsAt_seq, oddsAt_seq (φ <$> (call (z' 0) : P Out))]
      refine congrArg _ (funext fun r => ?_)
      exact oddsAt_each_moved φ N (fun k => z k.succ) (fun k => z' k.succ) j (fun v => G (Fin.cons r.1 v))
        (fun k hk => e _ fun c => hk (Fin.succ_injective _ c)) (fun v c T => by rw [Fin.cons_update]; exact h _ _ _) r.2

/-- A binding that sets its point to the value `out`. -/
def setting (a : Rho × Mat) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (st : Sim) (t : Vec 6 Fq) (z : Vec 5 ℤ) (b : Bool)
    (out : Out) : Prg (Option Salt × Sim) := do
  let salt ← sample (unif Salt)
  let mu ← digest (look st.table) (PK.of a t) (formatted salt msg)
  pure (some salt, ⟨update st.table (mu ++ w1Encode w1) (some out), st.t, update st.slots k (some ⟨z, some (mu, w1), b⟩)⟩)
theorem simStep_bind (a : Rho × Mat) (p : Fixed) {g : Option ℕ} {k : ℕ} (hg : g ≠ some k) (msg w1) {st : Sim} {t z b}
    (ht : st.t = some t) (hs : st.slots k = some ⟨z, none, b⟩) :
    simStep S a p g (.bind k msg w1) st = setting a k msg w1 st t.1 z b (p.outs k) := by
  simp only [simStep, ht, hs, if_neg hg, setting, pure_bind]
theorem simStep_refused (a : Rho × Mat) (p : Fixed) (g : Option ℕ) (k : ℕ) (msg w1) {st : Sim}
    (h : ¬ ∃ t z b, st.t = some t ∧ st.slots k = some ⟨z, none, b⟩) :
    simStep S a p g (.bind k msg w1) st = pure (none, st) := by
  simp only [simStep]
  split
  · exact absurd ⟨_, _, _, ‹_›, ‹_›⟩ h
  · rfl
/-- Slot `n` shows a uniform image and never answers, and its binding sets its point to a value drawn then. -/
def freshStep (a : Rho × Mat) (n : ℕ) (p : Fixed) : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)
  | .bind k msg w1, st => if k = n then
      match st.t, st.slots k with
      | some t, some ⟨z, none, b⟩ => do
        let salt ← sample (unif Salt)
        let mu ← digest (look st.table) (PK.of a t.1) (formatted salt msg)
        let out ← sample (unif Out)
        pure (some salt, ⟨update st.table (mu ++ w1Encode w1) (some out), st.t, update st.slots k (some ⟨z, some (mu, w1), b⟩)⟩)
      | _, _ => pure (none, st)
    else simStep S a p (some n) (.bind k msg w1) st
  | x, st => simStep S a p (some n) x st

/-- Slot `k` is bound. -/
def IsBound (k : ℕ) (st : Sim) : Prop := ∃ z b c, st.slots k = some ⟨z, some b, c⟩
theorem IsBound.update {n k : ℕ} {st : Sim} (h : IsBound n st) (tb t) {e : Held} (he : k = n → e.bound ≠ none) :
    IsBound n ⟨tb, t, update st.slots k (some e)⟩ := by
  by_cases c : n = k
  · subst c
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (he rfl)
    exact ⟨e.z, b, e.answered, by simp only [update_self, ← hb]⟩
  · simpa only [IsBound, update_of_ne c] using h
theorem leaves_bound (a : Rho × Mat) (p : Fixed) (g : Option ℕ) (x : Move S.X S.Off) {n : ℕ} {st : Sim} (h : IsBound n st) :
    Leaves (fun r => IsBound n r.2) (simStep S a p g x st) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => h
  | key r o => simp only [simStep]; split <;> exact h
  | «show» k r =>
    simp only [simStep]
    split
    · rename_i hs
      split
      · have c : k ≠ n := fun c => by
          obtain ⟨z, b, d, e⟩ := h
          rw [c, e] at hs; cases hs
        split <;> exact leaves_seq' _ fun u => h.update _ _ fun e => absurd e c
      · exact h
    · exact h
  | bind k msg w1 =>
    simp only [simStep]
    split
    · refine leaves_seq' _ fun _ => leaves_seq' _ fun _ => ?_
      split <;> exact leaves_seq' _ fun _ => h.update _ _ fun _ => Option.some_ne_none _
    · exact h
  | answer k =>
    simp only [simStep]
    split
    · split
      · exact h.update _ _ fun _ => Option.some_ne_none _
      · exact h
    · exact h

theorem fresh_same_mid (a : Rho × Mat) (n : ℕ) (p : Fixed) (A : Prog (Move S.X S.Off) Move.Reply α)
    (fin : α × Sim → Prg Prop) (st : Sim) : (A.serve (freshStep a n p) st >>= fin).Same
      (sample (each 1 fun _ => unif Out) >>= fun v =>
        A.serve (midStep a n { p with outs := update p.outs n (v 0) }) st >>= fin) := by
  have refl : ∀ {β : Type} (q : Prg (β × Sim)), Along Eq q q := fun q F F' c => Prog.Same.right q fun r => c r.1 r.2 r.2 rfl
  have other : ∀ (o : Out) k msg w1 st, k ≠ n → midStep a n { p with outs := update p.outs n o } (.bind k msg w1) st =
      simStep S a p (some n) (.bind k msg w1) st := fun o k msg w1 st c => by
    simp only [midStep, simStep, update_of_ne c, reduceCtorEq, if_false, Option.some.injEq, if_neg c.symm]
  refine ahead_same (Rel := Eq) (full := fun _ st => IsBound n st)
    (k := fun v => midStep a n { p with outs := update p.outs n (v 0) }) _ ?_ ?_ ?_
    (fun a s t e => e ▸ Prog.Same.refl _) A rfl
  · rintro x st _ rfl
    cases x with
    | bind k msg w1 =>
      by_cases c : k = n
      swap
      · exact .inl ⟨_, fun v => other _ k msg w1 st c, by simp only [freshStep, if_neg c]; exact refl _⟩
      subst c
      by_cases h : ∃ t z b, st.t = some t ∧ st.slots k = some ⟨z, none, b⟩
      · obtain ⟨t, z, b, ht, hs⟩ := h
        refine .inr ⟨0, setting a k msg w1 st t.1 z b, fun v => ?_, fun o => ?_, ?_⟩
        · simp only [midStep]
          rw [simStep_bind a _ (by simp) msg w1 ht hs]
          simp only [update_self]
        · exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨_, _, _, update_self ..⟩
        · refine Along.of_same ?_ (Prog.Same.refl _) (refl _)
          unfold setting
          simp only [freshStep, if_true, ht, hs]
          exact (Prog.Same.right _ fun y => (Prog.Same.sample_comm (unif Out) _ _).symm).trans
            (Prog.Same.sample_swap (unif Salt) (unif Out) _)
      · refine .inl ⟨pure (none, st), fun v => simStep_refused a _ _ k msg w1 h, ?_⟩
        simp only [freshStep, if_true]
        split
        · exact absurd ⟨_, _, _, ‹_›, ‹_›⟩ h
        · exact refl _
    | _ => exact .inl ⟨_, fun _ => rfl, refl _⟩
  · intro i v b x st full
    cases x with
    | bind k msg w1 =>
      by_cases c : k = n
      · subst c
        obtain ⟨z, b, d, e⟩ := full
        have h : ¬ ∃ t z b, st.t = some t ∧ st.slots k = some ⟨z, none, b⟩ := fun ⟨_, _, _, _, e'⟩ => by
          rw [e] at e'; cases e'
        exact (simStep_refused a _ _ k msg w1 h).trans (simStep_refused a _ _ k msg w1 h).symm
      · exact (other _ k msg w1 st c).trans (other _ k msg w1 st c).symm
    | _ => rfl
  · intro i v x st full
    cases x <;> (simp only [midStep]; exact leaves_bound a _ _ _ full)

/-- The signer with a blank slot `n` reads neither the challenge nor the hint of that slot. -/
theorem midStep_congr (a : Rho × Mat) (n : ℕ) {p p' : Fixed} (h1 : p.key = p'.key) (h2 : p.outs = p'.outs)
    (h3 : ∀ k, k ≠ n → p.cs' k = p'.cs' k ∧ p.h k = p'.h k) : midStep (S := S) a n p = midStep a n p' := by
  funext x st
  cases x with
  | «show» k r =>
    by_cases c : n = k
    · simp only [midStep, simStep, c, if_true]
    · simp only [midStep, simStep, (h3 k (Ne.symm c)).1, (h3 k (Ne.symm c)).2]
  | _ => simp only [midStep, simStep, h1, h2]

/-- The run after the values were drawn ahead. -/
def after (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat)
    (host : Fixed → (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)) (fin : Bytes × Salt × Sig → Sim → Prg Prop)
    (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) : Prg Prop := do
  let t ← sample (unif (Vec 6 Fq))
  let y ← sample (Hints.realHints W fun k : Fin S.cap => cs k)
  let r ← (𝒜 a).serve (host ⟨fun o => (t + o, t), outs, cs, cs, spread y.2⟩) .empty
  fin r.1 r.2
theorem idealAt_eq (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) (host fin) : idealAt W 𝒜 a host fin =
    mean (each S.cap fun _ => unif Out) fun v =>
      oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 48 (v k)) : Prg Out)) >>= fun cs =>
        after W 𝒜 a host fin (spread v) (spread cs)) fun _ => none := by
  unfold idealAt ahead
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [oddsAt_sample, ← unif_pi]
  rfl
theorem after_mid (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) (i : Fin S.cap) (fin outs) (cs : Fin S.cap → Fin 256 → ℤ)
    (c T) : oddsAt (after W 𝒜 a (midStep a i) fin outs (spread (update cs i c))) T =
      oddsAt (after W 𝒜 a (midStep a i) fin outs (spread cs)) T := by
  simp only [after, oddsAt_sample, Hints.realHints, mean_bind', mean_pure']
  refine congrArg _ (funext fun t => congrArg _ (funext fun s => congrArg _ (funext fun ys => ?_)))
  refine congrArg (fun h => oddsAt ((𝒜 a).serve h .empty >>= fun r => fin r.1 r.2) T) ?_
  refine midStep_congr a i (by rfl) (by rfl) fun k hk => ?_
  refine ⟨spread_update cs i c hk, ?_⟩
  simp only [spread]
  split
  · rw [update_of_ne fun e => hk (congrArg Fin.val e)]
  · rfl

/-- **The value of slot `n` may be drawn at its binding.** -/
theorem mid_eq_fresh (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) {n : ℕ} (hn : n < S.cap) (fin) :
    idealAt W 𝒜 a (midStep a n) fin = idealAt W 𝒜 a (freshStep a n) fin := by
  rw [idealAt_eq, idealAt_eq, mean_each_update _ ⟨n, hn⟩, mean_comm]
  refine congrArg _ (funext fun v => ?_)
  have moved : ∀ o, oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 48 (update v ⟨n, hn⟩ o k)) : Prg Out)) >>=
      fun cs => after W 𝒜 a (midStep a n) fin (spread (update v ⟨n, hn⟩ o)) (spread cs)) (fun _ => none) =
      oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 48 (v k)) : Prg Out)) >>=
      fun cs => after W 𝒜 a (midStep a n) fin (update (spread v) n o) (spread cs)) fun _ => none := fun o => by
    have e : spread (update v ⟨n, hn⟩ o) = update (spread v) n o := funext fun k => by
      by_cases c : k = n
      · subst c; rw [spread_lt _ hn, update_self, update_self]
      · rw [spread_update v ⟨n, hn⟩ o c, update_of_ne c]
    rw [e]
    exact oddsAt_each_moved sampleInBall _ _ _ ⟨n, hn⟩ _ (fun k hk => by rw [update_of_ne hk])
      (fun cs c T => after_mid W 𝒜 a ⟨n, hn⟩ fin _ cs c T) _
  simp only [moved, oddsAt_seq (each S.cap _)]
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  simp only [after, oddsAt_sample]
  rw [mean_comm]
  refine congrArg _ (funext fun t => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun y => ?_)
  rw [oddsAt_of_same (fresh_same_mid a n _ (𝒜 a) (fun r => fin r.1 r.2) .empty), oddsAt_sample,
    mean_each_update _ 0]
  simp only [update_self, mean_const]
end Freshet.Core.Late.Unsetting
