import Freshet.Proof.Late.Plan
import Common.Tools.Ring
/-! # A slot that never answers may show a uniform image

A win at the point of slot `n` needs that the slot has not answered. Until the slot is shown nothing reads its hint. The
shown value is the image of its nonce plus a shift that does not depend on the nonce, so a uniform vector may stand for it
at the cost of the ratio. After that only an answer reads the response, and an answer loses. -/
noncomputable section
namespace Freshet.Core.Late
open Common Common.Ladder ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α β σ Q : Type} {R : Q → Type} {κ : ℝ≥0∞} {n : ℕ}

/-! ## General steps -/
theorem mean_of_false {p : Prg Prop} (h : Leaves (¬ ·) p) {τ : Type} (g : Bytes → τ → PMF (Out × τ)) (s : τ) :
    mean (lawWith g p s) (fun r => ind r.1) = 0 :=
  le_antisymm (mean_le _ fun r hr => (ind_neg (lawWith_leaves h s r hr)).le) zero_le
theorem leaves_kept {k : (x : Q) → σ → Prg (R x × σ)} {Inv : σ → Prop}
    (stay : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (k x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve k s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact hs
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact leaves_seq' _ fun b => ih b hs
  | hc x f ih => simp only [serve_seq, serve_call]; exact leaves_seq (stay x s hs) fun r hr => ih r.1 hr
theorem below_right_of {P : α → Prop} {p : Prg α} (hp : Leaves P p) {f f' : α → Prg Prop}
    (e : ∀ a, P a → Below κ (f a) (f' a)) : Below κ (p >>= f) (p >>= f') := fun τ h s => by
  simp only [mean_lawWith_seq]; rw [← mean_mul]; exact mean_mono _ fun r hr => e r.1 (lawWith_leaves hp s r hr) τ h r.2
theorem below_of_same {p q p' : Prg Prop} (e : p.Same q) (h : Below κ q p') : Below κ p p' := fun τ g s => by
  rw [e]; exact h τ g s

/-! ## After the slot is shown -/
/-- The slots agree but for the response of slot `n`, which is shown and has not answered. -/
def Near (n : ℕ) (sl sl' : ℕ → Option Held) : Prop :=
  (∀ k, k ≠ n → sl k = sl' k) ∧ ∃ z z' b, sl n = some ⟨z, b, false⟩ ∧ sl' n = some ⟨z', b, false⟩
theorem Near.other {sl sl' : ℕ → Option Held} (h : Near n sl sl') {k : ℕ} (hk : k ≠ n) (e : Option Held) :
    Near n (update sl k e) (update sl' k e) :=
  ⟨fun j hj => by by_cases c : j = k; exacts [by rw [c, update_self, update_self], by rw [update_of_ne c, update_of_ne c, h.1 j hj]],
    by simpa only [update_of_ne hk.symm] using h.2⟩
theorem near_self {sl sl' : ℕ → Option Held} (h : ∀ k, k ≠ n → sl k = sl' k) (z z' b) :
    Near n (update sl n (some ⟨z, b, false⟩)) (update sl' n (some ⟨z', b, false⟩)) :=
  ⟨fun j hj => by rw [update_of_ne hj, update_of_ne hj, h j hj], z, z', b, update_self .., update_self ..⟩
theorem Near.shown {sl sl' : ℕ → Option Held} (h : Near n sl sl') (i : ℕ) : (sl i).isSome = (sl' i).isSome := by
  by_cases c : i = n
  · obtain ⟨z, z', b, e, e'⟩ := h.2
    rw [c, e, e']; rfl
  · rw [h.1 i c]
theorem Near.only {tb t} {sl sl' : ℕ → Option Held} (h : Near n sl sl') {b} (o : Only n ⟨tb, t, sl⟩ b) :
    Only n ⟨tb, t, sl'⟩ b := by
  obtain ⟨z, z', b', e, e'⟩ := h.2
  obtain ⟨⟨y, hy⟩, u⟩ := o
  obtain ⟨-, rfl, -⟩ := Held.mk.inj (Option.some.inj (e.symm.trans hy))
  exact ⟨⟨z', e'⟩, fun k y c hk => by_contra fun ne => ne (u k y c ((h.1 k ne).trans hk))⟩

variable (a : Rho × Mat)
/-- The run from a state, with the test at the point of slot `n`. -/
def endAt (n : ℕ) (host : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim))
    (A : Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)) (st : Sim) : Prg Prop :=
  A.serve host st >>= fun r => passes a (Only n) r.1 r.2
theorem passes_false {out} {st : Sim} (h : ∀ z b, st.slots n ≠ some ⟨z, b, false⟩) :
    Leaves (¬ ·) (passes a (Only n) out st) := by
  unfold passes; split
  · exact id
  · exact leaves_seq' _ fun _ => leaves_seq' _ fun _ c => c.2.1.elim fun z hz => h z _ hz
/-- A slot that has answered stays so. -/
theorem answered_stays (p : Fixed) (x : Move S.X S.Off) (st : Sim) (h : ∃ z b, st.slots n = some ⟨z, some b, true⟩) :
    Leaves (fun r => ∃ z b, r.2.slots n = some ⟨z, some b, true⟩) (simStep S a p none x st) := by
  obtain ⟨z, b, e⟩ := h
  have ne : ∀ {k v}, st.slots k = v → v ≠ some ⟨z, some b, true⟩ → n ≠ k := fun e' h c => h (by rw [← e', ← c, e])
  cases x with
  | hash x => exact leaves_map _ fun _ => ⟨z, b, e⟩
  | key r o => rw [simStep]; split <;> exact ⟨z, b, e⟩
  | «show» k g =>
    rw [simStep]; split
    · rename_i hk
      split_ifs <;> first
        | exact ⟨z, b, e⟩
        | exact leaves_seq' _ fun _ => ⟨z, b, (update_of_ne (ne hk nofun) ..).trans e⟩
    · exact ⟨z, b, e⟩
  | bind k msg w1 =>
    rw [simStep]; split
    · rename_i hk
      exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ =>
        ⟨z, b, (update_of_ne (ne hk nofun) ..).trans e⟩
    · exact ⟨z, b, e⟩
  | answer k =>
    rw [simStep]; split
    · split_ifs
      · by_cases c : n = k
        · subst c; exact ⟨_, _, update_self ..⟩
        · exact ⟨z, b, (update_of_ne c ..).trans e⟩
      · exact ⟨z, b, e⟩
    · exact ⟨z, b, e⟩
theorem lost (p : Fixed) (A) {st : Sim} (h : ∃ z b, st.slots n = some ⟨z, some b, true⟩) :
    Leaves (¬ ·) (endAt a n (simStep S a p none) A st) :=
  leaves_seq (leaves_kept (answered_stays a p) A h) fun r ⟨z, b, e⟩ => passes_false a fun _ _ c => by
    rw [e] at c; cases c

/-- The fixed values with another hint for slot `n`. -/
abbrev withHint (p : Fixed) (n : ℕ) (v : Pair) : Fixed := ⟨p.key, p.outs, p.cs, p.cs', update p.h n v⟩
theorem after (p : Fixed) (v : Pair) (A : Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)) :
    ∀ tb t sl sl', Near n sl sl' →
      (endAt a n (simStep S a (withHint p n v) none) A ⟨tb, t, sl⟩).Below (endAt a n (midStep a n p) A ⟨tb, t, sl'⟩) := by
  induction A using Prog.induction_do with
  | hp out =>
    intro tb t sl sl' h
    show (passes a (Only n) out ⟨tb, t, sl⟩).Below (passes a (Only n) out ⟨tb, t, sl'⟩)
    cases t with
    | none => exact .refl _
    | some t => exact .right _ fun ok => .right _ fun x => .pure fun c => ⟨c.1, h.only c.2⟩
  | hs β l f ih =>
    intro tb t sl sl' h
    simp only [endAt, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact .right _ fun b => ih b tb t sl sl' h
  | hc x f ih =>
    intro tb t sl sl' h
    simp only [endAt, serve_seq, serve_call, LawfulMonad.bind_assoc]
    obtain ⟨z, z', b, e, e'⟩ := h.2
    cases x with
    | hash x =>
      simp only [midStep, simStep, bind_map_left]
      exact .right _ fun o => ih o tb t sl sl' h
    | key r o => cases t <;> exact ih _ tb _ sl sl' h
    | «show» k g =>
      rcases t with _ | t
      · exact ih _ tb _ sl sl' h
      by_cases c : k = n
      · subst c
        simp only [midStep, simStep, e, e']
        exact ih _ tb _ sl sl' h
      rcases hk : sl' k with _ | w
      · have hk' : sl k = none := (h.1 k c).trans hk
        simp only [midStep, simStep, hk, hk', reduceCtorEq, Option.some.injEq, Ne.symm c, if_false, update_of_ne c]
        split_ifs
        · exact ih _ tb _ _ _ (h.other c _)
        · exact ih _ tb _ sl sl' h
      · have hk' : sl k = some w := (h.1 k c).trans hk
        simp only [midStep, simStep, hk, hk']
        exact ih _ tb _ sl sl' h
    | bind k msg w1 =>
      rcases t with _ | t
      · exact ih _ tb _ sl sl' h
      by_cases c : k = n
      · subst c
        rcases b with _ | b
        · simp only [midStep, simStep, e, e', reduceCtorEq, if_false, LawfulMonad.bind_assoc, pure_bind]
          exact .right _ fun salt => .right _ fun mu => ih _ _ _ _ _ (near_self h.1 _ _ _)
        · simp only [midStep, simStep, e, e']
          exact ih _ tb _ sl sl' h
      have hk' := h.1 k c
      rcases hk : sl' k with _ | ⟨y, _ | d, u⟩ <;> rw [hk] at hk' <;>
        simp only [midStep, simStep, hk, hk', reduceCtorEq, if_false, LawfulMonad.bind_assoc, pure_bind]
      · exact ih _ tb _ sl sl' h
      · exact .right _ fun salt => .right _ fun mu => ih _ _ _ _ _ (h.other c _)
      · exact ih _ tb _ sl sl' h
    | answer k =>
      by_cases c : k = n
      · subst c
        rcases b with _ | b
        · simp only [midStep, simStep, e, e']
          exact ih _ tb _ sl sl' h
        · simp only [midStep, simStep, e, e', ne_eq, not_true, and_false, if_false, pure_bind, reduceCtorEq, not_false_eq_true,
            and_true]
          split_ifs
          · exact fun τ g s => (mean_of_false (lost a _ _ ⟨_, _, update_self ..⟩) g s).trans_le zero_le
          · exact ih _ tb _ sl sl' h
      have hk' := h.1 k c
      rcases hk : sl' k with _ | ⟨y, _ | d, u⟩ <;> rw [hk] at hk' <;>
        simp only [midStep, simStep, hk, hk', h.shown, ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, Ne.symm c,
          pure_bind]
      · exact ih _ tb _ sl sl' h
      · exact ih _ tb _ sl sl' h
      · split_ifs
        · exact ih _ tb _ _ _ (h.other c _)
        · exact ih _ tb _ sl sl' h

/-! ## Before the slot is shown -/
/-- A move other than the showing of slot `n` reads no hint of the slot and leaves it free. -/
theorem early (p : Fixed) {x : Move S.X S.Off} {st : Sim} (h : st.slots n = none)
    (hx : ∀ g t, x = .show n g → st.t ≠ some t) (hn : n < S.cap) :
    (∀ v, simStep S a (withHint p n v) none x st = midStep a n p x st) ∧
      Leaves (fun r => r.2.slots n = none) (midStep a n p x st) := by
  obtain ⟨tb, t, sl⟩ := st
  have ne : ∀ {k v}, sl k = some v → n ≠ k := fun e c => by rw [← c, show sl n = none from h] at e; cases e
  cases x with
  | hash x => exact ⟨fun _ => rfl, leaves_map _ fun _ => h⟩
  | key r o => exact ⟨fun _ => rfl, by cases t <;> exact h⟩
  | «show» k g =>
    rcases t with _ | t
    · exact ⟨fun _ => rfl, h⟩
    have c : k ≠ n := fun c => hx g t (by rw [c]) rfl
    rcases hk : sl k with _ | w
    · simp only [midStep, simStep, hk, reduceCtorEq, Option.some.injEq, Ne.symm c, if_false, update_of_ne c, implies_true,
        true_and]
      split_ifs
      · exact (update_of_ne c.symm ..).trans h
      · exact h
    · simp only [midStep, simStep, hk, implies_true, true_and]
      exact h
  | bind k msg w1 =>
    refine ⟨fun _ => rfl, ?_⟩
    rw [midStep, simStep]; split
    · rename_i hk
      exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => (update_of_ne (ne hk) ..).trans h
    · exact h
  | answer k =>
    rcases hk : sl k with _ | ⟨y, _ | d, u⟩ <;> simp only [midStep, simStep, hk, implies_true, true_and]
    · exact h
    · exact h
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, ne hk, implies_true, true_and]
      split_ifs
      · exact (update_of_ne (ne hk) ..).trans h
      · exact h
theorem before (p : Fixed) (hn : n < S.cap) {l : PMF β} {v : β → Pair}
    (hl : ∀ t, RatioLe κ (l.map fun b => image a.2 (v b) - scale (p.cs' n) t) (unif (Vec 6 Fq)))
    (A : Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)) : ∀ st : Sim, st.slots n = none →
      Below κ (sample l >>= fun b => endAt a n (simStep S a (withHint p n (v b)) none) A st) (endAt a n (midStep a n p) A st) := by
  induction A using Prog.induction_do with
  | hp out =>
    exact fun st h τ g s => (mean_of_false (leaves_seq' _ fun _ => passes_false a (out := out) fun _ _ c => by
      rw [h] at c; cases c) g s).trans_le zero_le
  | hs γ l' f ih =>
    intro st h
    simp only [endAt, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact below_of_same (Prog.Same.sample_swap _ _ _) (Below.right _ fun c => ih c st h)
  | hc x f ih =>
    intro st h
    simp only [endAt, serve_seq, serve_call, LawfulMonad.bind_assoc]
    by_cases hx : ∀ g t, x = .show n g → st.t ≠ some t
    · obtain ⟨e, stay⟩ := early a p h hx hn
      simp only [e]
      exact below_of_same (Prog.Same.sample_comm _ _ _) (below_right_of stay fun r hr => ih r.1 r.2 hr)
    push Not at hx
    obtain ⟨g, t, rfl, ht⟩ := hx
    obtain ⟨tb, _, sl⟩ := st
    obtain rfl : _ = some t := ht
    have h' : sl n = none := h
    simp only [midStep, simStep, h', hn, reduceCtorEq, if_true, if_false, update_self, LawfulMonad.bind_assoc, pure_bind]
    intro τ k s
    simp only [mean_lawWith_sample_seq]
    refine le_trans (mean_mono _ fun b _ => after a p (v b) _ tb _ _ _ (near_self (fun _ _ => rfl) _ 0 none) τ k s) ?_
    have := (hl t.2).mean_le fun u => mean (lawWith k (endAt a n (midStep a n p) (f (some (S.form u)))
      ⟨tb, some t, update sl n (some ⟨0, none, false⟩)⟩) s) fun r => ind r.1
    rwa [mean_map] at this

/-! ## The step -/
theorem unif_sub {T : Type} [AddGroup T] [Fintype T] (u : T) : (unif T).map (· - u) = unif T :=
  Common.unif_map_equiv (Equiv.subRight u)
theorem ratio_shift {l : PMF Pair} {A : Mat} (h : RatioLe κ (l.map (Common.image A)) (unif (Vec 6 Fq))) (w : Pair)
    (d : Vec 6 Fq) : RatioLe κ (l.map fun y => Common.image A (w.1 + y.1, w.2 + y.2) - d) (unif (Vec 6 Fq)) := by
  have := h.map (· - (d - Common.image A w))
  rw [unif_sub, PMF.map_comp] at this
  refine (congrArg (fun f => RatioLe κ (l.map f) _) (funext fun y => ?_)).mp this
  rw [show (w.1 + y.1, w.2 + y.2) = w + y from rfl, Common.image_add, Function.comp]
  abel
/-- The fixed values of a run under a uniform key, from the share and the nonces of its hints. -/
def fixedAt (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Vec 6 Fq) (s : Pair) (ys : Fin S.cap → Pair) : Fixed :=
  ⟨fun o => (t + o, t), x.1, x.2, x.2, fun k => if hk : k < S.cap then
    (scale (x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩
theorem fixedAt_update (x t s) (ys : Fin S.cap → Pair) (hn : n < S.cap) (y : Pair) : fixedAt x t s (update ys ⟨n, hn⟩ y) =
    withHint (fixedAt x t s ys) n (scale (x.2 n) s.1 + y.1, scale (x.2 n) s.2 + y.2) := by
  refine congrArg (Fixed.mk _ _ _ _) (funext fun k => ?_)
  by_cases c : k = n
  · subst c; simp only [hn, dif_pos, update_self]
  · rw [update_of_ne c, fixedAt]
    dsimp only
    split
    · rw [update_of_ne fun e => c (congrArg Fin.val e)]
    · rfl
theorem idealAt_only (W : Widths) (𝒜 : Adversary S) (host : Fixed → (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)) :
    idealAt W 𝒜 a host (passes a (Only n)) = mean (lawWith (ro fun _ => unif Out) (ahead S) fun _ => none) fun x =>
      mean (unif (Vec 6 Fq)) fun t => mean (gauss₂ W.s1 W.s2) fun s => mean (each S.cap fun _ => gauss₂ W.y1 W.y2) fun ys =>
        oddsAt (endAt a n (host (fixedAt x.1 t s ys)) (𝒜 a) .empty) x.2 := by
  rw [idealAt, oddsAt_seq]
  refine congrArg _ (funext fun x => ?_)
  rw [oddsAt_sample]
  refine congrArg _ (funext fun t => ?_)
  rw [oddsAt_sample, Hints.realHints, mean_bind']
  refine congrArg _ (funext fun s => ?_)
  rw [mean_bind']
  refine congrArg _ (funext fun ys => ?_)
  rw [mean_pure']
  rfl
theorem ratio : Ratio := fun S W 𝒜 a κ n hn h => by
  rw [idealAt_only, idealAt_only, ← mean_mul]
  refine mean_mono _ fun x _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun t _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_mul, mean_each_update _ ⟨n, hn⟩ fun ys => oddsAt (endAt a n (simStep S a (fixedAt x.1 t s ys) none) _ _) _,
    mean_comm]
  refine mean_mono _ fun ys _ => ?_
  simp only [fixedAt_update]
  rw [← oddsAt_sample]
  exact before a (fixedAt x.1 t s ys) hn (fun t => ratio_shift h (scale (x.1.2 n) s.1, scale (x.1.2 n) s.2) _) (𝒜 a) .empty rfl _ _ _
end Freshet.Core.Late
