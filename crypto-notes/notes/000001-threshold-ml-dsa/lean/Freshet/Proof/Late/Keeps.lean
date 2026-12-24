import Freshet.Proof.Late.Plan
import Freshet.Proof.Late.Fits
import ShortLived.Proof.Keeps
/-! # The simulated signer on real hints

A win needs challenges that fit the budget, and then every slot keeps its challenge. With the challenges known at the start,
the nonces may be drawn at the start too. The shown value `Ā X^g y` is `Ā h - c Ā s` for the hint `h = c s + X^g y` of the rotated
share, and the response is the hint's first part. Exact Gaussians do not change under rotations. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function
open ShortLived.Plan (hintOf image_hint rotP_rotP_neg same_rot)
open scoped ENNReal
variable {S : Signer} {W : Widths}

namespace Keep
/-! ## After the key -/
/-- What the simulated signer keeps of the real slot `e` with the challenge `c`, for the rotated share `s'`. -/
def heldOf (s' : Pair) (c : Fin 256 → ℤ) (e : Slot) : Held :=
  ⟨scale c s'.1 + rot e.g e.y.1, e.bound.map fun b => (b.mu, b.w1), e.answered⟩
/-- The real state and the simulated one agree: the same key and set points, the simulated share is the real share turned by
the key's rotation, the slots correspond, and each binding holds the challenge of its slot. -/
def Agree (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (T : Vec 6 Fq) (g : Setting (Plan.exact S W)) (st : Sim) : Prop :=
  g.st.t = some T ∧ st.t = some (T, image a.2 s') ∧ rot g.st.r g.st.s.1 = s'.1 ∧ g.table = st.table ∧
    (∀ k, st.slots k = (g.st.slots k).map (heldOf s' (cs k))) ∧
    ∀ k e b, g.st.slots k = some e → e.bound = some b → b.c = cs k
theorem Agree.update {a cs s' T} {g : Setting (Plan.exact S W)} {st : Sim} (h : Agree a cs s' T g st) (k : ℕ) (e : Slot)
    (he : ∀ b, e.bound = some b → b.c = cs k) {e' : Held} (he' : e' = heldOf s' (cs k) e) (tb : Bytes → Option Out) :
    Agree a cs s' T (⟨{ g.st with slots := update g.st.slots k (some e) }, tb⟩ : Setting (Plan.exact S W))
      ⟨tb, st.t, update st.slots k (some e')⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, rfl, fun i => ?_, fun i x b hx hb => ?_⟩
  · by_cases c : i = k
    · subst c; simp only [update_self, he', Option.map_some]
    · simp only [update_of_ne c]; exact h.2.2.2.2.1 i
  · by_cases c : i = k
    · subst c
      simp only [update_self, Option.some.injEq] at hx
      exact he b (hx ▸ hb)
    · simp only [update_of_ne c] at hx; exact h.2.2.2.2.2 i x b hx hb

/-- The real signer with the set values and the challenges given. -/
abbrev leftHost (W : Widths) (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) :
    (x : Move S.X S.Off) → Setting (Plan.exact S W) → Prg (x.Reply × Setting (Plan.exact S W)) :=
  setWith (Plan.exact S W) a fun k => pure (outs k, cs k)
/-- The simulated signer with the hints of the share `s'` and of the nonces `v`. -/
def rightHost (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (v : Fin S.cap → Pair) :
    (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim) :=
  simStep S a ⟨fun o => (image a.2 s' + o, image a.2 s'), outs, cs, kept S cs,
    fun k => if hk : k < S.cap then hintOf s' (kept S cs k) (v ⟨k, hk⟩) else 0⟩ none

theorem filled {ss : ℕ → Option Held} {i k : ℕ} {e : Held} (h : ss i ≠ none) : update ss k (some e) i ≠ none := by
  by_cases c : i = k
  · subst c; simp
  · rwa [update_of_ne c]
theorem right_full {a outs cs s' v} (i : ℕ) (x : Move S.X S.Off) (st : Sim) (hi : st.slots i ≠ none) :
    Leaves (fun r => r.2.slots i ≠ none) (rightHost (S := S) a outs cs s' v x st) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => hi
  | key r o => simp only [rightHost, simStep]; split <;> exact hi
  | answer k =>
    simp only [rightHost, simStep]; split
    · split
      · exact filled hi
      · exact hi
    · exact hi
  | «show» k g =>
    simp only [rightHost, simStep]
    split
    · split
      · exact leaves_seq' _ fun _ => filled hi
      · exact hi
    · exact hi
  | bind k msg w1 =>
    simp only [rightHost, simStep]
    split
    · exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => filled hi
    · exact hi
theorem right_unread {a outs cs s'} (i : Fin S.cap) (v : Fin S.cap → Pair) (b : Pair) (x : Move S.X S.Off) (st : Sim)
    (hi : st.slots i ≠ none) : rightHost a outs cs s' (update v i b) x st = rightHost a outs cs s' v x st := by
  cases x with
  | «show» k g =>
    obtain ⟨tb, t, ss⟩ := st
    rcases t with _ | t
    · rfl
    rcases e : ss k with _ | e'
    swap
    · simp only [rightHost, simStep, e]
    have c : k ≠ i := fun c => hi (c ▸ e)
    have : (if hk : k < S.cap then hintOf s' (kept S cs k) (update v i b ⟨k, hk⟩) else 0) =
        if hk : k < S.cap then hintOf s' (kept S cs k) (v ⟨k, hk⟩) else 0 := by
      split
      · rw [update_of_ne fun e => c (congrArg Fin.val e)]
      · rfl
    simp only [rightHost, simStep, e, this]
  | _ => rfl

theorem step_agree {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ k < S.cap, kept S cs k = cs k) {s' : Pair} {T : Vec 6 Fq} (x : Move S.X S.Off)
    (g : Setting (Plan.exact S W)) (st : Sim) (h : Agree a cs s' T g st) :
    (∃ f, (∀ v, rightHost a outs cs s' v x st = f) ∧ Along (Agree a cs s' T) (leftHost W a outs cs x g) f) ∨
      ∃ i : Fin S.cap, ∃ f : Pair → Prg (x.Reply × Sim), (∀ v, rightHost a outs cs s' v x st = f (v i)) ∧
        (∀ b, Leaves (fun r => r.2.slots i ≠ none) (f b)) ∧
        Along (Agree a cs s' T) (leftHost W a outs cs x g) (sample (gauss₂ W.y1 W.y2) >>= f) := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  obtain ⟨tb', t', ss'⟩ := st
  obtain ⟨rfl, rfl, hr, rfl, hs, hb⟩ : t = some T ∧ t' = some (T, image a.2 s') ∧ rot r s.1 = s'.1 ∧ tb = tb' ∧ _ := id h
  dsimp only at hs hb
  cases x with
  | hash x => exact .inl ⟨_, fun _ => rfl, Along.map _ h⟩
  | key r' o => exact .inl ⟨_, fun _ => rfl, Along.pure h⟩
  | answer k =>
    refine .inl ⟨rightHost a outs cs s' 0 (.answer k) ⟨tb, _, ss'⟩, fun _ => rfl, ?_⟩
    have e' := hs k
    rcases e : ss k with _ | ⟨y, rg, _ | b, an⟩
    · rw [e] at e'
      simp only [leftHost, setWith, step, rightHost, simStep, e, e', Option.map_none]
      exact Along.pure h
    · rw [e] at e'
      simp only [leftHost, setWith, step, rightHost, simStep, e, e', Option.map_some, heldOf, Option.map_none]
      exact Along.pure h
    rw [e] at e'
    have same : (∀ i ≤ k, (ss i).isSome) ↔ ((∀ i ≤ k, (ss' i).isSome) ∧ (none : Option ℕ) ≠ some k) := by
      simp only [hs, Option.isSome_map, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    simp only [leftHost, setWith, step, rightHost, simStep, e, e', Option.map_some, heldOf]
    by_cases l : ∀ i ≤ k, (ss i).isSome
    · rw [if_pos (same.1 l)]; erw [if_pos l]
      rw [hb k _ b e rfl, hr, add_comm]
      exact Along.pure (h.update k ⟨y, rg, some b, true⟩ (fun b' c => hb k _ b' e c) rfl tb)
    · rw [if_neg (mt same.2 l)]; erw [if_neg l]
      exact Along.pure h
  | bind k msg w1 =>
    refine .inl ⟨rightHost a outs cs s' 0 (.bind k msg w1) ⟨tb, _, ss'⟩, fun _ => rfl, ?_⟩
    have e' := hs k
    rcases e : ss k with _ | ⟨y, rg, _ | b, an⟩
    · rw [e] at e'
      simp only [leftHost, setWith, rightHost, simStep, e, e', Option.map_none]
      exact Along.pure h
    swap
    · rw [e] at e'
      simp only [leftHost, setWith, rightHost, simStep, e, e', Option.map_some, heldOf]
      exact Along.pure h
    rw [e] at e'
    simp only [leftHost, setWith, rightHost, simStep, e, e', Option.map_some, heldOf, Option.map_none, reduceCtorEq, if_false,
      pure_bind]
    exact Along.seq _ fun salt => Along.seq _ fun mu => Along.pure
      (h.update k ⟨y, rg, some ⟨msg, w1, salt, mu, cs k⟩, an⟩ (fun _ c => Option.some.inj c ▸ rfl) rfl _)
  | «show» k rg =>
    have e' := hs k
    rcases e : ss k with _ | e1
    swap
    · rw [e, Option.map_some] at e'
      refine .inl ⟨pure (none, ⟨tb, some (T, image a.2 s'), ss'⟩), fun _ => by simp only [rightHost, simStep, e'], ?_⟩
      simp only [leftHost, setWith, step, e]; exact Along.pure h
    rw [e, Option.map_none] at e'
    by_cases l : k < S.cap
    swap
    · refine .inl ⟨pure (none, ⟨tb, some (T, image a.2 s'), ss'⟩), fun _ => by simp only [rightHost, simStep, e', if_neg l], ?_⟩
      simp only [leftHost, setWith, step, e]; erw [if_neg l]; exact Along.pure h
    refine .inr ⟨⟨k, l⟩, fun b => pure (some (S.form (image a.2 b)), ⟨tb, some (T, image a.2 s'),
      update ss' k (some ⟨(hintOf s' (cs k) b).1, none, false⟩)⟩), fun v => ?_,
      fun b => (show update ss' k _ k ≠ none by simp), ?_⟩
    · simp only [rightHost, simStep, e', if_pos l, dif_pos l, image_hint, reduceCtorEq, if_false, pure_bind, hc k l]
    · simp only [leftHost, setWith, step, e]; erw [if_pos l]
      show Along _ (sample (gauss₂ W.y1 W.y2) >>= fun y => pure (some (S.form (image a.2 (rotP rg y))),
        (⟨⟨s, some T, r, update ss k (some ⟨y, rg, none, false⟩)⟩, tb⟩ : Setting (Plan.exact S W)))) _
      refine Along.of_same (same_rot (W := W) (-rg) _) (Prog.Same.refl _) (Along.seq _ fun b => ?_)
      rw [rotP_rotP_neg]
      exact Along.pure (h.update k ⟨rotP (-rg) b, rg, none, false⟩ (fun _ c => nomatch c)
        (by simp only [heldOf, hintOf, rotP, rot_rot_neg, Option.map_none]) tb)

/-- The tests at the end of the two games. -/
abbrev leftEnd (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (r : (Bytes × Salt × Sig) × Setting (Plan.exact S W)) : Prg Prop :=
  testR (look r.2.table) a (True → Fits S.B (List.ofFn fun k : Fin S.cap => cs k)) r.1 r.2.st
abbrev rightEnd (S : Signer) (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (r : (Bytes × Salt × Sig) × Sim) : Prg Prop :=
  test S a cs r.1 r.2
/-- A bound slot of the simulated signer comes from a bound slot of the real one. -/
theorem held_iff {a cs s' T} {g : Setting (Plan.exact S W)} {st : Sim} (h : Agree a cs s' T g st) {k z b c} :
    st.slots k = some ⟨z, some b, c⟩ ↔ ∃ e b', g.st.slots k = some e ∧ e.bound = some b' ∧ b = (b'.mu, b'.w1) ∧
      c = e.answered ∧ z = scale (cs k) s'.1 + rot e.g e.y.1 := by
  rw [h.2.2.2.2.1 k]
  rcases g.st.slots k with _ | ⟨y, rg, _ | b', an⟩ <;> simp [heldOf, eq_comm, and_comm, and_assoc, and_left_comm]
theorem end_eq {a cs s' T} {g : Setting (Plan.exact S W)} {st : Sim} (h : Agree a cs s' T g st) (out : Bytes × Salt × Sig) :
    leftEnd a cs (out, g) = rightEnd S a cs (out, st) := by
  simp only [leftEnd, rightEnd, testR, test, h.1, h.2.1, h.2.2.2.1]
  refine congrArg _ (funext fun ok => congrArg _ (funext fun mu => congrArg _ (propext ?_)))
  refine and_congr_right' (and_congr (by simp) (and_congr ⟨fun p k z b e => ?_, fun p k e b he an hb => ?_⟩
    ⟨fun p k j z z' b c d e e' => ?_, fun p k j e e' b b' he he' hb hb' m w => ?_⟩))
  · obtain ⟨x, b', hx, hb, rfl, an, -⟩ := (held_iff h).1 e
    exact p k x b' hx an.symm hb
  · exact p k _ (b.mu, b.w1) ((held_iff h).2 ⟨e, b, he, hb, rfl, an.symm, rfl⟩)
  · obtain ⟨x, b1, hx, hb, rfl, -, -⟩ := (held_iff h).1 e
    obtain ⟨x', b2, hx', hb', q, -, -⟩ := (held_iff h).1 e'
    exact p k j x x' b1 b2 hx hx' hb hb' (congrArg Prod.fst q) (congrArg Prod.snd q)
  · exact p k j _ _ (b.mu, b.w1) _ _ ((held_iff h).2 ⟨e, b, he, hb, rfl, rfl, rfl⟩)
      ((held_iff h).2 ⟨e', b', he', hb', by rw [m, w], rfl, rfl⟩)
theorem after_same {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ} (hc : ∀ k < S.cap, kept S cs k = cs k)
    {s' : Pair} {T : Vec 6 Fq} (p : Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)) {g : Setting (Plan.exact S W)}
    {st : Sim} (h : Agree a cs s' T g st) : (p.serve (leftHost W a outs cs) g >>= leftEnd a cs).Same
      (sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v => p.serve (rightHost a outs cs s' v) st >>= rightEnd S a cs) :=
  ahead_same (Rel := Agree a cs s' T) (full := fun i st => st.slots i ≠ none) _ (step_agree hc)
    (fun i v b x st => right_unread i v b x st) (fun i _ x st => right_full i x st)
    (fun out _ _ h => Prog.Same.of_eq (end_eq h out)) p h

/-! ## Before the key -/
theorem before_same {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ} (hc : ∀ k < S.cap, kept S cs k = cs k)
    (p : Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)) (tb : Bytes → Option Out) :
    (sample (gauss₂ W.s1 W.s2) >>= fun s =>
      p.serve (leftHost W a outs cs) ⟨⟨s, none, 0, fun _ => none⟩, tb⟩ >>= leftEnd a cs).Same
    (sample (gauss₂ W.s1 W.s2) >>= fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
      p.serve (rightHost a outs cs s v) ⟨tb, none, fun _ => none⟩ >>= rightEnd S a cs) := by
  have swap : ∀ {β : Type} (q : Prg β) (F : β → Pair → Prg Prop) (F' : β → Pair → (Fin S.cap → Pair) → Prg Prop),
      (∀ b, (sample (gauss₂ W.s1 W.s2) >>= F b).Same (sample (gauss₂ W.s1 W.s2) >>= fun s =>
        sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= F' b s)) →
      (sample (gauss₂ W.s1 W.s2) >>= fun s => q >>= fun b => F b s).Same (sample (gauss₂ W.s1 W.s2) >>= fun s =>
        sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v => q >>= fun b => F' b s v) := fun q F F' e =>
    ((Prog.Same.sample_comm _ q fun s b => F b s).trans (Prog.Same.right q e)).trans
      ((Prog.Same.sample_comm _ q fun s b => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= F' b s).symm.trans
        (Prog.Same.right _ fun s => (Prog.Same.sample_comm _ q fun v b => F' b s v).symm))
  induction p using Prog.induction_do with
  | hp out => exact Prog.Same.right _ fun s => (Prog.Same.sample_const _ _).symm
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact swap (sample l) _ _ ih
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    cases x with
    | hash x =>
      refine Prog.Same.trans (Prog.Same.right _ fun s => Prog.Same.of_eq
        (bind_map_left (fun o => (o, (⟨⟨s, none, 0, fun _ => none⟩, tb⟩ : Setting (Plan.exact S W)))) (look tb x)
          fun r => (f r.1).serve (leftHost W a outs cs) r.2 >>= leftEnd a cs)) ((swap (look tb x) _ _ ih).trans
        (Prog.Same.right _ fun s => Prog.Same.right _ fun v => Prog.Same.of_eq
          (bind_map_left (fun o => (o, (⟨tb, none, fun _ => none⟩ : Sim))) (look tb x)
            fun r => (f r.1).serve (rightHost a outs cs s v) r.2 >>= rightEnd S a cs).symm))
    | answer k => exact ih none
    | «show» k g => exact ih none
    | bind k msg w1 => exact ih none
    | key r o =>
      refine Prog.Same.trans (Prog.Same.right _ fun s => after_same (W := W) hc (s' := rotP r s)
        (T := image a.2 (rotP r s) + o) (f (some (image a.2 (rotP r s) + o)))
        (g := ⟨⟨s, some (image a.2 (rotP r s) + o), r, fun _ => none⟩, tb⟩)
        (st := ⟨tb, some (image a.2 (rotP r s) + o, image a.2 (rotP r s)), fun _ => none⟩)
        ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ c => nomatch c⟩) ?_
      exact (same_rot (W := ⟨0, 0, W.s1, W.s2⟩) r fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
        (f (some (image a.2 s + o))).serve (rightHost a outs cs s v) ⟨tb, some (image a.2 s + o, image a.2 s), fun _ => none⟩ >>=
          rightEnd S a cs).symm

/-! ## Challenges that do not fit -/
theorem below_of_lost {p : Prg Prop} (h : Leaves (¬ ·) p) (p' : Prg Prop) : p.Below p' := fun _ _ s =>
  (mean_le _ fun r hr => (ind_neg (lawWith_leaves h s r hr)).le).trans zero_le
theorem left_lost {a : Rho × Mat} {cs : ℕ → Fin 256 → ℤ} (h : ¬ Fits S.B (List.ofFn fun k : Fin S.cap => cs k))
    (r : (Bytes × Salt × Sig) × Setting (Plan.exact S W)) : Leaves (¬ ·) (leftEnd a cs r) := by
  simp only [leftEnd, testR]
  split
  · exact id
  · exact leaves_seq' _ fun _ => leaves_seq' _ fun _ w => h (w.2.1 trivial)
end Keep

open Keep in
theorem keeps : Keeps := fun S W 𝒜 => by
  rw [pr_eq, pr_eq]
  refine ENNReal.toReal_mono (oddsAt_ne_top _ _) (Prog.Below.right _ (fun a => ?_) _ _ _)
  refine (Prog.Below.of_same (Prog.Same.sample_comm _ (ahead S) _)).trans (Prog.Below.right _ fun x => ?_)
  by_cases fit : Fits S.B (List.ofFn fun k : Fin S.cap => x.2 k)
  · refine Prog.Below.of_same ((before_same (fun _ => kept_of_fits fit) (𝒜 a) _).trans (Prog.Same.symm ?_))
    exact (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun s =>
      (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun v => Prog.Same.sample_pure _ _))
  · exact below_of_lost (leaves_seq' _ fun _ => leaves_seq' _ (left_lost fit)) _
end Freshet.Core.Late
