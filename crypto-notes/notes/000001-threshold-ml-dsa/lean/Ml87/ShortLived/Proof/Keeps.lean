import Ml87.ShortLived.Proof.Ahead
import Ml87.ShortLived.Proof.Kept
import Ml87.Common.Tools.RoundingCount
import Ml87.Common.Tools.RingRot
-- A copy of `ShortLived.Proof.Keeps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The simulated signer on real values

With the challenges known at the start, the nonce of slot `k` may be drawn at the start too, and the shown value
`Ā X^g y` is `Ā h - c' Ā s` for the hint `h = c' s + X^g y` of the rotated share. Exact Gaussians do not change under
rotations, so the rotated share and nonces have the same distributions as fresh ones. A slot that is answered keeps its
challenge, so the response is the hint's first part. -/
noncomputable section
namespace ShortLived.Plan
open Common Classical Finset Function Steps
open scoped ENNReal
variable {S : Signer} {W : Widths}

/-- The hint of a slot, for the share `s'`, the kept challenge `c'` and the nonce `b`. -/
def hintOf (s' : Pair) (c' : Fin 256 → ℤ) (b : Pair) : Pair := (scale c' s'.1 + b.1, scale c' s'.2 + b.2)
theorem image_hint (A : Mat) (s' b : Pair) (c' : Fin 256 → ℤ) :
    image A (hintOf s' c' b) - scale c' (image A s') = image A b := by
  have := image_response A c' b s'
  simp only [hintOf, add_comm (scale c' _)]
  rw [this]; abel
theorem rotP_rotP_neg (g : ZMod 512) (y : Pair) : rotP g (rotP (-g) y) = y := by
  simp only [rotP, rot_rot_neg]
/-- A draw of an exact Gaussian nonce, read through a rotation. -/
theorem same_rot {α : Type} (g : ZMod 512) (F : Pair → Prg α) :
    (sample (gauss₂ W.y1 W.y2) >>= F).Same (sample (gauss₂ W.y1 W.y2) >>= fun b => F (rotP g b)) := by
  refine Prog.Same.trans ?_ (Prog.Same.sample_map _ _ F)
  rw [show (gauss₂ W.y1 W.y2).map (rotP g) = gauss₂ W.y1 W.y2 from gauss₂_rot _ _ g]

/-! ## After the key -/
/-- The left state and the right one agree: the same key and points set, the right's share is the left's share turned by
the key's rotation, and in each slot the same digest, challenge and nonce's rotation, with the right's response the hint of
the left's turned nonce. -/
def Agree (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (T : Vec 8 Fq) (g : Setting (exact S W)) (st : Sim) : Prop :=
  g.st.t = some T ∧ st.t = some (T, image a.2 s') ∧ rot g.st.r g.st.s.1 = s'.1 ∧ g.table = st.table ∧
    ∀ k, (g.st.sessions k = none ↔ st.sessions k = none) ∧ ∀ e e', g.st.sessions k = some e → st.sessions k = some e' →
      e.mu = e'.mu ∧ e.c = e'.c ∧ e'.c = cs k ∧ k < S.cap ∧ e'.y = scale (kept S cs k) s'.1 + rot e.g e.y
theorem load_agree {a cs s' T} {g : Setting (exact S W)} {st : Sim} (h : Agree a cs s' T g st) (k : ℕ) (j : Fin 128) :
    load g.st.sessions k j = load st.sessions k j := by
  unfold load
  refine sum_congr rfl fun i _ => ?_
  rcases e : g.st.sessions i with _ | e1
  · rw [((h.2.2.2.2 i).1.1 e)]
  · rcases e' : st.sessions i with _ | e2
    · exact absurd ((h.2.2.2.2 i).1.2 e') (by simp [e])
    · simp only [Option.elim, ((h.2.2.2.2 i).2 e1 e2 e e').2.1]

/-- The right host after the key: the simulated signer with the hints of the rotated share `s'` and of the nonces `v`. -/
def rightHost (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (v : Fin S.cap → Pair) :
    (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim) :=
  simStep S a ⟨fun o => (image a.2 s' + o, image a.2 s'), outs, cs, kept S cs,
    fun k => if hk : k < S.cap then hintOf s' (kept S cs k) (v ⟨k, hk⟩) else 0⟩

theorem wins_congr {S S' : Signer} (hc : S.cap = S'.cap) (h : Bytes → Prg Out) (a : Rho × Mat) (out : Bytes × List Sig)
    (t : Option (Vec 8 Fq)) {ss ss' : ℕ → Option Session} (e : ∀ k mu, (∃ x ∈ ss k, x.mu = mu) ↔ (∃ x ∈ ss' k, x.mu = mu)) :
    winsWith S h a out t ss = winsWith S' h a out t ss' := by
  have : ∀ mu, ({k ∈ range S.cap | ∃ x ∈ ss k, x.mu = mu} : Finset ℕ) = {k ∈ range S'.cap | ∃ x ∈ ss' k, x.mu = mu} :=
    fun mu => hc ▸ filter_congr fun k _ => e k mu
  unfold winsWith
  simp only [this]

theorem agree_mu {a cs s' T} {g : Setting (exact S W)} {st : Sim} (h : Agree a cs s' T g st) (k : ℕ) (mu : Bytes) :
    (∃ x ∈ g.st.sessions k, x.mu = mu) ↔ (∃ x ∈ st.sessions k, x.mu = mu) := by
  rcases e : g.st.sessions k with _ | e1
  · rw [(h.2.2.2.2 k).1.1 e]
  · rcases e' : st.sessions k with _ | e2
    · exact absurd ((h.2.2.2.2 k).1.2 e') (by simp [e])
    · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ((h.2.2.2.2 k).2 e1 e2 e e').1]

theorem right_full {a outs cs s' v} (i : ℕ) (x : Move S.X S.Off) (st : Sim) (hi : st.sessions i ≠ none) :
    Leaves (fun r => r.2.sessions i ≠ none) (rightHost (S := S) a outs cs s' v x st) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => hi
  | key r o => simp only [rightHost, simStep]; split <;> exact hi
  | answer k => simp only [rightHost, simStep]; split
                · split <;> exact hi
                · exact hi
  | «open» k msg rg o =>
    simp only [rightHost, simStep]
    split
    · split
      · exact leaves_seq' _ fun _ => filled_update hi
      · exact hi
    · exact hi

theorem right_unread {a outs cs s'} (i : Fin S.cap) (v : Fin S.cap → Pair) (b : Pair) (x : Move S.X S.Off) (st : Sim)
    (hi : st.sessions i ≠ none) : rightHost a outs cs s' (update v i b) x st = rightHost a outs cs s' v x st := by
  cases x with
  | «open» k msg rg o =>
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

/-- The session that the right host opens in slot `k`, on the nonce `b`. -/
def rightOpen (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (T : Vec 8 Fq) (k : ℕ) (msg : Bytes)
    (rg : ZMod 512) (o : S.Off) (st : Sim) (b : Pair) : Prg (Option S.X × Sim) := do
  let mu ← digest (look st.table) (PK.of a T) msg
  pure (some (S.form (image a.2 b)), ⟨update st.table (mu ++ w1Encode (S.point o (S.form (image a.2 b)))) (some (outs k)),
    st.t, update st.sessions k (some ⟨mu, cs k, (hintOf s' (kept S cs k) b).1, rg⟩)⟩)
theorem agree_open {a cs s' T} {g : Setting (exact S W)} {st : Sim} (h : Agree a cs s' T g st) {k : ℕ} (l : k < S.cap)
    (mu : Bytes) (rg : ZMod 512) (b : Pair) (z : Bytes) (out : Option Out) :
    Agree a cs s' T (⟨{ g.st with sessions := update g.st.sessions k (some ⟨mu, cs k, (rotP (-rg) b).1, rg⟩) },
      update g.table z out⟩ : Setting (exact S W))
      ⟨update st.table z out, st.t, update st.sessions k (some ⟨mu, cs k, (hintOf s' (kept S cs k) b).1, rg⟩)⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1], fun i => ?_⟩
  by_cases c : i = k
  · subst c
    simp only [update_self, reduceCtorEq, iff_self, Option.some.injEq, true_and]
    rintro _ _ rfl rfl
    exact ⟨rfl, rfl, rfl, l, by simp only [hintOf, rotP, rot_rot_neg]⟩
  · simp only [update_of_ne c]; exact h.2.2.2.2 i

theorem step_agree {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) {s' : Pair} {T : Vec 8 Fq} (x : Move S.X S.Off)
    (g : Setting (exact S W)) (st : Sim) (h : Agree a cs s' T g st) :
    (∃ f, (∀ v, rightHost a outs cs s' v x st = f) ∧ Along (Agree a cs s' T) (aheadStep (exact S W) a outs cs x g) f) ∨
      ∃ i : Fin S.cap, ∃ f : Pair → Prg (x.Reply × Sim), (∀ v, rightHost a outs cs s' v x st = f (v i)) ∧
        (∀ b, Leaves (fun r => r.2.sessions i ≠ none) (f b)) ∧
        Along (Agree a cs s' T) (aheadStep (exact S W) a outs cs x g) (sample (gauss₂ W.y1 W.y2) >>= f) := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  obtain ⟨tb', t', ss'⟩ := st
  obtain ⟨rfl, rfl, hr, rfl, hs⟩ : t = some T ∧ t' = some (T, image a.2 s') ∧ rot r s.1 = s'.1 ∧ tb = tb' ∧ _ := id h
  dsimp only at hs
  cases x with
  | hash x => exact .inl ⟨_, fun _ => rfl, Along.map _ h⟩
  | key r' o => exact .inl ⟨_, fun _ => rfl, Along.pure h⟩
  | answer k =>
    refine .inl ⟨rightHost a outs cs s' 0 (.answer k) ⟨tb, _, ss'⟩, fun _ => rfl, ?_⟩
    rcases e : ss k with _ | e1
    · have e' : ss' k = none := (hs k).1.1 e
      simp only [aheadStep, setStep, step, rightHost, simStep, e, e']
      exact Along.pure h
    obtain ⟨e2, e'⟩ := Option.ne_none_iff_exists'.1 fun c => by simpa [e] using (hs k).1.2 c
    have same : (∀ j, load ss k j ≤ S.B * 2 ^ 32) ↔ ∀ j, load ss' k j ≤ S.B * 2 ^ 32 :=
      forall_congr' fun j => by rw [show load ss k j = load ss' k j from load_agree h k j]
    simp only [aheadStep, setStep, step, rightHost, simStep, e, e']
    by_cases l : ∀ j, load ss' k j ≤ S.B * 2 ^ 32
    · rw [if_pos l]; erw [if_pos (same.2 l)]
      obtain ⟨-, c1, c2, hl, hy⟩ := (hs k).2 e1 e2 e e'
      have keep : kept S cs k = cs k := kept_of_load hc (fun i x hx => by
        obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 fun c => by simpa [hx] using (hs i).1.1 c
        exact ((hs i).2 x' x hx' hx).2.2.1) hl e' l
      rw [hy, keep, c1, c2, hr, add_comm]
      exact Along.pure h
    · rw [if_neg l]; erw [if_neg (mt same.1 l)]
      exact Along.pure h
  | «open» k msg rg o =>
    rcases e : ss k with _ | e1
    swap
    · obtain ⟨e2, e'⟩ := Option.ne_none_iff_exists'.1 fun c => by simpa [e] using (hs k).1.2 c
      refine .inl ⟨pure (none, ⟨tb, some (T, image a.2 s'), ss'⟩), fun _ => by simp only [rightHost, simStep, e'], ?_⟩
      simp only [aheadStep, e]; exact Along.pure h
    have e' : ss' k = none := (hs k).1.1 e
    by_cases l : k < S.cap
    swap
    · refine .inl ⟨pure (none, ⟨tb, some (T, image a.2 s'), ss'⟩), fun _ => by simp only [rightHost, simStep, e', if_neg l], ?_⟩
      simp only [aheadStep, e]; erw [if_neg l]; exact Along.pure h
    refine .inr ⟨⟨k, l⟩, rightOpen a outs cs s' T k msg rg o ⟨tb, some (T, image a.2 s'), ss'⟩, fun v => ?_,
      fun b => leaves_seq' _ fun _ => (show update ss' k _ k ≠ none by simp), ?_⟩
    · simp only [rightHost, simStep, e', if_pos l, dif_pos l, image_hint, rightOpen]
    · simp only [aheadStep, e]; erw [if_pos l]
      refine Along.of_same (same_rot (W := W) (-rg) _) (Prog.Same.refl _) (Along.seq _ fun b => ?_)
      rw [rotP_rotP_neg]
      exact Along.seq _ fun mu => Along.pure (agree_open h l mu rg b _ _)

/-- The tests at the end of the two games. -/
abbrev leftEnd (a : Rho × Mat) (r : (Bytes × List Sig) × Setting (exact S W)) : Prg Prop :=
  winsWith (exact S W) (look r.2.table) a r.1 r.2.st.t r.2.st.sessions
abbrev rightEnd (S : Signer) (a : Rho × Mat) (r : (Bytes × List Sig) × Sim) : Prg Prop :=
  winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions
theorem after_same {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) {s' : Pair} {T : Vec 8 Fq}
    (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) {g : Setting (exact S W)} {st : Sim}
    (h : Agree a cs s' T g st) : (p.serve (aheadStep (exact S W) a outs cs) g >>= leftEnd a).Same
      (sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v => p.serve (rightHost a outs cs s' v) st >>= rightEnd S a) :=
  ahead_same (Rel := Agree a cs s' T) (full := fun i st => st.sessions i ≠ none) _ (step_agree hc)
    (fun i v b x st => right_unread i v b x st) (fun i _ x st => right_full i x st)
    (fun out g st h => Prog.Same.of_eq (by
      simp only [leftEnd, rightEnd, h.1, h.2.1, h.2.2.2.1, Option.map_some]
      exact wins_congr rfl _ _ _ _ (agree_mu h))) p h

/-! ## Before the key -/
theorem before_same {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig))
    (tb : Bytes → Option Out) :
    (sample (gauss₂ W.s1 W.s2) >>= fun s =>
      p.serve (aheadStep (exact S W) a outs cs) ⟨⟨s, none, 0, fun _ => none⟩, tb⟩ >>= leftEnd a).Same
    (sample (gauss₂ W.s1 W.s2) >>= fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
      p.serve (rightHost a outs cs s v) ⟨tb, none, fun _ => none⟩ >>= rightEnd S a) := by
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
      refine Prog.Same.trans (Prog.Same.right _ fun s => Prog.Same.of_eq ((LawfulMonad.bind_assoc _ _ _).trans
        (bind_map_left (fun o => (o, (⟨⟨s, none, 0, fun _ => none⟩, tb⟩ : Setting (exact S W)))) (look tb x)
          fun r => (f r.1).serve (aheadStep (exact S W) a outs cs) r.2 >>= leftEnd a))) ((swap (look tb x) _ _ ih).trans
        (Prog.Same.right _ fun s => Prog.Same.right _ fun v => Prog.Same.of_eq
          (bind_map_left (fun o => (o, (⟨tb, none, fun _ => none⟩ : Sim))) (look tb x)
            fun r => (f r.1).serve (rightHost a outs cs s v) r.2 >>= rightEnd S a).symm))
    | answer k => exact ih none
    | «open» k msg rg o => exact ih none
    | key r o =>
      refine Prog.Same.trans (Prog.Same.right _ fun s => after_same (W := W) hc (s' := rotP r s)
        (T := image a.2 (rotP r s) + o) (f (some (image a.2 (rotP r s) + o)))
        (g := ⟨⟨s, some (image a.2 (rotP r s) + o), r, fun _ => none⟩, tb⟩)
        (st := ⟨tb, some (image a.2 (rotP r s) + o, image a.2 (rotP r s)), fun _ => none⟩)
        ⟨rfl, rfl, rfl, rfl, fun k => ⟨Iff.rfl, fun _ _ c => nomatch c⟩⟩) ?_
      exact (same_rot (W := ⟨0, 0, W.s1, W.s2⟩) r fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
        (f (some (image a.2 s + o))).serve (rightHost a outs cs s v) ⟨tb, some (image a.2 s + o, image a.2 s), fun _ => none⟩ >>=
          rightEnd S a).symm

/-! ## The step -/
theorem seq_same {α β : Type} {P : α → Prop} {p : Prg α} {f f' : α → Prg β} (hp : Leaves P p)
    (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun _ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp s r hr) _ h r.2
theorem leaves_reads : ∀ (n : ℕ) (z : Fin n → Bytes),
    Leaves (fun cs => ∀ k, ∃ o, cs k = sampleInBall o) (each n fun k => sampleInBall <$> (call (z k) : Prg Out))
  | 0, _ => fun k => k.elim0
  | n + 1, z => by
    rw [each_succ]
    refine leaves_seq (P := fun c => ∃ o, c = sampleInBall o) (leaves_map _ fun o => ⟨o, rfl⟩) fun c hc =>
      leaves_seq (leaves_reads n fun i => z i.succ) fun v hv k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa only [Fin.cons_zero] using hc
    · simpa only [Fin.cons_succ] using hv j
theorem leaves_ahead (S : Signer) : Leaves (fun x => ∀ i, Light (x.2 i)) (ahead S) :=
  leaves_seq' _ fun _ => leaves_seq (leaves_reads _ _) fun cs h i => by
    dsimp only; split
    · obtain ⟨o, e⟩ := h ⟨i, ‹_›⟩; rw [e]; exact light_ball o
    · exact light_zero
theorem keeps_step : Keeps := fun S W _ _ _ 𝒜 => by
  refine pr_of_same (Prog.Same.right _ fun a => ?_)
  refine (Prog.Same.sample_comm _ (ahead S) _).trans (seq_same (leaves_ahead S) fun x hx => ?_)
  refine (before_same hx (𝒜 a) _).trans (Prog.Same.of_eq ?_)
  simp only [source, LawfulMonad.bind_assoc, pure_bind]; rfl
end ShortLived.Plan
