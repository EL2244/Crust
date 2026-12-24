import MoulinUnaided.Proof.Joined.Lazy
import Common.Hops.Proof.LawVal
/-! # The functionality under the translator is the scheme's preprocessing -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Layout (unlisted)
attribute [local irreducible] Prog.Same

section
variable {O α β γ S : Type} {RO : O → Type} {r : α → β → Prop}
theorem Lock.leaves {P : α → Prop} {p : Prog O RO α} {p' : Prog O RO β} (h : Lock r p p') (hp : Leaves P p) :
    Lock (fun a b => r a b ∧ P a) p p' := by
  induction h with
  | ret h => exact .ret ⟨h, hp⟩
  | draw d _ ih => exact .draw d fun c => ih c (hp c)
  | ask x _ ih => exact .ask x fun c => ih c (hp c)
/-- One program in lockstep with each of a family. -/
theorem Lock.family {r : S → α → β → Prop} (μ : PMF S) {p : S → Prog O RO α} {p' : Prog O RO β} (h : ∀ s, Lock (r s) (p s) p')
    {k : S → α → Prog O RO γ} {k' : β → Prog O RO γ}
    (e : ∀ b (a : S → α), (∀ s, r s (a s) b) → (k' b).Same (sample μ >>= fun s => k s (a s))) :
    (p' >>= k').Same (sample μ >>= fun s => p s >>= k s) := by
  induction p' generalizing p with
  | ret b =>
    have : ∀ s, ∃ a, p s = .ret a ∧ r s a b := fun s => by
      have := h s; generalize p s = q at this; cases this; exact ⟨_, rfl, ‹_›⟩
    choose a h1 h2 using this
    simp only [h1]; exact e b a h2
  | draw d f ih =>
    have : ∀ s, ∃ g, p s = .draw d g ∧ ∀ c, Lock (r s) (g c) (f c) := fun s => by
      have := h s; generalize p s = q at this; cases this; exact ⟨_, rfl, ‹_›⟩
    choose g h1 h2 using this
    simp only [h1]
    exact (Prog.Same.right (sample d) fun c => ih c fun s => h2 s c).trans
      (Prog.Same.sample_comm d (sample μ) fun c s => g s c >>= k s)
  | ask x f ih =>
    have : ∀ s, ∃ g, p s = .ask x g ∧ ∀ c, Lock (r s) (g c) (f c) := fun s => by
      have := h s; generalize p s = q at this; cases this; exact ⟨_, rfl, ‹_›⟩
    choose g h1 h2 using this
    simp only [h1]
    exact (Prog.Same.right (call x) fun c => ih c fun s => h2 s c).trans
      (Prog.Same.sample_comm μ (call x) fun s c => g s c >>= k s).symm
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem gate_open {O σ : Type} {RO : O → Type} {live x} (h : Open Q live x) (f) (w : σ) : gate (RO := RO) Q live f x w = f x w := by
  cases x <;> first | rfl | exact if_pos h
theorem gate_shut {live x} (h : ¬ Open Q live x) : ∃ r, ∀ (O σ : Type) (RO : O → Type) f (w : σ), gate (RO := RO) Q live f x w = pure (r, w) := by
  cases x with
  | oracle | corrupt => exact absurd trivial h
  | step | ideal => exact ⟨none, fun _ _ _ _ _ => if_neg h⟩
theorem open_names {live x} (h : Open Q live x) : ¬ Move.names x := by
  rcases x with _ | _ | _ | ⟨c, (_ | _) | _⟩ <;> first | exact id | exact fun _ => h
/-- Outside key generation, the parts that steps read do not rest on the key. -/
theorem draw_apart {t : Task} (ht : ∀ c, t ≠ .keygen c) (N live) : ∃ (Ω : Type) (μ : PMF Ω) (D : Pair → Ω → ℕ → Fetched),
    (∀ s, drawOf (· ∈ C) s t N = μ.map (D s)) ∧ ∀ s ω, kept C t live (D s ω) = kept C t live (D 0 ω) := by
  cases t with
  | keygen c => exact absurd rfl (ht c)
  | batch old h S k => exact ⟨_, drawOf (· ∈ C) 0 (.batch old h S k) N, fun _ => id, fun _ => (PMF.map_id _).symm, fun _ _ => rfl⟩
  | reshare old h S c =>
    refine ⟨Keying × Extra, (Keying.law (unif Auth)).bind fun x => (Extra.law .small).map (x, ·),
      fun s ω => deliver (· ∈ C) (.reshare old h S c) N ⟨ω.1.total s, 0, ω.1.wide, 0⟩ ω.2, fun s => ?_, fun s ω => funext fun i => ?_⟩
    · simp only [drawOf, totals, PMF.map_bind, PMF.map_comp, PMF.monad_map_eq_map, PMF.bind_map, comp_def, Task.size]
    · simp only [kept, deliver]
      split_ifs <;> simp only [trim, Keying.total, Prod.fst_sub, Prod.snd_sub]
def gens : Task → ℕ | .keygen _ => 1 | _ => 0
theorem takes_count {b : Prep} {sid t} (h : Takes Q C b sid t) (N) : (b.name Q (· ∈ C) sid t N).count.1 =
    b.count.1 + gens t ∧ (b.name Q (· ∈ C) sid t N).count.1 ≤ 1 := by
  have := ((takes_iff N).1 h).2
  unfold Prep.name at this ⊢; dsimp only at this ⊢
  split_ifs at this ⊢ with c
  · exact ⟨by cases t <;> rfl, c.2.2.1⟩
  · rw [h.1] at this; cases this
theorem name_congr {b b' : Prep} (h : b.named = b'.named) (h' : b.count = b'.count) (sid t N) :
    (b.name Q (· ∈ C) sid t N).named = (b'.name Q (· ∈ C) sid t N).named ∧
      (b.name Q (· ∈ C) sid t N).count = (b'.name Q (· ∈ C) sid t N).count := by
  unfold Prep.name; dsimp only; rw [h, h']; split_ifs <;> simp [h, h']
abbrev Tr (Z : Members) (C : Finset ℕ) (R : ℕ) := Lives × Engine.Tossed (Z.setup C R) × Prep
/-- The translator over the game that draws at the naming. -/
def both (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (x : (rest Q Z C R).Call) (u : Tr Z C R × Cfg Q) :
    Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Tr Z C R × Cfg Q) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator Q Z C R x u.1).serve (eager Q C) u.2
def verdict (a : Forgery τ) (w : Log (scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (model Q).unanswered 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩

theorem simulate (hG : Gives) (hN : NoName) {Rel} (hS : Simulates C Q Rel) (ok : Z.Ok C)
    (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel live (g s) g' ∧ (g s).key = s) (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count)
    (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (p.serve ((rest Q Z C R).functionality layout) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => p.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log) := by
  induction p generalizing live coins b g' g μ with
  | ret a =>
    refine .trans (Prog.Same.sample_const μ _).symm (Prog.Same.right _ fun s => .of_eq ?_)
    exact congrArg (fun w => (decide ·) <$> verdict a w) (hS.log (hr s).1).1
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun c => ih c live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun c s => (f c).serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨ρ, pts⟩ | ⟨a, u, out⟩⟩
    · by_cases ho : Open Q live x
      · simp only [Engine.Rest.functionality, rest, both, translator, gate_open ho, serve_map, serve_call, eager_of (open_names ho),
          bind_map_left]
        refine Lock.family μ (fun s => (hS.step x (hr s).1 ho).leaves (answer_kept hN (open_names ho) (g s))) fun r' r h => ?_
        refine (ih r'.1 live coins b r'.2 (fun s => (r s).2) μ (fun s => ⟨(h s).1.2.1, (h s).2.1.2.2.1.trans (hr s).2⟩)
          ⟨hb.1.trans (h 0).1.2.2.1.symm, hb.2.trans (h 0).1.2.2.2.symm⟩ fun c => hμ ((h 0).1.2.2.2 ▸ c)).trans
          (Prog.Same.right _ fun s => .of_eq ?_)
        rw [(h s).1.1]
      · obtain ⟨r, h⟩ := gate_shut ho
        simp only [Engine.Rest.functionality, rest, both, translator, h, map_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · simp only [Engine.Rest.functionality, both, translator]
      by_cases h : coins.length < R
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) live _ b g' g μ hr hb hμ).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Engine.Consistent layout coins a u out
    swap
    · simp only [Engine.Rest.functionality, both, translator, if_neg hc, if_neg (fun h : True ∧ _ => hc h.2)]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key a.t; let L := Live a.t (unlisted out.told); let N := names v a u out
    let after' (f : ℕ → Fetched) := (g'.enter C v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ f).setKey 0
    have tb : Takes Q C b v.sid t ↔ Takes Q C g'.prep v.sid t := takes_congr (fun j => by rw [hb.1]) hb.2
    have tg (s) : Takes Q C g'.prep v.sid t ↔ Takes Q C (g s).prep v.sid t :=
      takes_congr (fun j => ((hS.names (hr s).1).2 j).1) (hS.names (hr s).1).1
    have left : (rest Q Z C R).functionality layout (.inr (some v, .final a u out)) ((g', live), coins) =
        sample (given Engine.prior (a.Agrees u)) >>= fun u' => if Takes Q C g'.prep v.sid t then
          (fun f => (some (), (after' f, update live v.sid L), coins)) <$> sample (handed v (Engine.honestPart (a.entry u' out)))
        else pure (some (), (g', live), coins) := by
      refine (if_pos ⟨trivial, hc⟩).trans (congrArg _ (funext fun u' => (if_pos trivial).trans ?_))
      by_cases h : Takes Q C g'.prep v.sid t
      · rw [if_pos h]; exact congrArg _ (if_pos h)
      · rw [if_neg h]; exact congrArg _ (if_neg h)
    rw [left, LawfulMonad.bind_assoc]
    by_cases h : Takes Q C g'.prep v.sid t
    swap
    · simp only [if_neg h, pure_bind, both, translator, if_pos hc]
      rw [if_neg (mt tb.1 h)]
      exact (Prog.Same.sample_const ..).trans (ih (some ()) live coins b g' g μ hr hb hμ)
    have right (s) : both Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g s) = (fun f => (some (),
        (update live v.sid L, coins, b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩), (g s).enter C v.sid t N f)) <$>
          sample (drawOf (· ∈ C) s t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos (tb.2 h), serve_seq, serve_call, eager_name, if_pos nofun, if_pos ((tg s).1 h), (hr s).2]; rfl
    simp only [if_pos h, right, bind_map_left]
    have next (f') (G : Pair → Cfg Q) (ν : PMF Pair) (h1 : ∀ s, Rel (update live v.sid L) (G s) (after' f') ∧ (G s).key = s)
        (h2 : (after' f').prep.count.1 = 0 → ν = Stock.key) := ih (some ()) (update live v.sid L) coins _ (after' f') G ν h1
      (name_congr hb.1 hb.2 v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩) h2
    have rel (s s' f) : Rel (update live v.sid L) (((g s).enter C v.sid t N f).setKey s') (after' (kept C t L f)) :=
      hS.key s' 0 (hS.enter v.sid t N L f (hr s).1 h)
    have back (s f) : ((g s).enter C v.sid t N f).setKey s = (g s).enter C v.sid t N f := by
      conv_lhs => enter [2]; rw [← (hr s).2]
      rfl
    have cnt := takes_count h ⟨0, 0, 0, 0, 0, 0, 0⟩
    refine .trans (Prog.Same.sample_bind ..).symm ?_
    by_cases hk : ∀ c, t ≠ .keygen c
    · obtain ⟨Ω, ν, D, d1, d2⟩ := draw_apart (C := C) hk N L
      have law : ((given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out))) =
          ν.map fun ω => kept C t L (D 0 ω) := by
        have : _ = (ν.map (D 0)).map (kept C t L) := congrArg _ (d1 0)
        rw [hG Z C R v coins a u out 0 ok hc, PMF.map_comp] at *
        refine Eq.trans ?_ this
        simp only [drawOf, PMF.map_bind, PMF.map_comp]
        rcases ht : taskOf v.key a.t with c | _ | _
        · exact absurd ht (hk c)
        all_goals simp only [t, ht]; exact PMF.pure_bind ..
      rw [law]
      simp only [d1]
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun ω => next _ (fun s => (g s).enter C v.sid t N (D s ω)) μ
        (fun s => ⟨d2 s ω ▸ back s (D s ω) ▸ rel s s (D s ω), (hr s).2⟩) fun c => hμ ?_) ?_)
      · exact Nat.eq_zero_of_add_eq_zero_right (cnt.1.symm.trans c)
      · exact (Prog.Same.sample_comm ..).trans (Prog.Same.right _ fun s => .symm (Prog.Same.sample_map ..))
    · obtain ⟨c, ht⟩ : ∃ c, t = .keygen c := by simpa using hk
      have one : gens t = 1 := by rw [ht]; rfl
      rw [one] at cnt
      have law : ((given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out))) =
          Stock.key.bind fun s => (drawOf (· ∈ C) s t N).map (kept C t L) := by
        rw [hG Z C R v coins a u out 0 ok hc]
        simp only [drawOf, PMF.map_bind, PMF.map_comp, t, show taskOf v.key a.t = _ from ht]
        rfl
      rw [hμ (by omega), law]
      refine .trans (Prog.Same.sample_bind ..) (Prog.Same.right _ fun s => .trans (Prog.Same.sample_map ..) (Prog.Same.right _ fun f => ?_))
      refine (next _ (fun s' => ((g s).enter C v.sid t N f).setKey s') (.pure s) (fun s' => ⟨rel s s' f, rfl⟩) fun c => ?_).trans
        ((Prog.Same.sample_pure ..).trans (.of_eq (by rw [back])))
      exact absurd (cnt.1.symm.trans c) (by omega)
theorem translates (hG : Gives) (hS : Steps) (hN : NoName) : Translates := fun Q Z C R B ok => by
  obtain ⟨Rel, hS⟩ := hS Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  have h1 := simulate hG hN hS ok (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdict (translate Q B i) (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : ((model Q).game C ((model Q).unanswered 4) (translate Q B)).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdict r.1 r.2.2.log) := by
    have e : (model Q).game C ((model Q).unanswered 4) (translate Q B) = sample Stock.key >>= fun s =>
        (translate Q B i).serve (model Q).answer (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log := by
      refine congrArg (Prog.draw Stock.key) (funext fun s => ?_)
      show Prog.bind (Prog.serve _ (translate Q B ((), _)) (Cfg.start C Q s)) _ =
        Prog.bind (Prog.serve _ (translate Q B ((), _)) (Cfg.start C Q s)) _
      congr 4
      funext j; congr
    rw [e]
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [translate, serve_map, serve_serve_pair, bind_map_left]; rfl
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, MoulinUnaided.forgery, Model.adv, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
end MoulinUnaided.Joined
