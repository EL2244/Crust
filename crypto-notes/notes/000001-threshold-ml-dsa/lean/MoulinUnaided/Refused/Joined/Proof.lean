import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Refused.Joined.Statement
import MoulinUnaided.Proof.Joined.Top
import MoulinUnaided.Proof.Joined.Logs
import MoulinUnaided.Proof.Joined.Drawn
import MoulinUnaided.Proof.Joined.Counts
import MoulinUnaided.Proof.Joined.Board
import MoulinUnaided.Proof.Joined.Quantum
import MoulinUnaided.Proof.Joined.ManyUp
import MoulinUnaided.Proof.Joined.ManyTop
import MoulinUnaided.Proof.Joined.ManyEnd
import MoulinUnaided.Proof.Joined.ManyQuantum
import MoulinUnaided.Proof.Joined.Keys
import MoulinUnaided.Joined.Main
import MoulinUnaided.Refused.Forms.Proof
import MoulinUnaided.Refused.Engine.Transfer
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Layout (unlisted)
attribute [local irreducible] Prog.Same
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
def verdictBorn (a : Forgery τ) (w : Log (scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (model Q).bearing.unanswered 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩
theorem simulateBorn (hG : Gives) (hN : NoName) {Rel} (hS : Simulates C Q Rel) (ok : Z.Ok C)
    (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel live (g s) g' ∧ (g s).key = s) (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count)
    (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (p.serve ((rest Q Z C R).functionality layout) ((g', live), coins) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => p.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.log) := by
  induction p generalizing live coins b g' g μ with
  | ret a =>
    refine .trans (Prog.Same.sample_const μ _).symm (Prog.Same.right _ fun s => .of_eq ?_)
    exact congrArg (fun w => (decide ·) <$> verdictBorn a w) (hS.log (hr s).1).1
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun c => ih c live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun c s => (f c).serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.log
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
theorem translatesBorn (hG : Gives) (hS : Steps) (hN : NoName) : Refused.Translates := fun Q Z C R B ok => by
  obtain ⟨Rel, hS⟩ := hS Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  have h1 := simulateBorn hG hN hS ok (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdictBorn (translate Q B i) (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : ((model Q).game C ((model Q).bearing.unanswered 4) (translate Q B)).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdictBorn r.1 r.2.2.log) := by
    have e : (model Q).game C ((model Q).bearing.unanswered 4) (translate Q B) = sample Stock.key >>= fun s =>
        (translate Q B i).serve (model Q).answer (Cfg.start C Q s) >>= fun r => verdictBorn r.1 r.2.log := by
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
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, MoulinUnaided.Refused.forgery, Model.adv, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {b : Book Q Z C R n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.winsBorn (f : Forgery τ) (p : (board Q Z C R n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q Z C R n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using p.1.1, fun _ _ => trivial⟩,
    new_bearing.2 fun x l t => new_bearing.1 p.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem drawn_sameBorn (hG : Gives) (ok : Z.Ok C) (x w) : ((Refused.drawn Q Z C R).answer x w).Same ((Refused.after Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
    ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
  simp only [Engine.Draw.functionality, Engine.Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG ok h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_monoBorn {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.total Q n A x ≤ Refused.total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toSchemeBorn (hG : Gives) (hT : Refused.Translates) : Refused.ToScheme := fun Q Z C R n A ok => by
  have e := drawn_sameBorn (Q := Q) (R := R) hG ok
  have := engine_realizes_drawn.ending _ (Refused.last Q Z C R) (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  exact ((real_eq (Refused.after Q Z C R) _ e ..).symm.trans_le this).trans
    (total_monoBorn ((ideal_eq (Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)))
theorem toSignerBorn (hS : Refused.ToScheme) (hO : OnlineBorn) : Refused.ToSigner := fun Q Z C R n A ok hn =>
  (hS Q Z C R n A ok).trans (total_monoBorn (hO Q C (reduce Q n A) hn))
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open Moulin.Engine (Rules Crs Face Mid Top Mode World advance inTop family below trapdoor crs hybrid)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] crs trapdoor Engine.answer layout names
attribute [local irreducible] reduce Law.Calls
theorem secureBorn (hS : Refused.ToScheme) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := counted Q Z C R n A k M h3 h4
  have s := hC Q C (reduce Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_monoBorn s.1), (hS Q Z C R n A ok).trans (total_monoBorn s.2)⟩
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (s : Crs (Z.setup C R))
def realBorn (n : ℕ) (y : Engine.Move (rest Q Z C R).face) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y t.1)).serve (Refused.after Q Z C R).around t.2
def loweredBorn (x : Move (joined Q Z C R n).onBoard) (u : Book Q Z C R n × Under Q Z C R) :
    Prog Oracle Oracle.Answer (x.Reply × Book Q Z C R n × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering Q Z C R n s x u.1).serve (realBorn s n) u.2
theorem below_realBorn (x) (t : Under Q Z C R) : (below Q Z C R x).serve (realBorn s n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call, realBorn, Engine.answer, if_pos (show (rest Q Z C R).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_realBorn {y : Engine.Move (rest Q Z C R).face} (hy : ∀ x, y ≠ .base x) (w) (g : Cfg Q) (z : Store Z C R) :
    let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (realBorn s n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$>
      (ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y w)).serve (around Q Z C R) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := around Q Z C R) (h' := (Refused.after Q Z C R).around) (mark := outside)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (cnt_mode (e := outside) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules n) s (cnt_real (fun _ _ => rfl) (rules n) s) y
      (fun x e => absurd e (hy x)) w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem moveBorn (hN : NoName) (x) {u : Book Q Z C R n × Under Q Z C R} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (loweredBorn s x u).Same p ∧
    ((board Q Z C R n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .base x
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q Z C R y = true := by cases y <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_realBorn (n := n) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (joined Q Z C R n).onBoard} (r : x.Reply)
      (h1 : lowering Q Z C R n s x (L, run) = pure (r, L, run))
      (h2 : (board Q Z C R n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (loweredBorn s x ((L, run), w, (g, live), coins)) ∧ ((board Q Z C R n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> loweredBorn s x ((L, run), w, (g, live), coins)) := by
    rw [h2, loweredBorn, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [loweredBorn, lowering, serve_map, below_realBorn]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q Z C R n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    rw [if_neg h2, serve_map, below_realBorn]
    have asks : ((joined Q Z C R n).onBoard.step i k x () (g.state i, run i)).serve ((joined Q Z C R n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          (((g.state i).step i k x |>.via (pass Q Z C R)).via (joined Q Z C R n).route).serve
            ((joined Q Z C R n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      simp only [if_neg h2, open_iff]
      cases asked x with
      | none => simp only [Option.elim_none, pure_bind, if_true, via_map, serve_map]; exact (if_pos trivial).symm
      | some y =>
        have e : ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) = live y.1 y.2 := propext ⟨And.right, fun h => ⟨⟨i, rfl, h1.1⟩, h⟩⟩
        show Prog.serve _ (Prog.via _ (@ite _ ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) (propDecidable _) _ _)) _ = _
        by_cases h : live y.1 y.2
        · rw [if_pos (e.mpr h), if_pos (by exact h), via_map, serve_map]
        · rw [if_neg (mt e.mp h), if_neg (by exact h)]; rfl
    by_cases h3 : Open Q live (.step i k x)
    swap
    · rw [show gate Q live (model Q).answer (.step i k x) g = pure (none, g) from if_neg h3]
      refine ⟨quiet fun t e => ?_, .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      · subst e; rcases t with _ | _ | r | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd trivial h3
      · erw [asks, if_neg h3]
        exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    have h4 : ¬ g.log.Corrupt i ∧ (model Q).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t) :=
      ⟨hb ▸ h1.1, le_trans (Set.encard_le_encard fun a ha => by
        obtain ⟨h, S, m, e⟩ := ha
        exact ⟨h, S, m, e.imp id fun ⟨j, k, e⟩ => ⟨j, k, hl.started_up e⟩⟩) h1.2.1,
        fun e t st => h1.2.2 e t (hl.started_up st)⟩
    rw [gate_open h3, step_eq, if_pos h4]
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
      ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => ⟨hl.step h1.2.2 h2, hr.2.2.1.trans hk⟩)))), Prog.Same.right _ fun _ => ?_⟩
    erw [asks, if_pos h3]
    rw [bind_map_left, hb]
    refine ((step_real hN g.log.Corrupt i k x (g.state i) (s, w) live coins g.shared hk).left _).trans (.of_eq ?_)
    show _ = _ <$> _ <$> _ <$> _ <$> _ <$> Prog.serve _ _ _
    simp only [Functor.map_map, bind_map_left, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun r => congrArg (fun f => (some r.1.1, (⟨L.add (.step i k x r.1.1.1 r.1.1.2), f,
      ((s, w), (r.2.1.1, live), coins), r.2.2⟩ : Config _))) (funext fun j => ?_))
    by_cases e : j = i
    · subst e; simp
    · simp [raised, e]
  · exact still none rfl (by simp only [Model.answer, board, capped, Model.static, false_and, if_false])
  · by_cases h1 : ∀ i ∈ c, L.Corrupt i
    swap
    · exact still none (if_neg h1) (if_neg h1)
    rcases y with ⟨sid, t, new⟩ | ⟨sid, a⟩ | _ | y
    · refine still (some none) (if_pos h1) ((if_pos h1).trans ?_)
      rcases c with _ | c
      · rfl
      · have : g.prep.may L.Corrupt c sid t new = none := by
          simp only [Prep.may, Option.bind_eq_none_iff]; exact fun _ _ => if_neg fun h => h.2.1 (h1 c rfl)
        simp only [raised, Prep.answer, this]; rfl
    · refine still (some False) (if_pos h1) ((if_pos h1).trans ?_)
      exact congrArg (fun P => (pure (some P, raised s ((L, run), w, (g, live), coins)) : Prog Oracle Oracle.Answer _)) (eq_false fun h : (∃ i ∈ c, ¬ L.Corrupt i) ∧ live sid a => h.1.elim fun i hi => hi.2 (h1 i hi.1))
    · exact still (some s) (if_pos h1) (if_pos h1)
    obtain ⟨x, rfl⟩ : ∃ x, y = .base x := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [loweredBorn, lowering, serve_map, below_realBorn, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
    refine ⟨?_, .of_eq ?_⟩
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn g.log
      rw [hp g rfl]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      split_ifs with h
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
      · rfl
theorem playBorn (hN : NoName) (p : Prog (Move (joined Q Z C R n).onBoard) Move.Reply (Forgery τ)) (u) (hu : Inv u) :
    (p.serve (board Q Z C R n).answer (raised s u) >>= fun r => (board Q Z C R n).bearing.unanswered 4 r.1 r.2).Below
      (p.serve (loweredBorn s) u >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map ((protocol Q).verify () a.origin.key a.msg a.sig) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.winsBorn a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q Z C R n).bearing.unanswered 4 a (raised s u)).Below (verdictBorn a u.2.2.1.1.log)
    simp only [← bind_pure_comp, verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind] at this ⊢
    exact this
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨p, h1, h2, h3⟩ := moveBorn s hN x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 r.2 hr
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Z C R n).onBoard (Forgery τ))
omit s
theorem game_boardBorn : (board Q Z C R n).game C ((board Q Z C R n).bearing.unanswered 4) B = Engine.draws Engine.crs >>= fun s =>
    (B (input C)).serve (board Q Z C R n).answer (raised s (begin Q Z C R n)) >>= fun r => (board Q Z C R n).bearing.unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q Z C R n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
def wholeBorn : Prog Oracle Oracle.Answer Prop := Engine.draws Engine.crs >>= fun s =>
  (B (input C)).serve (loweredBorn s) (begin Q Z C R n) >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log
theorem game_realBorn : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((Refused.after Q Z C R).real (rules n)).play (lower B)) ((decide ·) <$> wholeBorn B) := by
  unfold wholeBorn
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1]
  erw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : Under Q Z C R => ((s, Engine.real (rules n) s), t)) (h := realBorn s n)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) t.1.1 t.1.2 x t.2.1)).serve (Refused.after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [realBorn, Functor.map_map])
    (lower B (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (begin Q Z C R n).2 trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> verdictBorn r.1 r.2.2.2.1.1.log
  refine .trans this (.of_eq ?_)
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  erw [_root_.map_bind]; rfl
theorem real_wholeBorn (A : Attacker Q Z C R) (p : Prog Oracle Oracle.Answer Prop)
    (h : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((Refused.after Q Z C R).real (rules n)).play A) ((decide ·) <$> p)) :
    Refused.forgery Q n A = (Env.random Oracle.law).Pr p := (chance_real _ _ _ _ h).trans (pr_decide ..).symm
theorem board_wholeBorn (hN : NoName) : (Env.random Oracle.law).Pr ((board Q Z C R n).game C ((board Q Z C R n).bearing.unanswered 4) B) ≤ (Env.random Oracle.law).Pr (wholeBorn B) :=
  game_boardBorn B ▸ (Prog.Below.right _ fun s => playBorn s hN _ _ inv_begin).pr _
theorem onBoardBorn (hN : NoName) : Refused.OnBoard := fun _ _ _ _ _ B => (board_wholeBorn B hN).trans (real_wholeBorn _ _ (game_realBorn B)).ge
theorem onWireBorn (h : ForgeriesBorn) (hB : Refused.OnBoard) : Refused.OnWire := fun Q Z C R n f A hA => by
  have := ((h τ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) (.random Oracle.law) C 4 (2 ^ 72) (2 ^ 180) 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)).1 A
    ⟨fun w => (hA.1 w).of_le fun x => by cases x <;> exact id,
      fun w => (hA.2 w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, acts_joined⟩).2.1
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.wireCost Refused.toHash
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  exact this.trans (add_le_add (hB Q Z C R n _) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem wireSecureBorn (h : Refused.OnWire) (s : Refused.Secure) : Refused.WireSecure := fun Q Z C R n f A α k M ok hQ hα hA hk hM le => by
  have calls := sameCalls τ _ _ _ rounds (joined Q Z C R n) (suite f) A 2
  have := s Q Z C R n (lower (simulator 2 A)) α k (5 * M) ok hQ hα
    (lower_calls (d := Move.isOracle) (fun _ => rfl) (fun y x h _ => by simp [h]) fun w => (((calls k).1 _ _ _ hk w).of_le fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law)
    (lower_calls (d := (!Move.isOracle ·)) (fun _ => rfl) (fun y x h h' => by simp [h, h']) fun w => ((calls M).2 hM w).law) (by omega)
  have w := h Q Z C R n f A hA
  exact ⟨w.trans (add_le_add_left this.1 _), w.trans (add_le_add_left this.2 _)⟩
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem game_pointwiseBorn : Law.Pointwise (isOracle Q) (fun _ => true) 1 (Refused.game Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call z, ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [Refused.game]; erw [answer_oracle]; rfl⟩
theorem game_runBorn (A) : Refused.forgery Q n A = (Env.random Oracle.law).Pr ((Refused.game Q Z C R n).run A ()) := by
  refine real_wholeBorn A _ ?_
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1, Code.run, Refused.game]
  erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun t : (Refused.game Q Z C R n).σ => t.1 = s) (φ := fun t => ((s, Engine.real (rules n) s), t.2)) (h := (Refused.game Q Z C R n).host)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) t.1.1 t.1.2 x t.2.1)).serve (Refused.after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ h => Leaves.map _ (Leaves.of_forall (fun _ => h) _)) (fun _ t _ h => by subst h; simp only [Refused.game, Functor.map_map])
    (A (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (s, (begin Q Z C R n).2) rfl).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> (model Q).bearing.unanswered 4 r.1 r.2.2.2.1.1
  refine .trans this (.of_eq ?_)
  simp only [bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  symm; erw [_root_.map_bind, pure_bind, _root_.map_bind]; rfl
theorem playedBorn : Refused.Played := fun Q Z C R n => by
  refine ⟨game_runBorn, game_pointwiseBorn, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (Refused.game Q Z C R n)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served game_pointwiseBorn v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((Refused.game Q Z C R n).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (Refused.game Q Z C R n)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ game_pointwiseBorn u ()).lawWith_eq _ s))
  rw [game_runBorn, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
theorem around_callsBorn (x w) : Law.Calls (fun _ => true) ((Refused.drawn Q Z C R).around x w) (39 * (moves x).toNat) := by
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · refine Law.calls_map.2 (Law.calls_map.2 ?_)
    cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact answer_calls .. | trivial
  · show Law.Calls _ ((rest Q Z C R).functionality layout (.inr (none, .toss _ _)) w) _
    simp only [Engine.Rest.functionality]; split <;> first | exact fun _ _ => trivial | trivial
  · trivial
  · trivial
  · show Law.Calls _ ((draw Q Z C R).functionality layout (.inr (some v, .final a u out)) w) _
    simp only [Engine.Draw.functionality, draw]; split_ifs; exacts [fun _ _ => trivial, trivial, trivial]
  · exact fun _ _ => trivial
  · show Law.Calls _ ((rest Q Z C R).handOver v e w) _
    rw [show (rest Q Z C R).handOver v e w = (fun r => (some r.1, r.2, w.2)) <$> (rest Q Z C R).enter v (Engine.honestPart e) w.1 from
      if_pos trivial]
    refine Law.calls_map.2 ?_
    show Law.Calls _ (ite (Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _) _
    split_ifs; exacts [fun _ _ => trivial, trivial]
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
attribute [local irreducible] Joined.Quantum.Runs
theorem forgery_alikeBorn {A B : Adversary (scheme Q) (Forgery τ)} (h : ∀ i, Alike (A i) (B i)) : MoulinUnaided.Refused.forgery Q C A = MoulinUnaided.Refused.forgery Q C B := by
  rw [(MoulinUnaided.Quantum.playedBorn Q C).1, (MoulinUnaided.Quantum.playedBorn Q C).1]
  exact (run_alike (MoulinUnaided.Quantum.Refused.game Q C) h ()).pr _
theorem secureBorn (hS : Refused.ToScheme) (hQ : _root_.MoulinUnaided.Refused.QuantumSecure) : Refused.Secure := fun Q Z C R n 𝒜 α q d h M ok h1 h2 u le => by
  have s := hQ Q C (lifted n 𝒜 h) α q d h M ⟨h1, h2, lifted_counts u, le⟩
  have e := forgery_alikeBorn (C := C) (lifted_alike (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoBorn (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoBorn (e.trans_le s.2))⟩
theorem atStockBorn (hS : Refused.ToScheme) (hQ : MoulinUnaided.Quantum.Refused.AtStock) : Refused.AtStock := fun Q Z C R n 𝒜 α q d h M pre S N L ok h1 h2 u le l l' =>
  (hS Q Z C R n _ ok).trans (total_monoBorn ((forgery_alikeBorn (C := C) (lifted_alike (n := n) u)).trans_le
    (hQ Q C (lifted n 𝒜 h) α q d h M pre S N L ⟨h1, h2, lifted_counts u, le⟩ l l')))
theorem figureBorn (hS : Refused.ToScheme) (hQ : MoulinUnaided.Quantum.Refused.Figure) : Refused.Figure := fun Q Z C R n 𝒜 q d h M ok z u => by
  have s := hQ Q C (lifted n 𝒜 h) q d h M z (lifted_counts u)
  have e := forgery_alikeBorn (C := C) (lifted_alike (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoBorn (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoBorn (e.trans_le s.2))⟩
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}
variable (w : Log (scheme Q))
theorem up_verdictBorn (f : Forgery τ) (s z) : (capped _ Q).bearing.unanswered 4 f ⟨up G w, s, z⟩ = verdictBorn f w := by
  have p : (capped _ Q).bearing.Protects (up G w) (strictAt 4) f.origin = (model Q).bearing.Protects w (strictAt 4) f.origin := by
    refine propext (protects_bearing.trans (Iff.trans (Eq.to_iff ?_) protects_bearing.symm))
    simp only [Log.Born, Log.Party, up_started, up_noted]
    all_goals rfl
  have n : (capped _ Q).bearing.New (up G w) (up G w).Answered true 4 f = (model Q).bearing.New w w.Answered true 4 f := by
    refine propext (new_bearing.trans (Iff.trans (Eq.to_iff ?_) new_bearing.symm))
    simp only [Model.New, up_line, up_answered]
    refine forall_congr fun h => congrArg (_ → ¬ ·) ?_
    show (∃ r, _ ∧ _ ∧ _ ∧ (_ → ∀ c, _ → _ → _ ∧ (false = true → _))) = ∃ r, _ ∧ _ ∧ _ ∧ (_ → ∀ c, _ → _ → _ ∧ (false = true → _))
    simp only [up_enough, up_honest, up_answered, Bool.false_eq_true, false_imp_iff]
  simp only [verdictBorn, Model.unanswered, Model.forged, Model.valid, p, n]
theorem play_upBorn (hN : NoName) (p : Prog (Move (scheme Q)) Move.Reply (Forgery τ)) (u : St Q) (hu : Bare C u) :
    ((p.via toMany).serve (capped _ Q).answer (u.up G) >>= fun r => (capped _ Q).bearing.unanswered 4 r.1 r.2).Same
      (p.serve (lazily G Q C) u >>= fun r => verdictBorn r.1 r.2.1) := by
  rw [serve_via]
  induction p generalizing u with
  | ret a => exact .of_eq (up_verdictBorn ..)
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨h1, h2⟩ := move_up (G := G) hN x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (h2.left _).trans ?_
    rw [bind_map_left]
    exact same_leaves h1 fun r hr => ih r.1 r.2 hr
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem answer_finalBorn (v a u out) (w : Joint Q Z C R) : answer G Q Z C R (.inr (some v, .final a u out)) w = if Engine.Consistent layout w.2 a u out then
    admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w else pure (none, w) := rfl
theorem simulateBorn (hN : NoName) (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins b) (g' : Cfg Q)
    (g : (Fin G → Pair) → St Q) (μ : Fin G → PMF Pair) (hr : ∀ κ, Tied C live (g κ) g' ∧ Holds κ (g κ))
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count) (hμ : ∀ j : Fin G, g'.prep.count.1 ≤ j → μ j = Stock.key) :
    (p.serve (answer G Q Z C R) ((g', live), coins) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.1.1.log).Same
      (sample (each G μ) >>= fun κ => p.serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.1) := by
  induction p generalizing live coins b g' g μ with
  | ret a => exact (Prog.Same.sample_const _ _).symm.trans (Prog.Same.right _ fun κ => .of_eq (congrArg (fun l => (decide ·) <$> verdictBorn a l) ((hr κ).1 0).log))
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun x => ih x live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun x κ => (f x).serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.1
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨j, y⟩ | ⟨a, u, out⟩⟩
    · have left : answer G Q Z C R (.inl x) ((g', live), coins) =
          (fun r => (r.1, (r.2, live), coins)) <$> gate Q live (model Q).answer x g' := Functor.map_map ..
      by_cases ho : Open Q live x
      · have right (κ) : both G Q Z C R (.inl x) ((live, coins, b), g κ) =
            (fun r => (patch Q live x r.1, (live, coins, b), r.2)) <$> host Q C x (g κ) := by
          simp only [both, translator, Joined.translator, gate_open ho, serve_map, serve_call, Functor.map_map, (lazily_of (open_names ho)).2]
        simp only [left, right, gate_open ho, bind_map_left]
        refine Lock.family _ (fun κ => ((hr κ).1.step x ho).leaves (host_stays hN x (g κ))) fun r A h => ?_
        refine (ih r.1 live coins b r.2 (fun κ => (A κ).2) μ (fun κ => ⟨(h κ).1.2.1, (h κ).2.1.2.2.1.trans (hr κ).2.1, fun sid c => ?_⟩)
          ⟨hb.1.trans (h 0).1.2.2.1.symm, hb.2.trans (h 0).1.2.2.2.symm⟩ fun j c => hμ j ((h 0).1.2.2.2 ▸ c)).trans
          (Prog.Same.right _ fun κ => .of_eq ?_)
        · have c' := (h κ).2.1.1 ▸ c
          exact ((h κ).2.1.2.2.2.1 sid c').trans ((hr κ).2.2 sid c')
        · rw [← (h κ).1.1]
      · obtain ⟨r, hq⟩ := gate_shut ho
        simp only [left, both, translator, Joined.translator, hq, map_pure, serve_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · by_cases h : coins.length < R
      · erw [answer_toss, if_pos h, bind_map_left]
        simp only [both, translator, Joined.translator, if_pos h, bind_map_left, serve_map, serve_sample, Functor.map_map]
        exact .trans (Prog.Same.right _ fun c => ih (some c) live (_ :: coins) b g' g μ hr hb hμ) (Prog.Same.sample_comm ..)
      · erw [answer_toss, if_neg h]
        simp only [both, translator, Joined.translator, if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Engine.Consistent layout coins a u out
    swap
    · erw [answer_finalBorn, if_neg hc]
      simp only [both, translator, if_neg hc]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key a.t; let L := Live a.t (Layout.unlisted out.told); let N := names v a u out
    have tb : Takes G Q C b v.sid t ↔ Takes G Q C g'.prep v.sid t := takes_congr (by rw [hb.1]) hb.2
    by_cases h : Takes G Q C g'.prep v.sid t
    swap
    · erw [answer_finalBorn, if_pos hc, admit, if_neg h]
      simp only [both, translator, if_pos hc]
      rw [if_neg (mt tb.1 h)]
      exact ih (some ()) live coins b g' g μ hr hb hμ
    have cnt (κ) : (g κ).2.2.1.1.count = g'.prep.count := ((hr κ).1 0).shared.count
    have free (κ) : (g κ).2.2.1.1.named v.sid = none :=
      Option.map_eq_none_iff.1 ((((hr κ).1 0).shared.named v.sid).trans (congrArg (Option.map _) h.1))
    have right (κ) : both G Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g κ) = (fun F => (some (),
        (update live v.sid L, coins, name G Q C b v.sid t), (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F))) <$>
          sample (ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos (tb.2 h), serve_seq, serve_call, eager, if_pos nofun, if_pos ((takes_congr (by simp only [free κ, h.1]) (cnt κ)).2 h)]
      rfl
    let after' (f) : Cfg Q := { g' with shared := (({ name G Q C g'.prep v.sid t with drawn := update g'.prep.drawn v.sid (some f) }, 0), g'.shared.2) }
    have next (f' F μ') (hF : ∀ s, kept C t L (F s) = f') (h2 : ∀ j : Fin G, (after' f').prep.count.1 ≤ j → μ' j = Stock.key) :=
      ih (some ()) (update live v.sid L) coins (name G Q C b v.sid t) (after' f')
        (fun κ => (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F)) μ' (fun κ => ⟨(hr κ).1.enter N L F h ((hr κ).2.2 _ (free κ)) hF,
          by simp only [St.on, setAhead, named, free κ, if_true]; exact (hr κ).2.1, fun j c => by
            have k := upTo_keeps (G := G) (Q := Q) (C := C) (g κ).2.2.1.1 v.sid t N
            exact (congrFun k.1 j).trans ((hr κ).2.2 j (by_contra fun d => d ((k.2.2 j (.inl d)).symm.trans c)))⟩) (name_congr hb.1 hb.2 ..) h2
    have count := takes_count h
    erw [answer_finalBorn, if_pos hc, admit, if_pos h, bind_map_left, redrawn_eq]
    simp only [right, bind_map_left]
    by_cases ht : ∀ c, t ≠ .keygen c
    · obtain ⟨ν, h1, h2, h3⟩ := ahead_apart (C := C) ht v.sid N L
      split
      · exact absurd ‹_› (ht _)
      rw [PMF.pure_bind, h2, PMF.map_comp]
      simp only [h1]
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_right _ fun F hF => next _ F μ (h3 F hF) fun j c => hμ j ?_)
        (Prog.Same.sample_comm ..))
      exact le_trans (count.1 ▸ Nat.le_add_right ..) c
    · obtain ⟨c, ht⟩ : ∃ c, t = .keygen c := by simpa using ht
      have one : gens t = 1 := by rw [ht]; rfl
      let j : Fin G := ⟨g'.prep.count.1, by omega⟩
      have key (κ) : ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N = (drawOf (· ∈ C) (κ j) t N).map fun f _ => f := by
        simp only [ht, ahead, keyAt, named, free κ, if_true, Task.old, Option.getD_none, update_self, (hr κ).2.1, cnt κ]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn]
      simp only [key, show taskOf v.key a.t = _ from ht]
      rw [each_split μ j, hμ j le_rfl, ← ht]
      refine .trans (Prog.Same.sample_bind ..) (.trans (Prog.Same.right _ fun s => ?_) (Prog.Same.sample_bind ..).symm)
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun f => next _ (fun _ => f) (update μ j (.pure s)) (fun _ => rfl)
        fun i c => ?_) (.trans (Prog.Same.sample_comm ..) (Prog.Same.sample_right _ fun κ hκ => ?_)))
      · have : (after' (kept C t L f)).prep.count.1 = g'.prep.count.1 + 1 := one ▸ count.1
        rw [update_of_ne fun e => by rw [e] at c; exact absurd c (by rw [this]; exact Nat.not_succ_le_self _), hμ i (le_trans (Nat.le_succ _) (this.symm.le.trans c))]
      · rw [each_at μ j s hκ]; exact .symm (Prog.Same.sample_map ..)
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed distM)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed redrawn Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem game_manyBorn (A : Adversary (many G Q) (Forgery τ)) : (capped _ Q).game C ((capped _ Q).bearing.unanswered 4) A =
    sample (each G fun _ => Stock.key) >>= fun κ => (A ((), fun i => if i ∈ C then some .init else none)).serve (capped _ Q).answer
      ((first Q C κ).up G) >>= fun r => (capped _ Q).bearing.unanswered 4 r.1 r.2 := by
  generalize (capped (many G Q) Q).bearing.unanswered 4 = win
  rw [Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, St.up, first, up, List.map_map]
  congr! 5
theorem translatesBorn (hN : NoName) : Refused.Translates := fun G Q Z C R B => by
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  have h1 := simulateBorn (G := G) hN (B i) (fun _ _ => False) [] .empty (.start C Q 0) (first Q C) (fun _ => Stock.key)
    (fun κ => ⟨fun σ => ⟨rfl, fun i => by simp [St.cfg, first, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, nofun, rfl, nofun⟩,
      fun _ _ => ⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, fun _ _ _ => id⟩, rfl, fun _ _ => rfl⟩) ⟨rfl, rfl⟩ fun _ _ => rfl
  have h2 : ((capped _ Q).game C ((capped _ Q).bearing.unanswered 4) (translate G B)).Same (sample (each G fun _ => Stock.key) >>= fun κ =>
      (B i).serve (both G Q Z C R) ((fun _ _ => False, [], .empty), first Q C κ) >>= fun r => verdictBorn r.1 r.2.2.1) := by
    rw [game_manyBorn]
    refine Prog.Same.right _ fun κ => (play_upBorn (C := C) hN _ _ ⟨fun _ => rfl, fun i => by simp [first, Log.Corrupt]⟩).trans
      ((lazy_eager hN verdictBorn _ _ [] nofun fun _ _ => ⟨rfl, rfl⟩).trans ?_)
    rw [show fillSt C [] (first Q C κ) = .pure (first Q C κ) from (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)]
    refine .trans (Prog.Same.sample_pure ..) (.of_eq ?_)
    simp only [serve_map, serve_serve_pair, bind_map_left]; rfl
  have h3 := (h1.trans (.of_eq (by simp only [_root_.map_bind]))).trans (h2.map (decide ·)).symm
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, Refused.forgeryMany, Model.adv, pr_decide]
  exact le_of_eq (congrArg (fun μ : PMF Bool => (μ true).toReal) (h3.lazy_eq Oracle.law fun _ => none))
theorem admit_coinsBorn (sid t L p) (w : (Refused.after Q Z C R).σ) (c) :
    admit G Q Z C R sid t L p (w.1, c) = (fun o => (o.1, o.2.1, c)) <$> admit G Q Z C R sid t L p w := by
  simp only [admit]; split_ifs
  exacts [rfl, rfl]
theorem ruledBorn (hG : Gives) (ok : Z.Ok C) : (Refused.later G Q Z C R).IdealRules layout := by
  let K := rest Q Z C R
  have st {β : Type} (p : Prog Oracle Oracle.Answer (β × K.St)) (T) : distM 0 ((Refused.later G Q Z C R).step p T) = K.law p T := K.law_step layout p T
  have one (x z T) : distM 0 ((Coin.Prog.ask x .ret).serve (Refused.later G Q Z C R).upper.answer (z, T)) = K.law ((Refused.later G Q Z C R).answer x z) T :=
    (congrArg _ (bind_pure ((Refused.later G Q Z C R).upper.answer x (z, T)))).trans (st _ _)
  refine ⟨(·.2), fun w c => (w.1, c), fun _ _ => True, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (admit_coinsBorn _ _ _ _ w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => absurd trivial h, fun _ r hr => ?_⟩,
    fun ρ v w => (one (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin layout w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (one (.inr (some v, .final a u out)) w.1 w.2).trans ?_,
    fun v a u out w h => absurd trivial h, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rintro (x | x) w c h
    · exact (st _ _).trans ((K.law_coins (K.outer_coins layout w.1 x c) _).trans (congrArg _ (st _ _)).symm)
    · exact absurd h (by simp)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (st _ _ ▸ hr)
    simp only [Refused.later, admit] at hy
    split_ifs at hy
    · obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hf; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  · have hc : Engine.Consistent layout w.1.2 a u out := ⟨h1, h2, h3, h4, h5, h6⟩
    have law : redrawn v a u out = (given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v _ a u out 0 ok hc).symm
    have e (u') : distM 0 ((Refused.later G Q Z C R).upper.enter v (a.entry u' out) w) = K.law (admit G Q Z C R v.sid (taskOf v.key a.t)
        (Live a.t (Layout.unlisted out.told)) (handed v (Engine.honestPart (a.entry u' out))) w.1) w.2 := st _ _
    rw [show (Refused.later G Q Z C R).answer (.inr (some v, .final a u out)) w.1 = admit G Q Z C R v.sid (taskOf v.key a.t)
      (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w.1 from if_pos hc, law]
    simp only [e, admit]
    split_ifs
    · show (PMF.bind (PMF.bind _ _) _).map _ = _
      rw [PMF.bind_bind, PMF.map_bind]; rfl
    · exact (PMF.bind_const ..).symm
  · show (Refused.later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2 = (Refused.later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2
    rw [Engine.honestPart_congr h1 h2 h3 h4, h1, h2]
theorem total_monoBorn {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.total G n A x ≤ Refused.total G n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toMany'Born (hG : Gives) (hT : Refused.Translates) (ok : Z.Ok C) (A : Attacker Q Z C R) :
    Refused.forgery G n A ≤ Refused.total G n A (Refused.forgeryMany G Q C (reduce G n A)) :=
  (Engine.realizes _ _ _ (Refused.later G Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (ruledBorn hG ok)).trans (total_monoBorn (hT G Q Z C R _))
attribute [local irreducible] reduce Law.Calls in
theorem secureBorn (hG : Gives) (hT : Refused.Translates) (hM : Refused.ManySecure) : Refused.Secure := fun G Q Z C R n A α k M ok h1 h2 h3 h4 le => by
  have s := hM G Q C (reduce G n A) α k M h1 h2 (reduce_calls (c := Move.isOracle) (d := Sum.elim Move.isOracle fun _ => false)
    (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h3 n) (reduce_sends h4) le
  exact ⟨(toMany'Born hG hT ok A).trans (total_monoBorn s.1), (toMany'Born hG hT ok A).trans (total_monoBorn s.2)⟩
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}
theorem around_callsBorn (x w) : Law.Calls (fun _ => true) ((Refused.later G Q Z C R).around x w) (39 * (moves x).toNat) := by
  have adm (sid t L p k) : Law.Calls (fun _ => true) (admit G Q Z C R sid t L p w) k := by
    simp only [admit]; split_ifs; exacts [fun _ _ => trivial, trivial]
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · exact Joined.Quantum.around_callsBorn (.base (.inl x)) w
  · exact Joined.Quantum.around_callsBorn (.base (.inr (none, .toss _ _))) w
  · trivial
  · trivial
  · by_cases hc : Engine.Consistent layout w.2 a u out
    · exact (show (Refused.later G Q Z C R).around (.base (.inr (some v, .final a u out))) w = _ from if_pos hc).symm ▸ adm ..
    · exact (show (Refused.later G Q Z C R).around (.base (.inr (some v, .final a u out))) w = _ from if_neg hc).symm ▸ trivial
  · exact fun _ _ => trivial
  · exact adm ..
theorem serve_aroundBorn {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {k} (h : Cnt moves p k) (w) :
    Law.Calls (fun _ => true) (Hop.lower ((ofCoins p).serve (Refused.later G Q Z C R).around w)) (39 * k) := by
  refine calls_lower ?_
  unfold Cnt at h
  generalize ofCoins p = p at h
  induction p generalizing k w with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b w (h b hb)
  | ask x f ih => exact Hop.calls_le (around_callsBorn x w) (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
theorem runsBorn {ι β : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((Refused.later G Q Z C R).under (rules n) pre post accept) q d h M := by
  let L := (Refused.later G Q Z C R).under (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.under]; erw [Joined.Quantum.answer_oracle]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_aroundBorn (cnt_mode (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
        (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
      simp only [L, Engine.After.under, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (u.2 _) s hs
  have := served_plain 𝒜 ⟨L.σ, L.first, L.host, L.last⟩ (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · simp only [L, Engine.After.under, Hop.lower, via_bind]
    refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) ?_ le_rfl fun b m _ => ?_)
    · refine calls_lower (via_calls (c := fun _ => false) (fun
        | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law)
    · obtain ⟨f, e, hf⟩ := hp b
      show Law.Spends _ (Prog.bind (Hop.lower ((ofCoins (post b)).serve _ _)) _) m _
      rw [e]
      erw [ofCoins_bind', serve_seq]
      simp only [Hop.lower, via_bind]
      erw [Prog.bind_assoc]
      exact Law.spends_bind.2 (Law.spends_of_calls (serve_aroundBorn (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => own _ _ (hf _))
  · refine calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
attribute [local irreducible] Joined.Quantum.Runs
theorem runs_solvingBorn {ι : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((Refused.later G Q Z C R).solving (rules n) i back pre) q d h M :=
  runsBorn u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem runs_trapdoorBorn (u : Joined.Quantum.Counts 𝒜 q d h M) (r) : Runs 𝒜 ((Refused.later G Q Z C R).forTrapdoor (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoor
  refine runsBorn u _ _ fun y => ⟨_, rfl, fun π => lean_real _⟩
theorem quantumSecureBorn (hG : Gives) (hT : Refused.Translates) (hQ : MoulinUnaided.Quantum.Refused.ManySecure) : Refused.QuantumSecure :=
  fun G Q Z C R n 𝒜 f α q d h M ok h1 h2 u le => by
  have caps : (lifted G n 𝒜 f h).Caps Move.isOracle 1 q d h := trimmed_caps (code_within u) f
  have sends : Sends Move.isOracle (lifted G n 𝒜 f h).shadow M := fun i => ((lifted_alike u f i).calls_iff _).1 (reduce_sends u.2 i)
  have run (A) : Refused.forgeryMany G Q C A = (Env.random Oracle.law).Pr ((Refused.manyGame C G Q).run A ()) := by
    simp only [Code.run, Refused.manyGame, Refused.forgeryMany, Model.adv, Model.game, Model.play, bind_map_left]
    exact congrArg _ (Law.bind_assoc ..)
  have e : Refused.forgeryMany G Q C (reduce G n 𝒜.shadow) = Refused.forgeryMany G Q C (lifted G n 𝒜 f h).shadow := by
    rw [run, run]; exact (run_alike (Refused.manyGame C G Q) (lifted_alike u f) ()).pr _
  exact ⟨⟨caps, sends, fun i => same_of_alike (lifted_alike u f i)⟩, ⟨runs_trapdoorBorn u, fun i back => ⟨runs_solvingBorn u i back _,
    fun _ => runs_solvingBorn u i back _, runs_solvingBorn u i back _, runs_solvingBorn u i back _⟩⟩,
    (toMany'Born hG hT ok _).trans (total_monoBorn (e.trans_le (hQ G Q C _ f α q d h M h1 h2 caps sends le)))⟩
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined
open Classical Common Common.Channels Common.Threshold Moulin MoulinUnaided.WireKeys
theorem keyedSecureBorn (h : Refused.WireSecure) (many : Channels.ManyKeys) (pair : PairKeys) : Refused.KeyedSecure := by
  intro Q Z C R n f K₀ X _ _ _ κ σ F₀ slot A α k M ok hQ hα inj s g hk hM le A' B D bound
  have a := pair _ K₀ (Octets 32) X _ κ σ (.random IdealSigner.Oracle.law) F₀ (Refused.network f slot A)
  rw [many _ _ _ _ _ _ _ _ _ _ (handles_all _ ∅), Fintype.card_fin] at a
  have b : (Env.random IdealSigner.Oracle.law).Pr (idealKeys F₀ (Refused.network f slot A)) = _ :=
    ideal_alone (τ := τ) (Γ := suite f) F₀ (board Q Z C R n) _ C _ A inj
  have c : Refused.keyedForgery f F₀ slot A ≤ Refused.wireForgery f A' + Refused.keyTerms f F₀ slot A := by
    have : (wired (board Q Z C R n)).adv (.random IdealSigner.Oracle.law) C (LogGoal.onWire (Γ := suite f) (onLog ((board Q Z C R n).bearing.unanswered 4)
      (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _))) A' = Refused.wireForgery f A' :=
      congrArg ((wired (board Q Z C R n)).adv _ C · A') (funext₂ fun a g => (via_self _).trans (by
        simp only [Model.unanswered, Model.forged, onLog, valid_eqBorn, new_eqBorn, answered_eq]))
    unfold Refused.keyedForgery Refused.keyTerms oneKey
    linarith
  have w := h Q Z C R n f A' α k M ok hQ hα ⟨calls_alone (τ := τ) (Γ := suite f) F₀ s fun x => by cases x <;> exact id,
    calls_alone (τ := τ) (Γ := suite f) F₀ g fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id⟩
    (fun w => calls_alone (τ := τ) (Γ := suite f) F₀ hk (fun _ => id) w) (fun w => calls_alone (τ := τ) (Γ := suite f) F₀ hM (fun _ => id) w) le
  exact ⟨c.trans (add_le_add_left w.1 _), c.trans (add_le_add_left w.2 _)⟩
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided
theorem joined_translatesBorn : Joined.Refused.Translates := Joined.translatesBorn Joined.gives Joined.steps Joined.noName
theorem joined_to_schemeBorn : Joined.Refused.ToScheme := Joined.toSchemeBorn engine_gives joined_translatesBorn
theorem joined_to_signerBorn : Joined.Refused.ToSigner := Joined.toSignerBorn joined_to_schemeBorn onlineBorn
theorem joined_secureBorn : Joined.Refused.Secure := Joined.secureBorn joined_to_schemeBorn (composesBorn Moulin.IdealSigner.secure_classical)
theorem joined_on_boardBorn : Joined.Refused.OnBoard := Joined.onBoardBorn Joined.noName
theorem joined_on_wireBorn : Joined.Refused.OnWire := Joined.onWireBorn Common.Channels.forgeriesBorn joined_on_boardBorn
theorem joined_wire_secureBorn : Joined.Refused.WireSecure := Joined.wireSecureBorn joined_on_wireBorn joined_secureBorn
theorem joined_keyed_secureBorn : Joined.Refused.KeyedSecure :=
  Joined.keyedSecureBorn joined_wire_secureBorn Common.Channels.many_keys Common.Channels.pair_keys
theorem joined_bornBorn : Joined.Quantum.Refused.Played := Joined.Quantum.playedBorn
theorem joined_quantumBorn : Joined.Quantum.Refused.Secure :=
  Joined.Quantum.secureBorn joined_to_schemeBorn (Quantum.Main.composesBorn Moulin.IdealSigner.secure_quantum).1
theorem joined_stockBorn : Joined.Quantum.Refused.AtStock := Joined.Quantum.atStockBorn joined_to_schemeBorn
  ((Quantum.Main.composesBorn Moulin.IdealSigner.secure_quantum).2.1 Moulin.IdealSigner.at_stock)
theorem joined_figureBorn : Joined.Quantum.Refused.Figure := Joined.Quantum.figureBorn joined_to_schemeBorn
  ((Quantum.Main.composesBorn Moulin.IdealSigner.secure_quantum).2.2 Moulin.IdealSigner.in_numbers)
theorem many_translatesBorn : Joined.Many.Refused.Translates := Joined.Many.translatesBorn Joined.noName
theorem many_secureBorn : Joined.Many.Refused.Secure :=
  Joined.Many.secureBorn engine_gives many_translatesBorn (Many.Main.composesBorn Moulin.IdealSigner.secure_classical)
theorem many_quantumBorn : Joined.Many.Refused.QuantumSecure :=
  Joined.Many.quantumSecureBorn engine_gives many_translatesBorn (Many.Main.quantum_composesBorn Moulin.IdealSigner.secure_quantum)
end MoulinUnaided
end

noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem joinedLarger : Refused.JoinedLarger := ⟨(by
    intro Z C R Q n A; unfold Joined.forgery Joined.Refused.forgery
    exact real_mono _ (fun _ _ => decided (unanswered_paired _ _ _ _)) _ _),
  (by
    intro G Q Z C R n A; unfold Joined.Many.forgery Joined.Many.Refused.forgery
    exact real_mono _ (fun _ _ => decided (unanswered_paired _ _ _ _)) _ _),
  (by
    intro Q Z C R n f A; unfold Joined.wireForgery Joined.Refused.wireForgery
    exact (game_paired _ _ (unanswered_paired _ _) _).pr _),
  (by
    intro Q Z C R n f K₀ X _ κ σ F₀ slot A; unfold Joined.keyedForgery Joined.Refused.keyedForgery Joined.network Joined.Refused.network exchanged openKeyed
    exact (realKeys_paired _ fun _ => (game_paired _ _ (fun _ _ => (unanswered_paired _ _ _ _).via _) _).served _ _).pr _)⟩
end MoulinUnaided
end
