import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Refused.LateJoin.Statement
import MoulinUnaided.Proof.Released.Wire
import MoulinUnaided.Proof.Released.Joined
import MoulinUnaided.Proof.Released.Figure
import MoulinUnaided.ReleasedJoin.Main
import MoulinUnaided.Refused.Late.Proof
import MoulinUnaided.Refused.Joined.Proof
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.Released
open Classical Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)
open Many in
theorem agree_goalBorn {S S' : Scheme τ Oracle Oracle.Answer} {Q} {c : Config S} {c' : Config S'} (e : Agree c.log c'.log)
    (v : S.verify = S'.verify) (f : Forgery τ) : Sim Eq ((capped S Q).bearing.unreleased 4 f c) ((capped S' Q).bearing.unreleased 4 f c') := by
  have new {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : Agree w w') (p : ∀ μ, (capped S Q).New w (w.Released μ) true 4 f)
      (μ) : (capped S' Q).New w' (w'.Released μ) true 4 f := by
    have b : Bear (capped S Q) (capped S' Q) := ⟨rfl, rfl⟩
    have r : w.Released = w'.Released := by unfold Log.Released; rw [e.party, e.started, e.noted]
    exact fun h l ⟨q, a, x, y, z⟩ => p μ h (e.symm.line ⟨rfl, rfl⟩ l) ⟨q, a, by rwa [e.enough b, r], by rwa [e.honest b, r],
      fun t j h a => ⟨(z t j (e.honest b ▸ h) (e.answered ▸ a)).1, nofun⟩⟩
  simp only [Model.unreleased, Model.forged, Model.valid, v]
  exact ((Sim.refl _).map (U := fun a a' => a = a') fun _ _ x => by
    rw [x]; exact propext (and_congr_right' ⟨e.protects ⟨rfl, rfl⟩, e.symm.protects ⟨rfl, rfl⟩⟩)).map
      fun _ _ x => by rw [x]; exact propext (and_congr_right' ⟨fun p y => new_bearing.2 (new e (fun μ => new_bearing.1 (p μ)) y),
        fun p y => new_bearing.2 (new e.symm (fun μ => new_bearing.1 (p μ)) y)⟩)
open Many in
theorem board_eqBorn (Q C) (B : Adversary (protocol Q).onBoard (Forgery τ)) :
    (board Q).adv (.random Oracle.law) C ((board Q).bearing.unreleased 4) B = Refused.forgery Q C fun x => (B x).via (same Q) := by
  refine Sim.pr (Sim.bind (T := fun a b => a.1 = b.1 ∧ Agree a.2.log b.2.log ∧ a.2.state = b.2.state ∧ a.2.shared = b.2.shared)
    (.draw _ fun s => ?_) fun ⟨a, c⟩ ⟨_, c'⟩ ⟨e, l, _⟩ => by cases e; exact agree_goalBorn l rfl _) _
  show Sim _ (Prog.serve _ _ _) (Prog.serve _ (Prog.via _ _) _)
  rw [serve_via]
  refine Sim.serve (Rel := fun (c : Config (protocol Q).onBoard) (c' : Config (scheme Q)) => Agree c.log c'.log ∧ c.state = c'.state ∧ c.shared = c'.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) _ (Prog.Calls.none _ 0)
    ⟨⟨rfl, rfl, by funext; simp [Log.Corrupt], by funext; simp [Log.Started], by funext; simp [Log.Noted]⟩, rfl, rfl⟩
  cases a; cases b
  replace l : Agree w w' := l
  have ideal (bad c y z) : (protocol Q).onBoard.ideal bad c y z = (scheme Q).ideal bad c y z := by rcases y with _ | _ | _ <;> rfl
  rcases x with y | ⟨i, n, x⟩ | i | ⟨c, y⟩ <;> simp only [same, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, l, rfl, rfl⟩
  · have g : (¬ w'.Corrupt i ∧ (model Q).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
        (¬ w.Corrupt i ∧ (board Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) := by
      simp only [model, board, capped, l.corrupt, l.started]
    by_cases h : ¬ w.Corrupt i ∧ (board Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap; · rw [Model.answer, Model.answer, if_neg h, if_neg (g.not.2 h)]; exact .ret ⟨rfl, l, rfl, rfl⟩
    have : ((protocol Q).onBoard.step i n x () (st i)).serve ((protocol Q).onBoard.link w.Corrupt i) z =
        ((scheme Q).step i n x () (st i)).serve ((scheme Q).link w'.Corrupt i) z := by
      show Prog.serve _ (Prog.via _ (_ <$> _)) _ = Prog.serve _ (_ <$> Prog.via _ _) _
      rw [via_map, Common.serve_map, Common.serve_map, serve_via, serve_via, l.corrupt]
      refine congrArg _ (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
      rcases c with (_ | _) | _ <;> rfl
    rw [Model.answer, Model.answer, if_pos h, if_pos (g.2 h)]
    refine .draw _ fun _ => ?_
    show Sim _ (((protocol Q).onBoard.step i n x () (st i)).serve _ z >>= _) (((scheme Q).step i n x () (st i)).serve _ z >>= _)
    rw [this]
    exact (Sim.refl _).bind fun r _ e => by cases e; exact .ret ⟨rfl, agree_add l fun _ => .rfl, rfl, rfl⟩
  · rw [Model.answer, Model.answer, if_neg fun e => e.1, if_neg fun e => e.1]; exact .ret ⟨rfl, l, rfl, rfl⟩
  · rw [Model.answer, Model.answer, ideal]
    dsimp only; rw [← l.corrupt]
    split_ifs
    · exact (Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, l, rfl, rfl⟩
    · exact .ret ⟨rfl, l, rfl, rfl⟩
theorem onWire_ofBorn (h : ForgeriesBorn) : Refused.OnWire := fun f Q C A hA => by
  have := ((h τ _ _ rounds (protocol Q) (suite f) (board Q) (.random Oracle.law) C 4 _ _ _
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).1 A (budget hA)).2.2
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.wireCost Refused.wireAdvantages Refused.toHash overBoard
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  rw [← board_eqBorn]
  refine this.trans (add_le_add (by convert le_rfl) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem wireSecure_ofBorn (h : Refused.OnWire) (s : Refused.Secure) : Refused.WireSecure := fun f Q C A α n M hQ hα hA hn hM le => by
  have c := wireCounted f Q A n M hn hM
  have := s Q C (overBoard f Q A) α n (5 * M) ⟨hQ, hα, c.1, c.2, by omega⟩
  have k := h f Q C A hA
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Layout (unlisted)
attribute [local irreducible] Prog.Same
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
def verdictBorn (a : Forgery τ) (w : Log (scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (model Q).bearing.unreleased 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩
set_option maxHeartbeats 800000 in
theorem simulateBorn (hG : Gives) (hN : NoName) (ok : Z.Ok C)
    (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel C live (g s) g' ∧ (g s).key = s) (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count)
    (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (p.serve ((rest Q Z C R).functionality layout) ((g', live), coins) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => p.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.log) := by
  have hS := simulates Q C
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
      · simp only [Engine.Rest.functionality, rest, both, translator, gate_open ho, serve_map, serve_call, early_of (open_names ho),
          bind_map_left]
        refine Lock.family μ (fun s => (late_step (hr s).1 x ho).leaves (late_kept hN (open_names ho) (g s))) fun r' r h => ?_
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
      rw [if_pos (tb.2 h), serve_seq, serve_call, early_name, if_pos nofun, if_pos ((tg s).1 h), (hr s).2]; rfl
    simp only [if_pos h, right, bind_map_left]
    have next (f') (G : Pair → Cfg Q) (ν : PMF Pair) (h1 : ∀ s, Rel C (update live v.sid L) (G s) (after' f') ∧ (G s).key = s)
        (h2 : (after' f').prep.count.1 = 0 → ν = Stock.key) := ih (some ()) (update live v.sid L) coins _ (after' f') G ν h1
      (name_congr hb.1 hb.2 v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩) h2
    have rel (s s' f) : Rel C (update live v.sid L) (((g s).enter C v.sid t N f).setKey s') (after' (kept C t L f)) :=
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
theorem late_gameBorn (p : Prog (Move (scheme Q)) Move.Reply (Forgery τ)) (g : Cfg Q) (c : Config (Released.scheme Q))
    (e : Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared) :
    Many.Sim Eq (p.serve (answer Q) g >>= fun r => verdictBorn r.1 r.2.log)
      ((p.via (toLate Q)).serve (Released.model Q).answer c >>= fun r => (Released.model Q).bearing.unreleased 4 r.1 r.2) := by
  rw [serve_via]
  refine (Many.Sim.serve (Rel := fun (g : Cfg Q) (c : Config (Released.scheme Q)) => Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) p (Prog.Calls.none _ 0) e).bind fun a b t => t.1 ▸ Released.agree_goalBorn t.2.1 rfl _
  cases a; cases b
  replace l : Agree w w' := l
  rcases x with y | ⟨i, n, x⟩ | i | ⟨c, y⟩ <;> simp only [toLate, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, l, rfl, rfl⟩
  · have g : (¬ w'.Corrupt i ∧ (Released.model Q).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
        (¬ w.Corrupt i ∧ (model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) := by
      simp only [model, Released.model, capped, l.corrupt, l.started]
    rw [answer_step, step_eq, late_eq]
    by_cases h : ¬ w.Corrupt i ∧ (model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap; · rw [if_neg h, if_neg (g.not.2 h)]; exact .ret ⟨rfl, l, rfl, rfl⟩
    rw [if_pos h, if_pos (g.2 h), _root_.map_bind]
    refine .draw _ fun _ => ?_
    dsimp only [Prog.bind]
    rw [Functor.map_map, l.corrupt]
    exact (Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, Released.agree_add l fun _ => .rfl, rfl, rfl⟩
  · rw [answer, Model.answer, if_neg fun e => e.1]; exacts [.ret ⟨rfl, l, rfl, rfl⟩, nofun]
  · show Many.Sim _ ((model Q).answer _ _) _
    rw [Model.answer, Model.answer]
    dsimp only; rw [← l.corrupt]
    split_ifs
    · exact (Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, l, rfl, rfl⟩
    · exact .ret ⟨rfl, l, rfl, rfl⟩
theorem translatesBorn (hG : Gives) (hN : NoName) : Refused.Translates := fun Q Z C R B ok => by
  have hS := simulates Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  let T := Joined.translate Q (Z := Z) (C := C) (R := R) (fun j => (B j).via (asJoined Q)) i
  have h1 := simulateBorn hG hN ok (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdictBorn T (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdictBorn r.1 r.2.log).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdictBorn r.1 r.2.2.log) := by
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [T, Joined.translate, serve_map, serve_serve_pair, bind_map_left, serve_via]
    congr 2; funext x u; cases x <;> simp only [asJoined, serve_call, Functor.map_map, both]
  have h5 : (Env.random Oracle.law).Pr (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdictBorn r.1 r.2.log) =
      Released.Refused.forgery Q C (translate Q B) := by
    refine Many.Sim.pr (.draw _ fun s => ?_) _
    have := late_gameBorn T (Cfg.start C Q s) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
      ⟨⟨rfl, rfl, by funext; simp [Cfg.start, Log.Corrupt], by funext; simp [Cfg.start, Log.Started], by funext; simp [Cfg.start, Log.Noted]⟩, rfl, rfl⟩
    refine cast ?_ this
    show Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Joined.translate Q _ ((), _))) _) _) =
      Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Joined.translate Q _ ((), _))) _) _)
    congr 6
    funext j; congr
  generalize (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdictBorn r.1 r.2.log) = W at h3 h5
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, ← h5, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
attribute [local irreducible] layout handed redrawn Engine.crs in
theorem toSchemeBorn (hG : Gives) (hT : Refused.Translates) : Refused.ToScheme := fun Q Z C R n A ok => by
  have e (x w) : ((Refused.drawn Q Z C R).answer x w).Same ((Refused.after Q Z C R).answer x w) := by
    rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
    exact drawn_sameBorn (Q := Q) hG ok (.inr (some v, .final a u out)) w
  have := engine_realizes_drawn.ending (rest Q Z C R) (Refused.last Q Z C R) (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  refine ((real_eq (Refused.after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ((ideal_eq (Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
end MoulinUnaided.Joined.Late
end

section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Layout (unlisted)
attribute [local irreducible] Prog.Same
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] reduce Law.Calls
theorem total_monoBorn {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.total Q n A x ≤ Refused.total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem secureBorn (hS : Refused.ToScheme) (hC : Released.Refused.Secure) : Refused.Secure := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := counted Q Z C R n A k M h3 h4
  have s := hC Q C (reduce Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_monoBorn s.1), (hS Q Z C R n A ok).trans (total_monoBorn s.2)⟩
end MoulinUnaided.Joined.Late
end

section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin
open IdealSigner.Released (late toLattices toForgery late_figure)
set_option exponentiation.threshold 4000
theorem board_figureBorn (s : Refused.Secure) (pos : IdealSigner.Released.Positive) {Q : Caps} (C A) {n M : ℕ} (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22)
    (hb : Q.batches ≤ 2 ^ 55) (ha : Q.attempts ≤ 2 ^ 60) (hn : ∀ i, Law.Calls Move.isOracle (A i) n) (hM : Sends Move.isOracle A M)
    (le : n + M ≤ 2 ^ 180) : ∀ Y ∈ [toLattices Q.signer (reduction Q C A), toForgery Q.signer (reduction Q C A)],
    0 ≤ Y + 1 / 2 ^ 199 ∧ Refused.forgery Q C A + 1 / 2 ^ 149 ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 := by
  obtain ⟨e0, e, h0, h⟩ := added_small h1 hr hb ha le
  obtain ⟨a, b⟩ := s Q C A 4096 n M ⟨h1, ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩, hn, hM, by omega⟩
  have one : Refused.forgery Q C A - Q.extra n M ≤ 1 :=
    sub_le_self _ e0 |>.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
  have t : 2.545 * (2 ^ 193 / 2 ^ 512) + 1 / 2 ^ 198 + 1 / 2 ^ 4000 ≤ (2.545 * (1 / 2 ^ 199) : ℝ) := by norm_num
  have u : hashed n M / 2 ^ 512 ≤ 2 ^ 193 / 2 ^ 512 := by gcongr
  have u0 : 0 ≤ hashed n M / 2 ^ 512 := by positivity
  have v : (0 : ℝ) ≤ 1 / 2 ^ 4000 := by positivity
  have fin {Y Y' : ℝ} (p : 0 ≤ late Y') (q : late Y' + 1 / 2 ^ 4000 ≤ 2.545 * (Y + 1 / 2 ^ 199))
      (l : Refused.forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts 4096 (late Y') + Q.extra n M) :
      0 ≤ Y + 1 / 2 ^ 199 ∧ Refused.forgery Q C A + 1 / 2 ^ 149 ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 :=
    ⟨by linarith, by linarith [late_figure hr ha one p q (sub_le_iff_le_add.2 l)]⟩
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C A) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  generalize (1 : ℝ) / 2 ^ 4000 = w at *; generalize (2 : ℝ) ^ 193 / 2 ^ 512 = w' at *
  exact ⟨fin (pos _ _) (by unfold late; linarith) a, fin (by unfold late; positivity) (by unfold late; linarith) b⟩
theorem wireFigure_ofBorn (h : Refused.OnWire) (s : Refused.Secure) (pos : IdealSigner.Released.Positive) : Refused.WireFigure :=
  fun f Q C A n M h1 hr hb ha hA hn hM le Y hY => by
  have c := wireCounted f Q A n M hn hM
  have := (board_figureBorn s pos C (overBoard f Q A) h1 hr hb ha c.1 c.2 le Y hY).2
  have k := h f Q C A hA
  unfold Refused.wireCost at k
  linarith
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Moulin
attribute [local irreducible] reduce Law.Calls
theorem figureBorn (hS : Refused.ToScheme) (s : Released.Refused.Secure) (pos : IdealSigner.Released.Positive) : Refused.Figure :=
  fun Q Z C R n A k M ok h1 hr hb ha hn hm h3 h4 le Y hY => by
  have c := counted Q Z C R n A k M h3 h4
  obtain ⟨y, b⟩ := Released.board_figureBorn s pos C (reduce Q n A) h1 hr hb ha c.1 c.2 le Y hY
  obtain ⟨f, t⟩ := Joined.small n hn Z.n hm _ le_rfl
  have p := Real.rpow_nonneg y (0.9978 : ℝ)
  have w := (hS Q Z C R n A ok).trans (total_monoBorn (y := 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
    ((le_add_of_nonneg_right (by positivity)).trans b))
  have := mul_le_mul_of_nonneg_right f p
  unfold Refused.total at w; unfold Refused.learnings
  linarith
end MoulinUnaided.Joined.Late
end

section
namespace MoulinUnaided.ReleasedJoin.Main
theorem on_wireBorn : Released.Refused.OnWire := Released.onWire_ofBorn Common.Channels.forgeriesBorn
theorem wire_secureBorn : Released.Refused.WireSecure := Released.wireSecure_ofBorn on_wireBorn Released.Main.secureBorn
theorem wire_figureBorn : Released.Refused.WireFigure :=
  Released.wireFigure_ofBorn on_wireBorn Released.Main.secureBorn Moulin.IdealSigner.Released.base_positive
theorem translatesBorn : Joined.Late.Refused.Translates := Joined.Late.translatesBorn engine_gives Joined.noName
theorem to_schemeBorn : Joined.Late.Refused.ToScheme := Joined.Late.toSchemeBorn engine_gives translatesBorn
theorem joined_secureBorn : Joined.Late.Refused.Secure := Joined.Late.secureBorn to_schemeBorn Released.Main.secureBorn
theorem joined_figureBorn : Joined.Late.Refused.Figure :=
  Joined.Late.figureBorn to_schemeBorn Released.Main.secureBorn Moulin.IdealSigner.Released.base_positive
end MoulinUnaided.ReleasedJoin.Main
end

noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem lateJoinLarger : Refused.LateJoinLarger := ⟨(by
    intro f Q C A; unfold Released.wireForgery Released.Refused.wireForgery
    exact (game_paired _ _ (unreleased_paired _ _) _).pr _),
  (by
    intro Z C R Q n A; unfold Joined.Late.forgery Joined.Late.Refused.forgery
    exact real_mono _ (fun _ _ => decided (unreleased_paired _ _ _ _)) _ _)⟩
end MoulinUnaided
end
