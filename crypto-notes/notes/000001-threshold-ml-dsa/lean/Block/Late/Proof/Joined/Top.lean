import Block.Late.Proof.Joined.Lazy
import Block.Late.Proof.Renote
import MoulinUnaided.Proof.Many.Last
/-! # The functionality under the translator is the scheme's preprocessing, with late notes -/
noncomputable section
namespace Block.Late.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open Block.Joined
set_option linter.unusedSectionVars false
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] Prog.Same
open Block.Joined.Layout (opened coinOf)
open MoulinBlock.Engine (Consistent Tossed)

theorem simulates (Q : Caps) (C : Finset ℕ) : Simulates C Q (Rel C) := {
  start s s' := ⟨rfl, fun i => by simp [Cfg.start, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, nofun, rfl, nofun⟩,
    fun _ _ => ⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, fun _ _ _ => id⟩
  key _ _ r := let s := r.shared
    ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, s.count, s.fetched, s.side, s.drawn, s.board, s.quiet⟩, r.machines, r.dead⟩
  log r := ⟨r.log, r.corrupt⟩
  names r := ⟨r.shared.count.symm, r.shared.side.2.2.symm, fun sid => by
    rw [← Option.map_eq_none_iff (f := Prod.fst), ← Option.map_eq_none_iff (f := Prod.fst) (x := Prep.named _ sid)]
    exact r.shared.named sid ▸ .rfl⟩
  step x r ho := r.step x ho
  enter sid t N L f r h := r.enter sid t N L f h }
def func (Q : Caps) (b : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (rest Q Z C R).Call) → (Cfg Q × Lives) × Tossed (Z.setup C R) →
    Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × (Cfg Q × Lives) × Tossed (Z.setup C R))
  | .inl x, w => (fun r => (r.1, (r.2, w.1.2), w.2)) <$> gate Q w.1.2 (answer Q) x w.1.1
  | .inr x, w => (draw Q b Z C R).functionality layout (.inr x) w
theorem func_eq (b) : (drawn Q b Z C R).answer = func Q b Z C R := by funext x w; cases x <;> rfl
/-- The translator over the game that draws at the naming. -/
def both (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (x : (rest Q Z C R).Call) (u : Tr Z C R × Cfg Q) :
    Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Tr Z C R × Cfg Q) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator Q Z C R x u.1).serve (early Q C) u.2
def verdict (a : Forgery τ) (w : Log (Block.scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (Block.model Q).unreleased 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩

theorem simulate (hN : NoName)
    (P : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel C live (g s) g' ∧ (g s).key = s) 
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count ∧ b.coins = g'.prep.coins) (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (P.serve (func Q true Z C R) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => P.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log) := by
  have hS := simulates Q C
  induction P generalizing live coins b g' g μ with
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
      · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, gate_open ho,
          serve_map, serve_call, early_of (open_names ho), bind_map_left]
        refine MoulinUnaided.Joined.Lock.family μ (fun s => (late_step (hr s).1 x ho).leaves (late_kept hN (open_names ho) (g s))) fun r' r h => ?_
        have hd := heard_congr hb.2.2 x r'.1
        refine (ih r'.1 live coins (heard Q b x r'.1) r'.2 (fun s => (r s).2) μ
          (fun s => ⟨(h s).1.2.1, (h s).2.1.2.2.1.trans (hr s).2⟩) ⟨hd.1.trans (hb.1.trans (h 0).1.2.2.1.symm),
            hd.2.1.trans (hb.2.1.trans (h 0).1.2.2.2.1.symm), hd.2.2.trans ?_⟩ fun c => hμ ((h 0).1.2.2.2.1 ▸ c)).trans
          (Prog.Same.right _ fun s => .of_eq ?_)
        · rw [(h 0).1.2.2.2.2, (h 0).1.1, heard_patch]
        · rw [(h s).1.1, heard_patch]
      · obtain ⟨r, h⟩ := gate_shut ho
        simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, h, map_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator]
      by_cases h : coins.length < R
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) live _ b g' g μ hr hb hμ).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Consistent layout coins a u out
    swap
    · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator, if_neg hc, if_neg (fun h : True ∧ _ => hc h.2)]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key (coinOf out.told) a.t; let L := Live a.t (opened out.told); let N := names v a u out
    let after' (f : ℕ → Fetched) := (g'.enter C v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ f).setKey 0
    have tb : Enters Q C b v.sid t ↔ Enters Q C g'.prep v.sid t := takes_congr (fun j => by rw [hb.1]) hb.2.1 hb.2.2
    have tg (s) : Enters Q C g'.prep v.sid t ↔ Enters Q C (g s).prep v.sid t :=
      takes_congr (hS.names (hr s).1).2.2 (hS.names (hr s).1).1 (hS.names (hr s).1).2.1
    have left : func Q true Z C R (.inr (some v, .final a u out)) ((g', live), coins) =
        if Enters Q C g'.prep v.sid t then
          (fun f => (some (), (after' f, update live v.sid L), coins)) <$> sample (redrawn v a u out)
        else pure (some (), (g', live), coins) := by
      refine (if_pos ⟨trivial, hc⟩).trans ?_
      by_cases h : Enters Q C g'.prep v.sid t
      · rw [if_pos h, draw, if_pos (by exact (takes_true ..).2 h)]
        simp only [entered, enrol_true]; rfl
      · rw [if_neg h, draw, if_neg (by exact mt (takes_true ..).1 h)]; rfl
    rw [left]
    by_cases h : Enters Q C g'.prep v.sid t
    swap
    · simp only [if_neg h, pure_bind, both, translator, if_pos hc]
      rw [if_neg (mt (takes_true ..).1 (mt tb.1 h))]
      exact ih (some ()) live coins b g' g μ hr hb hμ
    have right (s) : both Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g s) = (fun f => (some (),
        (update live v.sid L, coins, b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩), (g s).enter C v.sid t N f)) <$>
          sample (drawOf (· ∈ C) s t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos ((takes_true ..).2 (tb.2 h)), enrol_true, serve_seq, serve_call, early_name, if_pos nofun, if_pos ((tg s).1 h), (hr s).2]; rfl
    simp only [if_pos h, right, bind_map_left]
    have next (f') (G : Pair → Cfg Q) (ν : PMF Pair) (h1 : ∀ s, Rel C (update live v.sid L) (G s) (after' f') ∧ (G s).key = s)
        (h2 : (after' f').prep.count.1 = 0 → ν = Stock.key) := ih (some ()) (update live v.sid L) coins _ (after' f') G ν h1
      (name_congr hb.1 hb.2.1 hb.2.2 v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩) h2
    have rel (s s' f) : Rel C (update live v.sid L) (((g s).enter C v.sid t N f).setKey s') (after' (kept C t L f)) :=
      hS.key s' 0 (hS.enter v.sid t N L f (hr s).1 h)
    have back (s f) : ((g s).enter C v.sid t N f).setKey s = (g s).enter C v.sid t N f := by
      conv_lhs => enter [2]; rw [← (hr s).2]
      rfl
    have cnt := takes_count h ⟨0, 0, 0, 0, 0, 0, 0⟩
    by_cases hk : ∀ c, t ≠ .keygen c
    · obtain ⟨Ω, ν, D, d1, d2⟩ := draw_apart (C := C) hk N L
      have law : redrawn v a u out = ν.map fun ω => kept C t L (D 0 ω) := by
        have : _ = (ν.map (D 0)).map (kept C t L) := congrArg _ (d1 0)
        rw [PMF.map_comp] at this
        refine Eq.trans ?_ this
        unfold redrawn
        simp only [drawOf, PMF.map_bind, PMF.map_comp]
        rcases ht : taskOf v.key (coinOf out.told) a.t with c | _ | _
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
      have law : redrawn v a u out = Stock.key.bind fun s => (drawOf (· ∈ C) s t N).map (kept C t L) := by
        unfold redrawn
        simp only [drawOf, PMF.map_bind, PMF.map_comp, t, show taskOf v.key (coinOf out.told) a.t = _ from ht]
        rfl
      rw [hμ (by omega), law]
      refine .trans (Prog.Same.sample_bind ..) (Prog.Same.right _ fun s => .trans (Prog.Same.sample_map ..) (Prog.Same.right _ fun f => ?_))
      refine (next _ (fun s' => ((g s).enter C v.sid t N f).setKey s') (.pure s) (fun s' => ⟨rel s s' f, rfl⟩) fun c => ?_).trans
        ((Prog.Same.sample_pure ..).trans (.of_eq (by rw [back])))
      exact absurd (cnt.1.symm.trans c) (by omega)
open MoulinUnaided MoulinUnaided.Many in
/-- Logs that agree give one verdict. -/
theorem agree_goal {S S' : Scheme τ Oracle Oracle.Answer} {Q} {c : Config S} {c' : Config S'} (e : Agree c.log c'.log)
    (v : S.verify = S'.verify) (f : Forgery τ) : Sim Eq ((capped S Q).unreleased 4 f c) ((capped S' Q).unreleased 4 f c') := by
  have new {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : Agree w w') (p : ∀ μ, (capped S Q).New w (w.Released μ) true 4 f)
      (μ) : (capped S' Q).New w' (w'.Released μ) true 4 f := by
    have b : Bear (capped S Q) (capped S' Q) := ⟨rfl, rfl⟩
    have r : w.Released = w'.Released := by unfold Log.Released; rw [e.party, e.started, e.noted]
    exact fun h l ⟨q, a, x, y, z⟩ => p μ h (e.symm.line ⟨rfl, rfl⟩ l) ⟨q, a, by rwa [e.enough b, r], by rwa [e.honest b, r],
      fun t j h a => ⟨(z t j (e.honest b ▸ h) (e.answered ▸ a)).1, nofun⟩⟩
  simp only [Model.unreleased, Model.forged, Model.valid, v]
  exact ((Sim.refl _).map (U := fun a a' => a = a') fun _ _ x => by
    rw [x]; exact propext (and_congr_right' ⟨e.protects ⟨rfl, rfl⟩, e.symm.protects ⟨rfl, rfl⟩⟩)).map
      fun _ _ x => by rw [x]; exact propext (and_congr_right' ⟨new e, new e.symm⟩)
theorem agree_add {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : MoulinUnaided.Agree w w') {i n x x' o o' l}
    (h : ∀ c, x = .inl c ↔ x' = .inl c) : MoulinUnaided.Agree (w.add (.step i n x o l)) (w'.add (.step i n x' o' l)) :=
  ⟨e.card, e.given, corrupt_add.trans (e.corrupt.trans corrupt_add.symm), by funext j k c; simp only [started_add, e.started, h],
    by funext j k c; simp only [noted_add, e.noted]⟩
theorem late_eq (i n x) (g : Config (scheme Q)) : (model Q).answer (.step i n x) g =
    if ¬ g.log.Corrupt i ∧ (model Q).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then sample (PMF.pure ()) >>= fun _ =>
      (fun r => let l := notes n x (g.state i) r.1.1.2
        (some (r.1.1.1, l), ⟨g.log.add (.step i n x r.1.1.1 l), @update _ _ (fun _ _ => propDecidable _) g.state i r.1.2, r.2⟩)) <$>
        ((g.state i).step i n x).serve (link Q g.log.Corrupt i) g.shared
    else pure (none, g) := by
  have e : (scheme Q).link g.log.Corrupt i = (Block.scheme Q).link g.log.Corrupt i := by funext c s; cases c <;> rfl
  simp only [Model.answer, Common.serve_map, serve_via, bind_map_left, e]; simp only [← bind_pure_comp]; rfl
/-- The game with late notes is the game of the scheme with late approval. -/
theorem late_game (p : Prog (Move (Block.scheme Q)) Move.Reply (Forgery τ)) (g : Cfg Q) (c : Config (scheme Q))
    (e : MoulinUnaided.Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared) :
    MoulinUnaided.Many.Sim Eq (p.serve (answer Q) g >>= fun r => verdict r.1 r.2.log)
      ((p.via (toLate Q)).serve (model Q).answer c >>= fun r => (model Q).unreleased 4 r.1 r.2) := by
  rw [serve_via]
  refine (MoulinUnaided.Many.Sim.serve (Rel := fun (g : Cfg Q) (c : Config (scheme Q)) => MoulinUnaided.Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) p (Prog.Calls.none _ 0) e).bind fun a b t => t.1 ▸ agree_goal t.2.1 rfl _
  cases a; cases b
  replace l : MoulinUnaided.Agree w w' := l
  rcases x with y | ⟨i, n, x⟩ | i | ⟨c, y⟩ <;> simp only [toLate, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, l, rfl, rfl⟩
  · have g : (¬ w'.Corrupt i ∧ (model Q).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
        (¬ w.Corrupt i ∧ (Block.model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) := by
      simp only [model, Block.model, capped, l.corrupt, l.started]
    rw [answer_step, step_eq, late_eq]
    by_cases h : ¬ w.Corrupt i ∧ (Block.model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap; · rw [if_neg h, if_neg (g.not.2 h)]; exact .ret ⟨rfl, l, rfl, rfl⟩
    rw [if_pos h, if_pos (g.2 h), _root_.map_bind]
    refine .draw _ fun _ => ?_
    dsimp only [Prog.bind]
    rw [Functor.map_map, l.corrupt]
    exact (MoulinUnaided.Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, agree_add l fun _ => .rfl, rfl, rfl⟩
  · rw [answer, Model.answer, if_neg fun e => e.1]; exacts [.ret ⟨rfl, l, rfl, rfl⟩, nofun]
  · show MoulinUnaided.Many.Sim _ ((Block.model Q).answer _ _) _
    rw [Model.answer, Model.answer]
    dsimp only; rw [← l.corrupt]
    split_ifs
    · exact (MoulinUnaided.Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, l, rfl, rfl⟩
    · exact .ret ⟨rfl, l, rfl, rfl⟩
omit p in
theorem translates : Translates := fun Q Z C R B => by
  have hN := @noName
  have hS := simulates Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  let T := Block.Joined.translate Q (Z := Z) (C := C) (R := R) B i
  have h1 := simulate hN (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdict T (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdict r.1 r.2.2.log) := by
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [T, Block.Joined.translate, serve_map, serve_serve_pair, bind_map_left]; rfl
  have h5 : (Env.random Oracle.law).Pr (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) =
      Late.forgery Q C (translate Q B) := by
    refine MoulinUnaided.Many.Sim.pr (.draw _ fun s => ?_) _
    have := late_game T (Cfg.start C Q s) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
      ⟨⟨rfl, rfl, by funext; simp [Cfg.start, Log.Corrupt], by funext; simp [Cfg.start, Log.Started], by funext; simp [Cfg.start, Log.Noted]⟩, rfl, rfl⟩
    refine cast ?_ this
    show MoulinUnaided.Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Block.Joined.translate Q _ ((), _))) _) _) =
      MoulinUnaided.Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Block.Joined.translate Q _ ((), _))) _) _)
    congr 6
    funext j; congr
  generalize (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) = W at h3 h5
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [MoulinBlock.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, func_eq, ← h5, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
end Block.Late.Joined
