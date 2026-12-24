import MoulinUnaided.Proof.Released.Lazy
import MoulinUnaided.Proof.Released.Wire
import MoulinUnaided.Proof.Joined.Drawn
import MoulinUnaided.Proof.Joined.Counts
/-! # Late approval on the lattice engine -/
noncomputable section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Layout (unlisted)
attribute [local irreducible] Prog.Same
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

/-- The translator over the game that draws at the naming. -/
def both (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (rest Q Z C R).Call) → Tr Z C R × Cfg Q →
    Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Tr Z C R × Cfg Q)
  | .inl x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (translator Q Z C R (.inl x) u.1).serve (early Q C) u.2
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (translator Q Z C R (.inr x) u.1).serve (early Q C) u.2
def verdict (a : Forgery τ) (w : Log (scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (model Q).unreleased 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩
set_option maxHeartbeats 800000 in
theorem simulate (hG : Gives) (hN : NoName) (ok : Z.Ok C)
    (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel C live (g s) g' ∧ (g s).key = s) (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count)
    (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (p.serve ((rest Q Z C R).functionality layout) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => p.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log) := by
  have hS := simulates Q C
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
theorem late_eq (i n x) (g : Config (Released.scheme Q)) : (Released.model Q).answer (.step i n x) g =
    if ¬ g.log.Corrupt i ∧ (Released.model Q).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then sample (PMF.pure ()) >>= fun _ =>
      (fun r => let l := Released.notes n x (g.state i) r.1.1.2
        (some (r.1.1.1, l), ⟨g.log.add (.step i n x r.1.1.1 l), @update _ _ (fun _ _ => propDecidable _) g.state i r.1.2, r.2⟩)) <$>
        ((g.state i).step i n x).serve (link Q g.log.Corrupt i) g.shared
    else pure (none, g) := by
  have e : (Released.scheme Q).link g.log.Corrupt i = (scheme Q).link g.log.Corrupt i := by funext c s; cases c <;> rfl
  simp only [Model.answer, Common.serve_map, serve_via, bind_map_left, e]; simp only [← bind_pure_comp]; rfl
/-- The game with late notes is the game of the scheme with late approval. -/
theorem late_game (p : Prog (Move (scheme Q)) Move.Reply (Forgery τ)) (g : Cfg Q) (c : Config (Released.scheme Q))
    (e : Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared) :
    Many.Sim Eq (p.serve (answer Q) g >>= fun r => verdict r.1 r.2.log)
      ((p.via (toLate Q)).serve (Released.model Q).answer c >>= fun r => (Released.model Q).unreleased 4 r.1 r.2) := by
  rw [serve_via]
  refine (Many.Sim.serve (Rel := fun (g : Cfg Q) (c : Config (Released.scheme Q)) => Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) p (Prog.Calls.none _ 0) e).bind fun a b t => t.1 ▸ Released.agree_goal t.2.1 rfl _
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
theorem translates (hG : Gives) (hN : NoName) : Translates := fun Q Z C R B ok => by
  have hS := simulates Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  let T := Joined.translate Q (Z := Z) (C := C) (R := R) (fun j => (B j).via (asJoined Q)) i
  have h1 := simulate hG hN ok (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdict T (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdict r.1 r.2.2.log) := by
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [T, Joined.translate, serve_map, serve_serve_pair, bind_map_left, serve_via]
    congr 2; funext x u; cases x <;> simp only [asJoined, serve_call, Functor.map_map, both]
  have h5 : (Env.random Oracle.law).Pr (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) =
      Released.forgery Q C (translate Q B) := by
    refine Many.Sim.pr (.draw _ fun s => ?_) _
    have := late_game T (Cfg.start C Q s) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
      ⟨⟨rfl, rfl, by funext; simp [Cfg.start, Log.Corrupt], by funext; simp [Cfg.start, Log.Started], by funext; simp [Cfg.start, Log.Noted]⟩, rfl, rfl⟩
    refine cast ?_ this
    show Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Joined.translate Q _ ((), _))) _) _) =
      Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Joined.translate Q _ ((), _))) _) _)
    congr 6
    funext j; congr
  generalize (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) = W at h3 h5
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, ← h5, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
attribute [local irreducible] layout handed redrawn Engine.crs in
theorem toScheme (hG : Gives) (hT : Translates) : ToScheme := fun Q Z C R n A ok => by
  have e (x w) : ((drawn Q Z C R).answer x w).Same ((after Q Z C R).answer x w) := by
    rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
    exact drawn_same (Q := Q) hG ok (.inr (some v, .final a u out)) w
  have := engine_realizes_drawn _ _ (rest Q Z C R) (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  refine ((real_eq (after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
section
open Moulin.Engine
attribute [local irreducible] crs trapdoor Engine.answer layout names
/-- One mark, read on the scheme's moves, on the calls of the ideal game and on the engine's moves. -/
theorem reduce_calls {c' : Move (Released.scheme Q) → Bool} {c : Move (scheme Q) → Bool} {d : (rest Q Z C R).Call → Bool} {o : Engine.Move (rest Q Z C R).face → Bool}
    (h0 : ∀ x, Law.Calls c' (toLate Q x) (c x).toNat) (h1 : ∀ x, d (.inl x) = c x) (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls o (A i) k) (n i) : Law.Calls c' (reduce Q n A i) k := by
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce translate Joined.translate Layer.run aside
  refine via_calls h0 (Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (via_calls (c := d) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _))) _))
  · rcases x with x | ⟨_ | v, _ | _⟩
    · rw [h1]
      have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answer (F := (rest Q Z C R).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
end
theorem late_calls (x : Move (scheme Q)) : Law.Calls Move.isOracle (toLate Q x) x.isOracle.toNat ∧ Law.Calls (!Move.isOracle ·) (toLate Q x) (!x.isOracle).toNat := by
  cases x <;> first | exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩ | exact ⟨trivial, trivial⟩
attribute [local irreducible] reduce Law.Calls
theorem counted : Counted := fun Q Z C R n A k M h3 h4 =>
  ⟨fun i => reduce_calls (c := Move.isOracle) (d := Sum.elim Move.isOracle fun _ => false)
      (fun x => (late_calls x).1) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h3 n i,
    fun i => reduce_calls (c := (!Move.isOracle ·)) (d := Sum.elim (!Move.isOracle ·) fun _ => true)
      (fun x => (late_calls x).2) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun x _ h => by
        rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) h4 n i⟩
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem secure (hS : ToScheme) (hC : Released.Secure) : Secure := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := counted Q Z C R n A k M h3 h4
  have s := hC Q C (reduce Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
end MoulinUnaided.Joined.Late
