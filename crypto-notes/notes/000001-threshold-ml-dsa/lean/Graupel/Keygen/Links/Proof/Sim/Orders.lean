import Graupel.Keygen.Links.Proof.Sim.Relay
/-! # A reply and the command to begin keep the relation -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (Takes)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {v : Early}
  {W : World Λ} {b : Party → Seat Λ} {i : Party} {n : Bool} {g : Config (scheme F T N)} {l : List Entry}

/-- The parts of a step. -/
structure Rounds : Prop where
  (hashes : Hashing) (hears : Hears) (gathers : Gathers) (readies : Readies) (speaks : ∀ κ, 23 ≤ κ → κ ≤ 31 → Speaks κ) (stores : Storing)
theorem reply_tied (R : Rounds) (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (hi : i ∈ honest N C) (p sealed tags) :
    Exact (Relayed T N C F v W.a b i n g l) (lawWith (lower N C v) ((W.a i).step T N loads (.reply p sealed tags)) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i (.reply p sealed tags) b W.m.t.bare) ((n, W.s, g, l), W.o)) := by
  rw [step_reply, relay_reply]
  by_cases z : (W.a i).round = 0
  · have : ∀ (w : View) x, w.take 0 x = none := fun w x => by cases x <;> rfl
    rw [(f i).1, z, this, this]; exact .pure (relayed_still c f)
  have e : b i = (W.a i).face := (f i).2.2 z
  rw [show (b i).view.take (b i).round = (W.a i).view.take (W.a i).round by rw [e]; rfl]
  rcases k : (W.a i).view.take (W.a i).round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · exact .pure (relayed_still c f)
  have range := Order.take_range k
  obtain ⟨calls, heard⟩ := R.hears Λ T N C v W i tags (p.cut N) c hi (by simp [k])
  simp only [Option.elim, lawWith_seq]
  rw [show (b i).hear N tags (p.cut N) = (W.a i).hear N tags (p.cut N) by rw [e]; cases p.cut N <;> rfl,
    running_chan (v := v) calls W.o, PMF.bind_map]
  refine .same fun ⟨ok, o, m⟩ hr => ?_
  rcases heard _ hr with lost | ⟨rfl, c₁, h₁⟩
  · exact .of_support fun x hx _ _ => .inl (lost_stays _ lost x hx)
  dsimp only [comp_def] at c₁ h₁ ⊢
  by_cases pass : ok
  swap
  · rw [if_pos pass, if_pos pass]
    refine .pure (.inr ⟨rfl, rfl, f.update i ⟨rfl, (f i).2.1, fun e => (e rfl).elim⟩, W.s, W.log, g, rfl,
      c₁.stop (i := i) (by dsimp only; omega) W.s.round (fun _ _ => rfl) ?_, .inl ⟨rfl, rfl⟩⟩)
    have := (c.now i).round; rw [if_neg z] at this; omega
  have points : lawWith (lower N C v) (if (W.a i).round = 28 then (W.a i).gather T N else pure (W.a i).points) (W.o, m) =
      .pure (if (W.a i).round = 28 then W.s.points T N C i else (W.a i).points, W.o, m) := by
    split_ifs with r
    · rw [r] at k
      obtain ⟨J, eJ⟩ : ∃ J, p.cut N = .digits J := by
        generalize p.cut N = q at k
        cases q <;> first | exact ⟨_, rfl⟩ | cases k
      exact R.gathers Λ T N C v { W with m } i J le c₁ hi r (eJ ▸ h₁ pass)
    · rfl
  rw [if_neg (not_not.2 pass), if_neg (not_not.2 pass), lawWith_seq, points, PMF.pure_bind, lawWith_seq, lawWith_seq, lower_oracles,
    running_oracles, PMF.bind_map, PMF.bind_map, e]
  refine .same fun y hy => ?_
  have h := h₁ pass
  exact finish_tied (W := { W with m, o := y.2 }) R.readies R.speaks R.stores le (c₁.oracle (Order.grows_law _ _ y hy)) f hi
    ⟨h.1, h.2, h.3⟩ (Order.takes_of_reads k (Order.reads_of_mem (Order.take_plain k) hy))
theorem begin_tied (R : Rounds) (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (hi : i ∈ honest N C) (name past names keys) :
    Exact (Relayed T N C F v W.a b i n g l) (lawWith (lower N C v) ((W.a i).step T N loads (.begin name past names keys)) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i (.begin name past names keys) b W.m.t.bare) ((n, W.s, g, l), W.o)) := by
  simp only [Seat.step, relay, (f i).1]
  by_cases r : (W.a i).round = 22
  swap
  · rw [if_pos r, if_pos r]; exact .pure (relayed_still c f)
  rw [if_neg (not_not.2 r), if_neg (not_not.2 r)]
  have now := c.now i
  have round : W.s.round i = 22 := by have := now.round; rwa [r, if_neg (by omega)] at this
  have fresh : W.log i 23 = none := c.unlogged (by omega) (by omega)
  have view : W.s.view i = .start := by rw [Run.view, round, (now.unsent 22 (by
    rcases e : W.log i 22 with _ | h
    · rfl
    · have := (c.sent _ _ _ e).range; omega)).1]; rfl
  let W₁ : World Λ :=
    { W with m := { W.m with t := { W.m.t with names := update W.m.t.names i names, keys := update W.m.t.keys i keys } } }
  have c₁ : W₁.Core T N C v := c.link r names keys
  obtain ⟨d, m, masked, drew, hd⟩ : ∃ d m, lawWith (lower N C v) (if i.val < T then masks <$> prim (.masks i name) else pure (W.a i).draw)
      (W.o, W₁.m) = .pure (d, W.o, m) ∧ Mid.Drew i 23 W₁.m m ∧ (i.val < T → d = masks (v (.masks i)).1) := by
    split_ifs with u
    · have x : W₁.m.read (.inr (.masks name i)) = none := by
        by_contra q; have := c₁.due _ q; rw [World.Due, show W₁.log i 23 = none from fresh] at this; cases this
      have y : ¬ W₁.m.used (.masks i) := fun q => by
        have := c₁.spent _ q; rw [World.Spent, show W₁.log i 23 = none from fresh] at this; cases this
      refine ⟨_, _, ?_, Mid.drew_new (n := .masks i) (y := v (.masks i)) x ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, fun _ => rfl⟩
      rw [lawWith_map, lower_prim, Mid.answer, Mid.draw_new x y, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · exact ⟨_, _, rfl, .refl .., fun q => absurd q u⟩
  let a : Seat Λ := { W.a i with hist := (name, past.map .inl), draw := d }
  have ready : W₁.Ready T N C v i 23 a .start :=
    ⟨hi, ⟨congrArg (· + 1) r, le_rfl, by omega⟩, now.me, now.held, ⟨by omega, (now.blank (.inr r)).symm ▸ .start past⟩,
      ⟨fun _ => (now.blank (.inr r)).symm, by omega⟩, hd, by simpa [r] using now.points (by omega) (by omega), ⟨rfl, rfl, fun _ => rfl⟩,
      by omega, by omega⟩
  have linked : lawWith (lower N C v) (prim (.link i names keys)) (W.o, W.m) = .pure ((), W.o, W₁.m) := by
    rw [lower_prim]; simp only [Mid.answer, Mid.tables, Tables.answer, lawWith_pure, PMF.pure_map]; rfl
  have left : lawWith (lower N C v) (prim (.link i names keys) >>= fun _ => (if i.val < T then masks <$> prim (.masks i name)
      else pure (W.a i).draw) >>= fun d => (fun y => (some y.1, none, y.2)) <$>
        Seat.speak T N { W.a i with hist := (name, past.map .inl), draw := d } 23) (W.o, W.m) =
      lawWith (lower N C v) ((fun y => (some y.1, (none : Option Secrets), y.2)) <$> a.speak T N 23) (W.o, m) := by
    rw [lawWith_seq, linked, PMF.pure_bind, lawWith_seq, masked, PMF.pure_bind]
  have := speak_tied (loads := loads) (n := n) (g := g) (l := l) (R.speaks 23 le_rfl (by omega)) le c₁ f ready (congrArg (· + 1) r) drew
    (fun e => (e rfl).elim)
  rw [← left] at this
  convert this using 2
  · simp only [now.me]; rw [now.me]; split_ifs <;> rfl
  · show PMF.bind (game T N C loads F _ _) _ = _
    rw [game_reply hi (w := .start) (by rw [view, round]; exact .begin), round, if_neg (not_not.2 (by trivial)), if_neg (by omega), PMF.bind_map,
      (f i).2.2 (by omega)]
    rfl
theorem order_tied (R : Rounds) (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (hi : i ∈ honest N C) (o : Order Λ) :
    Exact (Relayed T N C F v W.a b i n g l) (lawWith (lower N C v) ((W.a i).step T N loads o) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i o b W.m.t.bare) ((n, W.s, g, l), W.o)) := by
  cases o
  exacts [begin_tied R le c f hi _ _ _ _, reply_tied R le c f hi _ _ _]
end Graupel.Keygen.Links
