import MoulinHelped.Sealed.OnBytes.Proof.CoreTopLast
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopSound
import MoulinHelped.Sealed.OnBytes.Proof.CoreFine
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal

/-- The relation at the table g, with room for m more steps. -/
def Linked (g : Fix G) (m : ℕ) (s : Seats D × Mid G) (t : Books D × Under G) : Prop := ∃ fedX opened fedY told,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened, fedY, told⟩ m ∧ Both.Fine ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened, fedY, told⟩
/-- A hash has collided, the budget is broken, or an input came as read. -/
def Lost (s : Seats D × Mid G) : Prop := ¬ (RawApart s.2.seen ∧ Budget s.1.log ∧ Fed s.1.log)
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with ((_ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z
  · infer_instance
  · cases z <;> infer_instance
  all_goals first | infer_instance | (cases z <;> infer_instance)
theorem both_le (p : PMF Bool) (c : Bool) : (p.bind fun b => .pure (b && c)) true ≤ p true := by
  cases c
  · simp
  · simp
theorem left_step (g : Fix G) (S : Seats D) (s : Mid G) (i run x) : fixed g (Law.nest moving' (mid true true true) (.step i run x) (S, s)) =
    if ¬ S.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ S.log.Started i run t) then
      let y := lefts g i ((S.desk i).step i D (mine S.recs i) x) s
      .pure (some (y.1.1, []), ⟨S.log.add (.step i run x y.1.1 []), S.recs, update S.desk i y.1.2⟩, y.2)
    else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs
  · rw [serve_map', mid_wants, fixed_map, fixed_map, runs_fixed (still_desk ..).1, PMF.pure_map, PMF.pure_map]
  · rfl
theorem start_inv {g : Fix G} {K : Keys G} {z : GameState G} {keep : KeyInfo → Bool} {v : V} {m} (gd : Sessions.Good z) (sh : ∀ a, Sessions.Spoke z a → Sessions.Shut a.2) (fs : z.2.fast = {})
    (room : z.1.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads z.1 + m ≤ G.maxBatches ∧ z.2.attemptsSpent + 32 * m ≤ G.maxAttempts) :
    Both.Inv (D := D) ⟨g, ⟨⟨((z.2.stored.filter (keep ·.2.1)).map (·.2.1), v), G.corrupt.toList.map .corrupt⟩, z.2.stored.filter (keep ·.2.1), fun _ => {}⟩,
      { keys := K }, { log := ⟨(((pubs z).filter (keep ·.2)).map (·.2), v), G.corrupt.toList.map .corrupt⟩, kept := (pubs z).filter (keep ·.2),
                       shown := (corruptPairs G).map fun p => (p, K.1 p) }, z, {}, fun _ => [], 0, fun _ => [], 0⟩ m := by
  have e₁ : (z.2.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs z).filter (keep ·.2)).map (·.2) := by simp [pubs, List.filter_map, comp_def]
  refine ⟨⟨congrArg (fun x => (⟨(x, v), _⟩ : Log (layered D))) e₁, fun i => by simp [Log.Corrupt], fun i run y ⟨x, o, l, m, _⟩ => by simp at m, rfl,
    by simp [pubs, List.filter_map, comp_def], ⟨keep, rfl⟩, gd, room, fun i j u => ?_, fun _ => ⟨rfl, nofun⟩, nofun, nofun,
    fun τ m S key K ts msg f past e ne => (ne (sh τ m ⟨S, key, K, by rw [e]⟩ _ (by rw [e]; rfl))).elim,
    by show ∀ y ∈ z.2.fast.pads, _; rw [fs]; nofun, by show ∀ y ∈ z.2.fast.waits, _; rw [fs]; nofun⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
  · have : pairOf i j ∈ corruptPairs G := u.elim (pair_opened · j) fun u => pair_swap i j ▸ pair_opened u i
    exact congrArg (Option.getD · 0) (lookup_keys K.1 this)
  all_goals constructor <;> intros <;> simp_all [Mid.Gave, Books.Gave, Both.Spoke, Both.Opened]
theorem books_wide {fin : α → Seats D → X Bool} {pick : Pick D α β} {ver} (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both D) m, w.Inv m → Apart w.s.seen → o = ora w.g → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs w.z) w.B) w.z) true)
    (steps : G.Ok → ∀ (w : Both D) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m)
    (mono : ∀ (w : Both D) m, w.Inv (m + 1) → w.Inv m) {A n₀ M₀ S₀ M} (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((worldBy D fin).run A) ≤ (lazilyOn G ver false).chance ((booksBy D pick).run A) := by
  have := countable_below (G := G)
  rw [veiled, staged, world_on', lazilyOn, books_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M Linked Lost (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · obtain ⟨S, s⟩ := s
    cases x with
    | oracle y => rcases y with y | y
                  · cases (PMF.mem_support_pure_iff ..).1 mr; exact d
                  · have : fixed g (Law.nest moving' (mid true true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
                      show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
                      rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
                    rw [this] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | corrupt i => cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | ideal _ y => exact y.elim
    | step i run y =>
      rw [left_step] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨RawApart.mono u.1 (seen_runs ..), budget_add u.2.1, fun i run p x y n m => u.2.2 i run p x y n (.tail _ m)⟩
      · exact d
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : RawApart s.2.seen
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun b => d ⟨a, b⟩)) zero_le
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : fixed g ((opening' D).serve (mid true true true) { keys := K }) = (fixed (ora g) (D.driver.serve Sessions.core GameState.init)).map fun y =>
        (let l := y.2.2.stored.filter (y.1.2 ·.2.1)
        (((l.map (·.2.1), y.1.1), fun i => if i ∈ G.corrupt then some ((mine l i, fun j => K.1 (pairOf i j), K.2 i), {}) else none),
        ⟨⟨(l.map (·.2.1), y.1.1), G.corrupt.toList.map .corrupt⟩, l, fun _ => {}⟩), { keys := K }) := by
      rw [opening', Sessions.serve_bind', fixed_bind, mid_aside, PMF.bind_map]
      refine congrArg _ (funext fun y => (congrArg (fixed g) ((Law.serve_bind ..).trans (?_ : _ = Prog.ret _))).trans rfl)
      rw [mid_keys _ _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [mid_hedges _ fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), _)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    let Ψ (y : (V × (KeyInfo → Bool)) × GameState G) (shown : List ((Party G × Party G) × Dig)) (hedge : Party G → Dig) : ℝ≥0∞ :=
      let kept := (pubs y.2).filter (y.1.2 ·.2)
      F' (((kept.map (·.2), y.1.1), fun i => if i ∈ G.corrupt then some ((kept.map fun y => (y.1, y.2, 0), fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
        { log := ⟨(kept.map (·.2), y.1.1), G.corrupt.toList.map .corrupt⟩, kept := kept, shown := shown }, y.2, {})
    have R : avg (fixed g (pure ((), GameState.init, ({} : Shelf G)) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve (lazyHost false) y.2)) F' =
        avg (fixed (ora g) (D.driver.serve Sessions.core GameState.init)) fun y => avg (keyLaw (corruptPairs G)) fun shown =>
          avg (unif (Party G → Dig)) fun hedge => Ψ y shown hedge := by
      rw [pure_bind, Sessions.mean_map]
      show avg (rights g (_ >>= _) _) _ = _
      rw [top_bind, top_via, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun y => ?_))
      show avg (rights g (List.mapM _ (corruptPairs G) >>= _) (y.2, {})) _ = _
      rw [top_bind, top_keys, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun shown => ?_))
      exact (avg_bind ..).trans (congrArg (avg _) (funext fun hedge => avg_pure ..))
    rw [R]
    simp only [Sessions.mean_bind, Sessions.mean_map, mean_sample, L, avg_map, avg_pair, ← avg_keys (corruptPairs G) (Finset.nodup_toList _)]
    rw [avg_swap (fixed _ _)]
    refine avg_le_avg fun K _ => ?_
    rw [avg_swap (fixed _ _)]
    refine avg_le_avg fun H _ => avg_le_avg fun ⟨⟨v, keep⟩, z⟩ mz => ?_
    obtain ⟨gd, sh, ln, mt, ld⟩ := driven hG (ora g) D.driver S₀ .init room.1 (by convert room.2.2.2.1 using 2; rename_i x; cases x <;> rfl) good_init ⟨nofun, nofun⟩ (fun a u => (spoke_init a u).elim) _ mz
    have fs := driven_fast hG (ora g) D.driver .init room.1 good_init ⟨nofun, nofun⟩ rfl _ mz
    have e₁ : (z.2.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs z).filter (keep ·.2)).map (·.2) := by simp [pubs, List.filter_map, comp_def]
    have e₂ (i) (u : i ∈ G.corrupt) : mine (z.2.stored.filter (keep ·.2.1)) i = ((pubs z).filter (keep ·.2)).map fun y => (y.1, y.2, 0) := by
      rw [pubs, List.filter_map, List.map_map]
      exact List.map_congr_left fun y m => if_neg fun e : y.1 = i =>
        gd.pubs (y.1, y.2.1) (List.mem_map.2 ⟨y, (List.mem_filter.1 m).1, rfl⟩) (e ▸ u)
    have J := start_inv (D := D) (g := g) (K := (K, H)) (keep := keep) (v := v) (m := M) gd sh fs (by
      obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := room
      have : leads (GameState.init : GameState G).1 = 0 := rfl
      have : (GameState.init : GameState G).1.runs.length = 0 := rfl
      have : (GameState.init : GameState G).2.attemptsSpent = 0 := rfl
      dsimp only at ln mt ld ⊢; omega)
    refine (h _ _ (_, z, {}) ⟨_, _, _, _, J, fun _ u => absurd u List.not_mem_nil, fun _ u => absurd u List.not_mem_nil, fun _ _ _ u => by cases u⟩).trans_eq (congrArg F' (Prod.ext (Prod.ext (Prod.ext e₁ rfl) (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [e₂ i u, lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, z, u⟩ := t
    obtain ⟨fx, op, fy, tl, J, A⟩ := J
    have same {r k} (J : Both.Inv ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ k) (e : k = m ∨ k = m + 1) : avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, z, u)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, fy, tl, e.elim (· ▸ J) fun e => mono _ _ (e ▸ J), A⟩
    cases x with
    | oracle y =>
      rcases y with y | y
      · exact same J (.inl rfl)
      have l : fixed g (Law.nest moving' (mid true true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
        show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
        rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
      have r : fixed g (Law.nest front (lazyHost false) (.oracle (.inr y)) (B, z, u)) = .pure (s.askAt g true y, B, z, u) := by
        rw [Law.nest, fixed_map]
        show PMF.map _ (rights g (_ <$> B.ask y) (z, u)) = _
        rw [top_map, ask_same J A.1 y, PMF.pure_map, PMF.pure_map]
      rw [l, r]; exact same J (.inl rfl)
    | corrupt i => exact same J (.inr rfl)
    | ideal _ y => exact y.elim
    | step i run y =>
      have lg : S.log = B.log := J.static.log
      rw [left_step, Law.nest, front]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, if_neg (lg ▸ c)]; exact same J (.inr rfl)
      rw [if_pos c, if_pos (lg ▸ c)]
      rw [avg_pure]
      by_cases d : RawApart (Both.left ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i y).2.seen ∧ Budget (Both.seats ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i run y).log ∧
          Fed (Both.seats ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i run y).log
      swap; · exact (zero _ (_, _) d).trans_le zero_le
      have all := steps hG ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ m i run y sd J A (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) d.1 d.2.1 d.2.2
      rw [fixed_map]
      show _ ≤ avg (PMF.map _ (rights g (_ <$> (stepping i y).run B) (z, u))) F'
      rw [top_map, avg_map, avg_map]
      refine (avg_const (rights g ((stepping i y).run B) (z, u)) _).symm.trans_le (avg_le_avg fun r mr => ?_)
      obtain ⟨e, fx', op', fy', tl', J'⟩ := all r mr
      dsimp only [comp]
      rw [e]
      exact h _ _ (_, r.2) ⟨fx', op', fy', tl', J'⟩
  · obtain ⟨fx, op, fy, tl, J, A⟩ := J
    obtain ⟨B, z, u⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind]
    show _ ≤ ((rights g (lastBy pick f B) (z, u)).bind _) true
    rw [show rights g (lastBy pick f B) (z, u) = .pure (_, z, u) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J A.1 rfl)
theorem books_by {fin : α → Seats D → X Bool} {pick : Pick D α β} {ver} (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both D) m, w.Inv m → Apart w.s.seen → o = ora w.g → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs w.z) w.B) w.z.2) true)
    (steps : G.Ok → ∀ (w : Both D) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m)
    (mono : ∀ (w : Both D) m, w.Inv (m + 1) → w.Inv m) {A n₀ M₀ S₀ M} (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((worldBy D fin).run A) ≤ (lazilyBy G ver false).chance ((booksBy D pick).run A) :=
  books_wide (ver := fun o z => ver o z.2) lost ends steps mono hG room hM
theorem toBooks_of (steps : G.Ok → ∀ (w : Both D) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m)
    (mono : ∀ (w : Both D) m, w.Inv (m + 1) → w.Inv m) {A n₀ M₀ S₀ M} (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((world D).run A) ≤ (lazily G false).chance ((books D).run A) :=
  books_by (fun o f s b => by obtain ⟨v, -, e⟩ := judged_at o s.log f; rw [e]; exact PMF.pure_apply_of_ne _ _ (by simp only [ne_eq, true_eq_decide_iff]; exact fun u => b u.2))
    (fun o f _ _ J _ _ => J.static.log ▸ last_step' hG o f J.static) steps mono hG room hM
end MoulinHelped.Sealed.OnBytes.Core
