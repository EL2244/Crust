import MoulinHelped.Sealed.OnBytes.Ids.Proof.Roots
import MoulinHelped.Sealed.OnBytes.Ids.Statement
import MoulinHelped.Sealed.OnBytes.Proof.CoreTop
/-! # From the machines to the books, while few identifiers stand -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal

open MoulinHelped.Spend MoulinHelped.Sealed.OnBytes.Ids
theorem ids_add (w : Log (layered D)) (e) : ids w ⊆ ids (w.add e) := fun _ m =>
  List.mem_toFinset.2 ((List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset (List.mem_toFinset.1 m))
theorem served_within (hG : G.Ok) (p : Prog (Move G) Move.Reply α) : ∀ z, Within z → Leaves (fun r => Within r.2) (p.serve Sessions.core z) := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun z h b => ih b z h
  | ask x k ih => exact fun z h => lbind (host_within hG plain_real x z h) fun r u => ih r.1 r.2 u.1
theorem leaves_at {Z : Type} {W : Z → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) {g} : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro b m; obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih x (h x) b m
  | ask x k ih => exact ih _ (h _)
theorem driven_signed (hG : G.Ok) (o) (p : Prog (Move G) Move.Reply α) : ∀ z, Law.Calls startsBatch p 0 → Within z →
    ∀ r ∈ (fixed o (p.serve Sessions.core z)).support, signerRuns r.2.1 = signerRuns z.1 := by
  induction p with
  | ret a => intro z _ _ r m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | draw q k ih => intro z c h r m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b z (c b hb) h r m
  | ask x k ih =>
    intro z c h r m
    have no : startsBatch x = false := by simpa using c.1
    have e : fixed o ((Prog.ask x k).serve Sessions.core z) = _ := fixed_bind ..
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (e ▸ m)
    obtain ⟨u, v⟩ := leaves_at (host_within hG plain_real x z h) y my
    rw [ih y.1 y.2 (by simpa [no] using c.2 y.1) u r m, signerRuns, signerRuns]
    rcases v with v | ⟨j, t, rfl, v⟩ <;> rw [v]
    rcases t with _ | _ | _
    case batch => cases no
    all_goals simp [Lead, Task.cap]
/-- The game holds one batch at most for each identifier of the books, and these stand in the set I. -/
structure Tally (S₀ : ℕ) (ρ : Roots G) (I : Finset Dig) (z : GameState G) : Prop where
  (within : Within z) (led : leads z.1 ≤ ρ.length) (spent : signerRuns z.1 ≤ ρ.length) (runs : z.1.runs.length ≤ S₀ + G.n * ρ.length) (once : (ρ.map (·.1)).Nodup) (shown : ∀ x ∈ ρ, x.1 ∈ I)
variable {S₀ n : ℕ} {ρ : Roots G} {I I' : Finset Dig} {z : GameState G}
theorem Tally.mono (h : Tally S₀ ρ I z) (u : I ⊆ I') : Tally S₀ ρ I' z := { h with shown := fun x m => u (h.shown x m) }
theorem Tally.room (h : Tally S₀ ρ I z) {n₀ M₀} (r : Room D.driver n₀ M₀ S₀ n) (few : #I ≤ n) :
    z.1.runs.length + min G.n 128 * 1 ≤ G.maxRuns ∧ leads z.1 + 1 ≤ G.maxBatches ∧ z.2.attemptsSpent + 32 * 1 ≤ G.maxAttempts := by
  obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := r
  have le : ρ.length ≤ n := by
    rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup h.once]
    refine (card_le_card fun y m => ?_).trans few
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    exact e ▸ h.shown x hx
  have := h.within.spent; have := h.led; have := h.spent; have := h.runs; have := Nat.mul_le_mul_left G.n le; have : G.n * (n + 1) = G.n * n + G.n := Nat.mul_succ ..
  have := Nat.min_le_left G.n 128
  omega
theorem Tally.next {b b' : Books D} {σ σ' : Under G} {w : Log (layered D)} {i run x} {y : OnBytes.Said G} (h : Tally S₀ b.roots (ids w) σ.1)
    (u : Next (y.2.map (·.2.1)) b σ b' σ') : Tally S₀ b'.roots (ids (w.add (.step i run x y []))) σ'.1 := by
  rcases u.2 with ⟨e, e'⟩ | ⟨rid, m, new, ⟨r, e⟩, l, l', k⟩
  · have : σ'.1.1.runs.length = σ.1.1.runs.length := by simpa only [seats, List.length_map] using congrArg List.length e'
    exact ⟨u.1, by rw [e, leads_seats, e', ← leads_seats]; exact h.led, by rw [e, signerRuns, e']; exact h.spent, by rw [e, this]; exact h.runs, e ▸ h.once, fun x v => ids_add _ _ (h.shown x (e ▸ v))⟩
  · have := h.led; have := h.spent; have := h.runs
    refine ⟨u.1, by rw [e, List.length_cons]; omega, by rw [e, List.length_cons]; omega, by rw [e, List.length_cons, Nat.mul_succ]; omega, ?_, fun x v => ?_⟩
    · rw [e]
      refine List.nodup_cons.2 ⟨fun v => ?_, h.once⟩
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 v
      have := List.lookup_eq_none_iff.1 new x hx
      simp_all
    · rcases List.mem_cons.1 (e ▸ v) with rfl | v
      · obtain ⟨a, _ | ⟨t, r', k⟩⟩ := y <;> cases m
        exact List.mem_toFinset.2 (.head _)
      · exact ids_add _ _ (h.shown x v)
/-- The relation at the table g, with the counts of the game. -/
def Tallied (S₀ : ℕ) (g : Fix G) (s : Seats D × Mid G) (t : Books D × Under G) : Prop := ∃ fedX opened fedY told,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened, fedY, told⟩ 0 ∧ Both.Fine ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened, fedY, told⟩ ∧
    Tally S₀ t.1.roots (ids s.1.log) t.2.1
/-- A hash has collided, the budget is broken, an input came as read, or more than n identifiers stand. -/
def Beyond (n : ℕ) (s : Seats D × Mid G) : Prop := ¬ (RawApart s.2.seen ∧ Budget s.1.log ∧ OnBytes.Fed s.1.log ∧ #(ids s.1.log) ≤ n)
theorem books_ids {fin : α → Seats D → X Bool} {pick : Pick D α β} {ver : β → GameState G → X Bool} {n : ℕ}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ OnBytes.Fed s.log ∧ #(ids s.log) ≤ n) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both D) m, w.Inv m → Apart w.s.seen → o = ora w.g → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs w.z) w.B) w.z) true)
    {A n₀ M₀ S₀ M} (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ n) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((worldBy D fin).run A) ≤ (lazilyOn G ver false).chance ((booksBy D pick).run A) := by
  have := countable_below (G := G)
  rw [veiled, staged, world_on', lazilyOn, books_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M (fun g _ => Tallied S₀ g) (Beyond n) (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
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
      · exact fun u => d ⟨RawApart.mono u.1 (seen_runs ..), budget_add u.2.1, fun i run p x y n m => u.2.2.1 i run p x y n (.tail _ m),
          (card_le_card (ids_add ..)).trans u.2.2.2⟩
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
    have J := start_inv (D := D) (g := g) (K := (K, H)) (keep := keep) (v := v) (m := 0) gd sh fs (by
      obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := room
      have : leads (GameState.init : GameState G).1 = 0 := rfl
      have : (GameState.init : GameState G).1.runs.length = 0 := rfl
      have : (GameState.init : GameState G).2.attemptsSpent = 0 := rfl
      dsimp only at ln mt ld ⊢; omega)
    have T : Tally S₀ [] ∅ z := ⟨leaves_at (served_within hG D.driver .init within_init) _ mz, ld, (driven_signed hG _ D.driver .init room.1 within_init _ mz).le,
      by simpa [GameState.init] using ln, .nil, nofun⟩
    refine (h _ _ (_, z, {}) ⟨_, _, _, _, J, ⟨fun _ u => absurd u List.not_mem_nil, fun _ u => absurd u List.not_mem_nil, fun _ _ _ u => by cases u⟩, T.mono (empty_subset _)⟩).trans_eq (congrArg F' (Prod.ext (Prod.ext (Prod.ext e₁ rfl) (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [e₂ i u, lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, z, u⟩ := t
    obtain ⟨fx, op, fy, tl, J, A, T⟩ := J
    have same {r} : avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, z, u)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, fy, tl, J, A, T⟩
    cases x with
    | oracle y =>
      rcases y with y | y
      · exact same
      have l : fixed g (Law.nest moving' (mid true true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
        show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
        rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
      have r : fixed g (Law.nest front (lazyHost false) (.oracle (.inr y)) (B, z, u)) = .pure (s.askAt g true y, B, z, u) := by
        rw [Law.nest, fixed_map]
        show PMF.map _ (rights g (_ <$> B.ask y) (z, u)) = _
        rw [top_map, ask_same J A.1 y, PMF.pure_map, PMF.pure_map]
      rw [l, r]; exact same
    | corrupt i => exact same
    | ideal _ y => exact y.elim
    | step i run y =>
      have lg : S.log = B.log := J.static.log
      rw [left_step, Law.nest, front]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, if_neg (lg ▸ c)]; exact same
      rw [if_pos c, if_pos (lg ▸ c)]
      rw [avg_pure]
      by_cases d : RawApart (Both.left ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i y).2.seen ∧ Budget (Both.seats ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i run y).log ∧
          OnBytes.Fed (Both.seats ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i run y).log ∧ #(ids (Both.seats ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ i run y).log) ≤ n
      swap; · exact (zero _ (_, _) d).trans_le zero_le
      have J₁ : Both.Inv ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ 1 :=
        { J with static := { J.static with room := T.room room ((card_le_card (ids_add ..)).trans d.2.2.2) } }
      have all := all_steps hG ⟨g, S, s, B, z, u, fx, op, fy, tl⟩ 0 i run y sd J₁ A (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) d.1 d.2.1 d.2.2.1
      rw [fixed_map]
      show _ ≤ avg (PMF.map _ (rights g (_ <$> (stepping i y).run B) (z, u))) F'
      rw [top_map, avg_map, avg_map]
      refine (avg_const (rights g ((stepping i y).run B) (z, u)) _).symm.trans_le (avg_le_avg fun r mr => ?_)
      obtain ⟨e, fx', op', fy', tl', J'⟩ := all r mr
      have nx := leaves_at (over_stepping hG i y B (z, u) T.within) (g := g) r mr
      dsimp only [comp] at nx ⊢
      rw [e] at nx ⊢
      exact h _ _ (_, r.2) ⟨fx', op', fy', tl', J'.1, J'.2, T.next nx⟩
  · obtain ⟨fx, op, fy, tl, J, A, -⟩ := J
    obtain ⟨B, z, u⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind]
    show _ ≤ ((rights g (lastBy pick f B) (z, u)).bind _) true
    rw [show rights g (lastBy pick f B) (z, u) = .pure (_, z, u) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J A.1 rfl)
end MoulinHelped.Sealed.OnBytes.Core
