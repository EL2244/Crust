import MoulinHelped.Sealed.Keys.Proof.CoreJoinLast
import MoulinHelped.Sealed.Proof.CoreTopJoin
noncomputable section
namespace MoulinHelped.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal
open MoulinHelped.Sealed.Core (on_le_dead both_le avg_keys)

/-- The relation at the table g, with room for m more steps. -/
def Linked (g : Fix G) (m : ℕ) (s : Seats W × Mid G) (t : Books W × Under G) : Prop := ∃ fedX opened fedY told,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, fedY, told⟩ m ∧ s.2.Apart
/-- A hash has collided, a ciphertext came early, or the budget or a cap is broken. -/
def Lost (s : Seats W × Mid G) : Prop := ¬ (s.2.Apart ∧ Budget s.1.log ∧ Capped s.1.log)
theorem countable_low : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · exact Sealed.Core.countable_below (.inl c)
  · rcases c with c | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases c <;> infer_instance
    all_goals infer_instance
  · exact Sealed.Core.countable_below (G := G) (.inr z)
theorem start_inv {g : Fix G} {K : Keys G} {m} (room : Room G m) :
    Both.Inv (W := W) ⟨g, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, { keys := K },
      { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := (corruptPairs G).map fun p => (p, K.1 p) }, {}, GameState.init, {}, [], fun _ => [], 0, fun _ => [], 0⟩ m := by
  refine ⟨⟨rfl, fun i => by simp [Log.Corrupt], ?_, ⟨(Nat.zero_add _).trans_le room.2.1, (Nat.zero_add _).trans_le room.2.2.1, (Nat.zero_add _).trans_le room.2.2.2⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, fun i j u => ?_, fun _ => ⟨rfl, nofun⟩, ⟨nofun, nofun⟩, nofun, fun a u => (spoke_init a u).elim, nofun, nofun⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
  · constructor <;> intros <;> simp_all [GameState.init, Approvals.Core.WaitsOk]
  · have : pairOf i j ∈ corruptPairs G := u.elim (pair_opened · j) fun u => pair_swap i j ▸ pair_opened u i
    exact congrArg (Option.getD · 0) (lookup_keys K.1 this)
  all_goals constructor <;> intros <;> simp_all [Mid.Gave, Books.Gave, Both.Spoke, Both.Opened, Stored, GameState.init]
theorem top_map' {g : Fix G} (f : α → β) (p : Deeds G α) (σ) : rights g (f <$> p) σ = (rights g p σ).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, top_bind]
  exact congrArg _ (funext fun r => top_pure ..)
theorem left_oracle {g : Fix G} {S : Seats W} {s : Mid G} {y} {p : Low G _} (n : NoDraw p)
    (e : Law.nest moving' (mid true true true true) (.oracle y) (S, s) = (fun r => (r.1.1, r.1.2, r.2)) <$> (((·, s) <$> p) >>= fun r => .ret ((r.1, S), r.2))) :
    fixed g (Law.nest moving' (mid true true true true) (.oracle y) (S, s)) = .pure (eval g p, S, s) := by
  rw [e, bind_map_left, fixed_map, fixed_bind, fixed_eval g n, PMF.pure_bind]; exact PMF.pure_map ..
theorem left_kem {g : Fix G} {S : Seats W} {s : Mid G} (c x) : fixed g (Law.nest moving' (mid true true true true) (.ideal c x) (S, s)) =
    if ∀ i ∈ c, S.log.Corrupt i then .pure (some (eval g (s.kem c x)).1, S, (eval g (s.kem c x)).2) else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs
  · show fixed g (_ <$> (s.kem c x >>= _)) = _
    rw [fixed_map, fixed_bind, fixed_eval g (noDraw_kem ..), PMF.pure_bind]; exact PMF.pure_map ..
  · rfl
theorem apart_kem {g : Fix G} {s : Mid G} (c x) : (eval g (s.kem c x)).2.Apart ↔ s.Apart := by
  cases x with
  | encaps => rfl
  | secret => rw [Mid.kem]; split_ifs <;> rfl
theorem right_ora {g : Fix G} {B : Books W} {σ} (y : Ora) : rights g (inFront (.oracle (.inl (.inl y))) B) σ = .pure ((ora g y, B), σ) :=
  top_map _ (top_ora ..)
theorem right_ask {g : Fix G} {B : Books W} {σ} {y : Point G} {v} (e : rights g (B.ask y) σ = .pure (v, σ)) :
    rights g (inFront (.oracle (.inl (.inr y))) B) σ = .pure ((v, B), σ) := top_map _ e
theorem right_more {g : Fix G} {B : Books W} {σ} {y : More G} {v} (e : rights g (B.more y) σ = .pure (v, σ)) :
    rights g (inFront (.oracle (.inr y)) B) σ = .pure ((v, B), σ) := top_map _ e
theorem right_corrupt {g : Fix G} {B : Books W} {σ} (i) : rights g (inFront (.corrupt i) B) σ = .pure ((none, B), σ) := top_pure ..
theorem right_kem {g : Fix G} {B : Books W} {σ} (c y) : rights g (inFront (.ideal c y) B) σ =
    if ∀ i ∈ c, B.log.Corrupt i then rights g ((fun y => (some y.1, y.2)) <$> B.kem c y) σ else .pure ((none, B), σ) := by
  rw [inFront]; split_ifs
  exacts [rfl, top_pure ..]
theorem right_step {g : Fix G} {B : Books W} {σ} (i run x) : rights g (inFront (.step i run x) B) σ =
    if ¬ B.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ B.log.Started i run t) then
      rights g ((fun y => (some (y.1, []), { y.2 with log := B.log.add (.step i run x y.1 []) })) <$> (stepping i x).run B) σ else .pure ((none, B), σ) := by
  rw [inFront]; split_ifs
  exacts [rfl, top_pure ..]
/-- The steps give the game with the numbers of the scheme. -/
theorem coded_by (steps : ∀ (G : Setup) (W : Wire G), G.Ok → ∀ (w : Both W) m i run x, Sound w.g → w.Inv (m + 1) → i ∉ G.corrupt → w.Steps' i run x m)
    (less : ∀ (G : Setup) (W : Wire G) (w : Both W) m, w.Inv (m + 1) → w.Inv m) {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (pubs w.z)) w.z.2) true)
    {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((worldBy W fin).run A) ≤ (codedBy G ver).chance (through pick true (booked W A)) := by
  have := countable_low (G := G)
  have hG := room.1
  rw [veiled, staged, world_on', coded_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M Linked Lost (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · obtain ⟨S, s⟩ := s
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · cases (PMF.mem_support_pure_iff ..).1 mr; exact d
      · rw [left_oracle (noDraw_ask true s y) rfl] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
      · rw [left_oracle (noDraw_more s y) rfl] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | corrupt i => cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | ideal c y =>
      rw [left_kem] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨(apart_kem c y).1 u.1, u.2⟩
      · exact d
    | step i run y =>
      rw [left_step] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨apart_runs _ _ _ u.1, budget_add u.2.1, capped_add u.2.2⟩
      · exact d
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : s.2.Apart
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun u => d ⟨a, u⟩)) zero_le
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : (opening' W).serve (mid true true true true) { keys := K } = pure (((([], ()),
        fun i => if i ∈ G.corrupt then some ((fun j => K.1 (pairOf i j), K.2 i), {}) else none), ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), { keys := K }) := by
      refine (Law.serve_bind ..).trans ?_
      rw [mid_keys _ _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [mid_hedges _ fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), _)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    let Ψ (shown : List ((Party G × Party G) × Dig)) (hedge : Party G → Dig) : ℝ≥0∞ :=
      F' ((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
        { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := shown }, {}, GameState.init, {}, [])
    have R : avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve deeds ({}, GameState.init, {}, []))) F' =
        avg (Sealed.Core.keyLaw (corruptPairs G)) fun shown => avg (unif (Party G → Dig)) fun hedge => Ψ shown hedge := by
      rw [Sessions.mean_map, fixed_deeds, atFirst, top_bind, top_keys, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun shown => ?_))
      show avg (rights g (sample _ >>= _) _) _ = _
      rw [top_bind, top_draw, PMF.bind_map]
      exact (avg_bind ..).trans (congrArg (avg _) (funext fun hedge => (congrArg (avg · _) (top_pure ..)).trans (avg_pure ..)))
    rw [R]
    simp only [Sessions.mean_bind, Sessions.mean_map, mean_sample, L, fixed_pure, avg_pure, avg_pair, ← avg_keys (corruptPairs G) (Finset.nodup_toList _)]
    refine avg_le_avg fun K _ => avg_le_avg fun H _ => ?_
    refine (h _ _ (_, {}, GameState.init, {}, []) ⟨_, _, _, _, start_inv (K := (K, H)) room, fun _ u => absurd u List.not_mem_nil, rfl⟩).trans_eq
      (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, d, z, u, used⟩ := t
    obtain ⟨fx, op, fy, tl, J, A⟩ := J
    have same {r k} (J : Both.Inv ⟨g, S, s, B, d, z, u, used, fx, op, fy, tl⟩ k) (e : k = m ∨ k = m + 1) :
        avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, d, z, u, used)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, fy, tl, e.elim (· ▸ J) fun e => less _ _ _ _ (e ▸ J), A⟩
    have right {x : Threshold.Move (layered W)} {y B' σ'} (e : rights g (inFront x B) (d, z, u, used) = .pure ((y, B'), σ')) :
        fixed g (Law.nest inFront deeds x (B, d, z, u, used)) = .pure (y, B', σ') := by
      rw [Law.nest, fixed_map, fixed_deeds, e, PMF.pure_map]
    have lg : S.log = B.log := J.static.log
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · rw [right (right_ora y)]; exact same J (.inl rfl)
      · rw [left_oracle (noDraw_ask true s y) rfl, right (right_ask (ask_same J A.1 y _))]; exact same J (.inl rfl)
      · rw [left_oracle (noDraw_more s y) rfl, right (right_more (more_same J y _))]; exact same J (.inl rfl)
    | corrupt i => rw [right (right_corrupt i)]; exact same J (.inr rfl)
    | ideal c y =>
      rw [left_kem]
      by_cases b : ∀ i ∈ c, S.log.Corrupt i
      swap; · rw [if_neg b, right ((right_kem c y).trans (if_neg (lg ▸ b)))]; exact same J (.inr rfl)
      obtain ⟨r, kn, ln, e, e'⟩ := kem_same J c y (d, z, u, used)
      rw [if_pos b, right (((right_kem c y).trans (if_pos (lg ▸ b))).trans (top_map _ e')), show eval g (s.kem c y) = _ from e, avg_pure, avg_pure]
      exact h _ _ _ ⟨fx, op, fy, tl, (less _ _ _ _ J).told kn ln, A⟩
    | step i run y =>
      rw [left_step]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, right ((right_step i run y).trans (if_neg (lg ▸ c)))]; exact same J (.inr rfl)
      rw [if_pos c, avg_pure]
      let w : Both W := ⟨g, S, s, B, d, z, u, used, fx, op, fy, tl⟩
      by_cases k : (w.left i y).2.Apart ∧ Budget (w.seats i run y).log ∧ Capped (w.seats i run y).log
      swap; · exact (zero _ (_, _) k).trans_le zero_le
      have all := steps G W hG w m i run y sd J (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) k.1 k.2.1 k.2.2
      rw [Law.nest, fixed_map, fixed_deeds, (right_step i run y).trans (if_pos (lg ▸ c)), top_map', avg_map, avg_map]
      refine (avg_const (rights g ((stepping i y).run B) (d, z, u, used)) _).symm.trans_le (avg_le_avg fun r mr => ?_)
      obtain ⟨e, fx', op', fy', tl', J'⟩ := all r mr
      dsimp only [comp]
      rw [e]
      exact h _ _ (_, r.2) ⟨fx', op', fy', tl', J', k.1⟩
  · obtain ⟨fx, op, fy, tl, J, A⟩ := J
    obtain ⟨B, d, z, u, used⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind, show fixed g ((lastBy pick f d true).serve codedHost (z, u, used)) = .pure (pick true f d (pubs z), z, u, used) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J)
/-- The layer of the books is the books over deeds, through translate. -/
theorem books_through {pick : Pick G α} {ver : Win → State G → X Bool} (A) :
    (lazilyBy G ver false).chance (through pick false (booked W A)) = (lazilyBy G ver false).chance ((booksBy W pick).run A) :=
  congrArg _ (books_through' A)
end MoulinHelped.Sealed.Keys.Core
