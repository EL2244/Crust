import MoulinMajority.Sealed.OnBytes.Ids.Proof.Roots
import MoulinMajority.Sealed.OnBytes.Ids.Counts
import MoulinMajority.Sealed.OnBytes.Proof.CoreTop
/-! # From the machines to the books, while few identifiers stand -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves Room
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal

open MoulinMajority.Spend MoulinMajority.Sealed.OnBytes.Ids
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
theorem _root_.MoulinMajority.Spend.Lead.least {j : Party G} {t : Task G} (h : Lead (j, t)) : Least j t := by
  obtain _ | ⟨S, key, K, _ | k, w⟩ | _ := t
  exacts [(nomatch h.2), ⟨rfl, h.1⟩, ⟨rfl, h.1⟩, (nomatch h.2)]
theorem led_add (w : Log (layered D)) (e) : led w ⊆ led (w.add e) := fun _ m =>
  List.mem_toFinset.2 ((List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset (List.mem_toFinset.1 m))
/-- The game holds one batch at most for each identifier of the books, these stand in the record w, and so do those whose least honest signer has dealt. -/
structure Tally (S₀ : ℕ) (b : Books D) (w : Log (layered D)) (z : GameState G) : Prop where
  (within : Within z) (lead : leads z.1 ≤ b.roots.length) (runs : z.1.runs.length ≤ S₀ + G.n * b.roots.length) (once : (b.roots.map (·.1)).Nodup)
  (shown : ∀ x ∈ b.roots, x.1 ∈ ids w)
  cover : ∀ c x, (seats z.1)[c]? = some x → Lead x → ∃ rid root, b.roots.lookup rid = some (x.2, root) ∧ root x.1 = .inl c
  dealt : ∀ rid j, (b.dealt.lookup (rid, j)).isSome → ∃ t root, b.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ led w)
variable {S₀ n T : ℕ}
theorem Tally.room {w : Both D} {m} (J : w.Inv m) (h : Tally S₀ w.B w.S.log w.z) {n₀ M₀} (r : Space D.driver n₀ M₀ S₀ n T) (few : #(ids w.S.log) ≤ n) (few' : #(led w.S.log) ≤ T) :
    w.z.1.runs.length + min G.n 128 * 1 ≤ G.maxRuns ∧ leads w.z.1 + 1 ≤ G.maxBatches ∧ w.z.2.attemptsSpent + 32 * 1 ≤ G.maxAttempts := by
  obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := r
  have le : w.B.roots.length ≤ n := by
    rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup h.once]
    refine (card_le_card fun y m => ?_).trans few
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    exact e ▸ h.shown x hx
  have : touched w.z.1 ≤ #(led w.S.log) := by
    refine touched_le (fun c rid => ∃ x root, (seats w.z.1)[c]? = some x ∧ Lead x ∧ w.B.roots.lookup rid = some (x.2, root) ∧ root x.1 = .inl c) (fun c a ha u => ?_) ?_
    · have sa : (seats w.z.1)[c]? = some (seat a) := by rw [seats, List.getElem?_map, ha]; rfl
      obtain ⟨rid, root, e, e'⟩ := h.cover c _ sa u.1
      refine ⟨rid, ?_, _, root, sa, u.1, e, e'⟩
      obtain ⟨c', e₁, e₂⟩ := (J.runs.roots _ _ _ e).2.2.2.2.1 _ (mem_of_min u.1.leader) (h.within.2.2.2 _ (List.mem_of_getElem? sa))
      cases e'.symm.trans e₁
      by_cases d : w.B.dealt.lookup (rid, (seat a).1) = none
      · exact (u.2 (congrArg (·.transcript.past) (Option.some.inj (ha.symm.trans (e₂ d))))).elim
      obtain ⟨t, root', e₃, e₄⟩ := h.dealt rid _ (Option.isSome_iff_ne_none.2 d)
      cases e.symm.trans e₃
      exact e₄ u.1
    · rintro c c' rid ⟨⟨j, t⟩, root, -, l, e, r⟩ ⟨⟨j', t'⟩, root', -, l', e', r'⟩
      cases e.symm.trans e'
      cases Option.some.inj (l.1.symm.trans l'.1)
      exact Sum.inl.inj (r.symm.trans r')
  have := h.within.spent; have := h.lead; have := h.runs; have := Nat.mul_le_mul_left G.n le; have : G.n * (n + 1) = G.n * n + G.n := Nat.mul_succ ..
  have := Nat.min_le_left G.n 128
  omega
theorem Tally.next {b : Books D} {σ : Under G} {w : Log (layered D)} {i run x} {y : OnBytes.Said G} (h : Tally S₀ b w σ.1) {w' : Both D} {m} (J : w'.Inv m) (A : Apart w'.s.seen)
    (hi : i ∉ G.corrupt) {b'} (u : Next i y.2 b σ b' (w'.z, w'.u)) (e₁ : w'.B.roots = b'.roots) (e₂ : w'.B.dealt = b'.dealt) (e₃ : w'.B.desk = b'.desk) :
    Tally S₀ w'.B (w.add (.step i run x y [])) w'.z := by
  have len {w w' : World G} (e : seats w = seats w') : w.runs.length = w'.runs.length := by simpa only [seats, List.length_map] using congrArg List.length e
  have keep (e : b'.roots = b.roots) (e' : seats w'.z.1 = seats σ.1.1) (d) : Tally S₀ w'.B (w.add (.step i run x y [])) w'.z :=
    ⟨u.1, by rw [e₁, e, leads_seats, e', ← leads_seats]; exact h.lead, by rw [e₁, e, len e']; exact h.runs, by rw [e₁, e]; exact h.once,
      fun x v => ids_add _ _ (h.shown x (e ▸ e₁ ▸ v)), by rw [e₁, e, e']; exact h.cover, d⟩
  have old (up : ∀ rid x, b.roots.lookup rid = some x → b'.roots.lookup rid = some x) (rid j) (v : (b.dealt.lookup (rid, j)).isSome) :
      ∃ t root, w'.B.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ led (w.add (.step i run x y []))) :=
    let ⟨t, root, a, c⟩ := h.dealt rid j v; ⟨t, root, e₁ ▸ up _ _ a, fun l => led_add _ _ (c l)⟩
  rcases u.2 with ⟨e, d, e'⟩ | ⟨p, a', k, hp, lv, dp, eo, rt, d⟩
  · exact keep e e' fun rid j v => old (fun _ _ => (e ▸ ·)) rid j (d ▸ e₂ ▸ v)
  obtain ⟨wd, o⟩ := y
  cases eo
  have dl (up : ∀ rid x, b.roots.lookup rid = some x → b'.roots.lookup rid = some x) (rid j) (v : (w'.B.dealt.lookup (rid, j)).isSome) :
      ∃ t root, w'.B.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ led (w.add (.step i run x (wd, some (a'.t, a'.rid, k)) []))) := by
    by_cases c : (rid, j) = (a'.rid, i)
    swap
    · refine old up rid j ?_
      rcases d with d | ⟨_, d⟩ <;> rw [e₂, d] at v
      exacts [v, lookup_ne c ▸ v]
    cases c
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((J.runs.dealt _).1 v)
    obtain ⟨t, root, -, -, -, rt, -⟩ := J.runs.base _ _ _ hq
    refine ⟨t, root, rt, fun l => List.mem_toFinset.2 ?_⟩
    obtain ⟨-, v⟩ | ⟨a, a₁, -, v, ok⟩ := J.procs i hi p <;> rw [e₃, hp] at v <;> cases v
    obtain ⟨⟨sh, shade⟩, -, -, st⟩ := ok
    have et : a'.t = a.t := by rw [sh]
    have er : a'.rid = a.rid := by rw [sh]
    obtain v | ⟨H, at', -⟩ := st (.inl (by rw [sh] at lv; exact lv))
    · obtain ⟨-, v'⟩ | ⟨_, _, v', -⟩ := shade.batch
      · simp [Proc.depth, v'] at dp
      · rw [v] at v'; cases v'
    have : t = a.t := J.root_task A at' (er ▸ rt)
    have : Least i a'.t := by rw [et, ← this]; exact l.least
    simp [Log.add, this]
  rcases rt with ⟨e, e'⟩ | ⟨new, t, root, e, l, rn, cv⟩
  · exact keep e e' (dl fun _ _ => (e ▸ ·))
  have up (rid x) (v : b.roots.lookup rid = some x) : b'.roots.lookup rid = some x := by
    rw [e, lookup_ne fun c => by rw [c, new] at v; cases v]; exact v
  have := h.lead; have := h.runs
  refine ⟨u.1, by rw [e₁, e, List.length_cons]; dsimp only at l; omega, by rw [e₁, e, List.length_cons, Nat.mul_succ]; dsimp only at rn; omega, ?_, fun x v => ?_, fun c x v l => ?_, dl up⟩
  · rw [e₁, e]
    refine List.nodup_cons.2 ⟨fun v => ?_, h.once⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 v
    have := List.lookup_eq_none_iff.1 new x hx
    simp_all
  · rcases List.mem_cons.1 (e ▸ e₁ ▸ v) with rfl | v
    exacts [List.mem_toFinset.2 (.head _), ids_add _ _ (h.shown x v)]
  · rcases cv c x v with v | ⟨v, v'⟩
    · obtain ⟨rid, r, a, a'⟩ := h.cover c x v l
      exact ⟨rid, r, e₁ ▸ up _ _ a, a'⟩
    · exact ⟨a'.rid, root, by rw [e₁, e, v]; exact lookup_at, v'⟩
/-- The relation at the table g, with the counts of the game. -/
def Tallied (S₀ : ℕ) (g : Fix G) (s : Seats D × Mid G) (t : Books D × Under G) : Prop := ∃ fedX opened,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened⟩ 0 ∧ Both.Fine ⟨g, s.1, s.2, t.1, t.2.1, t.2.2, fedX, opened⟩ ∧ Tally S₀ t.1 s.1.log t.2.1
/-- A hash has collided, the budget is broken, an input came as read, or too many identifiers stand. -/
def Beyond (n T : ℕ) (s : Seats D × Mid G) : Prop := ¬ (RawApart s.2.seen ∧ Budget s.1.log ∧ Fed s.1.log ∧ #(ids s.1.log) ≤ n ∧ #(led s.1.log) ≤ T)
theorem books_ids {fin : α → Seats D → X Bool} {pick : Pick D α β} {ver : β → GameState G → X Bool} {n T : ℕ}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log ∧ #(ids s.log) ≤ n ∧ #(led s.log) ≤ T) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both D) m, w.Inv m → Apart w.s.seen → o = ora w.g → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs w.z) w.B) w.z) true)
    {A n₀ M₀ S₀ M} (hG : G.Ok) (room : Space D.driver n₀ M₀ S₀ n T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (shut G).chance ((worldBy D fin).run A) ≤ (lazilyOn G ver false).chance ((booksBy D pick).run A) := by
  have := countable_below (G := G)
  rw [shut, staged, world_on', lazilyOn, books_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M (fun g _ => Tallied S₀ g) (Beyond n T) (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · obtain ⟨S, s⟩ := s
    cases x with
    | oracle y => rcases y with y | y
                  · cases (PMF.mem_support_pure_iff ..).1 mr; exact d
                  · have : fixed g (Law.nest moving' (mid true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
                      show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
                      rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
                    rw [this] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | corrupt i => cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | ideal _ y => exact y.elim
    | step i run y =>
      rw [left_step] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨RawApart.mono u.1 (seen_runs ..), budget_add u.2.1, fun i run p x y n m => u.2.2.1 i run p x y n (.tail _ m),
          (card_le_card (ids_add ..)).trans u.2.2.2.1, (card_le_card (led_add ..)).trans u.2.2.2.2⟩
      · exact d
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : RawApart s.2.seen
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun b => d ⟨a, b⟩)) zero_le
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : fixed g ((opening' D).serve (mid true true) { keys := K }) = (fixed (ora g) (D.driver.serve Sessions.core GameState.init)).map fun y =>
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
        avg (fixed (ora g) (D.driver.serve Sessions.core GameState.init)) fun y => avg (Sessions.keyLaw (corruptPairs G)) fun shown =>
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
    obtain ⟨gd, sh, ln, mt, ld⟩ := driven hG (ora g) D.driver S₀ .init room.1 (by convert room.2.2.2.1 using 2; rename_i x; cases x <;> rfl) good_init ⟨nofun, nofun⟩ nofun _ mz
    have e₁ : (z.2.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs z).filter (keep ·.2)).map (·.2) := by simp [pubs, List.filter_map, comp_def]
    have e₂ (i) (u : i ∈ G.corrupt) : mine (z.2.stored.filter (keep ·.2.1)) i = ((pubs z).filter (keep ·.2)).map fun y => (y.1, y.2, 0) := by
      rw [pubs, List.filter_map, List.map_map]
      exact List.map_congr_left fun y m => if_neg fun e : y.1 = i =>
        gd.pubs (y.1, y.2.1) (List.mem_map.2 ⟨y, (List.mem_filter.1 m).1, rfl⟩) (e ▸ u)
    have J := start_inv (D := D) (g := g) (K := (K, H)) (keep := keep) (v := v) (m := 0) gd sh (by
      obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := room
      have : leads (GameState.init : GameState G).1 = 0 := rfl
      have : (GameState.init : GameState G).1.runs.length = 0 := rfl
      have : (GameState.init : GameState G).2.attemptsSpent = 0 := rfl
      dsimp only at ln mt ld ⊢; omega)
    have none (c : ℕ) (x) (v : (seats z.1)[c]? = some x) (l : Lead x) : False := by
      have : leads z.1 = 0 := Nat.le_zero.1 ld
      rw [leads_seats, List.countP_eq_zero] at this
      exact this x (List.mem_of_getElem? v) (decide_eq_true ⟨l.leader, l.2⟩)
    have tl (b : Books D) (w) (e : b.roots = []) (e' : b.dealt = []) : Tally S₀ b w z :=
      ⟨leaves_at (served_within hG D.driver .init within_init) _ mz, e ▸ ld, by simpa [GameState.init, e] using ln, e ▸ .nil, by simp [e],
        fun c x v l => (none c x v l).elim, by simp [e']⟩
    refine (h _ _ (_, z, {}) ⟨_, _, J, ⟨fun _ u => absurd u List.not_mem_nil, fun _ u => absurd u List.not_mem_nil, fun _ _ _ u => by cases u⟩, tl _ _ rfl rfl⟩).trans_eq (congrArg F' (Prod.ext (Prod.ext (Prod.ext e₁ rfl) (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [e₂ i u, lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, z, u⟩ := t
    obtain ⟨fx, op, J, A, tl⟩ := J
    have same {r} : avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, z, u)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, J, A, tl⟩
    cases x with
    | oracle y =>
      rcases y with y | y
      · exact same
      have l : fixed g (Law.nest moving' (mid true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
        show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
        rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
      have r : fixed g (Law.nest front (lazyHost false) (.oracle (.inr y)) (B, z, u)) = .pure (s.askAt g true y, B, z, u) := by
        rw [Law.nest, fixed_map]
        show PMF.map _ (rights g (_ <$> B.ask y) (z, u)) = _
        rw [rights_map _ (ask_same J A.1 y), PMF.pure_map]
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
      by_cases d : RawApart (Both.left ⟨g, S, s, B, z, u, fx, op⟩ i y).2.seen ∧ Budget (Both.seats ⟨g, S, s, B, z, u, fx, op⟩ i run y).log ∧
          Fed (Both.seats ⟨g, S, s, B, z, u, fx, op⟩ i run y).log ∧ #(ids (Both.seats ⟨g, S, s, B, z, u, fx, op⟩ i run y).log) ≤ n ∧
          #(led (Both.seats ⟨g, S, s, B, z, u, fx, op⟩ i run y).log) ≤ T
      swap; · exact (zero _ (_, _) d).trans_le zero_le
      have J₁ : Both.Inv ⟨g, S, s, B, z, u, fx, op⟩ 1 :=
        { J with static := { J.static with room := (tl.room J room ((card_le_card (ids_add ..)).trans d.2.2.2.1) ((card_le_card (led_add ..)).trans d.2.2.2.2)) } }
      obtain ⟨B', z', u', fx', op', e, J'⟩ := all_steps hG ⟨g, S, s, B, z, u, fx, op⟩ 0 i run y sd J₁ A (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) d.1 d.2.1 d.2.2.1
      have nx := leaves_at (over_stepping hG i y B (z, u) tl.within) (g := g) _ ((show fixed g _ = _ from e) ▸ (PMF.mem_support_pure_iff ..).2 rfl)
      rw [fixed_map]
      show _ ≤ avg (PMF.map _ (rights g (_ <$> (stepping i y).run B) (z, u))) F'
      rw [rights_map _ e, PMF.pure_map, avg_pure]
      exact h _ _ _ ⟨fx', op', J'.1, J'.2, tl.next (σ := (z, u)) J'.1 J'.2.1 (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) nx rfl rfl rfl⟩
  · obtain ⟨fx, op, J, A, -⟩ := J
    obtain ⟨B, z, u⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind]
    show _ ≤ ((rights g (lastBy pick f B) (z, u)).bind _) true
    rw [show rights g (lastBy pick f B) (z, u) = .pure (_, z, u) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J A.1 rfl)
end MoulinMajority.Sealed.OnBytes.Core
