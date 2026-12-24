import MoulinMajority.Sealed.OnBytes.Moves.Starts.Proof.Roots
import MoulinMajority.Sealed.OnBytes.Moves.Starts.Counts
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Books
import MoulinMajority.Sealed.OnBytes.Ids.Proof.Books
/-! # From the machines to the books, while few identifiers stand -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Core.Wider
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Core (on_le_dead both_le avg_keys)
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open MoulinMajority.Spend MoulinMajority.Sealed.OnBytes.Moves.Starts
open MoulinMajority.Sealed.OnBytes.Ids (Least)
theorem marked_add {P} (w : Log (layered W)) (e) : marked P w ⊆ marked P (w.add e) := fun _ m =>
  List.mem_toFinset.2 ((List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset (List.mem_toFinset.1 m))
theorem few_add {n T} {w : Log (layered W)} {e} (h : Scarce n T (w.add e)) : Scarce n T w := ⟨(card_le_card (marked_add ..)).trans h.1, (card_le_card (marked_add ..)).trans h.2⟩
theorem marked_new {P} (w : Log (layered W)) {i run x} {y : Said G} {t rid k} (e : y.mark = some (t, rid, k)) (h : P i t) : rid ∈ marked P (w.add (.step i run x y [])) := by
  simp [marked, Log.add, e, h]
/-- The game holds one batch at most for each identifier of the books, these stand in the record w, and so do those whose least honest signer has dealt. -/
structure Tally (b : Books W) (w : Log (layered W)) (z : GameState G) : Prop where
  (within : Within z) (lead : leads z.1 ≤ b.roots.length) (runs : z.1.runs.length ≤ G.n * b.roots.length) (once : (b.roots.map (·.1)).Nodup)
  (shown : ∀ x ∈ b.roots, x.1 ∈ marked (fun _ _ => True) w)
  cover : ∀ c x, (seats z.1)[c]? = some x → Lead x → ∃ rid root, b.roots.lookup rid = some (x.2, root) ∧ root x.1 = .inl c
  dealt : ∀ rid j, (b.dealt.lookup (rid, j)).isSome → ∃ t root, b.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ marked Least w)
theorem tally_init (b : Books W) (w) (e : b.roots = []) (e' : b.dealt = []) : Tally b w .init :=
  ⟨within_init, Nat.zero_le _, Nat.zero_le _, e ▸ .nil, by simp [e], nofun, by simp [e']⟩
variable {n T : ℕ}
theorem Tally.room {w : Both W} {m} (J : w.Inv m) (h : Tally w.B w.S.log w.z) (r : Space G n T) (few : Scarce n T w.S.log) :
    w.z.1.runs.length + min G.n 256 * 1 ≤ G.maxRuns ∧ leaders w.z.1 1 + 1 ≤ G.maxBatches ∧ w.z.2.attemptsSpent + 32 * 1 ≤ G.maxAttempts := by
  obtain ⟨-, r₁, r₂, r₃⟩ := r
  have le : w.B.roots.length ≤ n := by
    rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup h.once]
    refine (card_le_card fun y m => ?_).trans few.1
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    exact e ▸ h.shown x hx
  have : touched w.z.1 ≤ #(marked Least w.S.log) := by
    refine touched_le (fun c rid => ∃ x root, (seats w.z.1)[c]? = some x ∧ Lead x ∧ w.B.roots.lookup rid = some (x.2, root) ∧ root x.1 = .inl c) (fun c a ha u => ?_) ?_
    · have sa : (seats w.z.1)[c]? = some (seat a) := by rw [seats, List.getElem?_map, ha]; rfl
      obtain ⟨rid, root, e, e'⟩ := h.cover c _ sa u.1
      refine ⟨rid, ?_, _, root, sa, u.1, e, e'⟩
      obtain ⟨c', e₁, e₂⟩ := (J.runs.roots _ _ _ e).2.2.2.2.1 _
        (let v := mem_sdiff.1 (mem_of_min u.1.leader); mem_sdiff.2 ⟨mem_union_left _ v.1, v.2⟩)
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
  have := Nat.min_le_left G.n 256
  have := few.2
  have : leaders w.z.1 1 = leads w.z.1 := rfl
  omega
theorem Tally.next {b : Books W} {σ : Under G} {w : Log (layered W)} {i run x} {y : Said G} (h : Tally b w σ.2.1) {w' : Both W} {m} (J : w'.Inv m) (A : w'.s.seen.Apart)
    (hi : i ∉ G.corrupt) {b'} (u : Next i y.mark b σ b' w'.σ) (e₁ : w'.B.roots = b'.roots) (e₂ : w'.B.dealt = b'.dealt) (e₃ : w'.B.desk = b'.desk) (e₄ : w'.B.formed = b'.formed) :
    Tally w'.B (w.add (.step i run x y [])) w'.z := by
  have len {w w' : World G} (e : seats w = seats w') : w.runs.length = w'.runs.length := by simpa only [seats, List.length_map] using congrArg List.length e
  have keep (e : b'.roots = b.roots) (e' : seats w'.z.1 = seats σ.2.1.1) (d) : Tally w'.B (w.add (.step i run x y [])) w'.z :=
    ⟨u.1, by rw [e₁, e, leads_seats, e', ← leads_seats]; exact h.lead, by rw [e₁, e, len e']; exact h.runs, by rw [e₁, e]; exact h.once,
      fun x v => marked_add _ _ (h.shown x (e ▸ e₁ ▸ v)), by rw [e₁, e, e']; exact h.cover, d⟩
  have old (up : ∀ rid x, b.roots.lookup rid = some x → b'.roots.lookup rid = some x) (rid j) (v : (b.dealt.lookup (rid, j)).isSome) :
      ∃ t root, w'.B.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ marked Least (w.add (.step i run x y []))) :=
    let ⟨t, root, a, c⟩ := h.dealt rid j v; ⟨t, root, e₁ ▸ up _ _ a, fun l => marked_add _ _ (c l)⟩
  have rooted {rid j} (v : (w'.B.dealt.lookup (rid, j)).isSome) : ∃ t root, w'.B.roots.lookup rid = some (t, root) :=
    let ⟨_, hq⟩ := Option.isSome_iff_exists.1 ((J.runs.dealt _).1 v); let ⟨_, _, _, _, rt, _⟩ := J.runs.base _ _ _ hq; ⟨_, _, rt⟩
  rcases u.2 with ⟨e, e', d⟩ | ⟨p, a', k, hp, lv, dp, eo, rt, d⟩
  · refine keep e e' fun rid j v => (d _ (e₂ ▸ v)).elim (old (fun _ _ => (e ▸ ·)) rid j) fun ⟨c, f, m, nb, er⟩ => ?_
    obtain ⟨t, root, rt⟩ := rooted v
    obtain ⟨o, _, _, at', -, -, -, -, -, fo, -⟩ := J.records.view _ _ _ (e₄ ▸ m)
    have : t = o.t := First.root_task J A at' (by rw [← fo.2.1]; exact (show f.seat.proc.rid = rid from er) ▸ rt)
    refine ⟨t, root, rt, fun l => ?_⟩
    have := l.least.1
    rw [‹t = o.t›, ← fo.1] at this
    revert nb this; cases f.seat.proc.t <;> simp [isBatch]
  have dl (up : ∀ rid x, b.roots.lookup rid = some x → b'.roots.lookup rid = some x) (rid j) (v : (w'.B.dealt.lookup (rid, j)).isSome) :
      ∃ t root, w'.B.roots.lookup rid = some (t, root) ∧ (Lead (j, t) → rid ∈ marked Least (w.add (.step i run x y []))) := by
    refine (d _ (e₂ ▸ v)).elim (old up rid j) fun c => ?_
    cases c
    obtain ⟨t, root, rt⟩ := rooted v
    refine ⟨t, root, rt, fun l => marked_new _ eo ?_⟩
    obtain ⟨-, v⟩ | ⟨a, a₁, -, v, ok⟩ := J.procs i hi p <;> rw [e₃, hp] at v <;> cases v
    obtain ⟨⟨-, -, sh, shade⟩, -, -, -, -, st⟩ := ok
    have et : a'.proc.t = a.proc.t := by rw [sh]
    have er : a'.proc.rid = a.proc.rid := by rw [sh]
    obtain ⟨v, -⟩ | ⟨o, H, fo, -, -, at', -⟩ := st (by rw [sh] at lv; exact lv)
    · obtain ⟨-, v'⟩ | ⟨_, _, v', -⟩ := shade.batch
      · simp [Proc.depth, v'] at dp
      · rw [v] at v'; cases v'
    have : t = o.t := First.root_task J A at' (by rw [← fo.2.1]; exact er ▸ rt)
    rw [et, fo.1, ← this]; exact l.least
  rcases rt with ⟨e, e'⟩ | ⟨new, t, root, e, l, rn, cv⟩
  · exact keep e e' (dl fun _ _ => (e ▸ ·))
  have up (rid x) (v : b.roots.lookup rid = some x) : b'.roots.lookup rid = some x := by
    rw [e, OnBytes.Core.lookup_ne fun c => by rw [c, new] at v; cases v]; exact v
  have := h.lead; have := h.runs
  refine ⟨u.1, by rw [e₁, e, List.length_cons]; exact l.trans (by omega), by rw [e₁, e, List.length_cons, Nat.mul_succ]; exact rn.trans (by omega), ?_, fun x v => ?_, fun c x v l => ?_, dl up⟩
  · rw [e₁, e]
    refine List.nodup_cons.2 ⟨fun v => ?_, h.once⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 v
    have := List.lookup_eq_none_iff.1 new x hx
    simp_all
  · rcases List.mem_cons.1 (e ▸ e₁ ▸ v) with rfl | v
    exacts [marked_new _ eo trivial, marked_add _ _ (h.shown x v)]
  · rcases cv c x v with v | ⟨v, v'⟩
    · obtain ⟨rid, r, a, a'⟩ := h.cover c x v l
      exact ⟨rid, r, e₁ ▸ up _ _ a, a'⟩
    · exact ⟨a'.proc.rid, root, by rw [e₁, e, v]; exact List.lookup_cons_self, v'⟩
/-- The relation at the table g, with the counts of the game. -/
def Tallied (g : Fix G) (s : Seats W × Mid G) (t : Books W × Under G) : Prop := ∃ fedX opened,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened⟩ 0 ∧
    Both.Fine ⟨g, s.1, s.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened⟩ ∧ Tally t.1 s.1.log t.2.2.1
/-- A hash has collided, a ciphertext came early, the budget or a cap is broken, or too many identifiers stand. -/
def Beyond (n T : ℕ) (s : Seats W × Mid G) : Prop := ¬ (s.2.Apart ∧ Budget s.1.log ∧ Capped s.1.log ∧ Scarce n T s.1.log)
theorem coded_few {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log ∧ Scarce n T s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (pubs w.z)) w.z.2) true)
    {A M} (room : Space G n T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.shut G).chance ((worldBy W fin).run A) ≤ (codedBy G ver).chance (through pick true (booked W A)) := by
  have := countable_low (G := G)
  have hG := room.1
  rw [RealKem.shut, RealKem.staged, world_on', coded_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M (fun g _ => Tallied g) (Beyond n T) (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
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
      · exact fun u => d ⟨raw_runs _ _ _ u.1, budget_add u.2.1, capped_add u.2.2.1, few_add u.2.2.2⟩
      · exact d
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : s.2.Apart
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun u => d ⟨a, u⟩)) zero_le
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : (opening' W).serve (mid true true true) { keys := K, learnt := RealKem.known G } = pure (((([], ()),
        fun i => if i ∈ G.corrupt then some ((fun j => K.1 (pairOf i j), K.2 i), {}) else none), ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), { keys := K, learnt := RealKem.known G }) := by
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
        { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := shown, learnt := RealKem.known G }, {}, GameState.init, {}, [])
    have R : avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (RealKem.atFirst W).serve deeds ({}, GameState.init, {}, []))) F' =
        avg (Sessions.keyLaw (corruptPairs G)) fun shown => avg (unif (Party G → Dig)) fun hedge => Ψ shown hedge := by
      rw [Sessions.mean_map, RealKem.atFirst, serve_map', Sessions.mean_map, fixed_deeds, atFirst, top_bind, top_keys, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun shown => ?_))
      show avg (rights g (sample _ >>= _) _) _ = _
      rw [top_bind, top_draw, PMF.bind_map]
      exact (avg_bind ..).trans (congrArg (avg _) (funext fun hedge => (congrArg (avg · _) (top_pure ..)).trans (avg_pure ..)))
    rw [R]
    simp only [Sessions.mean_bind, Sessions.mean_map, mean_sample, L, fixed_pure, avg_pure, avg_pair, ← avg_keys (corruptPairs G) (Finset.nodup_toList _)]
    refine avg_le_avg fun K _ => avg_le_avg fun H _ => ?_
    refine (h _ _ (_, {}, GameState.init, {}, []) ⟨_, _, (start_inv (K := (K, H)) ⟨hG, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩).told [] (RealKem.known G),
      ⟨⟨fun _ u => absurd u List.not_mem_nil, rfl⟩, fun _ u => absurd u List.not_mem_nil, fun _ _ _ _ u => (by cases u),
        fun _ _ _ _ _ u => (by obtain ⟨_, -, e⟩ := List.mem_map.1 u; cases e)⟩, tally_init _ _ rfl rfl⟩).trans_eq
      (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, d, z, u, used⟩ := t
    obtain ⟨fx, op, J, A, tl⟩ := J
    have same {r} : avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, d, z, u, used)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, J, A, tl⟩
    have right {x : Threshold.Move (layered W)} {y B' σ'} (e : rights g (inFront x B) (d, z, u, used) = .pure ((y, B'), σ')) :
        fixed g (Law.nest inFront deeds x (B, d, z, u, used)) = .pure (y, B', σ') := by
      rw [Law.nest, fixed_map, fixed_deeds, e, PMF.pure_map]
    have lg : S.log = B.log := J.static.log
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · rw [right (right_ora y)]; exact same
      · rw [left_oracle (noDraw_ask true s y) rfl, right (right_ask (ask_same J A.1.1 y _))]; exact same
      · rw [left_oracle (noDraw_more s y) rfl, right (right_more (more_same J y _))]; exact same
    | corrupt i => rw [right (right_corrupt i)]; exact same
    | ideal c y =>
      rw [left_kem]
      by_cases b : ∀ i ∈ c, S.log.Corrupt i
      swap; · rw [if_neg b, right ((right_kem c y).trans (if_neg (lg ▸ b)))]; exact same
      obtain ⟨r, kn, ln, e, e'⟩ := kem_same J c y (d, z, u, used)
      rw [if_pos b, right (((right_kem c y).trans (if_pos (lg ▸ b))).trans (top_map _ e')), show eval g (s.kem c y) = _ from e, avg_pure, avg_pure]
      exact h _ _ _ ⟨fx, op, J.told kn ln, A.told kn ln, tl.1, tl.2, tl.3, tl.4, tl.5, tl.6, tl.7⟩
    | step i run y =>
      rw [left_step]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, right ((right_step i run y).trans (if_neg (lg ▸ c)))]; exact same
      rw [if_pos c, avg_pure]
      let w : Both W := ⟨g, S, s, B, d, z, u, used, fx, op⟩
      by_cases k : (w.left i y).2.Apart ∧ Budget (w.seats i run y).log ∧ Capped (w.seats i run y).log ∧ Scarce n T (w.seats i run y).log
      swap; · exact (zero _ (_, _) k).trans_le zero_le
      have hi : i ∉ G.corrupt := fun v => c.1 (lg ▸ (J.static.bad i).2 v)
      obtain ⟨B', d', z', u', used', fx', op', e, J'⟩ := all_steps hG w 0 i run y (sound_of sd) { J with static := { J.static with room := (tl.room J room (few_add k.2.2.2)) } } A hi k.1 k.2.1 k.2.2.1
      have nx := Sealed.OnBytes.Core.leaves_at (over_stepping hG i y B (d, z, u, used) tl.within) (g := g) _ (((fixed_deeds ..).trans e) ▸ (PMF.mem_support_pure_iff ..).2 rfl)
      rw [right (((right_step i run y).trans (if_pos (lg ▸ c))).trans (top_map _ e)), avg_pure]
      exact h _ _ _ ⟨fx', op', J'.1, J'.2, tl.next (σ := (d, z, u, used)) J'.1 J'.2.1.seen hi nx rfl rfl rfl rfl⟩
  · obtain ⟨fx, op, J, -⟩ := J
    obtain ⟨B, d, z, u, used⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind, show fixed g ((lastBy pick f d true).serve codedHost (z, u, used)) = .pure (pick true f d (pubs z), z, u, used) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J)
theorem books_few {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log ∧ Scarce n T s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (Approvals.pubs w.z)) w.z.2) true)
    (same : ∀ d σ d' σ', Numbers.Paired d σ d' σ' → ∀ f,
      ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2)
    {A M} (room : Space G n T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.shut G).chance ((worldBy W fin).run A) ≤ (RealKem.lazilyBy G ver false).chance ((RealKem.booksBy W pick).run A) :=
  (coded_few lost ends room hM).trans ((renumbers same _).trans_eq (congrArg _ (books_through' A)))
end MoulinMajority.Sealed.OnBytes.Moves.Core.Wider
