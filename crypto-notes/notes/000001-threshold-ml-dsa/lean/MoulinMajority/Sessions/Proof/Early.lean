import MoulinMajority.Sessions.Proof.Late
open Common.Hop
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common hiding put put_self put_ne
open MoulinMajority.Approvals (Does)
open MoulinMajority.Approvals.Core (μ₀)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V β : Type} {Y : Type} {D : Form G V Y} {g : Fix G} {did : MoulinMajority.Party G → Threshold.Request (types G V) → Prop} {a : ℕ}
  {recs : Shares G} {mem : MoulinMajority.Party G → ℕ → Memory G} {I : Ideal G} {B : Books D} {z z' : GameState G} {i : MoulinMajority.Party G} {n : ℕ} {t : Task G}
  {root : Root G} {T : Table G}

theorem avg_each_succ {k : ℕ} (κ : Fin (k + 1) → PMF β) (F : (Fin (k + 1) → β) → ℝ≥0∞) :
    avg (each (k + 1) κ) F = avg (κ 0) fun a => avg (each k fun i => κ i.succ) fun v => F (Fin.cons a v) := by
  show avg ((κ 0).bind fun a => (each k fun i => κ i.succ).bind fun v => PMF.pure (Fin.cons a v)) F = _
  simp only [avg_bind, avg_pure]; rfl
theorem avg_each {k : ℕ} (κ : Fin k → PMF β) (j : Fin k) (F : β → ℝ≥0∞) : avg (each k κ) (fun v => F (v j)) = avg (κ j) F := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [avg_each_succ]
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, avg_const]
    | succ j => simp only [Fin.cons_succ, ih, avg_const]
theorem sim_coins {q : PMF β} {L R} {P : Memory G → Ideal G → Books D → GameState G → Prop} (h : ∀ v, Sim (L v) R P) : Sim (q.bind L) R P :=
  fun F F' u => by rw [avg_bind]; exact (avg_le_avg fun v _ => h v F F' u).trans_eq (avg_const ..)
theorem sim_bind {q : PMF β} {L R} {P : Memory G → Ideal G → Books D → GameState G → Prop} (h : ∀ v ∈ q.support, Sim (L v) (R v) P) :
    Sim (q.bind L) (q.bind R) P := fun F F' u => by rw [avg_bind, avg_bind]; exact avg_le_avg fun v m => h v m F F' u
theorem core_eq (x : Move G) : fixed (ora g) (core x z) =
    (fixed (ora g) (MoulinMajority.answer Task.plan μ₀ x z.1 z.2)).map fun r => (r.1.1, r.1.2, r.2) := fixed_map ..
theorem share_mine (t : Task G) : share (mine recs i) t i = share (recs.filter (·.1 = i)) t i := by
  cases t with
  | keygen => rfl
  | batch S key K | reshare S key K =>
    simp only [share, State.share]; split_ifs
    any_goals rfl
    induction recs with
    | nil => rfl
    | cons y l ih =>
      by_cases u : y.1 = i
      · by_cases v : y.2.1 = key <;> simp_all [mine, List.find?_cons]
      · simp_all [mine, List.find?_cons]
theorem share_eq (h : Rel did a recs mem I B z) {S key K} (m : (i, key) ∈ B.kept) :
    share (mine recs i) (.batch S key K) i = z.2.share (.batch S key K) i := by
  rw [share_mine]
  obtain ⟨keep, rfl⟩ := h.keep
  rw [h.kept] at m
  obtain ⟨y, my, e⟩ := List.mem_map.1 m
  have k : keep key = true := (show y.2.1 = key from congrArg Prod.snd e) ▸ (List.mem_filter.1 my).2
  simp only [share, State.share, List.find?_filter]
  congr 3; funext y
  by_cases u : y.2.1 = key <;> simp [u, k]
theorem Rel.batch (h : Rel did a recs mem I B z) {b : Book G} (P : ∀ b₀ ∈ B.book i n, b₀.t = b.t ∧ b₀.phases = b.phases)
    (hi : i ∉ G.corrupt) (ok : b.t.Ok) (key : ∃ S key K, b.t = .batch S key K ∧ (i, key) ∈ B.kept) (rt : B.nonces.lookup (n, b.t) = some root)
    (tb : I.tabs.lookup (n, b.t) = some T) (no : root i = .inl b.batch.no) (ph : Phases z.2 root i b.t (mem i n).phases b.phases)
    (bk : ∀ k p, b.phases k = some p → (B.book i n).isSome)
    {w : World G} {x x' made} (good : Good (w, z.2) ∧ leads w ≤ leads z.1) (runs : w.runs = z.1.runs.set b.batch.no x') (tables : w.tables = z.1.tables)
    (tags : z.1.tags ⊆ w.tags) (seat : x.party = i) (task : x.transcript.task = b.t) (wait : x'.wait = x.wait) (waits : b.batch.waits = x.wait.isSome)
    (live : x.wait.isSome → Live root T b.batch x x') (new : ∀ y ∈ made, Logged B (w, z.2) y) :
    Now did a recs mem i n { mem i n with batch := some x } { I with made := made ++ I.made } (B.set i n b made) (w, z.2) :=
  have lt := h.below _ _ _ _ rt no
  h.frame good.1 h.room.2.2 le_rfl good.2 tables rfl (by rw [runs, List.length_set]) (fun e u => by rw [runs, List.getElem?_set_ne u.symm])
    (fun _ _ _ => rfl) tags (List.Subset.refl _) ⟨hi, ok, key, x, x', root, T, rfl, rt, tb, no, by simp [runs, lt], seat, task, wait, waits, live, ph⟩
    new h.signed (fun b₀ u => (P b₀ u).1) (fun k p v => .inr (by
      obtain ⟨b₀, e⟩ := Option.isSome_iff_exists.1 (bk k p v); exact ⟨b₀, p, e, (P b₀ e).2 ▸ v, rfl⟩))
    fun k p _ _ v _ u _ => by
      obtain ⟨b₀, e⟩ := Option.isSome_iff_exists.1 (bk k p v); exact ((h.lt e ((P b₀ e).2 ▸ v)).not_ge u).elim
theorem stop_sim (hG : G.Ok) (h : Rel did a recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b) {x}
    (hx : (mem i n).batch = some x) : Sim (lefts g i n (stop (mem i n) x) I) (rights g
      ((fun y => ((y, 0), B.set i n { b with batch.waits := false } [])) <$> move (.abort b.batch.no)) z) (Now did a recs mem i n) := by
  obtain ⟨p₁, p₂, p₃, y, x', root, T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q, ph⟩ := P
  cases hx.symm.trans q₁
  have m : fixed (ora g) (core (.abort b.batch.no) z) = .pure (if x.wait.isSome ∧ x.transcript.task.attempts ≠ 0 ∧ ∀ y ∈ x.log.head?, ¬ y.1.step matches .commit
      then .disclosed x.own.streams x.own.dither else .quiet, { z.1 with runs := z.1.runs.set b.batch.no { x' with wait := none } }, z.2) := by
    rw [core_eq, answer_stop, q₅]
    refine (PMF.pure_map ..).trans (congrArg (fun y => PMF.pure (y, _)) ?_)
    dsimp only
    by_cases w : x.wait.isSome
    swap; · rw [if_neg fun u => w (q₈ ▸ u.1), if_neg fun u => w u.1]
    have L := q w
    rw [own_eq (I := ridOf b.t root) (by rw [L.dg, up_rid, q₇]) (by have := h.tabs (n, b.t); rw [q₂, q₃] at this; exact this.symm), q₈, L.head, L.own, L.dg]
    exact if_congr (and_congr_right fun _ => and_congr_right fun _ => (and_iff_right (by simp [up])).trans
      (forall₂_congr fun y _ => by cases y.1.step <;> rfl)) rfl rfl
  exact sim_pure rfl (rights_then _ ((rights_move _).trans m)) (h.batch (b := { b with batch.waits := false }) (made := [])
    (fun b₀ u => by cases e.symm.trans u; exact ⟨rfl, rfl⟩) p₁ p₂ p₃ q₂ q₃ q₄ ph (fun _ _ _ => by rw [e]; rfl)
    (have := h.moved hG (x := .abort _) trivial (does_pure m) nofun; ⟨this.1, this.2.2⟩) rfl rfl (List.Subset.refl _) q₆ q₇ rfl rfl nofun nofun)
theorem send_sim (h : Rel did a recs mem I B z) {b : Book G} (P : ∀ b₀ ∈ B.book i n, b₀.t = b.t ∧ b₀.phases = b.phases)
    (hi : i ∉ G.corrupt) (ok : b.t.Ok) (key : ∃ S key K, b.t = .batch S key K ∧ (i, key) ∈ B.kept) (rt : B.nonces.lookup (n, b.t) = some root)
    (tb : I.tabs.lookup (n, b.t) = some T) (no : root i = .inl b.batch.no) (ph : Phases z.2 root i b.t (mem i n).phases b.phases)
    (bk : ∀ k p, b.phases k = some p → (B.book i n).isSome) {x : Batch G} {x' : PrepRun G} {q : PreCommit G (PrepResult G)} (nd : ∀ κ, q ≠ .done κ) (lock : q.Locks)
    (seat : x.party = i) (seat' : x'.party = i) (task : x.transcript.task = b.t) (rooted : Rooted x.transcript.past) (dg : x'.transcript = up root x.transcript)
    (own : x.own = ownWith T x') (wait : x.wait = none) (wait' : x'.wait = none)
    (good : ∀ r ∈ (fixed (ora g) (z.1.settle μ₀ b.batch.no x' q z.2)).support, Good (r.1.2, r.2) ∧ leads r.1.2 ≤ leads z.1) :
    ∃ y x₁ made w, lefts g i n (send b.t false x q) I = .pure ((y, x₁), { I with made := made ++ I.made }) ∧
      fixed (ora g) (z.1.settle μ₀ b.batch.no x' q z.2) = .pure ((y.1, w), z.2) ∧
      Tagged g n b.t i false x.transcript.past (up root ⟨b.t, x.transcript.past⟩) z.1.tags w.tags y made ∧
      Now did a recs mem i n { mem i n with batch := some x₁ } { I with made := made ++ I.made }
        (B.set i n { b with batch := ⟨b.batch.no, x.transcript.past, 0, sent y⟩ } made) (w, z.2) := by
  obtain ⟨tags, made, l, tg⟩ := lefts_send (g := g) (n := n) (s := I) (t := b.t) (late := false) x seat q (up root ⟨b.t, x.transcript.past⟩) z.1.tags
  have ow : z.1.own x' = x.own := (own_eq (I := ridOf b.t root) (by rw [dg, up_rid, task])
    (by have := h.tabs (n, b.t); rw [rt, tb] at this; exact this.symm)).trans own.symm
  let w : World G := ⟨z.1.runs.set b.batch.no (next x' x.own q), logged i (up root ⟨b.t, x.transcript.past⟩) x.own z.1.tags q, z.1.tables, z.1.committed⟩
  have ed : up root ⟨b.t, x.transcript.past⟩ = x'.transcript := by rw [dg, ← task]
  have m : fixed (ora g) (z.1.settle μ₀ b.batch.no x' q z.2) = .pure ((word x.own q, w), z.2) := by
    cases q with
    | send s k => simp only [settle_fly, World.flown, ow, w, ed, next, logged, word, ← seat']; rfl
    | done κ => exact (nd κ rfl).elim
    | fail => rfl
    | ask y => exact y.elim
  refine ⟨_, _, made, _, l, m, tg, h.batch (b := { b with batch := ⟨b.batch.no, x.transcript.past, 0, sent (word x.own q, tags)⟩ }) P hi ok key rt tb no ph bk (w := w)
    (good ((_, w), _) (by rw [m]; exact (PMF.mem_support_pure_iff ..).2 rfl)) rfl rfl tg.sub ?_ ?_ ?_ ?_ (fun u => ?_) (Tagged.logged (late := false) tg rt)⟩
  all_goals cases q with
    | done κ => exact (nd κ rfl).elim
    | ask y => exact y.elim
    | send s k => first | exact seat | exact task | rfl | exact ⟨rfl, rooted, seat'.trans seat.symm, dg, rfl, own, fun _ v => by cases v; exact ⟨_, _, rfl, lock⟩⟩
    | fail => first | exact seat | exact task | exact wait'.trans wait.symm | (simp [sent, word, next, wait]; done) | simp [next, wait] at u
theorem pass_sim (h : Rel did a recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b)
    (rt : B.nonces.lookup (n, b.t) = some root) (tb : I.tabs.lookup (n, b.t) = some T) (e₀ : b.phases 0 = none)
    {x : Batch G} {x' : PrepRun G} {κ : PrepResult G} (seat : x.party = i) (seat' : x'.party = i) (task : x.transcript.task = b.t) (rooted : Rooted x.transcript.past)
    (dg : x'.transcript = up root x.transcript) (own : x.own = ownWith T x') (wait : x.wait = none) (wait' : x'.wait = none)
    (good : ∀ r ∈ (fixed (ora g) (z.1.settle μ₀ b.batch.no x' (.done κ) z.2)).support, Good (r.1.2, r.2) ∧ (∀ τ ∈ r.2.tags, Signed' did B τ) ∧
      leads r.1.2 ≤ leads z.1) :
    ∃ y m made w u, lefts g i n (commit i (mine recs i) (mem i n) x κ) I = .pure ((y, m), { I with made := made ++ I.made }) ∧
      fixed (ora g) (z.1.settle μ₀ b.batch.no x' (.done κ) z.2) = .pure ((y.1, w), u) ∧ w.tags = z.1.tags ∧
      u.runs.length = z.2.runs.length + 1 ∧
      Tagged g n b.t i true x.transcript.afterCommit.past (up root ⟨b.t.afterCommit, x.transcript.afterCommit.past⟩) z.2.tags u.tags y made ∧
      Now did a recs mem i n m { I with made := made ++ I.made } (B.set i n { b with
        batch.waits := false, phases := update b.phases 0 (some ⟨z.2.runs.length, x.transcript.afterCommit.past, 0, sent y⟩) } made) (w, u) := by
  obtain ⟨p₁, p₂, ⟨S, key, K, bt, mk⟩, y, y', root', T', q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q, ph⟩ := P
  cases rt.symm.trans q₂
  have lt := h.below _ _ _ _ rt q₄
  obtain ⟨S', K', at'⟩ : ∃ S' K', b.t.afterCommit = .batch S' key K' := by
    rw [bt]; rcases K with ⟨K, _ | k, w⟩ <;> exact ⟨_, _, rfl⟩
  have rid : x'.transcript.sid = some (ridOf b.t root) := by rw [dg, up_rid, task]
  have tab : z.1.tables.lookup (ridOf b.t root) = some T := by have := h.tabs (n, b.t); rw [rt, tb] at this; exact this.symm
  obtain ⟨ps, zero, first⟩ : ∃ ps, (ps.lookup (ridOf b.t root)).getD 0 = 0 ∧ ∀ w : World G, w.committed = z.1.committed → ∀ a κ s,
      w.firstAt μ₀ (ridOf b.t root) a κ s = pure ({ w with committed := ps }, s) := by
    rcases v : z.1.committed.lookup (ridOf b.t root) with _ | v'
    · exact ⟨z.1.committed ++ [(ridOf b.t root, 0)], by simp [List.lookup_append, v], fun w u _ _ _ => by
        rw [World.firstAt, u, v, if_neg (by simp)]; rfl⟩
    · refine ⟨z.1.committed, ?_, fun w u _ _ _ => by rw [World.firstAt, u, v, if_pos Option.isSome_some, ← u]; rfl⟩
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 v
      rw [v]; exact h.good.base.passed (ridOf b.t root, v') (by rw [e']; simp)
  let w : World G := { z.1 with runs := z.1.runs.set b.batch.no { x' with result := some κ }, committed := ps }
  have xt : x.transcript.afterCommit.task = .batch S' key K' := by rw [Transcript.after_t, task, at']
  obtain ⟨ua, ra, r4⟩ := up_after (root := root) rooted
  let E := w.entryAt (ridOf b.t root) { x' with result := some κ } κ
  let y₀ : Phase G := ⟨i, x.transcript.afterCommit, update (κ.out i x.own + Pi.single .pad (padOver i x.transcript.task.parties x.own.streams .online)) .key
    ((share (mine recs i) x.transcript.afterCommit.task i).getD 0), [], none, none⟩
  have Ed : E.transcript = up root x.transcript.afterCommit := by rw [ua, ← dg]; rfl
  have Eo : E.out = κ.out i x.own + Pi.single .pad (padOver i x.transcript.task.parties x.own.streams .online) := by
    have : w.own { x' with result := some κ } = x.own := (own_eq (a := { x' with result := some κ }) rid tab).trans own.symm
    simp only [E, World.entryAt, this, show w.committed = ps from rfl, zero, Pi.zero_apply, add_zero]; rw [seat', dg]; rfl
  let y₀' : OnlineRun G := ⟨i, E.transcript, (E.runNo, y₀.own), [], none, none⟩
  obtain ⟨o, x₁, made, u, x₁', l, m', runs, rs, mt, Tg, ph'⟩ := go_sim (g := g) (n := n) (I := I) (t := b.t) (root := root) (k := 0)
    (u := { z.2 with runs := z.2.runs ++ [y₀'] }) (e := z.2.runs.length) (x := y₀) (x' := y₀') (by simp) rfl rfl (xt.trans at'.symm)
    ra Ed rfl rfl rfl rfl rfl (calm_loading (t := x.transcript.afterCommit.task) (i := i) key (x.transcript.afterCommit.reply 4).word κ.revealed)
  have m : fixed (ora g) (z.1.settle μ₀ b.batch.no x' (.done κ) z.2) = .pure ((o.1, w), u) := by
    rw [settle_done, pass_eq (a := { x' with result := some κ }) (h := rid)]
    show fixed _ (World.firstAt μ₀ _ _ _ _ z.2 >>= _) = _
    rw [first _ (by rfl), pure_bind]
    show fixed _ (State.enter realHooks E z.2 >>= _) = _
    have : State.enter realHooks E z.2 = State.settle realHooks z.2.runs.length (some <$> openMaskedKey x.transcript.afterCommit.task i key (x.transcript.afterCommit.reply 4).word κ.revealed)
        { z.2 with runs := z.2.runs ++ [y₀'] } := by
      have Et : E.transcript.task = .batch S' key K' := by rw [Ed]; exact xt
      simp only [State.enter, Et, y₀', y₀, xt, share_eq h mk, Eo, show E.party = i from seat', pure_bind]
      rw [Ed, r4]; rfl
    rw [this, fixed_bind, m', PMF.pure_bind]; rfl
  have runs' : u.runs = z.2.runs ++ [x₁'] := by rw [runs]; simp
  obtain ⟨gd, sg, ld⟩ := good _ (by rw [m]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨o, ⟨some x, update (mem i n).phases 0 (some x₁)⟩, made, w, u, ?_, m, rfl, by simp [runs'], Tg,
    h.frame gd (mt ▸ h.room.2.2) le_rfl ld rfl rs List.length_set (fun e v => List.getElem?_set_ne v.symm)
      (fun e v _ => by rw [runs', List.getElem?_append_left v]) (List.Subset.refl _) Tg.sub
      ⟨p₁, p₂, ⟨S, key, K, bt, mk⟩, x, { x' with result := some κ }, root, T, rfl, rt, tb, q₄, by simp [w, lt], seat, task, wait'.trans wait.symm,
        by rw [wait]; rfl, (fun v => by simp [wait] at v), fun k => ?_⟩ (Tg.logged (late := true) rt) sg
      (fun b₀ v => by cases e.symm.trans v; rfl) (fun k p v => ?_) fun k₁ p₁ k₂ p₂ v₁ v₂ v₃ v₄ => ?_⟩
  · have : commit i (mine recs i) (mem i n) x κ = proceed x.transcript.task y₀ (some <$> openMaskedKey x.transcript.afterCommit.task i key (x.transcript.afterCommit.reply 4).word κ.revealed) >>=
        fun y => pure (y.1, ⟨some x, update (mem i n).phases 0 (some y.2)⟩) := by simp only [commit, y₀, xt]
    rw [this, task]; exact lefts_then _ l
  · by_cases c : k = 0
    · subst c; exact .inr ⟨x₁, _, x₁', rfl, rfl, by simp [runs'], ph' z.2.runs.length⟩
    simp only [update_of_ne c]
    exact (ph k).imp_right fun ⟨y, p, y', v₁, v₂, v₃, v₄⟩ => ⟨y, p, y', v₁, v₂, by
      rw [runs', List.getElem?_append_left (List.getElem?_eq_some_iff.1 v₃).1]; exact v₃, v₄⟩
  · by_cases c : k = 0
    · subst c; simp only [update_self] at v; cases v; exact .inl le_rfl
    · exact .inr ⟨b, p, e, (update_of_ne c ..).symm.trans v, rfl⟩
  · have at'' {k' p' q} (v : update b.phases 0 q k' = some p') (w : z.2.runs.length ≤ p'.no) : k' = 0 :=
      by_contra fun c => (h.lt e ((update_of_ne c ..).symm.trans v)).not_ge w
    rw [at'' v₁ v₃, at'' v₂ (v₄ ▸ v₃)]
theorem rid_task {d : Transcript G} {J : SessionId G} (h : d.sid = some J) : d.task = J.1 := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem early_sim (hG : G.Ok) (h : Rel did a recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b)
    {x r handed tags} (hx : (mem i n).batch = some x) (e₀ : b.phases 0 = none) (q : r.request.1 = []) :
    Sim ((coinLaw G).bind fun v => lefts g i n (replyBefore i (mine recs i) v (mem i n) x r handed tags) I) (rights g (if b.batch.waits then do
        let bad ← failing B i n b.t false b.batch.past r.list tags
        let d : Transcript G := ⟨b.t, r :: b.batch.past⟩
        let (y, made, c, c') ← play i n b.t (.reply b.batch.no r ⟨fun _ => none, handed, bad⟩) id fun c c' =>
          if c.phases < c'.phases then (true, d.afterCommit.past) else (false, d.past)
        pure (y, B.set i n (if c.phases < c'.phases then
          { b with batch.waits := false, phases := update b.phases 0 (some ⟨c.phases, d.afterCommit.past, 0, sent y⟩) }
          else { b with batch := ⟨b.batch.no, d.past, 0, sent y⟩ }) made)
      else pure ((.quiet, 0), B)) z) (Now did a recs mem i n) := by
  obtain ⟨p₁, p₂, p₃, y, x', root, T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, live, ph⟩ := id P
  cases hx.symm.trans q₁
  have hear' := lefts_hear (g := g) (n := n) (s := I) (t := x.transcript.task) (late := false) p₁ x r handed tags
  rcases w : x.wait with _ | κ
  · rw [if_neg (by rw [q₉, w]; simp)]
    refine sim_coins fun v => ?_
    rw [replyBefore, lefts_then _ hear']
    simp only [took, w]; exact sim_idle h
  have L := live (by rw [w]; rfl)
  obtain ⟨m, bd, hd, lock⟩ := L.flow κ w
  obtain ⟨ns, lk⟩ : m.spread = false ∧ ∀ r l, (κ r l).Locks := by cases lock; exact ⟨‹_›, ‹_›⟩
  have mem' := List.mem_of_getElem? q₅
  have xt : x'.transcript.task = b.t := by rw [L.dg]; exact q₇
  have bat : Batched b.t := let ⟨S, key, K, u, _⟩ := p₃; ⟨S, key, K, u⟩
  have tk := take_eq (tags := z.1.tags) (apart := fun j => x'.transcript.past.length = 2 ∧ z.1.KeysDiffer x' j) (r := r) (named := fun _ => none)
    (handed := handed) (ok := fun j e => passes g I.made ⟨n, b.t, j, i⟩ false x.transcript.past e (tags j)) w hd q₈ L.head L.seat fun j hj v u =>
      ⟨fun ap => ap.2.elim (· (h.good.base.unnamed x' mem' (xt ▸ bat) j hj)) fun ⟨o, mo, no⟩ => no (h.good.base.unnamed o
        (List.mem_of_find?_eq_some mo) (by
          have := (of_decide_eq_true (List.find?_some (p := fun b : PrepRun G => decide (b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = x'.transcript.sid)) mo)).2.2
          rw [L.dg, up_rid] at this; rw [rid_task this]; exact q₇ ▸ bat) _ (by rw [L.seat, q₆]; exact p₁)),
      by rw [L.dg, q₆, show x.transcript = ⟨b.t, x.transcript.past⟩ by rw [← q₇]]; exact h.passing (late := false) q₂ hj u⟩
  simp only [ns, Bool.false_eq_true, if_false] at tk
  have len : x'.transcript.past.length = x.transcript.past.length := by rw [L.dg, up_length L.rooted]
  have pos : x.transcript.past.length ≠ 0 := by obtain ⟨p, u⟩ := L.rooted; simp [u]
  let pr : Private G := ⟨fun _ => none, handed, univ.filter fun j => passes g I.made ⟨n, b.t, j, i⟩ false x.transcript.past (r.list j) (tags j) = false⟩
  have hears {y} (u : took x r handed (fun j e => passes g I.made ⟨n, b.t, j, i⟩ false x.transcript.past e (tags j)) = some y) :
      z.1.hears b.batch.no r pr = some y := by
    simp only [World.hears, q₅, Option.bind_eq_bind, Option.bind_some, pr, tk, u]
    simp only [len, pos, false_and, if_false]; rfl
  have same : ∀ b₀ ∈ B.book i n, b₀.t = b.t ∧ b₀.phases = b.phases := fun b₀ u => by cases e.symm.trans u; exact ⟨rfl, rfl⟩
  have bk : ∀ k p, b.phases k = some p → (B.book i n).isSome := fun _ _ _ => by rw [e]; rfl
  rw [if_pos (by rw [q₉, w]; rfl), rights_then _ (rights_failing ..), ← h.made, L.past, rights_bind, play_split, core_eq]
  simp only [replyBefore, q₇] at hear' ⊢
  simp only [lefts_then _ hear']
  rcases took_cases w hd r handed (fun j e => passes g I.made ⟨n, b.t, j, i⟩ false x.transcript.past e (tags j)) with ⟨y, e₄, ns⟩ | e₄
  · have m := answer_reply_word Task.plan μ₀ z.1 q₅ (hears e₄)
    have mv := h.moved (g := g) hG (x := .reply b.batch.no r pr) q (does_pure (by rw [core_eq, m]; exact PMF.pure_map ..)) nofun
    rw [e₄, m]
    refine sim_coins fun v => sim_pure (y := (y, 0)) rfl ?_ (h.batch (b := { b with batch := ⟨b.batch.no, r :: x.transcript.past, 0, sent (y, 0)⟩ }) (made := [])
      same p₁ p₂ p₃ q₂ q₃ q₄ ph bk ⟨mv.1, mv.2.2⟩ rfl rfl (List.Subset.refl _) q₆ q₇ rfl ns nofun nofun)
    show (((PMF.pure _).map _).bind _).bind _ = _
    rw [PMF.pure_map, PMF.pure_bind]
    erw [play_rest (z := z) (z' := ({ z.1 with runs := z.1.runs.set b.batch.no { x' with wait := none } }, z.2)) (y := (y, 0)) (late := false) (past := r :: x.transcript.past) (d := x.transcript) (old := []) (new := []) (by exact if_neg (lt_irrefl _)) (.inl ⟨rfl, rfl, rfl⟩) rfl]
    rw [PMF.pure_bind]
    exact congrArg (fun u => PMF.pure ((_, B.set i n u []), _)) (if_neg (lt_irrefl _))
  simp only [ns, Bool.false_eq_true, if_false] at e₄
  have m := answer_reply Task.plan μ₀ z.1 q₅ (hears e₄)
  have rid : (⟨x'.transcript.task, r :: x'.transcript.past⟩ : Transcript G) = up root ⟨x.transcript.task, r :: x.transcript.past⟩ := by rw [up_cons L.rooted, ← L.dg]
  have tab : z.1.tables.lookup (ridOf b.t root) = some T := by have := h.tabs (n, b.t); rw [q₂, q₃] at this; exact this.symm
  rw [World.drawn, rid, up_rid, q₇] at m
  simp only [tab, Option.isSome_some, if_true, pure_bind] at m
  let K : Out G × List (Use G) × Counts × Counts → Both G (Out G × Books D) := fun y => pure (y.1, B.set i n (if y.2.2.1.phases < y.2.2.2.phases then
    { b with batch.waits := false, phases := update b.phases 0 (some ⟨y.2.2.1.phases, (⟨b.t, r :: x.transcript.past⟩ : Transcript G).afterCommit.past, 0, sent y.1⟩) }
    else { b with batch := ⟨b.batch.no, r :: x.transcript.past, 0, sent y.1⟩ }) y.2.1)
  let X (v : ℕ → Pair) : Batch G :=
    { x with transcript := ⟨b.t, r :: x.transcript.past⟩, own := ⟨x.own.streams, b.t.receives x.transcript.past.length x.own.received handed, v⟩, wait := none }
  let Lf (v : ℕ → Pair) := lefts g i n (match κ r r.list with
    | .done κ => commit i (mine recs i) (mem i n) (X v) κ
    | p => (fun y => (y.1, { mem i n with batch := some y.2 })) <$> send b.t false (X v) p) I
  have at' (v : ℕ → Pair) (hv : ∀ y ∈ (fixed (ora g) (z.1.settle μ₀ b.batch.no (heard x' r pr v) (κ r r.list) z.2)).support,
      y ∈ (fixed (ora g) (MoulinMajority.answer Task.plan μ₀ (.reply b.batch.no r pr) z.1 z.2)).support) : Sim (Lf v)
      ((((fixed (ora g) (z.1.settle μ₀ b.batch.no (heard x' r pr v) (κ r r.list) z.2)).map fun r => (r.1.1, r.1.2, r.2)).bind fun y =>
        rights g (playRest i n b.t (fun c c' => if c.phases < c'.phases then (true, (⟨b.t, r :: x.transcript.past⟩ : Transcript G).afterCommit.past)
          else (false, r :: x.transcript.past)) (countsOf z) y.1) y.2).bind fun y => rights g (K y.1) y.2) (Now did a recs mem i n) := by
    let x₀ := X v
    simp only [Lf]
    have gd (y : (Response G × World G) × State G) (u : y ∈ _) := h.moved (g := g) hG (x := .reply b.batch.no r pr) (y := y.1.1) (z' := (y.1.2, y.2)) q (by
      unfold Does; rw [core_eq]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hv y u, rfl⟩) nofun
    have dg : (heard x' r pr v).transcript = up root x₀.transcript := rid.trans (by rw [q₇])
    have own : x₀.own = ownWith T (heard x' r pr v) := by
      simp only [x₀, X, heard, ownWith, len, pos, if_false, xt, L.own]; rfl
    by_cases dn : ∃ κ', κ r r.list = .done κ'
    · obtain ⟨κ', dn⟩ := dn
      rw [dn] at gd ⊢
      obtain ⟨y, m', made, w', u, l, m₂, tg, ln, Tg, now⟩ := pass_sim (g := g) (x := x₀) (x' := heard x' r pr v) h e P q₂ q₃ e₀ q₆ (L.seat.trans q₆) rfl L.rooted.cons dg own rfl rfl gd
      have up' : (countsOf z).phases < (countsOf (w', u)).phases := by simp [countsOf, ln]
      refine sim_pure l ?_ now
      rw [m₂, PMF.pure_map, PMF.pure_bind, play_rest (if_pos up') Tg (by simp only [countsOf, tg]; omega), PMF.pure_bind]
      simp only [K, if_pos up']; rfl
    · obtain ⟨y, x₁, made, w', l, m₂, Tg, now⟩ := send_sim (g := g) (x := x₀) (x' := heard x' r pr v) h same p₁ p₂ p₃ q₂ q₃ q₄ ph bk (fun κ' u => dn ⟨κ', u⟩) (lk r r.list) q₆
        (L.seat.trans q₆) rfl L.rooted.cons dg own rfl rfl fun y u => ⟨(gd y u).1, (gd y u).2.2⟩
      refine sim_pure (y := y) ?_ ?_ now
      · split
        · rename_i u; exact (dn ⟨_, u⟩).elim
        · exact lefts_then _ l
      rw [m₂, PMF.pure_map, PMF.pure_bind, play_rest (z := z) (z' := (w', z.2)) (by exact if_neg (lt_irrefl _)) Tg (by simp only [countsOf]; omega), PMF.pure_bind]
      exact congrArg (fun u => PMF.pure ((_, B.set i n u made), _)) (if_neg (lt_irrefl _))
  rw [e₄]
  have dr : Draws x' ↔ x.transcript.past.length = 1 ∧ i ∈ b.t.rounders ∧ b.t.attempts ≠ 0 := by rw [Draws, len, xt, L.seat, q₆]
  by_cases d : x.transcript.past.length = 1 ∧ i ∈ b.t.rounders ∧ b.t.attempts ≠ 0
  swap
  · rw [if_neg (mt dr.1 d), pure_bind] at m
    simp only [if_neg d]
    have := at' x'.own.2 (by rw [m]; exact fun _ => id)
    rw [m]; refine sim_coins fun _ => ?_
    rwa [show x.own.dither = x'.own.2 by rw [L.own]; rfl]
  rw [if_pos (dr.2 d)] at m
  have home : G.roundingRow (G.committee i) = (MoulinMajority.took x' r).transcript.task.roundingRow := by
    have : i ∈ b.t.parties := (mem_sort (· ≤ ·)).1 (List.mem_of_mem_take (List.mem_toFinset.1 d.2.1))
    rw [show (MoulinMajority.took x' r).transcript.task = b.t from xt, Task.roundingRow, (mem_filter.1 (p₂.1 this)).2]
  have m' : fixed (ora g) (MoulinMajority.answer Task.plan μ₀ (.reply b.batch.no r pr) z.1 z.2) = (each 64 fun _ => dither (G.roundingRow (G.committee i))).bind
      fun v => fixed (ora g) (z.1.settle μ₀ b.batch.no (heard x' r pr (nth v)) (κ r r.list) z.2) := by rw [m, home]; rfl
  simp only [if_pos d]
  intro F F' u
  rw [m', PMF.map_bind, PMF.bind_bind, PMF.bind_bind, avg_bind, avg_bind]
  refine le_of_eq_of_le (avg_each (fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) i fun v => avg (Lf (nth v)) F) (avg_le_avg fun v hv => ?_)
  have := at' (nth v) (fun y my => by rw [m']; exact (PMF.mem_support_bind_iff ..).2 ⟨v, hv, my⟩) F F' u
  rw [PMF.bind_bind] at this; exact this
end MoulinMajority.Sessions
