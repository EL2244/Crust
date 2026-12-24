import ExactSeeds.SlotBatch.Proof.Joined.MissSent
/-! # The invariant at Join, at a reply and before a pass -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put Others)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ l l' : Low J h} {s : J.E.Sim}

theorem holds_ended {i n i' n' L} (a : Holds (ended s i n) i' n' L) : (i', n') ≠ (i, n) ∧ Holds s i' n' L :=
  a.elim (fun a => (over_runs a (by simp)).imp_right .inl) fun a => (over_runs a (by simp)).imp_right .inr

theorem TopOk.join (ok : TopOk s l) (lo : LowOk l) {i n L T} (a : s.runs i n = .joining L) (eT : s.tracks L.view.rid = some T)
    (all : Others L.req.prog.targets i T.macs) (nice : Nice L.req.prog) : Pending (ended s i n) l i n L T := by
  obtain ⟨k1, ⟨B, b1, b2, b3⟩, k3, k4⟩ := ok.run i n L (.inl a)
  obtain ⟨B', c1, c2, -, c4, -⟩ := ok.track _ T eT
  obtain rfl : B = B' := Option.some.inj (b1.symm.trans c1)
  have nil := ok.joining i n L a
  have len : L.view.len = 0 := by simp [SeedEngine.Setting.View.len, nil]
  refine ⟨k1, ⟨B, b1, b2, b3, fun j hj hc => ?_⟩, k3, k4, fun m L' x e => ?_, eT, .nil nil, fun _ => ⟨?_, by omega⟩,
    fun r d ms x w => ?_, .inl (by have := nice.tied; omega)⟩
  · by_cases e : j = i
    · exact e ▸ b3
    · exact c4 j (all j (mem_erase.2 ⟨e, mem_sdiff.2 ⟨b2 ▸ hj, hc⟩⟩))
  · exact (holds_ended x).1 (by rw [ok.once i m n L' L (holds_ended x).2 (.inl a) e])
  · rw [len]; cases hv : L.view; simp only [hv] at nil c2; simp [SeedEngine.Setting.View.upto, nil, c2]
  · obtain ⟨rid, B₁, ms₁, m1, m2, -, -, m5⟩ := ok.sent r d i x
    obtain ⟨rfl, -⟩ := oneWalk l lo _ _ _ _ _ _ d m1 b1 m2 (b2 ▸ w)
    have := (m5 n L (.inl a) rfl).1
    rw [a] at this; cases this

theorem Followed.then {P v T T' T''} {l'' : Low J h} (f : Followed l₀ l l' P v T T') (sf : Soft l₀ l' l'') (al : Alike T' T'')
    (e : T''.record = T'.record) : Followed l₀ l l'' P v T T'' :=
  ⟨f.moves.trans sf.toMoves, al.macs.trans f.macs, e ▸ f.coin, by rw [al.main, al.doomed]; exact f.main,
    fun rid a => (sf.seen rid).trans (f.other rid a), by rw [al.stage, sf.seen]; exact f.named⟩

theorem namedOf_upto {P : J.E.Program} (nice : Nice P) (v : J.E.View) {k r : ℕ} (hr : r ≤ k) :
    namedOf P (v.upto k) r = namedOf P v r := by
  funext p
  unfold namedOf
  split_ifs with c
  · exact reply_upto v (by rcases (nice.rounds p).2 with e | e <;> omega)
  · rfl

theorem Followed.ext {P v T T'} (f : Followed l₀ l l' P v T T') : Ext T T' := by
  rcases f.main with ⟨a, e⟩ | ⟨-, e, d⟩
  · exact ⟨fun x => (a.1 x).elim, by rw [e, show T.main.len = v.len - 1 by have := a.2.2; omega]; exact a.2.1, f.macs, f.coin⟩
  · exact ⟨fun x => d.2 (.inl x), by rw [e, upto_all le_rfl], f.macs, f.coin⟩

theorem TopOk.follow (ok : TopOk s l) (lo : LowOk l) (lo' : LowOk l') (z : Unset l₀ s) {i n L T T' x}
    (a : s.runs i n = .live L) (eT : s.tracks L.view.rid = some T) (nice : Nice L.req.prog)
    (pv : Path l.T L.req.prog (snoc L.view x)) (f : Followed l₀ l l' L.req.prog (snoc L.view x) T T') :
    let s' := (ended s i n).note L.view.rid T'
    TopOk s' l' ∧ Unset l₀ s' ∧ Pending s' l' i n { L with view := snoc L.view x } T' := by
  intro s'
  obtain ⟨k1, ⟨B, b1, b2, b3⟩, k3, k4⟩ := ok.run i n L (.inr a)
  obtain ⟨v1, -, v3⟩ := ok.live i n L a
  obtain ⟨B', c1, c2, c3, -, c5, -, c7⟩ := ok.track _ T eT
  obtain rfl : B = B' := Option.some.inj (b1.symm.trans c1)
  have hl := snoc_len L.view x
  generalize hv : snoc L.view x = v at *
  have hr : v.rid = L.view.rid := hv ▸ rfl
  have mv := (ok.stop (sim' := ended s i n) rfl rfl rfl rfl).move (sim' := s') lo lo' f.moves z rfl rfl rfl
    (fun rid e => by
      by_cases k : rid = L.view.rid
      · rw [k, track_same]; simp
      · rwa [track_ne _ _ k]) fun rid U e => by
    by_cases k : rid = L.view.rid
    swap
    · rw [track_ne _ _ k] at e
      refine ⟨U, e, .refl U, rfl, fun B₁ hB => ?_⟩
      obtain ⟨B₂, d1, -, d3, -, d5, -, d7⟩ := ok.track rid U e
      obtain rfl : B₂ = B₁ := Option.some.inj (d1.symm.trans hB)
      rw [f.other rid (hr ▸ k)]
      exact ⟨d3.mono f.moves.table, d5, fun nd => ⟨(d7 nd).stage, (d7 nd).named, fun a => a.1⟩⟩
    subst k
    rw [track_same] at e; cases e
    refine ⟨T, eT, f.ext, by rw [f.ext.main]; rfl, fun B₁ hB => ?_⟩
    obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans hB)
    have fn := f.named
    rw [hr] at fn
    rw [b2] at c3 c7 ⊢
    refine ⟨f.main.elim (fun y => y.2 ▸ pv.mono f.moves.table) fun y => y.2.1 ▸ c3.mono f.moves.table, ?_, fun nd => ?_⟩
    · split_ifs at fn
      exacts [by rw [fn.1, fn.2], by rw [fn.1, fn.2, c5]]
    have nd₀ : ¬ T.doomed := fun d => nd (f.ext.doomed d)
    have calm := c7 nd₀
    have st := calm.stage
    rcases f.main with ⟨ah, e⟩ | ⟨-, e, d⟩
    · have e1 := ah.2.2
      have nm : ∀ r ≤ T.main.len, namedOf L.req.prog T.main r = namedOf L.req.prog v r := fun r hr => by
        rw [ah.2.1]; exact namedOf_upto nice v (by omega)
      refine ⟨?_, ?_, fun al => ?_⟩
      · rw [e]; split_ifs at fn <;> omega
      · rw [e]
        split_ifs at fn with c
        · rw [fn.1, fn.2, calm.named, nm _ (by omega)]
          funext p
          unfold namedOf
          dsimp only
          by_cases ht : L.req.prog.target p = none
          · by_cases c1 : L.req.prog.round p = T.stage + 1
            · rw [if_pos ⟨c1, ht⟩, if_pos ⟨c1.le, by omega, ht⟩]
            · rw [if_neg fun x => c1 x.1]
              exact if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨by omega, x.2⟩⟩ rfl rfl
          · simp [ht]
        · rw [fn.1, fn.2, calm.named, nm _ (by omega)]
      · by_contra lt
        obtain ⟨j, hj⟩ := nice.narrow.2
        have e2 : L.req.prog.tied = v.len := by have := al.1; rw [e] at this; omega
        have := al.2 j hj
        rw [key, e, e2, upto_all le_rfl] at this
        obtain ⟨rid, B₁, ms, m1, m2, -, m4, -⟩ := ok.sent _ _ j this
        obtain ⟨rfl, rfl⟩ := oneWalk l lo _ _ _ _ _ _ _ m1 b1 m2 (by rw [b2, ← hr]; exact pv.leads)
        rcases m4 T eT with y | y
        exacts [nd₀ y, by rw [msgs_len] at y; omega]
    · have : v = T.main.upto v.len := by_contra fun y => nd (d.2 (.inr y))
      have := len_le this
      rw [if_neg (by omega)] at fn
      rw [e, fn.1, fn.2]
      exact ⟨st, calm.named, fun al => e ▸ al.1⟩
  refine ⟨mv.1, mv.2, Pending.soft (l := l) ⟨k1, ?_, k3, hr ▸ k4, fun m L' y e => ?_, hr ▸ track_same .., pv, fun nd => ?_,
    fun r d ms y w => ?_, .inr (hr ▸ v1)⟩ (ok.walk i) lo' f.moves⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 v1
    obtain ⟨B₁, d1, d2, -⟩ := lo.page _ y hy
    obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans d1)
    exact ⟨B, hr ▸ b1, b2, b3, d2⟩
  · exact (holds_ended y).1 (by rw [ok.once i m n L' L (holds_ended y).2 (.inr a) (e.trans hr)])
  · obtain ⟨w1, w2⟩ := v3 T eT fun d => nd (f.ext.doomed d)
    refine ⟨?_, fun t => ?_⟩
    · rcases f.main with ⟨-, e⟩ | ⟨-, e, d⟩
      · rw [e]; exact (upto_all le_rfl).symm
      · rw [e]; exact by_contra fun y => nd (d.2 (.inr y))
    · have t' : L.req.prog.tied ≤ L.view.len := by dsimp only at t; omega
      rw [f.ext.key (t'.trans (len_le w1))]; exact w2 t'
  · obtain ⟨rid, B₁, ms₁, m1, m2, -, -, m5⟩ := ok.sent r d i y
    obtain ⟨rfl, rfl⟩ := oneWalk l lo _ _ _ _ _ _ d m1 b1 m2 (by rw [b2, ← hr]; exact w)
    have := (m5 n L (.inr a) rfl).2
    dsimp only; omega

/-- A sound whole view that all honest preparers hold has its offer. -/
theorem TopOk.ready (ok : TopOk s l) (lo : LowOk l) {i n L T} (a : s.runs i n = .live L) (eT : s.tracks L.view.rid = some T)
    (nice : Nice L.req.prog) (len : L.view.len = L.req.prog.last) (all : Others L.req.prog.preparers i (s.told L.view.now))
    (nd : ¬ T.doomed) (val : T.value (.coin false) = L.req.prog.reply L.view.seen (.coin false)) (rid r)
    (st : l.s.stand i n = .going rid r) :
    ∃ y, l.pages rid = some y ∧ l.desk.offers L.view.now = some (offerOf l.s rid y y.R.named y.R.stage) := by
  obtain ⟨-, ⟨B, b1, b2, -⟩, -, k4⟩ := ok.run i n L (.inr a)
  obtain rfl := k4 rid (.inr ⟨r, st⟩)
  obtain ⟨v1, pv, v3⟩ := ok.live i n L a
  obtain ⟨w1, w2⟩ := v3 T eT nd
  obtain ⟨B', c1, -, -, -, c5, -, c7⟩ := ok.track _ T eT
  obtain rfl : B = B' := Option.some.inj (b1.symm.trans c1)
  have calm := c7 nd
  rw [b2] at calm
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 v1
  obtain ⟨B₁, d1, -, d3, -⟩ := lo.page _ y hy
  obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans d1)
  have ti := nice.tied
  have ml := len_le w1
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 (calm.coin.2 ⟨by omega, fun j hj => by
    by_cases e : j = i
    · exact e ▸ w2 (by omega)
    · obtain ⟨rid, B₁, ms, m1, m2, m3⟩ := ok.told _ j (all j (mem_erase.2 ⟨e, mem_sdiff.2
        ⟨nice.narrow.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩⟩))
      obtain ⟨rfl, -⟩ := oneWalk l lo _ _ _ _ _ _ _ m1 b1 m2 (b2 ▸ pv.leads)
      obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans m1)
      exact b2 ▸ (m3 T eT nd).2⟩)
  refine ⟨y, hy, ?_⟩
  have seen : l.seen L.view.rid = (y.R.named, y.R.stage) := by simp [Low.seen, hy]
  have e1 : y.R.stage = L.req.prog.span := by have := calm.stage; rw [seen] at c5; dsimp only at c5; omega
  have e2 : y.R.named = repliesOf L.req.prog (msgs L.view) := by
    have := calm.named
    rw [seen, c5, seen, e1, ← namedOf_upto nice T.main (k := L.view.len) (by omega), ← w1] at this
    rw [← replies_msgs]
    refine this.trans (funext fun p => ?_)
    unfold namedOf
    split_ifs with c
    · rfl
    · rw [SeedEngine.Setting.Program.replies, reply_msgs]
      split_ifs with c0
      · rfl
      · have r1 := nice.rounds p
        obtain ⟨e, m, _, -, -, -, q⟩ := pv (L.req.prog.when (.prog p) - 1) (by omega)
        rw [q, Option.getD_some, SeedEngine.Setting.Program.keep, if_neg]
        exact fun x => c ⟨r1.1, by omega, x.2.2.2 p rfl⟩
  by_contra no
  refine calm.dead (msgs L.view) L.view.now ⟨y, hy, by rw [d3, b2]; exact pv.leads, by rw [d3, b2, msgs_len, len],
    by rw [d3, b2, ← e1, ← e2]; exact no⟩ τ hτ ?_
  obtain ⟨e, m, x, q1, q2, q3, q4⟩ := pv L.req.prog.tied (by omega)
  refine ⟨e, x, m, ?_, q1, ?_, ?_⟩
  · rw [key, ← q2, w1, upto_upto, min_eq_left (by omega)]
  · rw [SeedEngine.Setting.Track.value, hτ, reply_msgs, nice.coin, if_neg (by omega), Nat.add_sub_cancel, q4] at val
    refine Eq.trans ?_ val.symm
    rw [Option.getD_some, SeedEngine.Setting.Program.keep, if_pos ⟨nice.coin, by omega, fun ⟨_, e⟩ => (by cases e), fun _ e => by cases e⟩]
  · have := pv.reaches (r := L.req.prog.tied + 1) (L.view.len - (L.req.prog.tied + 1)) (by omega)
    rwa [← q3, Nat.add_sub_cancel' (by omega), upto_all le_rfl] at this
end ExactSeeds.SlotBatch.Joined.Proof.Miss
