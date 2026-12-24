import RobustTools.Proof.BatchToCellsInv
/-! The acts that name streams, draw, start, send and take outputs keep what holds of the box. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open Cells (Agree Local)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {T T₀ : Tape G} {v : G.View} {L : G.Live}
  {B : Bx G} {sim : E.Sim} {real : G.Real} {aux : Aux G} {tb : Tb₁ E} {rid : G.Dg} {P : G.Program} {i j : G.H} {n : ℕ} {V : Set G.View}
  {α : Type} {x : Hy E} {s : LowB E}

variable (X M) in
abbrev ends (p : Prog (AskM E) (AnsM E) α) (s : LowB E) : Set (α × LowB E) := (lawWith (belowB X M true) p s).support
variable (X M) in
structure Pre (T₀ : Tape G) (V : Set G.View) (sim : E.Sim) (s : LowB E) : Prop where
  grows : Grows T₀.tab s.2.1.1.tab
  sane : Sane X M (s.1.1, T₀)
  kept : Kept X T₀.tab sim s.1.1 s.1.2 s.2.2
  copies : sim.base.runs = mirrors s.1.1
  named : ∀ v ∈ V, Named X T₀.tab v
variable (X M) in
def Good (V : Set G.View) (x : Hy E) (s : LowB E) : Prop := ∃ T₀, Pre X M T₀ V x.sim s
variable (X M) in
/-- What an act shows before its look. -/
def After (V : Set G.View) (sim : E.Sim) (s : LowB E) : Prop :=
  Sane X M (s.1.1, s.2.1.1) → Kept X s.2.1.1.tab sim s.1.1 s.1.2 s.2.2 ∧ ∀ v ∈ V, Named X s.2.1.1.tab v

theorem below_pure {c : Plus G} {a s'} (e : plusB (E := E) X M c s.1 = pure (a, s')) :
    lawWith (belowB X M true) (upM c) s = .pure (a, s', s.2) := by rw [below_up, e, lawWith_pure, PMF.pure_map]
theorem fresh_law (y : Lay E) (s : LowB E) : lawWith (belowB X M true) (fresh upM y) s =
    .pure (({ y.1 with base := { y.1.base with runs := mirrors s.1.1 } }, y.2 ∨ ¬ Sane X M (s.1.1, s.2.1.1)), s) := by
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  rw [fresh, lawWith_seq, below_pure (c := .look) rfl, PMF.pure_bind, lawWith_seq, below_up true .clash]
  simp only [plusB, lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith_map, seeTape, lawWith_call, deep, outer, tapeSeen, Lock.beside]
theorem done_ends {p : Prog (AskM E) (AnsM E) (α × E.Sim × Prop)} {r} (hr : r ∈ ends X M (doneH upM x p) s) (ok : ¬ r.1.2.bad) :
    ∃ y ∈ ends X M p s, ¬ y.1.2.2 ∧ r.1.1 = y.1.1 ∧ ∀ V, After X M V y.1.2.1 y.2 → Good X M V r.1.2 r.2 := by
  rw [ends, doneH, mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [lawWith_seq, fresh_law, PMF.pure_bind] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  have sane : Sane X M (y.2.1.1, y.2.2.1.1) := by_contra fun c => ok (.inl (.inr c))
  refine ⟨y, hy, fun c => ok (.inr (.inr c)), rfl, fun V h => ⟨_, .refl _, sane, ?_, rfl, (h sane).2⟩⟩
  have k := (h sane).1
  exact { k with logs := fun rid a b => ⟨(k.logs rid a b).said, (k.logs rid a b).verdict, (k.logs rid a b).log⟩ }

theorem deep_low (p : Prog (Low G) Low.Ans α) (T : Tape G) (tb : Tb₁ E) (B : Bx G) :
    lawWith (deep X true) (p.via low) ((T, tb), B) = (lawWith (tape X) p T).map fun r => (r.1, (r.2, tb), B) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun T => ((T, tb), B)) (fun c T => ?_) p T).symm
  simp only [low, lawWith_call, deep, outer, tapeSeen, Lock.beside, PMF.map_comp]; rfl
theorem below_plain {c : Plus G} (hc : (∃ k, c = .fix k) ∨ (∃ i, c = .draw i) ∨ ∃ i y z, c = .start i y z) {r}
    (hr : r ∈ ends X M (upM c) ((real, aux), (T, tb), B)) :
    (r.1, (r.2.1.1, r.2.2.1.1), r.2.1.2) ∈ (plusReal E.entry X M c ((real, T), aux)).support ∧ r.2.2.2 = B := by
  rw [ends, below_up] at hr
  rcases hc with ⟨k, rfl⟩ | ⟨i, rfl⟩ | ⟨i, y, z, rfl⟩ <;>
  · simp only [plusB, lawWith_map, deep_low, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    simp only [plusReal, realHost, under, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨⟨w, hw, rfl⟩, rfl⟩
theorem below_hashes (p : Prog G.Hash (Setting.Hash.Ans G) α) (s : LowB E) : lawWith (belowB X M true) (p.via fun z => upM (.hash z)) s =
    (lawWith (tape X) (lift p) s.2.1.1).map fun r => (r.1, s.1, (r.2, s.2.1.2), s.2.2) := by
  rw [lift, lawWith_via, lawWith_via]
  refine (lawWith_abs (fun T => (s.1, (T, s.2.1.2), s.2.2)) (fun z T => ?_) p s.2.1.1).symm
  rw [lawWith_call, below_hash]

variable (fine : Fine E X M) (h : Pre X M T₀ V sim ((real, aux), (T, tb), B))
include h

theorem post_fix {k k' r} (hr : r ∈ ends X M (upM (.fix k)) ((real, aux), (T, tb), B)) :
    After X M V { sim with base := { sim.base with known := some (sim.base.known.getD k) }, marks := k' } r.2 := fun _ => by
  obtain ⟨h₁, h₂⟩ := below_plain (.inl ⟨_, rfl⟩) hr
  obtain ⟨a, b, c⟩ := Turns.mem_fix h₁
  dsimp only at a b c
  have k₀ := h.kept.mono h.grows
  rw [a, b, c, h₂]
  refine ⟨{ k₀ with known := by rw [k₀.known], logs := fun rid p q => ?_ }, fun v hv => (h.named v hv).mono h.grows⟩
  have l := k₀.logs rid p q
  cases e : real.known with
  | some a => exact l.frame (fun _ c _ => c) (fun _ c _ => c) rfl (by simp only [k₀.known, e, Option.getD_some]) (fun _ _ _ => .rfl) fun _ => .rfl
  | none =>
    have none (j C) : ¬ St real j C := fun ⟨n, L, a, _⟩ => by
      obtain ⟨_, -, -, -, -, -, c⟩ := h.sane.run a
      simp [e] at c
    refine ⟨l.said, l.verdict, fun t => (l.log t).trans (iff_of_true ?_ ?_)⟩ <;>
      exact ⟨fun j _ _ _ C _ _ c => (none j C c).elim, fun _ _ _ _ _ c => let ⟨j, hj⟩ := c.1; (none j _ (c.2 j hj).1).elim⟩

theorem post_draw {r} (hr : r ∈ ends X M (upM (.draw i)) ((real, aux), (T, tb), B)) : After X M V sim r.2 := fun _ => by
  obtain ⟨h₁, h₂⟩ := below_plain (.inr (.inl ⟨_, rfl⟩)) hr
  obtain ⟨a, -, b, c, d, st⟩ := Turns.mem_draw h₁
  dsimp only at a b c d st
  have k := h.kept.mono h.grows
  rw [c, d, h₂]
  exact ⟨{ k with
    known := b ▸ k.known, las := ⟨st ▸ k.las.1, a ▸ k.las.2⟩
    logs := fun rid p q => (k.logs rid p (by simpa only [NoPass, a] using q)).frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl
      (fun _ _ _ => by simp only [St, a]) fun _ => .rfl }, fun v hv => (h.named v hv).mono h.grows⟩

include fine in
theorem post_start {y priv r} (hr : r ∈ ends X M (upM (.start i y priv)) ((real, aux), (T, tb), B)) :
    After X M (V ∪ {v | ∃ n q rid, r.1 = some (n, q, rid) ∧ v = ⟨rid, []⟩}) sim r.2 := fun sane => by
  obtain ⟨h₁, h₂⟩ := below_plain (.inr (.inr ⟨_, _, _, rfl⟩)) hr
  obtain ⟨g, a, b⟩ := Turns.mem_start h₁
  obtain ⟨o, ⟨real', aux'⟩, ⟨T', tb'⟩, B'⟩ := r
  dsimp only at *
  subst a h₂
  have k := h.kept.mono (h.grows.trans g)
  have old (v) (hv : v ∈ V) := (h.named v hv).mono (h.grows.trans g)
  rcases o with _ | ⟨n, q, rid⟩
  · subst b; exact ⟨k, fun v hv => hv.elim (old v) fun ⟨_, _, _, e, _⟩ => nomatch e⟩
  obtain ⟨rfl, p, nm, salt, L, rfl, vw, las, rfl⟩ := b
  have un := unused_of h.sane salt
  have new : living (put real.runs i (real.count i) (.joining L) i (real.count i)) = some L := by rw [put_is, if_pos ⟨rfl, rfl⟩]; rfl
  have keep {j n L'} (e : living (real.runs j n) = some L') : living (put real.runs i (real.count i) (.joining L) j n) = some L' ∧
      ¬ (j = i ∧ n = real.count i) := by
    have : ¬ (j = i ∧ n = real.count i) := by rintro ⟨rfl, rfl⟩; rw [un] at e; cases e
    exact ⟨by rw [put_is, if_neg this, e], this⟩
  refine ⟨{ k with las := ⟨k.las.1, fun j n L' e => ?_⟩, logs := fun rid' w np => ?_ }, fun v hv => hv.elim (old v) ?_⟩
  · dsimp only at e
    rw [put_is] at e
    split_ifs at e
    · rw [← Option.some.inj e, las, k.las.1]; rfl
    · exact k.las.2 j n L' e
  · have l := k.logs rid' w (noPass_put (by rw [un]; nofun) rfl np)
    have st (j C) (c : ¬ (j = i ∧ C.view.rid = L.view.rid)) :
        St { real with salt := update real.salt i none, runs := put real.runs i (real.count i) (.joining L) } j C ↔ St real j C := by
      refine ⟨fun ⟨n, L', e, b⟩ => ?_, fun ⟨n, L', e, b⟩ => ⟨n, L', (keep e).1, b⟩⟩
      dsimp only at e
      rw [put_is] at e
      split_ifs at e with q
      · exact absurd ⟨q.1, by rw [← b, ← Option.some.inj e]; rfl⟩ c
      · exact ⟨n, L', e, b⟩
    by_cases q : rid' = L.view.rid
    · subst q
      have alone (C) (c : St real i C) (d : C.view.rid = L.view.rid) : False := by
        obtain ⟨n, L', e, rfl⟩ := c
        exact (keep e).2 ⟨rfl, (sane.same_run fine.profile (keep e).1 new d).1⟩
      have none : sim.verdict L.view.rid = none := by_contra fun c => by
        obtain ⟨P, f, ⟨j, hj⟩, full⟩ := l.verdict c
        obtain ⟨⟨n, L', e, b⟩, p', q'⟩ := full j hj
        obtain ⟨_, -, -, -, c₁, c₂, -⟩ := sane.run new
        have : L.req.prog = P := by rw [← p', ← b, sane.same_req new (keep e).1 (by rw [← q', ← b]; rfl)]; rfl
        have := full i (mem_sdiff.2 ⟨by rw [← this, ← (fine.robust _ _ p).2.1]; exact c₂, c₁⟩)
        exact alone _ this.1 this.2.2
      have other {j v z m} (a : (j, v, z, m) ∈ sim.said) (b : v.rid = L.view.rid) : j ≠ i := by
        rintro rfl
        obtain ⟨C, c, d⟩ := l.said _ v z m a b
        exact alone C c d
      refine ⟨fun j v z m a b => ?_, fun c => absurd none c, fun t => (l.log t).trans (and_congr ?_ (by simp [none]))⟩
      · obtain ⟨C, c, d⟩ := l.said j v z m a b
        exact ⟨C, (st j C fun e => other a b e.1).2 c, d⟩
      · exact ⟨fun k j v z m C a b c d => k j v z m C a b ((st j C fun e => other a b e.1).1 c) d,
          fun k j v z m C a b c d => k j v z m C a b ((st j C fun e => other a b e.1).2 c) d⟩
    · exact l.frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl (fun j C c => st j C fun e => q (c.symm.trans e.2)) fun _ => .rfl
  · rintro ⟨_, _, _, e, rfl⟩
    cases e
    exact ⟨y, _, p, nm, .base⟩

omit h in
theorem mem_keep {o} {r} (hr : r ∈ ends X M (keep upM i sim o P) s) : r.2.1 = s.1 ∧ r.2.2.2 = s.2.2 ∧ Grows s.2.1.1.tab r.2.2.1.1.tab ∧
    ((∃ v m z, o = some (v, some m) ∧ r.1 = { sim with said := (i, v, z, m) :: sim.said } ∧ Coined r.2.2.1.1.tab P i (v.len + 1) v.now m z) ∨
      ((∀ v m, o ≠ some (v, some m)) ∧ r.1 = sim)) := by
  rcases o with _ | ⟨v, _ | m⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, .refl _, .inr ⟨nofun, rfl⟩⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, .refl _, .inr ⟨nofun, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  split_ifs at hy with c
  · rw [grow_pure, mem_lawWith_map, below_hashes] at hy
    obtain ⟨_, hw, rfl⟩ := hy
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨a, b, -⟩ := mem_grow_pure hw'
    refine ⟨rfl, rfl, lift_grows hw', .inl ⟨v, m, _, rfl, rfl, ?_⟩⟩
    rw [Coined, if_pos c]
    exact ⟨_, a.congr fun k hk => let ⟨_, _, e⟩ := b k hk; e⟩
  · obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨rfl, rfl, .refl _, .inl ⟨v, m, 0, rfl, rfl, by rw [Coined, if_neg c]⟩⟩

include fine in
/-- A run of the engine has spoken on the view `v`, and the message is kept. -/
theorem post_said (e : living (real.runs i n) = some L) {o L' T₁ B' J} (g : Grows T.tab T₁.tab) (vr : v.rid = L.view.rid)
    (nv : Named X T₁.tab v) (sp : Spoke E T₁.tab B B' L.view.rid { L with view := v } (fun t => (plugR real t).table L.req.prog) i o L') {r}
    (hr : r ∈ ends X M (keep upM i sim (some (v, o)) L.req.prog)
      (({ real with runs := put real.runs i n (.live L'), joined := J }, aux), (T₁, tb), B')) : After X M (insert v V) r.1 r.2 := fun sane => by
  obtain ⟨a, b, g', c⟩ := mem_keep hr
  obtain ⟨sim', ⟨real', aux'⟩, ⟨T', tb'⟩, B''⟩ := r
  dsimp only at *
  cases a
  subst b
  have gr := (h.grows.trans g).trans g'
  have k := h.kept.mono gr
  have named (w) (hw : w ∈ insert v V) : Named X T'.tab w := hw.elim (· ▸ nv.mono g') fun c => (h.named w c).mono gr
  have same : bare L' = bare L ∧ L'.las = L.las := by
    unfold Spoke at sp
    split_ifs at sp
    · obtain ⟨m, z, -, rfl, -⟩ := sp; exact ⟨by simp only [bare, vr], rfl⟩
    · obtain ⟨-, rfl, -⟩ := sp; exact ⟨by simp only [bare, vr], rfl⟩
  have st (j C) := st_put (j := j) (C := C) (real' := { real with runs := put real.runs i n (.live L'), joined := J }) e rfl same.1 rfl
  have np {rid} := noPass_put (rid := rid) (real' := { real with runs := put real.runs i n (.live L'), joined := J })
    (fun _ _ q => by rw [q] at e; cases e) rfl
  have las (j k' L₁) (q : living (put real.runs i n (.live L') j k') = some L₁) : L₁.las = 0 := by
    rw [put_is] at q
    split_ifs at q
    exacts [by rw [← Option.some.inj q, same.2, k.las.2 _ _ _ e], k.las.2 _ _ _ q]
  unfold Spoke at sp
  split_ifs at sp
  · obtain ⟨m, z, rfl, -, co, rd⟩ := sp
    obtain ⟨_, _, z', q, rfl, co'⟩ := c.resolve_right fun c => c.1 _ _ rfl
    cases q
    obtain rfl : z = z' := by
      unfold Coined at co co'
      split_ifs at co co'
      · obtain ⟨_, a⟩ := co; obtain ⟨_, b⟩ := co'; exact ((a.mono g').unique b fun _ _ => rfl).2
      · rw [co, co']
    have fr := k.reads sane.tidy rd (by rw [← vr]; exact (nv.mono g').both)
    refine ⟨{ k with fair := fr.1, owned := fr.2, cur := rd.cur ▸ k.cur, las := ⟨k.las.1, las⟩, logs := fun rid w p => ?_ }, named⟩
    have l := k.logs rid w (np p)
    by_cases q : rid = L.view.rid
    · subst q
      obtain ⟨_, -, -, -, -, -, kn⟩ := h.sane.run e
      refine ⟨fun j v' z' m' a b => ?_, fun a => by simpa only [Full, st] using l.verdict a, fun t => ?_⟩
      · rcases List.mem_cons.1 a with a | a
        · cases a; exact ⟨_, (st _ _).2 ⟨n, L, e, rfl⟩, rfl⟩
        · simpa only [st] using l.said j v' z' m' a b
      · rw [rd.log, l.log]
        beta_reduce
        rw [table_eq (real := real) k.known kn]
        simp only [Says, Full, st, List.mem_cons]
        refine ⟨fun a => ⟨fun j v' z' m' C b c d f => b.elim (fun b => ?_) fun b => a.1.1 j v' z' m' C b c d f, a.1.2⟩,
          fun a => ⟨⟨fun j v' z' m' C b => a.1 j v' z' m' C (.inr b), a.2⟩, a.1 i v z m (bare L) (.inl rfl) vr ⟨n, L, e, rfl⟩ rfl⟩⟩
        cases b
        rw [d.one fine.profile h.sane e f]
        exact a.2
    · exact l.frame (fun y a b => (List.mem_cons.1 a).resolve_left fun c => q (by rw [← b, c]; exact vr)) (fun _ a _ => .tail _ a) rfl rfl
        (fun _ _ _ => st _ _) fun t => by rw [rd.other _ q]
  · obtain ⟨rfl, -, rfl⟩ := sp
    obtain ⟨-, rfl⟩ := c.resolve_left fun ⟨_, _, _, c, _⟩ => nomatch c
    refine ⟨{ k with las := ⟨k.las.1, las⟩, logs := fun rid w p => ?_ }, named⟩
    exact (k.logs rid w (np p)).frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl (fun _ _ _ => st _ _) fun _ => .rfl

end RobustTools.Proof.Batch.Boxed
