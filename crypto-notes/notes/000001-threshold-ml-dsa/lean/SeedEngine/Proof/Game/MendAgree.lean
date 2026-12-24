import SeedEngine.Proof.Game.Top
import SeedEngine.Proof.Game.MendAgreeFunc
import SeedEngine.Proof.Game.MendAgreeViews
import SeedEngine.Proof.Game.MendAgreeLayer
/-! The promises on the trace of the middle game off clashes, and so of the real world. -/
noncomputable section
namespace SeedEngine.Proof.Agreed
open Common Finset Function Classical Setting Proof.Game
open Proof.Promise (Move reading strip)
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α : Type}

/-! ## Calls on the helper -/

theorem lift_mem {p : Prog G.Hash (Hash.Ans G) α} {Tp : Tape G} {w} (hw : w ∈ (lawWith (tape X) (lift p) Tp).support) :
    (w.1, w.2.tab) ∈ (lawWith (ro (Hash.law G)) p Tp.tab).support := by
  rw [← ToIdeal.low_lift, ← ToIdeal.tape_low (X := X)]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩

theorem inner_move (c : G.Both) (u : Vault G × Tape G) : ∀ r ∈ (Game.inner X M true (.inl c) u).support,
    ∃ T, Move X M u.1.F T c r.1 r.2.1.F := by
  obtain ⟨V, Tp⟩ := u
  intro r hr
  rcases c with c | c
  · by_cases hc : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hc
      rw [← law_usr, run_draw] at hr
      split_ifs at hr with k
      · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨Tp.tab, .draw _ _ k.1 k.2⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨Tp.tab, .noDraw _ k⟩
    · rw [← law_usr, run_usr fun i e => hc ⟨i, e⟩] at hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨_, (Promise.user_step c _ _ _ (lift_mem hw)).1⟩
  · rw [← law_adv, run_adv'] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨_, (Promise.adversary_step c _ _ _ (lift_mem hw)).1⟩

theorem inner_help (c : Help G) (u : Vault G × Tape G) : ∀ r ∈ (Game.inner X M true (.inr c) u).support, r.2.1.F = u.1.F := by
  obtain ⟨V, Tp⟩ := u
  intro r hr
  cases c with
  | sides k =>
    rw [inner_eq, vault₀, lawWith_map, lawWith_call, PMF.map_comp] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl
  | reveal rid S v z ask =>
    rw [← law_help, run_reveal'] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rfl
  | world rid test =>
    rw [inner_eq, vault₀, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl

theorem move_count {s s' : G.Func} {T c a} (m : Move X M s T c a s') (hc : ∀ i, c ≠ .inl (.draw i)) : s'.count = s.count := by
  cases m <;> first | rfl | exact absurd rfl (hc _)

/-- The state `s` follows `s₀` with no draw and no new pass. -/
structure Calm (X : G.Profile) (l : G.Log) (took : G.H → ℕ → List G.Str) (Q : G.Dg → G.Program → G.Dg → G.Replies → Prop)
    (s₀ s : G.Func) : Prop where
  holds : Holds X l s
  ended : Ended X l s took Q
  count : s.count = s₀.count
  back : ∀ i n out, s.stand i n = .passed out → s₀.stand i n = .passed out

theorem quiet_keep {l took Q s₀} {p : Plays G α} (hp : p.Calls loud 0) {u : Vault G × Tape G} (h : Calm X l took Q s₀ u.1.F) :
    ∀ r ∈ (lawWith (Game.inner X M true) p u).support, Calm X l took Q s₀ r.2.1.F := by
  induction p generalizing u with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) h r hr
  | ask c k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih a.1 ((hp.2 a.1).mono (Nat.sub_le ..)) ?_ r hr
    have z : loud c = false := by simpa using hp.1
    rcases c with c | c
    · obtain ⟨T, m⟩ := inner_move c u a ha
      have np : ¬ Passing c := by
        rcases c with c | (_ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _ | _⟩) <;> first | exact id | cases z
      refine ⟨(h.holds.move m).drop ?_, h.ended.move h.holds.inv m np, (move_count m ?_).trans h.count,
        fun i n out e => h.back i n out (passed_back m np e)⟩
      · rintro (⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ | ⟨_, k⟩) <;> cases (Sigma.mk.inj k).1 <;> cases z
      · rintro i rfl; cases z
    · rw [inner_help c u a ha]; exact h

/-! ## The invariant of a trace -/

/-- The table leads to a view with this digest and these replies. -/
def Led (X : G.Profile) (T : Tb G) (rid : G.Dg) (P : G.Program) (g : G.Dg) (e : G.Replies) : Prop :=
  ∃ v, Leads X T P rid v ∧ v.now = g ∧ e = P.replies v.seen

/-- The invariant, for the table `T`. -/
structure Tracks (X : G.Profile) (t : G.Trace) (σ : G.Sim) (s : G.Func) (T : Tb G) : Prop where
  holds : Holds X t.log s
  ended : Ended X t.log s t.taken (Led X T)
  count : ∀ i, s.count i = t.drawn i
  views : Views X σ t.taken

variable {t : G.Trace} {m : Mid G} {Γ : Ghost G}

theorem Tracks.calm {σ s T} (h : Tracks X t σ s T) : Calm X t.log t.taken (Led X T) s s := ⟨h.holds, h.ended, rfl, fun _ _ _ => id⟩

theorem step (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (h : Tracks X t m.1 m.2.1.F m.2.2.tab) (c : G.Call) :
    ∀ r ∈ (mid X M true c m).support, Tracks X (⟨c, r.1⟩ :: t) r.2.1 r.2.2.1.F m.2.2.tab := by
  have quiet : ∀ {β : Type} {p : Plays G (β × G.Sim)} {E : β × G.Sim → Prop}, p.Calls loud 0 → Common.Leaves E p →
      ∀ r ∈ (onInner X M p m.2).support, E (r.1, r.2.1) ∧ Calm X t.log t.taken (Led X m.2.2.tab) m.2.1.F r.2.2.1.F :=
    fun q e r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨lawWith_leaves e _ y hy, quiet_keep q h.calm y hy⟩
  have kept : ∀ {T d a s'}, Move X M m.2.1.F T d a s' → ¬ Passing d →
      Holds X (⟨d, a⟩ :: t.log) s' ∧ Ended X (⟨d, a⟩ :: t.log) s' t.taken (Led X m.2.2.tab) := fun k np =>
    ⟨h.holds.move k, (h.ended.move h.holds.inv k np).mono (List.subset_cons_self ..) (fun _ _ _ _ => rfl) fun _ _ _ _ => id⟩
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨v, k⟩ := quiet (p := (·, m.1) <$> adv (.hash z)) (E := fun r => Views X r.2 t.taken) (.map (hash_quiet z))
      (fun _ => h.views) r hr
    exact ⟨k.holds, k.ended, fun i => (congrFun k.count i).trans (h.count i), v⟩
  | aside i n p y =>
    rw [mid_aside] at hr
    obtain ⟨v, k⟩ := quiet (plain_quiet (simulator_free (.aside i n p y) nofun nofun _)) (Ends.via (aside_views h.views i n p y) _) r hr
    exact ⟨k.holds, k.ended, fun i => (congrFun k.count i).trans (h.count i), v⟩
  | join i n y f =>
    obtain ⟨v, k⟩ := quiet (join_quiet i n y f m.1) (join_views h.views i n y f) r hr
    exact ⟨k.holds, k.ended, fun i => (congrFun k.count i).trans (h.count i), v⟩
  | reply i n e y =>
    obtain ⟨⟨v, live⟩, k⟩ := quiet (reply_quiet i n e y m.1) (reply_views h.views i n e y) r hr
    refine ⟨k.holds, k.ended.mono (List.Subset.refl _) (fun j o out w => ?_) fun _ _ _ _ => id,
      fun i => (congrFun k.count i).trans (h.count i), v⟩
    refine (congrArg (t.taken j o ++ ·) (if_neg ?_)).trans (List.append_nil _)
    rintro ⟨rfl, rfl, ne⟩
    obtain ⟨L, hL⟩ := live ne
    obtain ⟨p, B, T, hh, hB, hT, hc, -⟩ := Reply.live hs hL
    have st := (hs.runAt hh hB hT).state
    rw [hc] at st
    cases st.2.2.symm.trans (k.back _ _ _ w)
  | fix k =>
    rw [mid_fix] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨a, b⟩ := kept (Move.fix (T := m.2.2.tab) fun P => (k P).src) id
    exact ⟨a, b, h.count, h.views⟩
  | store k n v y =>
    rw [mid_usr (d := .store k n v y) (f := id) rfl, law_usr] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨T, k⟩ := inner_move (.inl (.store k n v y)) _ w hw
    exact ⟨(kept k id).1, (kept k id).2, fun i => (congrFun (move_count k nofun) i).trans (h.count i), h.views⟩
  | result i n =>
    rw [mid_usr (d := .result i n) (f := id) rfl, law_usr] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨T, k⟩ := inner_move (.inl (.result i n)) _ w hw
    exact ⟨(kept k id).1, (kept k id).2, fun i => (congrFun (move_count k nofun) i).trans (h.count i), h.views⟩
  | peek i n late =>
    rw [mid_usr (d := .peek i n late) (f := id) rfl, law_usr] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨T, k⟩ := inner_move (.inl (.peek i n late)) _ w hw
    exact ⟨(kept k id).1, (kept k id).2, fun i => (congrFun (move_count k nofun) i).trans (h.count i), h.views⟩
  | draw i =>
    rw [mid_usr (d := .draw i) (f := id) rfl, law_usr] at hr
    obtain ⟨⟨b, V, Tp⟩, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨T, k⟩ := inner_move _ _ _ hw
    have a := (h.holds.move k).drop (by rintro (⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ | ⟨_, k⟩) <;> cases (Sigma.mk.inj k).1)
    have e := h.ended.move h.holds.inv k id
    dsimp only [id] at k a e ⊢
    generalize V.F = F at k a e ⊢
    cases k with
    | noDraw => exact ⟨a, e, h.count, h.views⟩
    | draw =>
      refine ⟨a, e, fun j => ?_, h.views⟩
      by_cases d : i = j
      · subst d; simp [Trace.drawn, h.count]
      · simp [Trace.drawn, d, update_of_ne (Ne.symm d), h.count]
  | start i x priv =>
    rw [mid_start, law_usr] at hr
    obtain ⟨⟨b, V, Tp⟩, hw, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨T, k⟩ := inner_move _ _ _ hw
    have cnt := move_count k nofun
    dsimp only at k hr cnt
    rcases b with _ | ⟨rid, n⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨(h.holds.move k).drop (by rintro (⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ | ⟨_, k⟩) <;> cases k),
        h.ended.move h.holds.inv k id, fun i => (congrFun cnt i).trans (h.count i), h.views⟩
    · obtain ⟨a, e⟩ := kept k id
      have new : n = m.2.1.F.count i ∧ (m.2.1.F.salt i).isSome := by
        generalize V.F = F at k
        generalize z : (some (rid, n) : Both.Ans G (.inl (.start i x priv))) = o at k
        cases k with
        | start _ _ _ y _ _ _ f => exact ⟨(Prod.mk.inj (Option.some.inj z)).2, by rw [f.2.1]; rfl⟩
        | _ => cases z
      obtain ⟨rfl, sl⟩ := new
      obtain ⟨g, sl⟩ := Option.isSome_iff_exists.1 sl
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      have q := quiet_keep (plain_quiet (simulator_free (.started i _ x rid) nofun nofun m.1)) (u := (V, Tp))
        ⟨a, e, rfl, fun _ _ _ => id⟩ y hy
      have v := lawWith_leaves (Ends.via (started_views (M := M) h.views
        (hs.idle _ _ (hs.base.salt i g sl).2.2.2.2.1).1 x rid) _) _ y hy
      rw [h.count i] at q
      exact ⟨q.holds, q.ended, fun j => (congrFun (q.count.trans cnt) j).trans (h.count j), v⟩
  | verdict i n y =>
    have drop : ∀ {T o s'}, Move X M m.2.1.F T (.inr (.judge i n o)) () s' → Holds X t.log s' := fun k =>
      (h.holds.move k).drop (by rintro (⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ | ⟨_, k⟩) <;> cases (Sigma.mk.inj k).1)
    rcases live_or hs i n with ⟨p, B, T, hh, hl, hB, hT⟩ | hn
    · have st := (hs.runAt hh hB hT).state
      rw [hl] at st
      have ends : ∀ σ : G.Sim, σ.runs = put m.1.runs i n .over → Views X σ t.taken := fun _ e =>
        h.views.put e trivial fun _ _ _ => rfl
      by_cases hp : Lets X M m i p T y
      · rw [right_pass hs hh hl hB hT y ok hX hp] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        have k : Ripe X M m Γ i n p B T := ⟨hs, hh, hl, ⟨hp.1, hp.2.2.1⟩, hB, hT⟩
        have so := hp.2.2.2.1
        have hP : B.req.prog = p.P := congrArg (·.prog) k.req
        have sh := (k.good hX).shape
        have mv := Move.pass (X := X) (M := M) (T := m.2.2.tab) i n _ _ p.L.got (namedPts m p T) _ _ B _ st.2.2 hB
          k.run.record.2.2.1 (k.allows ok hX so) (k.first_ok ok hX so)
        have w : Wrote X p.P p.v (t.taken i n) := by have := h.views i n; rwa [hl] at this
        have run (b) : B.run (m.2.1.F.streams B.req.prog p.rid) b = p.P.replies p.v.seen :=
          (Promise.run_indep ok.within (hP ▸ sh) (k.run.joined (.inl (by rw [k.sent]; omega))) ..).trans (k.run_eq ok hX so)
        refine ⟨drop mv, h.ended.pass h.holds.inv mv st.2.2 hB (hP ▸ w.1.trans hp.1) (fun b => Eq.trans ?_ rfl) fun b => ?_,
          h.count, ends _ rfl⟩
        · rw [run, hP]
          exact w.replies fun q => ⟨(sh.places q).1, hp.1 ▸ sh.round_last q⟩
        · rw [run, hP]
          exact ⟨p.v, k.run.leads, rfl, rfl⟩
      · rw [right_fail hs hh hl hT y hp] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        have mv := Move.fail (X := X) (M := M) (T := m.2.2.tab) i n none (.inr ⟨_, _, st.2.2⟩)
        exact ⟨drop mv, h.ended.move h.holds.inv mv id, h.count, ends _ rfl⟩
    · rw [right_idle hn] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨h.holds, h.ended, h.count, h.views⟩

theorem mid_tracks (ok : G.Ok) (hX : X.Ok M) (A : Prog G.Call (Call.Ans G) α) : ∀ r ∈ (runMid X M true (watched A)).support,
    ¬ r.2.2.2.bad → (∃ Γ, Inv X M r.2 Γ none) ∧ Tracks X r.1 r.2.1 r.2.2.1.F r.2.2.2.tab := by
  intro r hr
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  refine lawWith_serve_inv (g := mid X M true) (Inv := fun (t : G.Trace) (m : Mid G) =>
    ¬ m.2.2.bad → (∃ Γ, Inv X M m Γ none) ∧ Tracks X t m.1 m.2.1.F m.2.2.tab) (fun c t m hm r hr hb => ?_) A
    (fun _ => ⟨⟨_, Inv.first ω⟩, holds_first ω.1, ended_first ω.1, fun _ => rfl, fun _ _ => by exact Eq.refl []⟩) y hy
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hw
  obtain ⟨⟨Γ, hs⟩, h⟩ := hm fun b => hb (clash_mid b c w hw)
  have k := step ok hX hs h c w hw
  exact ⟨keeps ok hX hs c w hw hb, k.holds, k.ended.mono (List.Subset.refl _) (fun _ _ _ _ => rfl)
    fun _ _ _ _ ⟨v, a, b⟩ => ⟨v, a.mono (mid_stays c w hw).tape.tab, b⟩, k.count, k.views⟩

/-! ## The points -/

theorem points (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (h : Tracks X t m.1 m.2.1.F m.2.2.tab) {rid}
    (d : rid ∈ (reading m.2.1.F).done) {y} (p : t.log.Names X rid y) {s o u} (hu : y.prog.out s o = some u) (j : G.H) :
    (reading m.2.1.F).pts rid s o j = y.prog.wire u.wire (some j)
      { (reading m.2.1.F).hand rid with car := (reading m.2.1.F).carried y j } ((reading m.2.1.F).run rid) := by
  have sh : ∀ x y, X.parse x = some y → y.prog.Shape X := fun x y e => (hX.good x y e).1.shape
  have I := h.holds.inv
  have E := Promise.explains ok.within sh I h.holds.reads
  obtain ⟨C, c⟩ := id d
  obtain rfl := I.closed_req p c
  obtain ⟨B, hB, rfl, f⟩ := id c
  obtain ⟨⟨g, z⟩, f⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨i, a, pr, -⟩ := (I.sound c).1.2.2
  obtain ⟨-, r2, r3, r4⟩ := Promise.reading_at ok.within sh I c f pr
  obtain ⟨T, hT, N⟩ := hs.name rid B hB
  obtain ⟨v, -, lv, -, now, -, -, -, pts, -⟩ := N.first g z f
  obtain ⟨w, lw, now', run⟩ := (h.ended.name rid _ g z c f).1 a
  obtain rfl : v = w := (Leads.unique hs.tidy N.carries.parse N.carries.parse N.carries.name N.carries.name lv lw
    (now.trans now'.symm)).2.2.2
  have placed := ((sh _ _ N.carries.parse).outputs s o u hu).1
  let D (j : G.H) : G.World :=
    ⟨{ (m.2.1.world rid B).toHand with car := (reading m.2.1.F).carried B.req j }, (m.2.1.streams B.req.prog).2 rid⟩
  have sp : Spread B.req.prog (m.2.1.world rid B) D Set.univ := ⟨N.values, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl,
    fun k c ad e => by
      obtain ⟨d', -, y', u', n', o', -, sl, -, val⟩ := E.carried rid d _ p k c ad e
      have := (E.shares _ d' y' n' k _ u' o').2
      rw [sl, ← val, r2] at this
      simp only [D, Reading.carried, e, Option.map_some, Option.getD_some]
      exact this⟩
  have shares := (wire_shares sp placed (B.req.prog.replies v.seen)).1
  rw [← G.plus.2] at shares
  rw [r4 s o u hu, r2, r3, run]
  refine Eq.trans (congrFun (Points.fill_congr _ _ _ fun l hl => ?_) j)
    (shares.eq_fill ((G.kind s).isSlot _) (Set.subset_univ _) (Set.mem_univ j)).symm
  rw [pts s o u l hu hl]
  have sees : Sees B.req.prog l (T.world (m.1.table B.req.prog) rid 0 l) (D l) :=
    have q := hs.spread_plus ok hX hB hT
    ⟨q.t l hl, q.vals l hl⟩
  refine (sees.near fun k c rd => ?_).wire placed False.elim _
  obtain ⟨ad, e⟩ := Option.isSome_iff_exists.1 rd
  obtain ⟨C', z', i', a', u', c', f', p', o', -⟩ := (I.each _ _ hB).reads k c ad e
  obtain ⟨B', hB', rfl, -⟩ := id c'
  obtain ⟨T', -, N'⟩ := hs.name _ B' hB'
  obtain ⟨_, -, -, -, -, -, -, -, -, -, made, -⟩ := N'.first _ z' f'
  show T.car l k c = (reading m.2.1.F).carried B.req l k c
  rw [(N.source k c rd).2 l hl, (made k _ u' o').1 l hl, Reading.carried, e, Option.map_some, Option.getD_some,
    (Promise.reading_at ok.within sh I c' f' p').2.2.2 k _ u' o', Points.fill_mem ((G.kind k).isSlot _) _ _ hl]

theorem watch_one : Layer.OneForOne fun c (l : G.Trace) => (fun a => (a, (⟨c, a⟩ :: l : G.Trace))) <$> call c :=
  fun c _ => ⟨c, _, rfl, fun _ => rfl, .inl rfl⟩

theorem _root_.SeedEngine.Proof.Game.Agree.agree : SeedEngine.Agree := fun G _ ok X M hX k link one res hl α A N hN => by
  have hW : N.Bound (watched A) := watch_one.bound hN _ _
  have sh : ∀ x y, X.parse x = some y → y.prog.Shape X := fun x y e => (hX.good x y e).1.shape
  have bad := mid_le ok hX (watched A) hl hW (g := fun _ => 0) fun _ => zero_le_one
  rw [mean_const, zero_add] at bad
  rw [ofReal_bound N one]
  refine (toMid ok hX one res _ hW.2.2.2.1 fun _ => ind_le_one _).trans
    ((add_le_add (le_trans (mean_mono _ fun r hr => ?_) bad) le_rfl).trans (le_of_eq (by ring)))
  split_ifs with b
  · exact le_rfl
  · obtain ⟨⟨Γ, hs⟩, h⟩ := mid_tracks ok hX A r hr fun c => b (.inl c)
    exact (ind_neg fun n => n (h.holds.agrees ok.within sh ⟨fun _ _ _ p => h.holds.stored p,
      fun _ d _ p => h.ended.replies ok.within sh h.holds d p, fun _ d _ p _ _ _ hu => points ok hX hs h d p hu⟩)).le

end SeedEngine.Proof.Agreed
