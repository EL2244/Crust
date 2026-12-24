import RobustTables.Proof.Joined.Whole.KeepsBatchMoves

/-! # The first state, the key and the taking of a result keep the invariants -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open Walk Framing Moving
namespace Taking
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {ε : ℝ} {j : p.Party} {b : Name}

theorem kept_first (Z : Setup E J) (a : Under E J) (e : Hid E) : Kept Z a (first J e) {} :=
  ⟨⟨rfl, rfl, nofun, nofun, fun _ _ _ => rfl, fun _ l => (l rfl).elim, fun _ _ l => (l rfl).elim, nofun⟩,
    ⟨rfl, rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => ⟨fun h => (not_nonempty_empty h).elim, fun ⟨_, h⟩ => (h rfl).elim⟩, rfl, rfl, fun h => (h rfl).elim, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ _ => ⟨nofun, nofun⟩⟩,
    ⟨nofun, nofun, nofun, nofun, fun _ _ h => (h rfl).elim, nofun⟩, ⟨fun _ _ h => (h rfl).elim, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, fun _ _ h => (h rfl).elim, nofun⟩⟩

theorem on_key (good : Good Z ε) (rear : RearStays) (ran : RanStays) (k : Kept Z a s L) (named) (trim : ∀ k i l, (named k : Named F.R).gram i l ∈ F.R.up.range) {r}
    (hr : r ∈ (turned Z a (.key named) s.1.1.home s.2).support) : Went Z a s L (.key named) r := by
  rw [mem_lawWith_pure.1 hr]
  have t := k.ties
  have o := k.own
  by_cases c : s.1.1.home.held.desk.book.keyed
  · rw [if_pos c]
    have e : L.after Z.X (.batch (.key named) : Chain.Act E J.R) s.1.1.home.held.desk.book.key = L := by
      have := t.dealt
      cases d : s.1.1.home.held.desk.book.key with
      | none => rfl
      | some v =>
        obtain ⟨_ | m, rest⟩ := L
        · rw [d] at this; cases this.1 rfl
        · rfl
    rw [Went, e]; exact still k
  rw [if_neg c]
  have none' : s.1.1.home.held.desk.book.key = none := by_contra fun d => c (t.keyed d)
  have dealt : L.dealt = none := t.dealt.2 none'
  generalize (if KeyTest Z.key.2 then some Z.key.pub else none) = v
  obtain ⟨L', e, l₁, l₂⟩ : ∃ d, L.after Z.X (.batch (.key named) : Chain.Act E J.R) v = { L with dealt := d } ∧ (d = none ↔ v = none) ∧ ∀ m, d = some m → m = named v := by
    cases v with
    | none => exact ⟨L.dealt, rfl, ⟨fun _ => rfl, fun _ => dealt⟩, fun m c => nomatch dealt.symm.trans c⟩
    | some v => exact ⟨_, rfl, ⟨nofun, nofun⟩, fun m c => by rw [dealt] at c; exact (Option.some.inj c).symm⟩
  simp only [Went, e]
  have g (s' : Inside E J.toJoint) (T : s'.1.1.track = s.1.1.track) (u : s'.2 = s.2) : Grew s L s' { L with dealt := L' } :=
    ⟨fun c => (c dealt).elim, fun _ => ⟨rfl, by rw [u]⟩, fun _ => by rw [T], fun _ _ => by rw [T], fun _ _ _ => rfl⟩
  refine ⟨⟨k.engine, ⟨t.fixed, t.salts, t.runs, t.known, t.offers, t.takers, t.set, t.named, fun _ => trivial, l₁, t.has⟩,
    ⟨fun m c => ?_, o.kept, o.ready, o.passed, o.marks, fun j c hc => said_grow o (g _ rfl rfl) (o.said j c hc)⟩,
    (rear _ _ _ _ _ _ _ Z ε good _ _ _ _ k.rear).2 none' v, ran _ _ _ _ _ _ _ Z ε good a s L _ _ k (g _ rfl rfl) rfl rfl rfl⟩, g _ rfl rfl⟩
  obtain rfl := l₂ m c
  exact ⟨trim v, fun j => by dsimp only; exact update_self ..⟩

/-- The items of a batch are those at its indices. -/
theorem at_iff (good : Good Z ε) {rid} {o : Request F} {t} (h : Z.X.request t = some o) (y : Item) : Y.batch y = Y.lot rid o.crew ↔ ∃ i, Y.At rid o.crew i y := by
  have fits : o.Fits := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
  exact ((good.tied.joined.fine.ok.items _).2 y).symm.trans ((good.tied.joined.names.lots rid o.crew fits.2.1).2 y)
theorem on_collect (good : Good Z ε) (faithful : Faithful) (rear : RearStays) (ran : RanStays) (k : Kept Z a s L) (j n) {r}
    (hr : r ∈ (turned Z a (.collect j n) s.1.1.home s.2).support) : Went Z a s L (.collect j n) r := by
  have no : Went Z a s L (.collect j n) ((False, s.1.1.home), s.2) := by
    simp only [Went, Log.after, if_false]; exact still k
  have t := k.ties
  have o := k.own
  simp only [turned, turn, t.runs] at hr
  cases hd : L.runs j n with
  | none => rw [hd] at hr; rw [mem_lawWith_pure.1 hr]; exact no
  | some d =>
  simp only [hd, Option.map_some, Option.elim_some, Bool.false_eq_true, if_false, pure_bind] at hr
  by_cases c : s.1.1.home.front.stage j (Y.lot d.rid d.order.crew) = .locked ∧ s.1.1.home.under j (Y.lot d.rid d.order.crew) = n
  swap
  · rw [if_neg c] at hr; rw [mem_lawWith_pure.1 hr]; exact no
  rw [if_pos c, lawWith_seq, engine_result, PMF.pure_bind] at hr
  cases ho : s.2.2.out j n with
  | none => rw [ho] at hr; rw [mem_lawWith_pure.1 hr]; exact no
  | some out =>
  rw [ho] at hr
  rw [mem_lawWith_pure.1 hr]
  simp only [Went, Log.after, if_true, hd, Option.elim_some]
  obtain ⟨fix, y, req⟩ := k.engine.asked j n d hd
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (k.engine.sound.out j n out ho).2
  obtain ⟨d', hd', follows⟩ := k.engine.live j n v hv
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  set b := Y.lot d.rid d.order.crew with hb
  have new : L.kept j b = none := by
    by_contra e
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 e
    exact (o.kept j b x e).2.2.2.2.1 c.1
  have away {i b'} (e : L.kept i b' ≠ none) : ¬ (i = j ∧ b' = b) := by rintro ⟨rfl, rfl⟩; exact e new
  set m := learn Y (s.1.1.home.mine j) d.rid d.order.crew (v.result (s.2.2.table v.req.prog) j)
  have mine {i y} (e : ¬ (i = j ∧ Y.batch y = b)) : update s.1.1.home.mine j m i (some y) = s.1.1.home.mine i (some y) := by
    by_cases w : i = j
    · subst w
      rw [update_self]
      exact dif_neg fun z => e ⟨rfl, (at_iff good req y).2 z⟩
    · rw [update_of_ne w]
  have base (i) : update s.1.1.home.mine j m i none = s.1.1.home.mine i none := by
    by_cases w : i = j
    · subst w; rw [update_self]; rfl
    · rw [update_of_ne w]
  have kept (i b') : update L.kept j (update (L.kept j) b (some d)) i b' = if i = j ∧ b' = b then some d else L.kept i b' := both_at ..
  have stage (i b') : (s.1.1.home.front.move j b .ready).stage i b' = if i = j ∧ b' = b then .ready else s.1.1.home.front.stage i b' := both_at ..
  have more {i b'} (e : L.kept i b' ≠ none) : update L.kept j (update (L.kept j) b (some d)) i b' = L.kept i b' := (kept i b').trans (if_neg (away e))
  have g (s' : Inside E J.toJoint) (T : s'.1.1.track = s.1.1.track) (u : s'.2 = s.2) : Grew s L s' { L with kept := update L.kept j (update (L.kept j) b (some d)) } :=
    ⟨fun _ => rfl, fun _ => ⟨rfl, by rw [u]⟩, fun _ => by rw [T], fun _ _ => by rw [T], fun _ _ e => more e⟩
  have lift {i b'} {H : Chain.Hall J.R} (e : L.kept i b' ≠ none) (z : Lifted a s.1.1 L i b') (T : H.track = s.1.1.track) (w : H.home.mine = update s.1.1.home.mine j m) :
      Lifted a H { L with kept := update L.kept j (update (L.kept j) b (some d)) } i b' :=
    lifted_grow z rfl (by rw [T]) rfl fun n hn => by
      rw [w]; refine mine fun x => away e ⟨x.1, .trans ?_ x.2⟩
      obtain ⟨u, hu, x⟩ := List.mem_filterMap.1 hn
      cases u <;> cases x
      exact (((good.tied.joined.fine.ok.items b').2 _).1 hu).symm
  refine ⟨⟨k.engine, ⟨t.fixed, t.salts, t.runs, t.known, t.offers, fun b' => ?_, t.set, t.named, t.keyed, t.dealt, fun i z => ?_⟩,
    ⟨fun x e => ⟨(o.dealt x e).1, fun i => (base i).trans ((o.dealt x e).2 i)⟩, fun i b' x e => ?_, fun i b' e => ?_, fun i b' e => ?_, fun i y e => ?_,
      fun i x hx => said_grow o (g _ rfl rfl) (o.said i x hx)⟩,
    (rear _ _ _ _ _ _ _ Z ε good _ _ _ _ k.rear).1 fun i y e => ⟨mine (away (o.marks i y e).1), base i⟩,
    ran _ _ _ _ _ _ _ Z ε good a s L _ _ k (g _ rfl rfl) rfl rfl rfl⟩, g _ rfl rfl⟩ <;> dsimp only at *
  · by_cases w : b' = b
    · subst w
      rw [update_self]
      exact iff_of_true (insert_nonempty ..) ⟨j, by rw [kept, if_pos ⟨rfl, rfl⟩]; nofun⟩
    · simp only [update_of_ne w, kept, w, and_false, if_false]
      exact t.takers b'
  · have old : z ∈ s.1.1.home.has i → ∃ b' x, update L.kept j (update (L.kept j) b (some d)) i b' = some x ∧ x.order.Makes Y x.rid z := fun h =>
      let ⟨b', x, e, made'⟩ := (t.has i z).1 h; ⟨b', x, (more (e.trans_ne nofun)).trans e, made'⟩
    refine ⟨fun h => ?_, fun ⟨b', x, e, made'⟩ => ?_⟩
    · by_cases w : i = j
      · subst w
        rw [update_self] at h
        exact h.elim old fun made' => ⟨b, d, by rw [kept, if_pos ⟨rfl, rfl⟩], made'⟩
      · exact old (by rwa [update_of_ne w] at h)
    · rw [kept] at e
      split_ifs at e with w
      · cases e; rw [w.1, update_self]; exact .inr made'
      · have := (t.has i z).2 ⟨b', x, e, made'⟩
        by_cases v : i = j
        · subst v; rw [update_self]; exact .inl this
        · rwa [update_of_ne v]
  · rw [kept] at e
    rw [stage]
    split_ifs at e ⊢ with w
    · obtain ⟨rfl, rfl⟩ := w
      cases e
      refine ⟨rfl, ⟨y, req⟩, fix, nofun, nofun, fun z hz => ?_⟩
      have at' := (at_iff good req z).1 hz
      rw [update_self]
      simp only [m, heldOf, learn, dif_pos at', streamsOf, ← follows.prog]
      rw [faithful _ _ _ _ _ _ _ Z ε good d v _ i follows]
      cases z <;> rfl
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := o.kept i b' x e
      exact ⟨c₁, c₂, c₃, c₄, c₅, fun z hz => by rw [mine (hz ▸ w)]; exact c₆ z hz⟩
  · rw [stage] at e
    rw [kept]
    split_ifs at e ⊢
    exacts [nofun, o.ready i b' e]
  · rw [stage] at e
    split_ifs at e
    exact lift (o.ready i b' (.inr e)) (o.passed i b' e) rfl rfl
  · obtain ⟨c₁, c₂⟩ := o.marks i y e
    exact ⟨(more c₁).trans_ne c₁, fun n hn => lift c₁ (c₂ n hn) rfl rfl⟩
end Taking
open Taking

theorem keepsBatch_of (faithful : Faithful) (rear : RearStays) (ran : RanStays) : KeepsBatch := fun p F Y C C' E J _ _ Z ε good => by
  refine ⟨kept_first Z, fun x hx trim a s L k r hr => ?_⟩
  by_cases c : Dropped x
  · cases x with
    | cover n => rw [acted_cover, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨k, grew_refl s L⟩
    | move y => exact (hx y rfl).elim
    | _ => exact c.elim
  rw [acted_batch Z a c] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | hash z => exact on_hash k z hy
  | key named => exact on_key good rear ran k named trim hy
  | fix n marks beside => exact on_fix good ran k n marks beside hy
  | read rid S => exact on_read k rid S hy
  | draw j => exact on_draw good ran k j hy
  | start j t => exact on_start good ran k j t hy
  | post j n z => exact on_post good ran k j n z hy
  | collect j n => exact on_collect good faithful rear ran k j n hy
  | cover n => exact (c trivial).elim
  | move u => exact (hx u rfl).elim

end RobustTables.Whole.Knit.Hop
