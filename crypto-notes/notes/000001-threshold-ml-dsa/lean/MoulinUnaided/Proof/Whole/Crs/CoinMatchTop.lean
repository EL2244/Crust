import MoulinUnaided.Proof.Whole.Crs.CoinMatch
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (Bound Reply piece)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Store)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α γ : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {K : Taking F α} {ρ : Moulin.Engine.Rules G}
  {k : Supply D G} {u : Book G (Slot G)} {w w' : Moulin.Engine.World G} {t : (up K k).σ} {B : Blocks} {n : ℕ} {S T : Coins G}

theorem drawn_grows {p r} (h : r ∈ (drawn p T).support) : r.2 p = some r.1 ∧ ∀ q v, T q = some v → r.2 q = some v := by
  unfold drawn tab at h
  cases e : T p with
  | some v => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨e, fun _ _ => id⟩
  | none =>
    rw [e] at h
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine ⟨by simp, fun q v' a => ?_⟩
    have : q ≠ p := fun z => by rw [z, e] at a; cases a
    simpa [this] using a
theorem asked_some {p r} (h : r ∈ (asked p (S, T)).support) : r.2.1 = S ∧ (∀ v, S p = some v → r.1 = v) ∧
    (S p = none → r.2.2 p = some r.1) ∧ ∀ q v, T q = some v → r.2.2 q = some v := by
  unfold asked at h
  cases e : S p with
  | some v => simp only [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, fun _ q => Option.some.inj q, nofun, fun _ _ => id⟩
  | none =>
    simp only [e] at h
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact ⟨rfl, nofun, fun _ => (drawn_grows ha).1, (drawn_grows ha).2⟩
theorem run_name (g : Moulin.Engine.Coin) (z : Ground K k) : run K ρ k (.base (.inr (some g))) z = .pure (some none, z.1, (z.2.1.1, some g), z.2.2) := by
  rw [run, answer_base, Moulin.Engine.answer, if_pos (by exact rfl), Moulin.Engine.Toss.lawU_upper]
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem run_named {c a kk r held off g} (ha : w'.runs[c]? = some a) (hw : a.wait = some (some .four, kk)) (hr : w'.Admits c a (some .four) r)
    (hn : w'.fours.lookup a.dg.near = none) (ht : t.1.2 = some g) :
    run K ρ k (.reply c r held off) (w', t) = run K ρ k (.reply c r held off) (w'.withFour a.dg g, t) := by
  rw [run, run, answer_reply _ _ _ r held off ha hw, answer_reply (w := w'.withFour a.dg g) _ _ _ r held off ha hw, if_pos hr,
    if_pos (by exact hr), Moulin.Engine.World.fourFor, Moulin.Engine.World.fourFor, if_pos rfl, if_pos rfl, Moulin.Engine.Early.four_withFour, Moulin.Engine.Early.four_of_none hn, Moulin.Engine.lawU_bind,
    Moulin.Engine.lawU_bind, Moulin.Engine.lawU_map, Moulin.Engine.lawU_pure, Moulin.Engine.Toss.lawU_upper]
  obtain ⟨⟨s, o⟩, T⟩ := t
  cases ht
  exact congrArg (fun p => PMF.map _ (PMF.bind p _)) ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))
variable {Φ : γ → Book G (Slot G) → RealAt K k → ℝ≥0∞} {Ψ : γ → Book G (Slot G) → IdealAt K k → ℝ≥0∞}
  (E : Below name K ρ k Φ Ψ) (one : ∀ y u z, Φ y u z ≤ 1)
include E one
theorem go_le {c r held off} (f : Moulin.Engine.Seen G × List ℕ → γ) (hb : w.bare = w'.bare) (h : Fit name ρ k u w' n S T)
    (A : Moulin.Engine.Alike (F := coordinator (Named F D)) w w' (.reply c r held off)) :
    val (hR name K ρ k) (fun z => Φ (f z.1) z.2) (call (Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
      (fun z => ((y, z.1), z.2)) <$> opens c u) (((w, t), B), (n, S), T) ≤
    avg (run K ρ k (.reply c r held off) (w', t)) (fun y => val (hI name K ρ k) (fun z => Ψ (f (y.1, z.1)) z.2) (opens c u)
      ((y.2, B), S, T)) + left ρ n := by
  refine (val_bind ..).trans_le ((val_call (hR name K ρ k) (.move (.reply c r held off)) _ _).trans_le ((avg_map ..).trans_le ?_))
  simp only [val_map]
  refine run_le h.tidy hb (by nofun) A fun y W t w₁ o b _ => ?_
  have b' (v) : w₁.bare = (W v).bare := b.trans (o.bare ..)
  rcases o.kind with q | ⟨c', _, _, _, j, d, e, s, ex, tags, hj, he, new⟩
  · exact le_flat fun v => quiet_le E (fun l => f (y, l)) (b' v) (h.moved o nofun v) ((q v).2 _ _ _ _ rfl)
  · cases ex
    exact toss_le E one (fun l => f (y, l)) h (((o.level nofun (0, 0, 1)).head ..).1 (Chain.head_seen (tags _).2)) b'
      (fun v => h.moved o nofun v) tags hj he new
omit E one in
theorem go_ideal {c r held off} (g : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G) → IdealAt K k → ℝ≥0∞) (z : Ground K k) :
    val (hI name K ρ k) g (call (Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
      (fun z => ((y, z.1), z.2)) <$> opens c u) ((z, B), S, T) =
    avg (run K ρ k (.reply c r held off) z) fun y => val (hI name K ρ k) (fun z => g ((y.1, z.1), z.2)) (opens c u) ((y.2, B), S, T) := by
  refine (val_bind ..).trans ((val_call (hI name K ρ k) (.move (.reply c r held off)) _ _).trans ((avg_map ..).trans ?_))
  simp only [val_map]; rfl
omit E one
variable {gate : ℕ → ℕ} {μ : Drawing} (hG : G.Ok) (hk : ∀ i, Bound (k.1.ring i))
include hG hk
theorem step_le (x : Moulin.Engine.Act (upper F)) {Φ : Reply x → Book G (Slot G) → RealAt K k → ℝ≥0∞} {Ψ : Reply x → Book G (Slot G) → IdealAt K k → ℝ≥0∞}
    (E : Below name K ρ k Φ Ψ) (one : ∀ y u z, Φ y u z ≤ 1) (hb : w.bare = w'.bare) (h : Fit name ρ k u w' n S T) :
    val (hR name K ρ k) (fun z => Φ z.1 z.2) (layer D name gate ρ.nb μ x u) (((w, t), B), (n, S), T) ≤
      val (hI name K ρ k) (fun z => Ψ z.1 z.2) (layer D name gate ρ.nb μ x u) (((w', t), B), S, T) + left ρ n := by
  have l1 (g) : val (hR name K ρ k) g look (((w, t), B), (n, S), T) = g (seenOf w') (((w, t), B), (n, S), T) := by
    rw [look_real, seen_eq hb]
  have audit (c) {γ : Type} {Φ : γ → Book G (Slot G) → RealAt K k → ℝ≥0∞} {Ψ : γ → Book G (Slot G) → IdealAt K k → ℝ≥0∞}
      (E : Below name K ρ k Φ Ψ) (f : Option (Moulin.Engine.FirstDraws G) → γ) :
      val (hR name K ρ k) (fun z => Φ z.1 z.2) ((fun y => (f y, u)) <$> call (Tell.move (.audit c))) (((w, t), B), (n, S), T) ≤
      val (hI name K ρ k) (fun z => Ψ z.1 z.2) ((fun y => (f y, u)) <$> call (Tell.move (.audit c))) (((w', t), B), S, T) + left ρ n := by
    rw [val_map, val_map, val_call (hR name K ρ k) (.move (.audit c)), val_call (hI name K ρ k) (.move (.audit c))]
    simp only [realH, idealH, step, avg_map]
    refine run_le h.tidy hb (by nofun) (by trivial) fun r W t w₁ o b _ => le_flat fun v => ?_
    exact E _ _ _ _ _ _ _ _ _ (b.trans (o.bare ..)) (h.moved o nofun v)
  rcases x with ((y | s) | ⟨j, a⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  · rw [layer, val_map, val_map, val_call (hR name K ρ k) (.move (.base (y, none))), val_call (hI name K ρ k) (.move (.base (y, none)))]
    simp only [realH, idealH, step, avg_map]
    refine run_le h.tidy hb (by nofun) (by trivial) fun r W t w₁ o b _ => le_flat fun v => ?_
    exact E _ _ _ _ _ _ _ _ _ (b.trans (o.bare ..)) (h.moved o nofun v)
  · rw [layer, val_map, val_map, val_call (hR name K ρ k) (.block s), val_call (hI name K ρ k) (.block s)]
    simp only [realH, idealH, avg_map]
    exact add_avg _ fun r _ => E _ _ _ _ _ _ _ _ _ hb h
  · simp only [layer]
    split
    · simp only [val_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
    next h0 =>
    split
    swap
    · simp only [val_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
    next s hs =>
    simp only [val_bind, l1, look_ideal]
    rw [val_call (hR name K ρ k) (.start j _ s), val_call (hI name K ρ k) (.start j _ s)]
    simp only [realH, idealH, step, avg_map]
    refine run_le h.tidy hb (by nofun) (by trivial) fun y W t w₁ o b did => le_flat fun v => ?_
    obtain e | ⟨hy, tidy, began⟩ := Chain.Tame.start h.tidy (did nofun v)
    · rw [show y = none from (Prod.mk.inj e).1]
      simp only [val_pure]
      exact E _ _ _ _ _ _ _ _ _ (b.trans (o.bare ..)) (by rw [show W v = w' from (Prod.mk.inj e).2]; exact h)
    obtain ⟨y', rfl⟩ := Option.isSome_iff_exists.1 hy
    obtain q | ⟨_, _, _, _, _, _, _, _, ex, -⟩ := o.kind
    swap; · cases ex
    obtain ⟨⟨l, hl, hn⟩, -⟩ := q v
    simp only [val_bind, val_call (hR name K ρ k) (.ring _), val_call (hI name K ρ k) (.ring _), realH, idealH, avg_pure,
      val_sample, val_pure, show (seenOf w').length = w'.runs.length from List.length_map _]
    exact add_avg _ fun a _ => E _ _ _ _ _ _ _ _ _ (b.trans (o.bare ..)) (h.begun tidy began hl hn (o.fours v) hs (by cases s <;> rfl) Iff.rfl
      (fun q => h0 (.inr (.inr q))) (not_le.1 fun q => h0 (.inr (.inl q))) a _)
  · exact audit c E (·, [])
  · simp only [layer, val_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
  · simp only [layer, val_bind, l1, look_ideal]
    split
    swap
    · simp only [val_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
    next j d e hs =>
    split
    swap
    · simp only [val_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
    next r _ =>
    simp only [val_bind, val_pure]
    rw [val_call (hR name K ρ k) (.move (.pass c (v, r.name))), val_call (hI name K ρ k) (.move (.pass c (v, r.name)))]
    simp only [realH, idealH, step, avg_map, seen_eq hb]
    split
    swap
    · simp only [avg_pure]; exact E _ _ _ _ _ _ _ _ _ hb h
    refine run_le h.tidy hb (by nofun) (by trivial) fun y W t w₁ o b did => le_flat fun v => E _ _ _ _ _ _ _ _ _ (b.trans (o.bare ..)) ?_
    split
    exacts [(h.passed hs (Chain.moves_gate (did nofun v) ‹_› hs)).moved o nofun v, h.moved o nofun v]
  · have go {u : Book G (Slot G)} {w t T} (hb : w.bare = w'.bare) (h : Fit name ρ k u w' n S T)
        (A : Moulin.Engine.Alike (F := coordinator (Named F D)) w w' (.reply c r held off)) :=
      (go_le (t := t) (B := B) E one id hb h A).trans_eq (congrArg (· + _) (go_ideal (fun z => Ψ z.1 z.2) (w', t)).symm)
    have drop := audit c E fun _ => ((none, []) : Moulin.Engine.Seen G × List ℕ)
    have calm (q : ∀ j d e, (seenOf w')[c]? = some (j, d, some e) → e ≠ .four ∧ j ∉ d.1.old) :
        Moulin.Engine.Alike (F := coordinator (Named F D)) w w' (.reply c r held off) := fun a ha e kk hw _ => by
      have ha' : w'.runs[c]? = some a := Moulin.Engine.World.runs_eq hb ▸ ha
      have hs := seen_of ha'
      rw [hw] at hs
      obtain ⟨_, -, hW, -⟩ := h.tidy.waits a (List.mem_of_getElem? ha') e kk hw
      exact ⟨fun z => absurd rfl (q _ _ _ (z ▸ hs)).1, .inl (hW.ignores fun ⟨o, e', z, _⟩ => (q _ _ e' (z ▸ hs)).2 o)⟩
    simp only [layer, val_bind, l1, look_ideal]
    split
    swap
    · next hs => exact go hb h (calm fun j d e q => (hs _ _ _ q).elim)
    next j d e hs =>
    split
    · exact drop
    rcases e with _ | e
    · exact go hb h (calm fun _ _ e' q => by cases hs.symm.trans q)
    dsimp only
    split
    swap
    · exact drop
    next ring hring =>
    obtain ⟨ring', _, hr', -, -, -, two, four⟩ := h.rings c j d.1 (Chain.head_seen hs)
    cases hring.symm.trans hr'
    obtain ⟨a, ha, rfl, rfl, ew⟩ := seen_some hs
    obtain ⟨⟨e', kk⟩, hw, ew'⟩ := Option.bind_eq_some_iff.1 ew
    obtain rfl : e' = some e := ew'
    obtain ⟨_, -, hW, -⟩ := h.tidy.waits a (List.mem_of_getElem? ha) _ kk hw
    by_cases hp : u.notes.Passes (if e = .four then ring.four else ring.two) a.party e a.dg r
    swap
    · simp only [if_neg hp]; exact drop
    simp only [if_pos hp]
    by_cases hu : e = .four ∨ a.party ∈ a.dg.1.old
    swap
    · simp only [if_neg hu]
      exact go hb h (calm fun _ _ e' q => by cases hs.symm.trans q; exact not_or.1 hu)
    simp only [if_pos hu, val_bind]
    rw [val_call (hR name K ρ k) (.ask _), val_call (hI name K ρ k) (.ask _)]
    simp only [realH, idealH, boxer, avg_map]
    refine add_avg _ fun b hb' => ?_
    obtain ⟨v, S', T'⟩ := b
    obtain ⟨rfl, b1, b2, b3⟩ := asked_some hb'
    rw [val_call (hR name K ρ k) (.fix e a.dg v), val_call (hI name K ρ k) (.fix e a.dg v)]
    have same {a' : Moulin.Engine.Run G} {w : Moulin.Engine.World G} (hb : w.bare = w'.bare) (q : a' ∈ w.runs[c]?) : a' = a :=
      Option.some.inj ((Option.mem_def.1 q).symm.trans (Moulin.Engine.World.runs_eq hb ▸ ha))
    by_cases h4 : e = .four
    · subst h4
      rw [if_pos rfl, four] at hp
      obtain ⟨full, pt⟩ := four_point (name := name) hk hp
      obtain ⟨P, -, sets⟩ := h.sets
      have hv : T' (spotFour name k u a.dg.near) = some v := pt ▸ b2 (Option.eq_none_iff_forall_ne_some.2 fun _ q => (sets _ _ q).2 rfl)
      simp only [realH, idealH, if_true, avg_pure, reduceCtorEq, if_false]
      rw [run_name, PMF.pure_map, avg_pure]
      refine (val_bind ..).symm.trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_bind ..)))
      have hb1 : (w.fix .four a.dg v).bare = w'.bare := Moulin.Engine.World.bare_fix.trans hb
      have alike {w' : Moulin.Engine.World G} (q : w'.Admits c a (some .four) r → w'.fours.lookup a.dg.near = some v.2)
          (hb1 : (w.fix .four a.dg v).bare = w'.bare) :
          Moulin.Engine.Alike (F := coordinator (Named F D)) (w.fix .four a.dg v) w' (.reply c r held off) := fun a' ha' e' k' hw' ad => by
        obtain rfl := same (Moulin.Engine.World.bare_fix.trans hb) ha'
        cases hw.symm.trans hw'
        exact ⟨fun _ => ⟨v.2, by simp [Moulin.Engine.World.fix], q ((Moulin.Engine.World.admits_congr hb1).1 ad)⟩,
          .inl (hW.ignores fun ⟨_, e, z, p⟩ => by cases z; exact Moulin.Engine.not_tossed_four p)⟩
      by_cases ad : w'.Admits c a (some .four) r ∧ w'.fours.lookup a.dg.near = none
      · have T1 : (w'.withFour a.dg v.2).Tidy ρ := ⟨h.tidy.ok, ⟨h.tidy.sane.length, h.tidy.sane.seat, h.tidy.sane.cap, h.tidy.sane.nonce,
          h.tidy.sane.kept, h.tidy.sane.passed, h.tidy.sane.tags⟩, h.tidy.waits, h.tidy.late, h.tidy.length, h.tidy.once⟩
        refine (go_le E one id (w' := w'.withFour a.dg v.2) hb1 ((h.table b3).named T1 full hv rfl)
          (alike (fun _ => List.lookup_cons_self) hb1)).trans_eq (congrArg (· + _) ?_)
        rw [go_ideal (fun z => Ψ z.1 z.2), run_named ha hw ad.1 ad.2 rfl]; rfl
      · refine go hb1 (h.table b3) (alike (fun q => ?_) hb1)
        obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 fun z => ad ⟨q, z⟩
        obtain ⟨-, v', q1, q2⟩ := h.fours _ _ hg
        rw [hg, ← q2, Option.some.inj ((b3 _ _ q1).symm.trans hv)]
    · have old := hu.resolve_left h4
      rw [if_neg h4, two] at hp
      obtain ⟨v', q1, q2, q3⟩ := h.point hG hk hs h4 old hp
      obtain rfl := b1 v' q1
      simp only [realH, idealH, if_neg h4, avg_pure]
      refine (val_bind ..).symm.trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_bind ..)))
      refine go (Moulin.Engine.World.bare_fix.trans hb) ?_ fun a' ha' e' k' hw' _ => ?_
      · split
        exacts [(h.table b3).summed (‹e = _› ▸ hs) (‹e = _› ▸ hp) old _, h.table b3]
      · obtain rfl := same (Moulin.Engine.World.bare_fix.trans hb) ha'
        cases hw.symm.trans hw'
        refine ⟨fun z => absurd (Option.some.inj z) h4, .inr ?_⟩
        rw [Option.getD_some, q2, Moulin.Engine.World.coin_fix_self]
        obtain ⟨i, hi, q⟩ := Option.bind_eq_some_iff.1 (Option.eq_some_of_isSome q3)
        have : (w.tag e a'.dg i).isSome := by rw [← Moulin.Engine.World.isSome_tag_bare, hb, Moulin.Engine.World.isSome_tag_bare, q]; rfl
        obtain ⟨τ, this⟩ := Option.isSome_iff_exists.1 this
        simp [hi, this]
  · simp only [layer, val_map, l1, look_ideal]; exact E _ _ _ _ _ _ _ _ _ hb h
  · rw [layer, val_map, val_map, val_call (hR name K ρ k) (.ask p), val_call (hI name K ρ k) (.ask p)]
    simp only [realH, idealH, boxer, avg_map]
    refine add_avg _ fun b hb' => ?_
    obtain ⟨v, S', T'⟩ := b
    obtain ⟨rfl, -, -, b3⟩ := asked_some hb'
    exact E _ _ _ _ _ _ _ _ _ hb (h.table b3)
theorem run_below (A : Prog (Moulin.Engine.Act (upper F)) Reply α) : Below name K ρ k
    (fun (_ : Unit) u => val (hR name K ρ k) (fun r z => Moulin.Engine.Toss.pay (after K k) r.1 z.1.1.2) (A.serve (layer D name gate ρ.nb μ) u))
    fun _ u => val (hI name K ρ k) (fun r z => Moulin.Engine.Toss.pay (after K k) r.1 z.1.1.2) (A.serve (layer D name gate ρ.nb μ) u) := by
  intro _ u w w' t B n S T hb h
  induction A generalizing u w w' t B n S T with
  | ret a => exact (val_ret ..).trans_le (le_of_eq_of_le (by rfl) (le_add_right (val_ret (hI name K ρ k) _ (a, u) _).ge))
  | draw q f ih =>
    exact (val_draw ..).trans_le ((add_avg _ fun b _ => ih b u w w' t B n S T hb h).trans_eq (congrArg (· + _) (val_draw ..).symm))
  | ask x f ih =>
    refine (val_bind' _ _ (layer D name gate ρ.nb μ x u) _ _).trans_le (le_of_le_of_eq ?_
      (congrArg (· + _) (val_bind' _ _ (layer D name gate ρ.nb μ x u) _ _).symm))
    exact step_le hG hk x (Φ := fun y u => val (hR name K ρ k) _ ((f y).serve (layer D name gate ρ.nb μ) u))
      (Ψ := fun y u => val (hI name K ρ k) _ ((f y).serve (layer D name gate ρ.nb μ) u))
      (fun y u w w' t B n S T hb h => ih y u w w' t B n S T hb h) (fun _ _ _ => val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _) hb h
omit hG hk in
theorem supply_bound (hG : G.Ok) (hk : k ∈ (Moulin.Engine.distM 0 (supply D (withTrapdoors D))).support) (i) : Bound (k.1.ring i) := by
  rw [supply, Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at hk
  obtain ⟨x, hx, hk⟩ := hk
  rw [Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at hk
  obtain ⟨s, -, hk⟩ := hk
  rw [Moulin.Engine.lawM_pure, PMF.mem_support_pure_iff] at hk
  subst hk
  exact (stored G D hG).1 x hx i
omit hG hk in
theorem matches' : Matches := fun G F α D name K ρ k gate A hG hρ _ hk => by
  refine (add_avg _ fun y _ => run_below hG (supply_bound hG hk) _ () .empty .empty .empty _ _ 0 _ _ rfl (fit_empty hρ)).trans_eq ?_
  rw [show left ρ 0 = 9 * ρ.nb ^ 2 / 2 ^ 512 by simp only [left, Nat.sub_zero]; congr 1; push_cast; ring]; rfl
end MoulinUnaided.Whole.CrsLayer.Land
