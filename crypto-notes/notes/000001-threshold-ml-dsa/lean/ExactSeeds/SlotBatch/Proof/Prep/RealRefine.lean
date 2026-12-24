import ExactSeeds.SlotBatch.Proof.Prep.RealState
import ExactSeeds.SlotBatch.Proof.Prep.Forward
/-! # The simulator opens a page, lets a batch go on, and mends a page -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K}
/-- The answers of the preparation to the simulator. -/
abbrev below' (M : G.Program → G.Matching) (L : Reading G N) (A : Mat) (Δ : Dealing B) :=
  under G.oracle.answer (preparing M L B A Δ.rule)
theorem mean_call {β : Type} (x : Ask G Δ.rule) (k : x.Ans → Acts (G := G) Δ β) (u T) (φ) :
    mean (lawWith (below' M L A Δ) (call (R := Ask.Ans) x >>= k) (u, T)) φ = mean (lawWith G.oracle.answer
      (preparing M L B A Δ.rule x u) T) fun r => mean (lawWith (below' M L A Δ) (k r.1.1) (r.1.2, r.2)) φ := by
  rw [mean_lawWith_seq, lawWith_call]
  exact mean_map ..
theorem mean_call_pure {β : Type} {x : Ask G Δ.rule} (k : x.Ans → Acts (G := G) Δ β) {u a} (T) (φ)
    (h : preparing M L B A Δ.rule x u = pure a) : mean (lawWith (below' M L A Δ) (call (R := Ask.Ans) x >>= k) (u, T)) φ =
      mean (lawWith (below' M L A Δ) (k a.1) (a.2, T)) φ := by rw [mean_call, h, mean_lawWith_pure]
theorem from_pick {S : G.Record} {a k ε o ξ κ} (V : S.req.prog.Values (S.hand (pick a k)))
    (e : a = K.build S.req.prog (known k) ε ξ κ) (h : openedBy ((K.note L A S.req.prog (known k) ε 0 0 o).start
      (heldParts (L.start Δ.rule S.req.prog S.car) (L.req S.req.prog))) ξ = o) :
    From K L A S.req.prog (S.hand (pick a k)) ε o ξ κ := by
  unfold From
  rw [show known (S.hand (pick a k)).t = known k from known_pick ..]
  exact ⟨V, (pick_plus ..).trans e, h⟩
theorem dress_ext {t t' : St K} (s : ∀ r, { t'.s with records := r } = { t.s with records := r })
    (r : ∀ hid, (t'.dress hid).records = (t.dress hid).records) : t'.dress = t.dress := funext fun hid => by
  have := congrArg (fun z : G.Func => { z with hid := hid }) (s (t.dress hid).records)
  rw [← r] at this
  exact this.trans (by rw [r]; rfl)
theorem coord_other {t t' : St K} {rid n : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R')
    (γ : ∀ n ≠ rid, t'.γ n = t.γ n) (c : n ≠ rid) : t'.coord L A n = t.coord L A n := by
  simp only [St.coord, book, s, Setting.Func.note, update_of_ne c, γ n c]; rfl
theorem records_other {t t' : St K} {rid n : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R')
    (c : n ≠ rid) (hid) : (t'.dress hid).records n = (t.dress hid).records n := by
  simp only [St.dress, book, s, Setting.Func.note, update_of_ne c]; rfl

theorem step_open (g : Given X M K L A) (h : Inv X L A t) {rid R} (hb : t.book rid = none) (hR : t.s.records rid = some R)
    (j : R.Joined) (F : G.Func → ℝ≥0∞) : let R₀ : G.Record := { R with car := 0, las := 0, priv := fun j => blank (R.priv j) }
    t.mean L A F = mean (opens K L A (bare t.s) rid R₀) (fun y => (t.set rid y).mean L A F) ∧
    ∀ y ∈ (opens K L A (bare t.s) rid R₀).support, Inv X L A (t.set rid y) ∧ Settled L A t.s rid y := by
  intro R₀
  rw [opens_eq K L A _ rid R₀ g.sound]
  have r := h.record rid R hR
  obtain ⟨hp, hs⟩ := r.plain g
  have kn (P) : known ((bare t.s).streams P rid) = known (t.s.streams P rid) := by rw [streams_eq (s' := bare t.s) r.known rfl, known_pick]
  have shape (y) (hy : y ∈ (opensGiven K L A (bare t.s) rid R₀).support) : y.R = R₀ ∧ y.drawn = false ∧ y.mended = false ∧
      y.o ∈ (openings B (L.req R.req.prog)).support ∧
      ∃ ξ κ, From K L A R.req.prog (R₀.hand (pick y.a (t.s.streams R.req.prog rid))) y.ε y.o ξ κ := by
    simp only [opensGiven, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff, Page.note, kn] at hy
    obtain ⟨o, ho, v, hv, ε, -, ξ, hξ, κ, -, rfl⟩ := hy
    refine ⟨rfl, rfl, rfl, ho, { ξ with mask := v.2.2.2 }, κ,
      from_pick (S := R₀) (values_hand _ (fun _ _ => zero_mem _) fun _ _ => zero_mem _) rfl ?_⟩
    refine (after_fits ExactSeeds.SlotBatch.Proof.batchLaw g.sound ((K.note L A R.req.prog (known (t.s.streams R.req.prog rid)) ε 0 0 o).start
      (heldParts (L.start Δ.rule R.req.prog 0) (L.req R.req.prog))) ho 
      (y := (o.parts B (L.req R.req.prog) v.1 v.2.1 v.2.2.1, { ξ with mask := v.2.2.2 })) ?_).1
    simp only [after, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
    exact ⟨v, hv, ξ, hξ, rfl⟩
  refine ⟨mean_split rid _ _ F (fun φ => ?_) (fun y n c => coord_other rfl (note_self hR).symm (fun _ _ => rfl) c)
    fun y hy => dress_ext (fun _ => rfl) fun hid => funext fun n => ?_, fun y hy => ?_⟩
  · simp only [St.coord, hb, St.set, update_self, hR, opensGiven, mean_bind', mean_pure', Bool.false_eq_true, if_false, pageLaw,
      mean_bind, mean_map, mean_const, Page.note, hp.streams (known (t.s.streams R.req.prog rid))]
    refine Eq.trans (congrArg _ (funext fun ε => ?_)) (mean_comm ..)
    exact mean_after ExactSeeds.SlotBatch.Proof.batchLaw g.sound ((K.note L A R.req.prog (known (t.s.streams R.req.prog rid)) ε 0 0 .blank).start
      (heldParts (L.start Δ.rule R.req.prog R.car) (L.req R.req.prog))) fun _ _ ξ => mean (Δ.rest (L.req R.req.prog)) fun κ =>
        φ (K.build R.req.prog (known (t.s.streams R.req.prog rid)) ε ξ κ)
  · by_cases c : n = rid
    · subst c
      simp only [St.dress, St.set, update_self, hb, hR, Option.elim, Option.map_some, (shape y hy).1, truly, R₀]
      congr 2
      rw [r.terms]
      funext p j
      simp only [reterm, Option.bind_none]
    · exact records_other (t' := t.set rid y) rfl (note_self hR).symm c hid
  · obtain ⟨e, d, m, o, f⟩ := shape y hy
    have u := r.unopened hb
    refine ⟨h.at rfl (note_self hR).symm (fun _ _ => rfl) (fun _ _ => rfl) j ⟨r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage,
      fun a => by simp [St.set] at a, fun y' a => ?_⟩, ?_⟩
    · obtain rfl : y = y' := by simpa [St.set] using a
      refine ⟨by rw [e], by rw [e], by rw [e], by rw [e], j, by rw [e]; exact o, by rw [e]; exact f, ?_, fun i => ?_,
        fun _ => ⟨h.values rid hb, u.2, m⟩, fun _ => u.1, by simp [d], by simp [m]⟩
      · rw [e]; exact ⟨fun p j d c => by simp [R₀, r.terms] at c, fun p v c => by simp [R₀, r.own] at c⟩
      · rw [e]; simp [R₀, blank]
    · rw [Settled, m, if_neg nofun, d]
      refine ⟨fun F z c => ?_, nofun⟩
      have := (hp.rounds.1 F).1
      simp only [Page.note, Link.note, e, R₀, r.stage] at c
      rw [if_neg (by omega)] at c; cases c

section Draw
variable (g : Given X M K L A) (h : Inv X L A t) {rid : G.Dg} {y : Page K} {R : G.Record} (hy : t.book rid = some y)
  (hR : t.s.records rid = some R) (hd : y.drawn = false) {b : G.Func} (hb : b.known = t.s.known)
include g h hy hR hd hb
/-- The batch goes on. The values that it leaves fix the hidden stream. -/
theorem step_go {β : Type} (k : Unit → Acts (G := G) Δ β) (T φ) (F : G.Func → ℝ≥0∞)
    (f : Held Δ.rule → G.Stream → St K) (book : ∀ v a, ∃ y' R', (f v a).book = update t.book rid (some y') ∧ y'.drawn = true ∧
      (f v a).s = t.s.note rid R' ∧ (f v a).γ = update t.γ rid a ∧ (f v a).dress = t.dress)
    (next : let z := y.note K L A t.s rid; let h₀ := L.start Δ.rule y.R.req.prog R.car
      ∀ k' f' g' (ξ : Residues) κ, openedBy (z.start (heldParts h₀ z.r)) ξ = y.o →
      ((∀ F, z.Has F) → partsBy (z.start (heldParts h₀ z.r)) ξ = y.o.parts B z.r k' f' g') →
      let v := put B.slots z.A h₀ z.b z.r k' f' (Δ.known z.pieces).named g'
        (z, ⟨k', f', noncesOf h₀ z.b z.r k' f', g'⟩, { ξ with mask := 0 }, κ) ξ.mask
      mean (lawWith (below' M L A Δ) (k ()) ((t.s, update t.v rid (some (v, z.Gives))), T)) φ =
        (f v (K.build y.R.req.prog (known (t.s.streams y.R.req.prog rid)) y.ε ξ κ)).mean L A F) :
    t.mean L A F = mean (lawWith (below' M L A Δ) (draws K L A b rid y >>= k) ((t.s, t.v), T)) φ := by
  have r := h.record rid R hR
  have p := r.page y hy
  let fix (a : G.Stream) : St K := { t with book := update t.book rid (some { y with drawn := true }), γ := update t.γ rid a }
  have same (v a) : (f v a).mean L A F = (fix a).mean L A F := by
    obtain ⟨y', R', e₁, e₂, e₃, e₄, e₅⟩ := book v a
    have : (fix a).dress = t.dress := dress_ext (fun _ => rfl) fun hid => funext fun n => by
      by_cases c : n = rid
      · simp only [St.dress, fix, c, update_self, hy]; rfl
      · exact records_other (t' := fix a) rfl (note_self hR).symm c hid
    rw [St.mean, St.mean, e₅, this]
    congr 2
    funext n
    by_cases c : n = rid
    · simp only [St.coord, c, e₁, e₃, e₄, fix, Setting.Func.note, update_self, e₂, hR, if_true]
    · rw [coord_other e₁ e₃ (fun n c => by rw [e₄, update_of_ne c]) c,
        coord_other (t' := fix a) rfl (note_self hR).symm (fun n c => update_of_ne c ..) c]
  rw [mean_split rid (pageLaw L A t.s rid y R) fix F (fun φ => ?_)
    (fun a n c => coord_other rfl (note_self hR).symm (fun n c => update_of_ne c ..) c)
    fun a _ => dress_ext (fun _ => rfl) fun hid => funext fun n => ?_]
  · rw [draws, mean_call, note_eq r.known hb]
    simp only [preparing, hR]
    rw [if_pos ⟨p.joined, (p.fresh hd).1, fun i c => g.size ▸ named_range _ i c⟩, mean_lawWith_map, ← p.req, pageLaw, mean_bind]
    simp only [mean_map]
    refine (draw_core g.sound _ T (z := y.note K L A t.s rid) p.opened _ _ _
      (fun ξ κ => (fix (K.build y.R.req.prog (known (t.s.streams y.R.req.prog rid)) y.ε ξ κ)).mean L A F) fun k' f' g' ξ κ ζ a c => ?_).symm
    exact (next k' f' g' _ κ a c).trans (same ..)
  · simp only [St.coord, hy, hR, hd, fix, update_self, if_true, mean_pure, Bool.false_eq_true, if_false]
  · by_cases c : n = rid
    · simp only [St.dress, fix, c, update_self, hy]; rfl
    · exact records_other (t' := fix a) rfl (note_self hR).symm c hid
theorem step_draw {β : Type} (k : Unit → Acts (G := G) Δ β) (T φ) (F : G.Func → ℝ≥0∞) (ties : Ties (y.note K L A t.s rid))
    (late : y.R.req.prog.span ≤ y.R.stage) (next : ∀ t' : St K, Inv X L A t' → t'.s = t.s →
      t'.book = update t.book rid (some { y with drawn := true }) →
      t'.mean L A F = mean (lawWith (below' M L A Δ) (k ()) ((t'.s, t'.v), T)) φ) :
    t.mean L A F = mean (lawWith (below' M L A Δ) (draws K L A b rid y >>= k) ((t.s, t.v), T)) φ := by
  have r := h.record rid R hR
  have p := r.page y hy
  obtain ⟨hp, -⟩ := p.req ▸ r.plain g
  let f (v a) : St K := ⟨update t.book rid (some { y with drawn := true }), t.s,
    update t.v rid (some (v, (y.note K L A t.s rid).Gives)), update t.γ rid a⟩
  refine step_go g h hy hR hd hb k T φ F f (fun v a => ⟨_, R, rfl, rfl, (note_self hR).symm, rfl,
    dress_ext (fun _ => rfl) fun hid => funext fun n => ?_⟩) fun k' f' g' ξ κ a c => (next (f _ _) ?_ rfl rfl).symm
  · by_cases c : n = rid
    · simp only [St.dress, f, c, update_self, hy]; rfl
    · exact records_other (t' := f v a) rfl (note_self hR).symm c hid
  refine h.at rfl (note_self hR).symm (fun n c => update_of_ne c ..) (fun n c => update_of_ne c ..) p.joined
    ⟨r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage, fun a => by simp [f] at a, fun y' e => ?_⟩
  obtain rfl : { y with drawn := true } = y' := by simpa [f] using e
  have all (F) : (y.note K L A t.s rid).Has F := by
    simp [Note.Has, Page.note, Link.note, ((hp.rounds.1 F).2.trans y.R.req.prog.depth_le_span).trans late]
  exact ⟨p.x, p.req, p.first, p.las, p.joined, p.opened, p.fake, p.kept, p.priv, nofun, p.live, fun _ _ => ⟨late, _, ξ, κ,
    update_self rid _ t.v, from_pick (S := truly _ R _) (values_hand _ r.car r.las) (update_self rid _ t.γ) a, cut_eq g.sound rfl (note_fit hp ties).1 (note_fit hp ties).2 all _ κ a (c all)⟩,
    fun m => by simp [(p.fresh hd).2.2] at m⟩
theorem step_mend {β : Type} (k : Page K → Acts (G := G) Δ β) (T φ) (F : G.Func → ℝ≥0∞)
    (next : ∀ (t' : St K) y', Inv X L A t' → t'.s = t.s.note rid { R with spoiled := True } → t'.book = update t.book rid (some y') →
      y'.mended = true → y'.note K L A t.s rid = y.note K L A t.s rid → y'.R.spoiled = y.R.spoiled →
      t'.mean L A F = mean (lawWith (below' M L A Δ) (k y') ((t'.s, t'.v), T)) φ) :
    t.mean L A F = mean (lawWith (below' M L A Δ) (mends K L A b rid y >>= k) ((t.s, t.v), T)) φ := by
  have r := h.record rid R hR
  have p := r.page y hy
  obtain ⟨hp, -⟩ := p.req ▸ r.plain g
  let page (a : G.Stream) : Page K := { y with a := a, drawn := true, mended := true, R := { y.R with
    car := R.car, priv := R.priv, terms := reterm { y.R with car := R.car, priv := R.priv } (pick a (t.s.streams y.R.req.prog rid)) } }
  let f (v a) : St K := ⟨update t.book rid (some (page a)), t.s.note rid { R with spoiled := True },
    update t.v rid (some (v, (y.note K L A t.s rid).Gives)), update t.γ rid a⟩
  have kept (a) : Kept (page a).R (pick a (t.s.streams y.R.req.prog rid)) := by
    refine ⟨fun q j d c => ?_, p.kept.own⟩
    obtain ⟨d', -, c⟩ := Option.bind_eq_some_iff.1 c
    obtain ⟨x, hx, c⟩ := Option.bind_eq_some_iff.1 c
    split_ifs at c with n
    exact ⟨Option.isSome_iff_exists.2 ⟨x, hx⟩, x, 0, n.some, by rw [← Option.some.inj c]; rfl⟩
  rw [mends, bind_assoc]
  refine step_go g h hy hR hd hb _ T φ F f (fun v a => ⟨_, _, rfl, rfl, rfl, rfl,
    dress_ext (fun _ => rfl) fun hid => funext fun n => ?_⟩) fun k' f' g' ξ κ a c => ?_
  · by_cases c : n = rid
    · simp only [St.dress, f, c, update_self, hy, hR, Setting.Func.note, Option.elim, Option.map_some, truly, page]
      congr 2
      funext q j
      unfold reterm
      dsimp only
      cases y.R.terms q j
      · rfl
      cases R.priv j
      · rfl
      by_cases n : Nonempty G.Entry <;> simp only [n, dif_pos, dif_neg, Option.bind_some, Option.bind_none, not_false_eq_true]
      rfl
    · exact records_other (t' := f v a) rfl rfl c hid
  intro v
  rw [bind_assoc, mean_call_pure (a := (some (_, R.car, R.priv), t.s.note rid { R with spoiled := True }, _)) _ _ _ (by
    simp only [preparing, hR, update_self, if_pos (p.fresh hd).2.1, v, put, Page.note, Link.note]; rfl)]
  simp only [pure_bind, streams_eq r.known hb, known_pick, pick_pick]
  refine (next (f v _) (page _) ?_ rfl rfl rfl rfl rfl).symm
  refine h.at rfl rfl (fun n c => update_of_ne c ..) (fun n c => update_of_ne c ..) p.joined
    ⟨r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage, fun a => by simp [f] at a, fun y' e => ?_⟩
  obtain rfl : page _ = y' := by simpa [f] using e
  exact ⟨p.x, p.req, p.first, p.las, p.joined, p.opened,
    ⟨ξ, κ, from_pick (S := (page _).R) (values_hand _ r.car fun _ _ => p.las ▸ zero_mem _) rfl a⟩, kept _,
    fun _ => rfl, nofun, nofun, fun _ => nofun, fun _ => ⟨rfl, rfl, update_self rid _ t.γ, (p.fresh hd).2.1⟩⟩
end Draw
end ExactSeeds.SlotBatch.Prep.Proof.Sim
