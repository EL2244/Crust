import ExactSeeds.SlotBatch.Proof.Prep.RealDraw
/-! # The functionality of the engine, seen from the simulation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B}
/-- The premises of the claim. -/
structure Given (X : G.Profile) (M : G.Program → G.Matching) (K : Link G Δ) (L : Reading G N) (A : Mat) : Prop where
  (profile : X.Ok M) (sound : B.Sound) (size : B.f = G.f)
  prepares : ∀ x y, X.parse x = some y → Prepares K L A y.prog
/-- A state of the simulation, with the true hidden streams of batches that have gone on. -/
structure St (K : Link G Δ) where
  (book : G.Dg → Option (Page K)) (s : G.Func) (v : G.Dg → Option (Held Δ.rule × (Part → ℕ → Prop))) (γ : G.Dg → G.Stream)
variable {K : Link G Δ} (X : G.Profile) (L : Reading G N) (A : Mat)
def St.set (t : St K) (rid : G.Dg) (y : Page K) : St K := { t with book := update t.book rid (some y) }
/-- The true hidden stream of a page, given its openings. -/
def pageLaw (s : G.Func) (rid : G.Dg) (y : Page K) (R : G.Record) : PMF G.Stream :=
  (after ((y.note K L A s rid).start (heldParts (L.start Δ.rule y.R.req.prog R.car) (L.req y.R.req.prog))) y.o).bind fun w =>
    (Δ.rest (L.req y.R.req.prog)).map (K.build y.R.req.prog (known (s.streams y.R.req.prog rid)) y.ε w.2)
def St.coord (t : St K) (rid : G.Dg) : PMF G.Stream := match t.book rid, t.s.records rid with
  | some y, some R => if y.drawn then PMF.pure (t.γ rid) else pageLaw L A t.s rid y R
  | _, _ => unif G.Stream
/-- The state of the functionality with the hidden streams `hid`. -/
def St.dress (t : St K) (hid : G.Dg → G.Stream) : G.Func :=
  { t.s with hid := hid, records := fun rid => (t.book rid).elim (t.s.records rid) fun y =>
      (t.s.records rid).map fun R => truly y.R R (pick (hid rid) (t.s.streams y.R.req.prog rid)) }
def St.mean (t : St K) (F : G.Func → ℝ≥0∞) : ℝ≥0∞ := Common.mean (Subgaussian.pi (t.coord L A)) fun hid => F (t.dress hid)
structure PageOk (t : St K) (rid : G.Dg) (y : Page K) (R : G.Record) : Prop where
  (x : y.R.x = R.x) (req : y.R.req = R.req) (first : y.R.first = R.first) (las : y.R.las = 0) (joined : R.Joined)
  opened : y.o ∈ (openings B (L.req y.R.req.prog)).support
  fake : ∃ ξ κ, From K L A y.R.req.prog (y.R.hand (pick y.a (t.s.streams y.R.req.prog rid))) y.ε y.o ξ κ
  kept : Kept y.R (pick y.a (t.s.streams y.R.req.prog rid))
  priv : ∀ j, (R.priv j).isSome = (y.R.priv j).isSome
  fresh : y.drawn = false → t.v rid = none ∧ R.first = none ∧ y.mended = false
  live : y.mended = false → ¬ R.spoiled
  passed : y.drawn = true → y.mended = false → y.R.req.prog.span ≤ y.R.stage ∧ ∃ h ξ κ,
    let z := y.note K L A t.s rid
    t.v rid = some (h, z.Gives) ∧
    From K L A y.R.req.prog ((truly y.R R (pick (t.γ rid) (t.s.streams y.R.req.prog rid))).hand
      (pick (t.γ rid) (t.s.streams y.R.req.prog rid))) y.ε y.o ξ κ ∧
    (held A h).cut B z.r z.Gives = (computed (z.run (heldParts (L.start Δ.rule y.R.req.prog R.car) z.r) ξ κ)).cut B z.r z.Gives
  mended : y.mended = true → y.R.priv = R.priv ∧ y.R.car = R.car ∧ t.γ rid = y.a ∧ R.first = none
structure RecOk (t : St K) (rid : G.Dg) (R : G.Record) : Prop where
  (known : t.s.known.isSome) (parse : X.parse R.x = some R.req)
  (car : ∀ s c, R.car s c ∈ (G.kind s).W) (las : ∀ s l, R.las s l ∈ (G.kind s).W)
  (terms : R.terms = fun _ _ => none) (own : R.own = fun _ => none) (stage : R.stage = 0)
  unopened : t.book rid = none → ¬ R.spoiled ∧ R.first = none
  page : ∀ y, t.book rid = some y → PageOk L A t rid y R
structure Inv (t : St K) : Prop where
  salt : ∀ i, t.s.salt i ≠ none → i ∉ G.corrupt ∧ t.s.known.isSome
  record : ∀ rid R, t.s.records rid = some R → RecOk X L A t rid R
  made : ∀ g m k o a v, t.s.made g = some m → m k o = some (a, v) → v ∈ (G.kind k).W
  store : ∀ k l v, t.s.store k l = some v → v.1 ∈ (G.kind k).W
  joining : ∀ i n rid, t.s.stand i n = .joined rid → i ∉ G.corrupt
  going : ∀ i n rid r, t.s.stand i n = .going rid r → i ∉ G.corrupt ∧ ∃ R, t.s.records rid = some R ∧ R.Joined
  went : ∀ i n y, t.s.went i n = some y → Plain y.1
  booked : ∀ rid y, t.book rid = some y → ∃ R, t.s.records rid = some R
  values : ∀ rid, t.book rid = none → t.v rid = none
/-- A page between two calls: its ties hold, or it is mended and cannot pass. -/
def Settled (s : G.Func) (rid : G.Dg) (y : Page K) : Prop :=
  if y.mended then y.R.spoiled ∨ ¬ Ties (y.note K L A s rid) else Ties (y.note K L A s rid) ∧ (y.drawn → y.R.first ≠ none)
/-- All pages but those of names in `S` are settled. -/
def Rests (t : St K) (S : G.Dg → Prop) : Prop := ∀ rid y, ¬ S rid → t.book rid = some y → Settled L A t.s rid y

variable {X L A} {M : G.Program → G.Matching} {t : St K}
theorem pick_pick (a b : G.Stream) (k : G.Sets → G.Stream) : pick a (pick b k) = pick a k := funext fun U => by
  unfold pick; split_ifs <;> rfl
theorem streams_eq {s s' : G.Func} (h : s.known.isSome) (e : s'.known = s.known) (rid : G.Dg) {P : G.Program} :
    s'.streams P rid = pick (s'.hid rid) (s.streams P rid) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  simp only [Setting.Func.streams, e, hk, Option.getD_some, pick_pick]
theorem note_eq {s s' : G.Func} (h : s.known.isSome) (e : s'.known = s.known) (rid : G.Dg) (y : Page K) :
    y.note K L A s' rid = y.note K L A s rid := by rw [Page.note, Page.note, streams_eq h e, known_pick]
theorem RecOk.plain (g : Given X M K L A) {rid R} (h : RecOk X L A t rid R) :
    Prepares K L A R.req.prog ∧ R.req.prog.Shape X := ⟨g.prepares _ _ h.parse, (g.profile.good _ _ h.parse).1.shape⟩
theorem values_hand {S : G.Record} (t) (car : ∀ s c, S.car s c ∈ (G.kind s).W) (las : ∀ s l, S.las s l ∈ (G.kind s).W) :
    S.req.prog.Values (S.hand t) := ⟨fun s c => ⟨car s c, rfl⟩, las⟩
/-- The true hand of a page. -/
theorem page_from (g : Given X M K L A) (h : Inv X L A t) {rid y R} (hy : t.book rid = some y) (hR : t.s.records rid = some R)
    {hid} (hh : hid ∈ (Subgaussian.pi (t.coord L A)).support) : let τ := pick (hid rid) (t.s.streams y.R.req.prog rid)
    (y.drawn = true → hid rid = t.γ rid) ∧ ∃ ξ κ, From K L A y.R.req.prog ((truly y.R R τ).hand τ) y.ε y.o ξ κ := by
  have r := h.record rid R hR
  have p := r.page y hy
  have m := pi_mem hh rid
  simp only [St.coord, hy, hR] at m
  cases d : y.drawn
  · rw [d, if_neg nofun, pageLaw, PMF.mem_support_bind_iff] at m
    obtain ⟨w, hw, m⟩ := m
    obtain ⟨κ, -, m⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    refine ⟨nofun, w.2, κ, values_hand _ r.car r.las, (pick_plus ..).trans (m.symm.trans (by rw [← known_pick (hid rid)]; rfl)), ?_⟩
    have := (after_fits ExactSeeds.SlotBatch.Proof.batchLaw g.sound ((y.note K L A t.s rid).start
      (heldParts (L.start Δ.rule y.R.req.prog R.car) (L.req y.R.req.prog))) p.opened hw).1
    rw [Page.note, ← known_pick (hid rid)] at this
    exact this
  · rw [d, if_pos rfl, PMF.mem_support_pure_iff] at m
    refine ⟨fun _ => m, ?_⟩
    rw [m]
    cases e : y.mended
    · obtain ⟨-, _, ξ, κ, -, a, -⟩ := p.passed d e
      exact ⟨ξ, κ, a⟩
    · obtain ⟨ξ, κ, a⟩ := p.fake
      obtain ⟨-, c, b, -⟩ := p.mended e
      rw [b]
      exact ⟨ξ, κ, values_hand _ r.car r.las, a.2.1, by have := a.2.2; rw [show (y.R.hand _).car = R.car from c] at this; exact this⟩
theorem page_alike (g : Given X M K L A) (h : Inv X L A t) {rid y R} (hy : t.book rid = some y) (hR : t.s.records rid = some R)
    (ok : y.mended = true ∨ Ties (y.note K L A t.s rid)) {hid} (hh : hid ∈ (Subgaussian.pi (t.coord L A)).support) :
    Alike y.R.req.prog ((truly y.R R (pick (hid rid) (t.s.streams y.R.req.prog rid))).hand
      (pick (hid rid) (t.s.streams y.R.req.prog rid))) (y.R.hand (pick y.a (t.s.streams y.R.req.prog rid))) y.R.named y.R.stage := by
  have r := h.record rid R hR
  have p := r.page y hy
  obtain ⟨hp, hs⟩ := p.req ▸ r.plain g
  obtain ⟨d, ξ, κ, a⟩ := page_from g h hy hR hh
  rcases ok with e | e
  · obtain ⟨-, c, b, -⟩ := p.mended e
    have : y.drawn = true := by by_contra n; have := (p.fresh (by simpa using n)).2.2; simp [e] at this
    rw [d this, b]
    have := alike_las hs hp.plain (y.R.hand (pick y.a (t.s.streams y.R.req.prog rid))) R.las y.R.named y.R.stage
    simp only [Setting.Record.hand, truly, ← c] at this ⊢
    exact this
  · obtain ⟨ξ', κ', b⟩ := p.fake
    exact alike_ties g.sound hs hp ((known_pick ..).trans (known_pick ..).symm) a b
      (by rw [Page.note, ← known_pick (hid rid)] at e; exact e)
/-- A change at one name, with the same side of the parties. -/
theorem Inv.at (h : Inv X L A t) {t' : St K} {rid : G.Dg} {y' : Page K} {R' : G.Record} (book : t'.book = update t.book rid (some y'))
    (s : t'.s = t.s.note rid R') (v : ∀ n ≠ rid, t'.v n = t.v n) (γ : ∀ n ≠ rid, t'.γ n = t.γ n) (j : R'.Joined)
    (ok : RecOk X L A t' rid R') : Inv X L A t' := by
  have st : t'.s.streams = t.s.streams := by rw [s]; rfl
  refine ⟨s ▸ h.salt, fun n R e => ?_, s ▸ h.made, s ▸ h.store, s ▸ h.joining, fun i n m r e => ?_, s ▸ h.went,
    fun n y e => ?_, fun n e => ?_⟩
  · by_cases c : n = rid
    · subst c
      obtain rfl : R' = R := by simpa [s, Setting.Func.note] using e
      exact ok
    · have r := h.record n R (by simpa [s, Setting.Func.note, update_of_ne c] using e)
      refine ⟨s ▸ r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage, fun a => r.unopened ?_, fun y a => ?_⟩
      · rwa [book, update_of_ne c] at a
      · have p := r.page y (by rwa [book, update_of_ne c] at a)
        exact ⟨p.x, p.req, p.first, p.las, p.joined, p.opened, st ▸ p.fake, st ▸ p.kept, p.priv, v n c ▸ p.fresh, p.live,
          by simpa only [Page.note, st, v n c, γ n c] using p.passed, γ n c ▸ p.mended⟩
  · obtain ⟨a, R, b, d⟩ := h.going i n m r (s ▸ e :)
    by_cases c : m = rid
    · exact ⟨a, R', by simp [s, Setting.Func.note, c], j⟩
    · exact ⟨a, R, by simpa [s, Setting.Func.note, update_of_ne c] using b, d⟩
  · by_cases c : n = rid
    · exact ⟨R', by simp [s, Setting.Func.note, c]⟩
    · simpa [s, Setting.Func.note, update_of_ne c] using h.booked n y (by rwa [book, update_of_ne c] at e)
  · have c : n ≠ rid := fun c => by simp [book, c] at e
    rw [v n c]; exact h.values n (by rwa [book, update_of_ne c] at e)
theorem note_self {s : G.Func} {rid R} (h : s.records rid = some R) : s.note rid R = s := by
  rw [Setting.Func.note, ← h, update_eq_self]
/-- The law of one stream may be split, if the other names and the dressed states stay. -/
theorem mean_split {β : Type} (rid : G.Dg) (μ : PMF β) (f : β → St K) (F : G.Func → ℝ≥0∞)
    (law : ∀ φ, mean (t.coord L A rid) φ = mean μ fun b => mean ((f b).coord L A rid) φ)
    (rest : ∀ b n, n ≠ rid → (f b).coord L A n = t.coord L A n) (dress : ∀ b ∈ μ.support, (f b).dress = t.dress) :
    t.mean L A F = mean μ fun b => (f b).mean L A F := by
  rw [St.mean, mean_pi_split _ rid μ (fun b => (f b).coord L A rid) law]
  refine mean_congr _ fun b hb => ?_
  rw [St.mean, dress b hb]
  congr 2
  funext n
  by_cases c : n = rid
  exacts [c ▸ update_self .., (update_of_ne c ..).trans (rest b n c).symm]
end ExactSeeds.SlotBatch.Prep.Proof.Sim
