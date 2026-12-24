import ExactSeeds.SlotBatch.Proof.Joined.KeysShape
import Common.Tools.OracleTable
/-! # Many keys: what one call does to the ideal step -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys.Acts
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash user adversary put)
open Prep.Key (generating)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}

/-- The table only gains entries. -/
def Within (T T' : Tape S) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Within.refl (T : Tape S) : Within T T := fun _ _ h => h
theorem within_ro {z : S.E.Hash} {T : Tape S} {r} (hr : r ∈ (ro (Hash.law S.E) z T).support) :
    Within T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, h⟩ := mem_ro _ hr
  refine ⟨fun z' v hv => ?_, by rw [e, update_self]⟩
  rw [e]
  by_cases c : z' = z
  · subst c; rw [update_self, h v hv]
  · rwa [update_of_ne c]
/-- A run stays as it is, moves on under its name, or ends. -/
def Slides (a b : S.E.Stand) : Prop :=
  b = a ∨ ∃ rid, (a = .joined rid ∨ ∃ r, a = .going rid r) ∧ (b = .over ∨ ∃ r, b = .going rid r)
theorem put_self {β : Type} (s : S.E.H → ℕ → β) (i n) (b : β) : put s i n b i n = b := by simp [put]
theorem put_ne {β : Type} (s : S.E.H → ℕ → β) {i n j m} (b : β) (h : ¬ (j = i ∧ m = n)) : put s i n b j m = s j m := by
  unfold put
  by_cases e : j = i
  · subst e; rw [update_self, update_of_ne fun c => h ⟨rfl, c⟩]
  · rw [update_of_ne e]
theorem slides_put (s : S.E.H → ℕ → S.E.Stand) {i n b} (h : Slides (s i n) b) (j m) : Slides (s j m) (put s i n b j m) := by
  by_cases e : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := e; rwa [put_self]
  · exact .inl (put_ne s b e)

/-- The effect of a call that draws no salt, takes no input and reads no result. -/
inductive Act : Desk S × Tape S → Desk S × Tape S → Prop
  | soft {s s' : S.E.Func} {v l T T'} : s'.records = s.records → s'.made = s.made → s'.count = s.count → s'.salt = s.salt →
      (∀ i n, Slides (s.stand i n) (s'.stand i n)) → Within T T' → Act (((s, v), l), T) (((s', v), l), T')
  | draw {s : S.E.Func} {v l T} (rid y) : s.records rid ≠ none → v rid = none →
      Act (((s, v), l), T) (((s, update v rid (some y)), l ++ [rid]), T)
  | spoil {s : S.E.Func} {v l T} (rid) (R : S.E.Record) (y) : s.records rid = some R → R.first = none → (∀ y' ∈ v rid, y = y') →
      Act (((s, v), l), T) (((s.note rid { R with spoiled := True }, update v rid (some y)), l), T)
  | pass {s s' : S.E.Func} {v l T} (i n rid r) (R : S.E.Record) (κ : Rho × Pair) (y : S.E.Outs) (f) (out : S.E.Result) : s.stand i n = .going rid r → s.records rid = some R →
      v rid = some κ → ¬ R.spoiled → S.K.reading.shows R.req.prog out.shown = (κ.1, image (S.K.expandA κ.1) κ.2) →
      ((R.first = none ∧ s.made out.digest = none) ∨ R.first = some (out.digest, y)) →
      s'.records = update s.records rid (some { R with first := some (out.digest, y) }) →
      s'.stand = put s.stand i n (.passed out) → s'.made = update s.made out.digest (some f) → s'.count = s.count →
      s'.salt = s.salt → (∀ k x, (out.held k x).map (·.point) = (R.req.prog.out k x).map fun u =>
        (S.E.kind k).pts.fill ((S.E.kind k).slot u.wire.slot) S.E.plus.1
          (S.K.reading.wire R.req.prog (KeyBatch.sharings κ.2) k x) (y k x) i) →
      Act (((s, v), l), T) (((s', v), l), T)

theorem mem_base {o k} {c : Ask S} {d : Desk S × Tape S} {r} :
    r ∈ (base o k c d).support ↔ ∃ y ∈ (lawWith (ro (Hash.law S.E)) (stepWith o k c d.1) d.2).support, (y.1.1, y.1.2, y.2) = r :=
  PMF.mem_support_map_iff _ _ _
theorem still (d : Desk S × Tape S) : Act d d := .soft rfl rfl rfl rfl (fun _ _ => .inl rfl) (.refl _)

theorem act_judge (i n o) (s : S.E.Func) (v l) (T : Tape S) :
    ∃ s', generating S.π.matching S.K.reading S.K.expandA (.judge i n o) (s, v) = pure ((), s', v) ∧
      Act (((s, v), l), T) (((s', v), l), T) := by
  refine ⟨_, rfl, ?_⟩
  have fail (rid) (h : s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r) :
      Act (((s, v), l), T) ((({ s with stand := put s.stand i n .over }, v), l), T) :=
    .soft rfl rfl rfl rfl (slides_put _ (.inr ⟨rid, h, .inl rfl⟩)) (.refl _)
  dsimp only
  split
  · rename_i rid r d shown y hs
    split
    · rename_i R κ hR hv
      split
      · rename_i ok
        refine .pass i n rid r R κ ((R.first.map (·.2)).getD y) _ ⟨d, shown, _⟩ hs hR hv ok.1 ok.2.1 ?_ rfl rfl rfl rfl rfl
          fun k x => ?_
        · have := ok.2.2
          rcases e : R.first with _ | ⟨g, y'⟩ <;> rw [e] at this
          exacts [.inl ⟨rfl, this⟩, .inr (by obtain rfl : g = d := this; rfl)]
        · simp only [Option.map_map]; rfl
      · exact fail rid (.inr ⟨r, hs⟩)
    · exact fail rid (.inr ⟨r, hs⟩)
  · rename_i rid r hs; exact fail rid (.inr ⟨r, hs⟩)
  · rename_i rid hs; exact fail rid (.inl hs)
  · exact still _

theorem act_ask (c : Prep.Key.Ask S.E) (s : S.E.Func) (v l) (T : Tape S)
    (old : ¬ ∃ rid, c = .draw rid ∧ v rid = none ∧ ∃ R ∈ s.records rid, R.Joined) :
    ∀ y ∈ (lawWith (ro (Hash.law S.E)) (generating S.π.matching S.K.reading S.K.expandA c (s, v)) T).support,
      Act (((s, v), l), T) ((y.1.2, l), y.2) := by
  intro y hy
  cases c with
  | hash z =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hx
    exact .soft rfl rfl rfl rfl (fun _ _ => .inl rfl) (within_ro hx).1
  | fix k => obtain rfl := mem_lawWith_pure.1 hy; exact .soft rfl rfl rfl rfl (fun _ _ => .inl rfl) (.refl _)
  | points | look => obtain rfl := mem_lawWith_pure.1 hy; exact still _
  | go i n =>
    obtain rfl := mem_lawWith_pure.1 hy
    dsimp only
    split
    · rename_i rid hs
      split
      · split
        · exact .soft rfl rfl rfl rfl (slides_put _ (.inr ⟨rid, .inl hs, .inr ⟨_, rfl⟩⟩)) (.refl _)
        · exact still _
      · exact still _
    · exact still _
  | take i n =>
    obtain rfl := mem_lawWith_pure.1 hy
    dsimp only
    split
    · rename_i rid r hs
      exact .soft rfl rfl rfl rfl (slides_put _ (.inr ⟨rid, .inr ⟨r, hs⟩, .inr ⟨_, rfl⟩⟩)) (.refl _)
    · exact still _
  | draw rid =>
    simp only [generating] at hy
    split at hy
    · rename_i j
      obtain ⟨κ, hv⟩ := Option.ne_none_iff_exists'.1 fun e : v rid = none => old ⟨rid, rfl, e, j⟩
      rw [hv] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      rw [← hv, update_eq_self]; exact still _
    · obtain rfl := mem_lawWith_pure.1 hy; exact still _
  | spoil rid =>
    simp only [generating] at hy
    split at hy
    · rename_i R hR
      split at hy
      · rename_i j
        obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
        obtain rfl := mem_lawWith_pure.1 hy
        rcases hv : v rid with _ | κ <;> rw [hv] at hx
        · obtain ⟨a, ha, hx⟩ := mem_lawWith_seq.1 hx
          obtain ⟨b, hb, hx⟩ := mem_lawWith_seq.1 hx
          obtain rfl := mem_lawWith_pure.1 hx
          rw [(mem_lawWith_sample.1 hb).2, (mem_lawWith_sample.1 ha).2]
          exact .spoil rid R _ hR j.2 (by simp [hv])
        · obtain rfl := mem_lawWith_pure.1 hx
          exact .spoil rid R _ hR j.2 (by simp [hv])
      · obtain rfl := mem_lawWith_pure.1 hy; exact still _
    · obtain rfl := mem_lawWith_pure.1 hy; exact still _
  | judge i n o =>
    obtain ⟨s', e, a⟩ := act_judge i n o s v l T
    rw [e] at hy
    obtain rfl := mem_lawWith_pure.1 hy
    exact a

/-- Each quiet call acts in one of the four ways. -/
theorem act_base {o k} {c : Ask S} (q : loud c = false) {d : Desk S × Tape S} : ∀ r ∈ (base o k c d).support, Act d r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_base.1 hr
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  rcases c with c | c
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
    cases c with
    | draw | start | result => simp [loud] at q
    | store | give => obtain rfl := mem_lawWith_pure.1 hx; exact .soft rfl rfl rfl rfl (fun _ _ => .inl rfl) (.refl _)
    | peek => obtain rfl := mem_lawWith_pure.1 hx; exact still _
  · simp only [stepWith] at hy
    split at hy
    · rename_i h
      generalize h.choose_spec = p at hy
      generalize h.choose = rid at p hy
      obtain ⟨rfl, hv, j⟩ := p
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
      simp only [generating, if_pos j] at hx
      obtain ⟨z, hz, hx⟩ := mem_lawWith_seq.1 hx
      obtain rfl := mem_lawWith_pure.1 hx
      have e : z.2 = T := lawWith_inv (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) _ trivial z hz |> fun _ => by
        rcases hw : (if l.length = k then update v rid o else v) rid with _ | κ <;> rw [hw] at hz
        · obtain ⟨a, ha, hz⟩ := mem_lawWith_seq.1 hz
          obtain ⟨b, hb, hz⟩ := mem_lawWith_seq.1 hz
          obtain rfl := mem_lawWith_pure.1 hz
          rw [(mem_lawWith_sample.1 hb).2, (mem_lawWith_sample.1 ha).2]
        · rw [mem_lawWith_pure.1 hz]
      have u : update (if l.length = k then update v rid o else v) rid (some z.1) = update v rid (some z.1) := by
        split <;> simp
      obtain ⟨R, hR, -⟩ := j
      dsimp only
      rw [e, u]
      exact .draw rid _ (by rw [Option.mem_def.1 hR]; simp) hv
    · rename_i h
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
      exact act_ask c s v l T h x hx

theorem base_result {o k} (i n) (d : Desk S × Tape S) : base o k (.inl (.result i n)) d =
    .pure ((match d.1.1.1.stand i n with | .passed out => some out | _ => none), d) := by
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  refine (congrArg (PMF.map _) (lawWith_pure _ _ _)).trans ((PMF.pure_map _ _).trans (congrArg PMF.pure ?_))
  dsimp only
  cases s.stand i n <;> rfl
theorem base_draw {o k} (i) {d : Desk S × Tape S} : ∀ r ∈ (base o k (.inl (.draw i)) d).support, (r.1 = none ∧ r.2 = d) ∨
    ∃ g, r.1 = some g ∧ r.2 = ((({ d.1.1.1 with
      count := update d.1.1.1.count i (d.1.1.1.count i + 1), salt := update d.1.1.1.salt i (some g)
      stood := update d.1.1.1.stood i d.1.1.1.store }, d.1.1.2), d.1.2), d.2) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_base.1 hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
  simp only [user] at hx
  split at hx
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hx
    exact .inr ⟨z.1, rfl, by rw [(mem_lawWith_sample.1 hz).2]⟩
  · obtain rfl := mem_lawWith_pure.1 hx; exact .inl ⟨rfl, rfl⟩
/-- A start is refused, or the party joins the record of its input. -/
theorem base_start {o k} (i x p) {s : S.E.Func} {v l} {T : Tape S} : ∀ r ∈ (base o k (.inl (.start i x p)) (((s, v), l), T)).support,
    (r.1 = none ∧ ∃ T', Within T T' ∧ (r.2 = (((s, v), l), T') ∨ r.2 = ((({ s with salt := update s.salt i none }, v), l), T'))) ∨
    ∃ rid R T', r.1 = some (rid, s.count i) ∧ Within T T' ∧ T' (.name x) = some rid ∧ s.salt i ≠ none ∧ R.x = x ∧
      (s.records rid = some R ∨ (s.records rid = none ∧ S.X.parse x = some R.req ∧ ¬ R.spoiled ∧ R.first = none)) ∧
      r.2 = ((({ s with
        salt := update s.salt i none, records := update s.records rid (some { R with priv := update R.priv i (some p) })
        stand := put s.stand i (s.count i) (.joined rid) }, v), l), T') := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_base.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  simp only [user] at hz
  split at hz
  · obtain rfl := mem_lawWith_pure.1 hz; exact .inl ⟨rfl, T, .refl _, .inl rfl⟩
  rename_i q hq
  split at hz
  swap
  · obtain rfl := mem_lawWith_pure.1 hz; exact .inl ⟨rfl, T, .refl _, .inl rfl⟩
  rename_i fits
  obtain ⟨w, hw, hz⟩ := mem_lawWith_seq.1 hz
  rw [lawWith_call] at hw
  obtain rfl := mem_lawWith_pure.1 hz
  dsimp only
  split
  · rename_i ok
    refine .inr ⟨w.1, _, w.2, rfl, (within_ro hw).1, (within_ro hw).2, by rw [fits.2.1]; simp, ok.1, ?_, rfl⟩
    rcases e : s.records w.1 with _ | R
    exacts [.inr ⟨rfl, hq, id, rfl⟩, .inl rfl]
  · exact .inl ⟨rfl, w.2, (within_ro hw).1, .inr rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Keys.Acts
