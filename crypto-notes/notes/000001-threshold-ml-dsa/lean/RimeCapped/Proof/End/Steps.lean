import RimeCapped.Proof.End.Flat
import Common.Tools.Encoding
/-! # The steps of the joint host, call by call -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ}

/-- The table holds all inputs of 48 bytes. -/
def Loaded (T : Table) : Prop := ∀ y, y.length = 48 → (T y).isSome
/-- The challenge that the value o gives. -/
def ball (T : Table) (o : Out) : Challenge := sampleInBall ((T (take 48 o)).getD default)
def toss (ρ : Row) (base : Option ρ.Low) (T : Table) : PMF (Option (Out × Challenge)) :=
  (coin (1 / ρ.M)).bind fun β => if base.isSome ∧ β then (unif Out).map fun o => some (o, ball T o) else .pure none
def armOf (ρ : Row) (t : Vec 6 Fq) (x : Option (Out × Challenge)) : Option (Challenge × Vec 6 Fq) :=
  (x.filter (ρ.passes ·.2)).map fun x => (x.2, scale x.2 t)
namespace Joint
variable (u : Joint S)
def meet (y : Bytes) : Joint S := { u with s := { u.s with met := y :: u.s.met } }
def drawn (ℓ : ℕ) (base : Option ρ.Low) (keys : ρ.Keys) (k : ρ.Index) (x : Option (Out × Challenge)) (arm : Option (Challenge × Vec 6 Fq)) :
    Joint S :=
  ⟨{ u.s with attempts := update u.s.attempts u.b.books.att (some ⟨base, keys, k, x, .drawn⟩) }, u.owner,
    { u.b with books := u.b.books.drawn 1, entries := update u.b.entries u.b.books.att (some ⟨ℓ, arm, k, 0, none⟩) }⟩
def stage (j : ℕ) (v : Sim.Attempt ρ) (g : Sim.Stage ρ) (b : Box.State S) : Joint S := ⟨u.s.stage j v g, u.owner, b⟩
def aimed (j : ℕ) (v : Sim.Attempt ρ) (I : Places ρ.m) (mu y : Bytes) : Joint S :=
  ⟨{ u.s.stage j v (.aimed I y) with
    written := v.coin.elim u.s.written fun x => update u.s.written y (some x.1), met := y :: u.s.met, lost := u.s.lost || y ∈ u.s.met,
    aimed := mu :: u.s.aimed }, update u.owner y (some j), u.b⟩
def flagged (j : ℕ) (v : Sim.Attempt ρ) (y : Bytes) : Joint S :=
  ⟨{ u.s.stage j v .flagged with flagged := y :: u.s.flagged }, u.owner, u.b⟩
end Joint

variable (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)
theorem mean_step (c : Core.Call ρ) (φ : c.Reply × Joint S × Table → ℝ≥0∞) : mean (step a img c (u, T)) φ =
    mean (lawWith hro ((Sim.answer a.2 img c u.s).serve (below (Box.answer false S a.2)) u.b) T) fun r =>
      φ (r.1.1.1, ⟨r.1.1.2, mark a.2 c u.s u.owner, r.1.2⟩, r.2) := by
  simp only [step, under, joint, mean_map, mean_lawWith_map]
theorem serve_box (c : Box.Call ρ) (b : Box.State S) :
    (Sim.box c).serve (below (Box.answer false S a.2)) b = sample (Box.answer false S a.2 c b) := serve_call _ _ _
theorem serve_hash' (y : Bytes) (b : Box.State S) :
    (Sim.hash y).serve (below (Box.answer false S a.2)) b = (·, b) <$> call y := serve_call _ _ _
section
variable {α β : Type} (b : Box.State S) (φ : (β × Box.State S) × Table → ℝ≥0∞)
theorem run_box (c : Box.Call ρ) (f : c.Reply → Box.Player ρ β) :
    mean (lawWith hro ((Sim.box c >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (Box.answer false S a.2 c b) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) r.2) T) φ := by
  rw [serve_seq, serve_box, mean_lawWith_sample_seq]
theorem run_hash (y : Bytes) (f : Out → Box.Player ρ β) :
    mean (lawWith hro ((Sim.hash y >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (hro y T) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) b) r.2) φ := by
  rw [serve_seq, serve_hash', mean_lawWith_seq, mean_lawWith_map, lawWith_call]
theorem run_sample (l : PMF α) (f : α → Box.Player ρ β) :
    mean (lawWith hro ((sample l >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean l fun r =>
      mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ := mean_bind _ _ _
end
theorem step_pure {c : Core.Call ρ} {r : c.Reply × Sim.State ρ} (h : Sim.answer a.2 img c u.s = pure r) :
    step a img c (u, T) = .pure (r.1, ⟨r.2, mark a.2 c u.s u.owner, u.b⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_pure, mean_lawWith_pure, mean_pure]
theorem step_box {c : Core.Call ρ} {c' : Box.Call ρ} {f : c'.Reply → c.Reply × Sim.State ρ}
    (h : Sim.answer a.2 img c u.s = f <$> Sim.box c') : step a img c (u, T) =
      (Box.answer false S a.2 c' u.b).map fun r => ((f r.1).1, ⟨(f r.1).2, mark a.2 c u.s u.owner, r.2⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_map, serve_box, mean_lawWith_map, mean_lawWith_sample, mean_map]

theorem step_hash (y : Bytes) : step a img (.hash y) (u, T) =
    (u.s.written y).elim ((hro y T).map fun r => (r.1, u.meet y, r.2)) fun o => .pure (o, u.meet y, T) := ext_mean fun φ => by
  rw [mean_step]
  simp only [Sim.answer, serve_map, serve_read, mean_lawWith_map, readP]
  cases u.s.written y with
  | none => simp only [Option.elim_none, lawWith_call, mean_map]; rfl
  | some o => simp only [Option.elim_some, mean_lawWith_pure, mean_pure]; rfl
theorem step_deal (rest : Vec 6 Fq) : step a img (.deal rest) (u, T) = .pure (if u.s.key.isSome then (none, u, T) else
    (some (img rest), { u with s := { u.s with key := some (img rest, img rest + rest) } }, T)) := by
  rw [step_pure a img u T rfl]; split_ifs <;> rfl
theorem step_books : step a img .books (u, T) = .pure (u.b.books, u, T) := by
  rw [step_box a img u T rfl]; exact PMF.pure_map _ _
theorem step_slot : step a img .slot (u, T) = .pure ((), { u with b := (if u.b.books.MayOpen then
    { u.b with books := u.b.books.opened 1, src := S.opened u.b.books u.b.src } else u.b) }, T) := by
  rw [step_box a img u T rfl]; exact PMF.pure_map _ _
theorem step_close (ℓ : ℕ) : step a img (.close ℓ) (u, T) = .pure ((), { u with b := (if ℓ ∈ u.b.books.slots then
    { u.b with books := u.b.books.closed {ℓ}, src := S.closed ℓ u.b.src } else u.b) }, T) := by
  rw [step_box a img u T rfl]; exact PMF.pure_map _ _
theorem filter_false {α : Type} (x : Option α) : x.filter (fun _ => false) = none := by cases x <;> rfl
theorem box_draw (hp : ∀ c, ρ.passes c → Peak ρ.P c) {ℓ : ℕ} {b : Box.State S} (h : b.books.MayDraw ℓ) (t : Vec 6 Fq)
    (x : Option (Out × Challenge)) : Box.answer false S a.2 (.draw ℓ (armOf ρ t x)) b = (unif ρ.Index).map fun k => (some (some k),
      { b with books := b.books.drawn 1, entries := update b.entries b.books.att (some ⟨ℓ, armOf ρ t x, k, 0, none⟩) }) := by
  have e : ∀ y ∈ armOf ρ t x, Peak ρ.P y.1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hy
    exact hp _ (by simpa using (Option.mem_filter_iff.1 hz).2)
  refine ext_mean fun φ => ?_
  simp only [Box.answer, if_pos (And.intro h e), filter_false, Option.elim_none, mean_map', mean_map]; rfl
theorem step_draw (hp : ∀ c, ρ.passes c → Peak ρ.P c) (hT : Loaded T) (ℓ : ℕ) (base : Option ρ.Low) :
    step a img (.draw ℓ base) (u, T) = u.s.key.elim (.pure (none, u, T)) fun key => if u.b.books.MayDraw ℓ then
      (unif ρ.Keys).bind fun keys => (toss ρ base T).bind fun x => (unif ρ.Index).map fun k : ρ.Index =>
        (some (Row.low k, keys), u.drawn ℓ base keys k x (armOf ρ key.1 x), T) else .pure (none, u, T) := ext_mean fun φ => by
  rw [mean_step]
  obtain ⟨⟨key, s2, s3, s4, s5, s6, s7⟩, g, b⟩ := u
  cases key with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some key =>
    refine (run_box a T _ _ .books _).trans ((mean_pure _ _).trans ?_)
    by_cases h : b.books.MayDraw ℓ
    · simp only [h, not_true, if_false, if_true, Option.elim_some, mean_bind, toss]
      refine (run_sample a T _ _ _ _).trans (mean_congr _ fun keys _ => (run_sample a T _ _ _ _).trans (mean_congr _ fun β _ => ?_))
      split_ifs
      · rw [mean_map]
        refine (run_sample a T _ _ _ _).trans (mean_congr _ fun o _ => (run_hash a T _ _ _ _).trans ?_)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hT (take 48 o) (length_take48 o))
        rw [hro_some hv, mean_pure, show ball T o = sampleInBall v by rw [ball, hv]; rfl]
        refine (run_box a T _ _ (.draw ℓ (armOf ρ key.1 (some (o, sampleInBall v)))) _).trans ?_
        rw [box_draw a hp h, mean_map, mean_map]
        exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
      · rw [mean_pure]
        refine (run_box a T _ _ (.draw ℓ (armOf ρ key.1 none)) _).trans ?_
        rw [box_draw a hp h, mean_map, mean_map]
        exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
    · simp only [h, not_false_iff, if_true, if_false, Option.elim_some, mean_pure]
      exact mean_lawWith_pure _ _ _ _
end RimeCapped.End
