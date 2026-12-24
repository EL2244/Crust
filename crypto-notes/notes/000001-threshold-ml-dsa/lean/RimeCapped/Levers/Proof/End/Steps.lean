import RimeCapped.Levers.Proof.End.Flat
import RimeCapped.Levers.Proof.End.Seek
/-! # The steps of the joint host, call by call -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some below serve_hash Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ}

/-- What the steps ask of a row. -/
structure Tidy (ρ : Row) : Prop where
  peak : ∀ c, ρ.Fits c → Peak ρ.P (c - ρ.fixed)
  moves : ∀ I a, Injective (ρ.moves I a)
theorem Tidy.inj (h : Tidy ρ) (I : ρ.Places) (a : Vec 6 ℤ) : Injective (candidate I a) := fun _ _ e => by
  unfold candidate at e; exact h.moves I a (add_left_cancel e)
def toss (ρ : Row) (base : Option (Core.Base ρ)) (T : Table) : PMF (Option (Out × Challenge)) :=
  (coin (ρ.g / ρ.k / ρ.M)).bind fun β => if base.isSome ∧ β then tries (seekLaw ρ (ball T)) (2 ^ 19) else .pure none
def armOf (ρ : Row) (t : Vec 6 Fq) (x : Option (Out × Challenge)) : Option (Challenge × Vec 6 Fq) :=
  x.map fun x => (x.2 - ρ.fixed, scale (x.2 - ρ.fixed) t)
/-- The rank, the stage and the written value that Reveal gives, from the challenges cs, the number i and the uniform rank n. -/
def sow (arm : Option (Out × Challenge)) (aim : Core.Aim ρ) (I : ρ.Places) (a : Vec 6 ℤ) (cs : Fin ρ.G → Challenge) (i : Fin ρ.g) (n : Fin ρ.k) :
    Fin ρ.k × Sim.Stage ρ × Option (Bytes × Out) :=
  let p := Sim.plant arm cs i
  let cs := p.elim cs fun p => update cs p.1 p.2.2
  let hit := p.bind fun p => Sim.ranked cs (aim.rate I a cs) p.1
  (hit.getD n, (picked aim.rate aim.mu I a cs (hit.getD n)).elim .done fun v => .aimed I v.1 v.2 hit.isSome,
    p.map fun p => (aim.mu ++ w1Encode (candidate I a p.1), p.2.1))
namespace Joint
variable (u : Joint S)
def meet (y : Bytes) : Joint S := { u with s := { u.s with met := y :: u.s.met } }
def drawn (ℓ : ℕ) (base : Option (Core.Base ρ)) (keys : ρ.Keys) (k : ρ.Index) (x : Option (Out × Challenge)) (arm : Option (Challenge × Vec 6 Fq)) :
    Joint S :=
  ⟨{ u.s with attempts := update u.s.attempts u.b.books.att (some ⟨base, keys, k, x, .drawn⟩) }, u.owner,
    { u.b with books := u.b.books.drawn 1, entries := update u.b.entries u.b.books.att (some ⟨ℓ, arm, k, 0, none⟩) }⟩
def stage (j : ℕ) (v : Sim.Attempt ρ) (g : Sim.Stage ρ) (b : Box.State S) : Joint S := ⟨u.s.stage j v g, u.owner, b⟩
def lose (j : ℕ) (v : Sim.Attempt ρ) : Joint S := ⟨{ u.s.stage j v .done with lost := true }, u.owner, u.b⟩
def aimed (j : ℕ) (v : Sim.Attempt ρ) (g : Sim.Stage ρ) (p : Option (Bytes × Out)) (mu : Bytes) (y : Fin ρ.G → Bytes) : Joint S :=
  ⟨{ u.s.stage j v g with
    written := p.elim u.s.written fun p => update u.s.written p.1 (some p.2), met := List.ofFn y ++ u.s.met, aimed := mu :: u.s.aimed },
    claim u.owner y j, u.b⟩
def flagged (j : ℕ) (v : Sim.Attempt ρ) (y : Bytes) : Joint S :=
  ⟨{ u.s.stage j v .flagged with flagged := y :: u.s.flagged }, u.owner, u.b⟩
end Joint
theorem mem_tries {ch : Out → Challenge} : ∀ n, ∀ x ∈ (tries (seekLaw ρ ch) n).support, ∀ y ∈ x, ρ.Fits y.2
  | 0, x, hx, y, hy => by rw [(PMF.mem_support_pure_iff ..).1 hx] at hy; cases hy
  | n + 1, x, hx, y, hy => by
    obtain ⟨z, hz, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    split_ifs at hx with c
    · rw [(PMF.mem_support_pure_iff ..).1 hx] at hy; cases hy; exact c
    · exact mem_tries n x hx y hy

variable (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)
theorem mean_step (c : Core.Call ρ) (φ : c.Reply × Joint S × Table → ℝ≥0∞) : mean (step a img c (u, T)) φ =
    mean (lawWith hro ((Sim.answer img c u.s).serve (below (Box.answer false S a.2)) u.b) T) fun r =>
      φ (r.1.1.1, ⟨r.1.1.2, mark c u.s u.owner, r.1.2⟩, r.2) := by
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
attribute [local irreducible] sampleInBall in
theorem run_seek (hT : Loaded T) (f : Option (Out × Challenge) → Box.Player ρ β) (n : ℕ) :
    mean (lawWith hro ((firstSome (Sim.seek ρ) n >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (tries (seekLaw ρ (ball T)) n) fun r =>
      mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ := by
  induction n with
  | zero => exact (mean_pure _ fun r => mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ).symm
  | succ n ih =>
    simp only [firstSome, Sim.seek, bind_assoc, pure_bind, tries, mean_bind', seekLaw, mean_map]
    refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun o => (run_hash a T _ _ _ _).trans ?_))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hT (take 48 o) (length_take48 o))
    rw [hro_some hv, mean_pure, show ball T o = sampleInBall v by rw [ball, hv, Option.getD_some]]
    dsimp only
    split_ifs
    · rw [Option.elim_some, Option.elim_some, pure_bind, mean_pure']
    · exact ih
attribute [local irreducible] candidate sampleInBall in
theorem run_challenges (hm : Tidy ρ) (hT : Loaded T) {mu : Bytes} (h64 : mu.length = 64) (I : ρ.Places) (x : Vec 6 ℤ)
    (new : ∀ m, T (mu ++ w1Encode (candidate I x m)) = none) (f : (Fin ρ.G → Challenge) → Box.Player ρ β) :
    mean (lawWith hro ((challenges Sim.hash mu I x >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (unif (Fin ρ.G → Out)) fun os =>
      mean (lawWith hro ((f (ball T ∘ os)).serve (below (Box.answer false S a.2)) b) (fill T (fun m => mu ++ w1Encode (candidate I x m)) os)) φ := by
  have e : challenges (Sim.hash (ρ := ρ)) mu I x = (challenges call mu I x : P _).via Sim.hash := by
    simp only [challenges, via_each, via_map, challengeOf, via_bind, via_call, via_pure]
  rw [serve_seq, e, serve_hash _ _ _ call (serve_hash' a), via_self, mean_lawWith_seq, mean_lawWith_map, challenges]
  exact mean_each mu (candidate I x) h64 (hm.inj I x) T hT new fun r =>
    mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) b) r.2) φ
end
theorem step_pure {c : Core.Call ρ} {r : c.Reply × Sim.State ρ} (h : Sim.answer img c u.s = pure r) :
    step a img c (u, T) = .pure (r.1, ⟨r.2, mark c u.s u.owner, u.b⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_pure, mean_lawWith_pure, mean_pure]
theorem step_box {c : Core.Call ρ} {c' : Box.Call ρ} {f : c'.Reply → c.Reply × Sim.State ρ}
    (h : Sim.answer img c u.s = f <$> Sim.box c') : step a img c (u, T) =
      (Box.answer false S a.2 c' u.b).map fun r => ((f r.1).1, ⟨(f r.1).2, mark c u.s u.owner, r.2⟩, T) :=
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
theorem box_draw (hp : Tidy ρ) {ℓ : ℕ} {b : Box.State S} (h : b.books.MayDraw ℓ) (t : Vec 6 Fq)
    {x : Option (Out × Challenge)} (hx : ∀ y ∈ x, ρ.Fits y.2) : Box.answer false S a.2 (.draw ℓ (armOf ρ t x)) b = (unif ρ.Index).map fun k => (some (some k),
      { b with books := b.books.drawn 1, entries := update b.entries b.books.att (some ⟨ℓ, armOf ρ t x, k, 0, none⟩) }) := by
  have e : ∀ y ∈ armOf ρ t x, Peak ρ.P y.1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hy
    exact hp.peak _ (hx z hz)
  refine ext_mean fun φ => ?_
  simp only [Box.answer, if_pos (And.intro h e), RimeCapped.End.filter_false, Option.elim_none, mean_map', mean_map]; rfl
theorem step_draw (hp : Tidy ρ) (hT : Loaded T) (ℓ : ℕ) (base : Option (Core.Base ρ)) :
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
      · refine (run_seek a T _ _ hT _ _).trans (mean_congr _ fun x hx => ?_)
        refine (run_box a T _ _ (.draw ℓ (armOf ρ key.1 x)) _).trans ?_
        rw [box_draw a hp h _ (mem_tries _ x hx), mean_map, mean_map]
        exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
      · rw [mean_pure]
        refine (run_box a T _ _ (.draw ℓ (armOf ρ key.1 none)) _).trans ?_
        rw [box_draw a hp h _ (x := none) (fun _ e => by cases e), mean_map, mean_map]
        exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
    · simp only [h, not_false_iff, if_true, if_false, Option.elim_some, mean_pure]
      exact mean_lawWith_pure _ _ _ _
end RimeCapped.Levers.End
