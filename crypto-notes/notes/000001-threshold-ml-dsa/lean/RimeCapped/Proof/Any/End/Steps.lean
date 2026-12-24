import RimeCapped.Proof.Any.End.Flat
import RimeCapped.Proof.Any.End.Late
import Common.Tools.Encoding
/-! # Any T of N: the steps of the joint host, call by call -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro below hro_some hro_none mem_hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G}

abbrev Log (G : Sharing) := Core.Record G G.ρ.Index (Sim.Toss G)
abbrev Attempt (G : Sharing) := Core.Attempt G G.ρ.Index
abbrev Team (G : Sharing) := Core.Team G (Sim.Toss G)
/-- The table holds the values g at all inputs of 48 bytes. -/
def Loaded (g : Bytes → Out) (T : Table) : Prop := ∀ y, y.length = 48 → T y = some (g y)
/-- The challenge that the value o gives. -/
def ball (g : Bytes → Out) (o : Out) : Challenge := sampleInBall (g (take 48 o))
def toss (g : Bytes → Out) (join : Option (Join G)) (coins : Party G → Bool) : PMF (Sim.Toss G) :=
  if ∃ x ∈ join, ∀ l ∈ x.S.honest, coins l then (unif Out).map fun o => ⟨coins, some o, ball g o⟩ else .pure ⟨coins, none, 0⟩
def armOf (shown : Key G) (t : Vec 6 Fq) (i : Party G) (join : Option (Join G)) (τ : Sim.Toss G) : Option (Box.Arm G) :=
  (join.filter fun _ => τ.o.isSome ∧ G.ρ.passes τ.c).map (Sim.arm shown t i · τ.c)
/-- H as the caller sees it. -/
def look (s : Sim.State G) (y : Bytes) (T : Table) : PMF (Out × Table) := (s.written y).elim (hro y T) fun o => .pure (o, T)
/-- The challenge of the team t when it is aimed at the input y. -/
def challenge (g : Bytes → Out) (s : Sim.State G) (t : Team G) (y : Bytes) (T : Table) : PMF (Challenge × Table) :=
  if t.val.o.isSome then .pure (t.val.c, T) else (look s y T).map fun r => (ball g r.1, r.2)
/-- A reveal that aims a team: the attempt, what it kept, the team with its name, μ and the challenge input. -/
structure Aiming (G : Sharing) where (v : Attempt G) (k : Core.Kept G) (m : Name G) (t : Team G) (mu y : Bytes)
def aiming (A : Mat) (l : Log G) (n : Name G) (aim : Option (RimeCapped.Core.Aim G.ρ)) : Option (Aiming G) :=
  ((l.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).bind fun v => v.kept.bind fun k => (l.aims n v aim).map fun x =>
    ⟨v, k, x.1, x.2.1, x.2.2.1.mu, x.2.2.1.mu ++ w1Encode (highs A x.2.2.2 k.I (v.val + x.2.2.1.up) (steps k.I k.r + x.2.2.1.fine))⟩
namespace Joint
variable (u : Joint S)
def meet (y : Bytes) : Joint S := { u with s := { u.s with met := y :: u.s.met } }
def lose : Joint S := { u with s := { u.s with lost := true } }
def drawn (i : Party G) (ℓ : ℕ) (join : Option (Join G)) (keys : G.ρ.Keys) (k : G.ρ.Index) (τ : Sim.Toss G) (arm : Option (Box.Arm G)) :
    Joint S :=
  ⟨{ u.s with log := u.s.log.drawn (i, (u.b.books i).att) ℓ join (Row.low k) keys k τ }, drawnBox u.b i ℓ arm k⟩
def put (n : Name G) (v : Attempt G) (b : Box.State S) : Joint S := ⟨{ u.s with log := u.s.log.put n v }, b⟩
def aimed (n : Name G) (z : Aiming G) (c : Challenge) : Joint S :=
  ⟨{ u.s with
    log := { u.s.log.put n { z.v with stage := .shown } with
      teams := update u.s.log.teams z.m (some { z.t with aim := some (z.k.I, z.y), val := { z.t.val with c := c } })
      aimed := z.mu :: u.s.log.aimed }
    written := z.t.val.o.elim u.s.written fun o => update u.s.written z.y (some o), met := z.y :: u.s.met
    lost := u.s.lost || z.y ∈ u.s.met }, u.b⟩
def flag (n : Name G) (v : Attempt G) (t : Team G) (y : Bytes) (β : Bool) : Joint S := ⟨{ u.s with log := u.s.log.flag n v t y β }, u.b⟩
end Joint

theorem Loaded.hro {g T y} (h : Loaded g T) {r} (hr : r ∈ (hro y T).support) : Loaded g r.2 := fun z hz => by
  rw [mem_hro hr]
  by_cases e : z = y
  · subst e; rw [hro_some (h z hz)] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr, update_self]
  · rw [update_of_ne e]; exact h z hz
theorem Loaded.look {g T y} {s : Sim.State G} (h : Loaded g T) {r} (hr : r ∈ (look s y T).support) : Loaded g r.2 := by
  unfold End.look at hr
  cases e : s.written y <;> rw [e] at hr
  · exact h.hro hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
theorem law_readP (s : Sim.State G) (y : Bytes) (T : Table) : lawWith hro (readP s y) T = look s y T := by
  unfold readP look
  cases s.written y
  · exact lawWith_call _ _ _
  · rfl

variable (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)
theorem mean_step (c : Core.Call G) (φ : c.Reply × Joint S × Table → ℝ≥0∞) : mean (step a shown img c (u, T)) φ =
    mean (lawWith hro ((Sim.answer a.2 shown img c u.s).serve (below (Box.answer false S a.2)) u.b) T) fun r =>
      φ (r.1.1.1, ⟨r.1.1.2, r.1.2⟩, r.2) := by
  simp only [step, under, joint, mean_map, mean_lawWith_map]
theorem serve_box (c : Box.Call G) (b : Box.State S) :
    (Sim.box c).serve (below (Box.answer false S a.2)) b = sample (Box.answer false S a.2 c b) := serve_call _ _ _
section
variable {α β : Type} (b : Box.State S) (φ : (β × Box.State S) × Table → ℝ≥0∞)
theorem run_box (c : Box.Call G) (f : c.Reply → Box.Player G β) :
    mean (lawWith hro ((Sim.box c >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (Box.answer false S a.2 c b) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) r.2) T) φ := by
  rw [serve_seq, serve_box, mean_lawWith_sample_seq]
theorem run_ball {g} (hT : Loaded g T) (o : Out) (f : Out → Box.Player G β) :
    mean (lawWith hro ((Sim.hash (take 48 o) >>= f).serve (below (Box.answer false S a.2)) b) T) φ =
      mean (lawWith hro ((f (g (take 48 o))).serve (below (Box.answer false S a.2)) b) T) φ := by
  rw [serve_seq, show (Sim.hash (take 48 o)).serve (below (Box.answer false S a.2)) b = (·, b) <$> call (take 48 o) from serve_call _ _ _,
    mean_lawWith_seq, mean_lawWith_map, lawWith_call, hro_some (hT _ (length_take48 o)), mean_pure]
theorem run_read (s : Sim.State G) (y : Bytes) (f : Out → Box.Player G β) :
    mean (lawWith hro ((Sim.read s y >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (look s y T) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) b) r.2) φ := by
  rw [serve_seq, serve_read, mean_lawWith_seq, mean_lawWith_map, law_readP]
theorem run_sample (l : PMF α) (f : α → Box.Player G β) :
    mean (lawWith hro ((sample l >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean l fun r =>
      mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ := mean_bind _ _ _
end
theorem step_pure {c : Core.Call G} {r : c.Reply × Sim.State G} (h : Sim.answer a.2 shown img c u.s = pure r) :
    step a shown img c (u, T) = .pure (r.1, ⟨r.2, u.b⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_pure, mean_lawWith_pure, mean_pure]
theorem step_box {c : Core.Call G} {c' : Box.Call G} {f : c'.Reply → c.Reply × Sim.State G}
    (h : Sim.answer a.2 shown img c u.s = f <$> Sim.box c') : step a shown img c (u, T) =
      (Box.answer false S a.2 c' u.b).map fun r => ((f r.1).1, ⟨(f r.1).2, r.2⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_map, serve_box, mean_lawWith_map, mean_lawWith_sample, mean_map]

theorem step_hash (y : Bytes) : step a shown img (.hash y) (u, T) = (look u.s y T).map fun r => (r.1, u.meet y, r.2) :=
  ext_mean fun φ => by
    rw [mean_step]
    simp only [Sim.answer, serve_map, serve_read, mean_lawWith_map, law_readP, mean_map]; rfl
theorem step_deal (rest : Vec 6 Fq) : step a shown img (.deal rest) (u, T) = .pure (if u.s.key.isSome then (none, u, T) else
    (some (img rest), { u with s := { u.s with key := some (img rest, img rest + rest) } }, T)) := by
  rw [step_pure a shown img u T rfl]; split_ifs <;> rfl
theorem step_books (i : Party G) : step a shown img (.books i) (u, T) = .pure (u.b.books i, u, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
theorem step_slot (i : Party G) : step a shown img (.slot i) (u, T) = .pure ((), { u with b := (if i ∉ G.C.1 ∧ (u.b.books i).MayOpen then
    { u.b with books := update u.b.books i ((u.b.books i).opened 1), src := S.opened (i, (u.b.books i).next) u.b.src } else u.b) }, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
theorem step_close (i : Party G) (ℓ : ℕ) : step a shown img (.close i ℓ) (u, T) = .pure ((), { u with b := (if ℓ ∈ (u.b.books i).slots then
    { u.b with books := update u.b.books i ((u.b.books i).closed {ℓ}), src := S.closed (i, ℓ) u.b.src } else u.b) }, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
/-- The test of the simulator before a draw. -/
def Refuses (u : Joint S) (i : Party G) (ℓ : ℕ) (join : Option (Join G)) : Prop :=
  u.s.lost ∨ ¬ ((u.b.books i).MayDraw ℓ ∧ ∀ x ∈ join, u.s.log.MayJoin (i, (u.b.books i).att) x)
/-- The part of a draw after the toss. -/
def place (i : Party G) (ℓ : ℕ) (join : Option (Join G)) (keys : G.ρ.Keys) (τ : Sim.Toss G) (arm : Option (Box.Arm G)) :
    PMF (Option (G.ρ.Low × G.ρ.Keys) × Joint S × Table) :=
  if Fits u.b i ℓ arm then (unif G.ρ.Index).map fun k : G.ρ.Index => (some (Row.low k, keys), u.drawn i ℓ join keys k τ arm, T)
  else .pure (some (0, keys), u.lose, T)
theorem step_draw {g} (hT : Loaded g T) (i : Party G) (ℓ : ℕ) (join : Option (Join G)) :
    step a shown img (.draw i ℓ join) (u, T) = u.s.key.elim (.pure (none, u, T)) fun key => if Refuses u i ℓ join then .pure (none, u, T) else
      (unif G.ρ.Keys).bind fun keys => (each _ fun _ => coin (1 / G.ρ.M)).bind fun coins => (toss g join coins).bind fun τ =>
        place u T i ℓ join keys τ (armOf shown key.1 i join τ) := ext_mean fun φ => by
  rw [mean_step]
  obtain ⟨⟨key, s2, s3, s4, s5⟩, b⟩ := u
  cases key with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some key =>
    refine (run_box a T _ _ (.books i) _).trans ((mean_pure _ _).trans ?_)
    simp only [Option.elim_some]
    by_cases h : s5 = true ∨ ¬ ((b.books i).MayDraw ℓ ∧ ∀ x ∈ join, s2.MayJoin (i, (b.books i).att) x)
    · rw [if_pos h, if_pos (c := Refuses ⟨⟨some key, s2, s3, s4, s5⟩, b⟩ i ℓ join) h]
      exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · rw [if_neg h, if_neg (c := Refuses ⟨⟨some key, s2, s3, s4, s5⟩, b⟩ i ℓ join) h]
      simp only [mean_bind, toss]
      refine (run_sample a T _ _ _ _).trans (mean_congr _ fun keys _ => (run_sample a T _ _ _ _).trans (mean_congr _ fun coins _ => ?_))
      have last (τ : Sim.Toss G) := (run_box a T b (fun r => φ (r.1.1.1, ⟨r.1.1.2, r.1.2⟩, r.2)) (.draw i ℓ (armOf shown key.1 i join τ))
        fun k => pure (k.join.elim (some (0, keys), (⟨some key, s2, s3, s4, true⟩ : Sim.State G)) fun k =>
          (some (low k, keys), ⟨some key, s2.drawn (i, (b.books i).att) ℓ join (low k) keys k τ, s3, s4, s5⟩))).trans
        (show _ = mean (place ⟨⟨some key, s2, s3, s4, s5⟩, b⟩ T i ℓ join keys τ (armOf shown key.1 i join τ)) φ by
          rw [box_draw, place]
          split_ifs
          · rw [mean_map, mean_map]; exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
          · rw [mean_pure, mean_pure]; exact mean_lawWith_pure _ _ _ _)
      split_ifs
      · rw [mean_map]
        exact (run_sample a T _ _ _ _).trans (mean_congr _ fun o _ => (run_ball a T _ _ hT o _).trans (last ⟨coins, some o, ball g o⟩))
      · rw [mean_pure]; exact last ⟨coins, none, 0⟩
end RimeCapped.Any.End
