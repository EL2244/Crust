import Graupel.Keygen.Quantum.Joins.Proof.Plan
import Graupel.Keygen.Quantum.Proof.Late.SimMoves
import Graupel.Keygen.Joins.Proof.Wire.Run
/-! # At fixed private functions each move keeps the relation, or the log clashes -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Sim
open Classical Finset Function Common Whole Links _root_.Graupel.Keygen.Joins
open Late (Log Clash Pt Agree Hit Silent Only held fit sided sided_left sided_right run_fit morePrints morePads moreBase logAt)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α) (v : Links.Early)
  (g : (c : Late.Cell) → c.Ans)

abbrev Watching := ((Bool × Links.Joins.Floor Λ F) × Log) × Whole.Answers × Mid Λ
abbrev Playing := Desk Λ × Links.Joins.Played F × Whole.Answers
def leftAt : Hosting (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) (Watching F) := under (held N C v g) (logging T N C loads F)
def rightAt : Hosting (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) (Playing F) :=
  under (fun y s => fixed g (sided (Links.Joins.game T N C loads F) y s)) (simulator T N C F).host
/-- The relation of the classical proof holds on tables of values that were read before replies. -/
def Close (x : Watching F) (y : Playing F) : Prop := ∃ P D B, Agree g P D B ∧ (∀ z f, P z = some f → (z, f) ∈ x.1.2) ∧
  Links.Joins.Tie T N C F v (x.1.1, x.2.1, fit x.2.2 P D B False) ((y.1, y.2.1), y.2.2)
variable {T N C loads F v g}
theorem keeps_fit {z} (k : Links.Joins.Keeps T N C loads F v z) {P D B} (a : Agree g P D B) {s o} {m : Mid Λ} {l : Log}
    (lg : ∀ z f, P z = some f → (z, f) ∈ l) (hit : Only (Hit C g P D B) (Links.Joins.upper Λ T N C loads F z s)) {d u o'}
    (tie : Links.Joins.Tie T N C F v (s, o, fit m P D B False) ((d, u), o')) :
    Exact (fun r r' => r.1.1 = r'.1.1 ∧ Close T N C F v g ((r.1.2, l), r.2) (r'.1.2, r'.2))
      (lawWith (held N C v g) (Links.Joins.upper Λ T N C loads F z s) (o, m))
      (lawWith (Links.Joins.game T N C loads F) (Links.Joins.simulated T N C F z d) (u, o')) := by
  have := k _ _ tie
  rw [Links.Joins.left_eq, Links.Joins.right_eq, run_fit hit, PMF.map_comp] at this
  exact this.of_map.mono (fun r r' e => e.elim False.elim fun e => ⟨e.1, P, D, B, a, lg, e.2⟩) le_rfl le_rfl
theorem silent_upper {z} (s) (h₁ : ∀ x, z ≠ .inl (.inr (.inr (.inl x))))
    (h₂ : ∀ i p sealed tags, z ≠ .inl (.inr (.inr (.inr (i, .reply p sealed tags))))) :
    Only (Silent C) (Links.Joins.upper Λ T N C loads F z s) := by
  obtain ⟨b, s, c, l⟩ := s
  rcases z with (x | z | x | ⟨i, _ | _⟩) | σ
  · exact .map (.map (.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _))
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (h₁ _ rfl).elim
  · exact .map (.ite (fun _ => trivial) fun _ => (Late.silent_begin ..).map)
  · exact (h₂ _ _ _ _ rfl).elim
  · exact .ite (fun _ => trivial) fun _ _ => trivial
theorem step_at (k : ∀ z, (∀ x, z ≠ .inl (.inr (.inr (.inl x)))) → Links.Joins.Keeps (Λ := Λ) T N C loads F v z) (z) (x : Watching F) (y)
    (h : Close T N C F v g x y) : Exact (fun r r' => Clash r.2.1.2 ∨ r.1 = r'.1 ∧ Close T N C F v g r.2 r'.2)
      (leftAt T N C loads F v g z x) (rightAt T N C loads F g z y) := by
  obtain ⟨⟨s, l⟩, o, m⟩ := x
  obtain ⟨⟨n, b, t⟩, u, o'⟩ := y
  obtain ⟨P, D, B, a, lg, tie⟩ := h
  dsimp only at lg tie
  have plain (h₁ : ∀ x, z ≠ .inl (.inr (.inr (.inl x)))) (h₂ : ∀ i p sealed tags, z ≠ .inl (.inr (.inr (.inr (i, .reply p sealed tags)))))
      (e₁ : logging T N C loads F z (s, l) = (fun r => (r.1, r.2, l)) <$> Links.Joins.upper Λ T N C loads F z s)
      (e₂ : (simulator T N C F).host z (n, b, t) = (Links.Joins.simulated T N C F z (n, b, t)).via fun y => .ask (.inl y) .ret) :
      Exact (fun r r' => Clash r.2.1.2 ∨ r.1 = r'.1 ∧ Close T N C F v g r.2 r'.2)
        (leftAt T N C loads F v g z ((s, l), o, m)) (rightAt T N C loads F g z ((n, b, t), u, o')) := by
    simp only [leftAt, rightAt, under]
    rw [e₁, e₂, lawWith_map, PMF.map_comp]; erw [sided_left]
    exact .map ((keeps_fit (k z h₁) a lg ((silent_upper s h₁ h₂).mono fun _ => Late.Silent.hit) tie).mono (fun _ _ => .inr) le_rfl le_rfl)
  rcases z with (x | z | x | ⟨i, _ | ⟨p, sealed, tags⟩⟩) | σ
  iterate 2 exact plain nofun nofun rfl rfl
  · have e : t = (fit m P D B False).t.bare := tie.2.2.2.2.2.2.1
    simp only [leftAt, rightAt, under, logging, Links.Joins.upper, Links.Joins.front, simulator, lawWith_map, sided_right, Late.fixed_look,
      PMF.pure_map, PMF.map_comp]
    rw [show lawWith (held N C v g) (prim (.G x)) (o, m) = _ from (PMF.bind_pure _).trans (Late.held_G ..), PMF.pure_map]
    exact .pure (.inr ⟨by rw [e, a.look]; rfl, P, D, B, a, lg, tie⟩)
  · exact plain nofun nofun rfl rfl
  swap; · exact plain nofun nofun rfl rfl
  obtain ⟨n', c, cf, rec⟩ := s
  obtain ⟨n'', w, cf', org, rec'⟩ := u
  simp only [Links.Joins.Tie] at tie
  obtain ⟨rfl, rfl, rfl, rfl, rfl, inside, rfl, blank, faces, log, core⟩ := tie
  let s := Λ.sid (c i).hist.1; let p' := p.cut N
  simp only [leftAt, rightAt, under, logging, simulator, lawWith_seq, Late.held_watch, sided_right, sided_left, (faces i).2.1, a.fetch,
    PMF.pure_map, PMF.pure_bind, lawWith_map, PMF.map_comp]
  by_cases bad : Clash (logAt N C g s p' ++ l)
  · exact .map (.of_support fun _ _ _ _ => .inl bad)
  have hit : Only (Hit C g (morePrints N C g s p' P) (morePads N C g s p' D) (moreBase N C g s p' B))
      (Links.Joins.upper Λ T N C loads F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) (n'', c, cf', rec')) :=
    .map (.ite (fun _ => trivial) fun _ => (Late.only_reply (fun _ => Late.Silent.hit) _ _ _ _ (Late.hit_hear ..)).map)
  refine .map ((keeps_fit (k _ (by nofun)) (a.more s p') (Late.more_logged lg s p') hit
    ⟨rfl, rfl, rfl, rfl, rfl, inside, rfl, blank, faces, log, ?_⟩).mono (fun _ _ => .inr) le_rfl le_rfl)
  exact core.grow (.refl _) (a.grew s p') (fun _ => .inl) (fun x j r r' f e e' => by_contra fun ne =>
    bad ⟨_, Late.more_logged lg s p' _ _ e, _, Late.more_logged lg s p' _ _ e', rfl, rfl, ne, rfl⟩) id
theorem clash_stays (z) (x : Watching F) (bad : Clash x.1.2) : ∀ r ∈ (leftAt T N C loads F v g z x).support, Clash r.2.1.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> simp only [logging] at hy
  case reply =>
    obtain ⟨l, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨a, ha, b, hb, e⟩ := bad
    exact ⟨a, List.mem_append_right _ ha, b, List.mem_append_right _ hb, e⟩
  all_goals obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact bad
end Graupel.Keygen.Quantum.Joins.Sim
