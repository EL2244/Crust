import Graupel.Keygen.Quantum.Proof.Late.SimFixed
/-! # At fixed private functions each move keeps the relation, or the log clashes -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open MoulinUnaided (Bits)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (v : Links.Early)
  (g : (c : Cell) → c.Ans) (Within : Config (scheme F T N) → Prop)

/-- A host beside the private functions. -/
def sided {Q σ : Type} {R : Q → Type} (h : Hosting R σ) : (y : Q ⊕ Cell) → σ → Prog Cell Cell.Ans (Two R Cell.Ans y × σ)
  | .inl y, s => sample (h y s)
  | .inr c, s => .ask c fun r => .ret (r, s)
section
variable {Q σ α : Type} {R : Q → Type} (h : Hosting R σ)
theorem sided_left (p : Prog Q R α) (s) :
    lawWith (fun y s => fixed g (sided h y s)) (p.via fun y => .ask (.inl y) .ret) s = lawWith h p s := by
  rw [lawWith_via]; exact congrArg (lawWith · p s) (funext₂ fun y s => (PMF.bind_pure _).trans (PMF.bind_pure _))
theorem sided_right (p : Prog Cell Cell.Ans α) (s) :
    lawWith (fun y s => fixed g (sided h y s)) (p.via fun y => .ask (.inr y) .ret) s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => exact Eq.symm (PMF.pure_map _ a)
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask c k ih => exact (PMF.pure_bind ..).trans (ih _)
end
abbrev Watching := ((Bool × Floor Λ T N F) × Log) × Answers × Mid Λ
abbrev Playing := Desk Λ × Played T N F × Answers
def leftAt : Hosting (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Watching (Λ := Λ) T N F) := under (held N C v g) (logging T N C loads F)
def rightAt : Hosting (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Playing (Λ := Λ) T N F) :=
  under (fun y s => fixed g (sided (game T N C loads F) y s)) (simulator Λ T N C F).host
/-- The relation of the classical proof holds on tables of values that were read before replies. -/
def Near' (x : Watching (Λ := Λ) T N F) (y : Playing (Λ := Λ) T N F) : Prop := ∃ P D B, Agree g P D B ∧ (∀ z f, P z = some f → (z, f) ∈ x.1.2) ∧
  Tie T N C F v Within (x.1.1, x.2.1, fit x.2.2 P D B False) ((y.1, y.2.1), y.2.2)
variable {T N C loads F v g Within}
theorem keeps_fit {z} (k : Keeps T N C loads F v Within z) {P D B} (a : Agree g P D B) {s o} {m : Mid Λ} {l : Log} (lg : ∀ z f, P z = some f → (z, f) ∈ l)
    (hit : Only (Hit C g P D B) (upper Λ T N C loads F z s)) {d u o'} (tie : Tie T N C F v Within (s, o, fit m P D B False) ((d, u), o')) :
    Exact (fun r r' => r.1.1 = r'.1.1 ∧ Near' T N C F v g Within ((r.1.2, l), r.2) (r'.1.2, r'.2))
      (lawWith (held N C v g) (upper Λ T N C loads F z s) (o, m)) (lawWith (game T N C loads F) (simulated T N C F z d) (u, o')) := by
  have := k _ _ tie
  rw [left_eq, right_eq, run_fit hit, PMF.map_comp] at this
  exact this.of_map.mono (fun r r' e => e.elim False.elim fun e => ⟨e.1, P, D, B, a, lg, e.2⟩) le_rfl le_rfl
theorem silent_upper {z} (s) (h₁ : ∀ x, z ≠ .inl (.inr (.inr (.inl x)))) (h₂ : ∀ i p sealed tags, z ≠ .inl (.inr (.inr (.inr (i, .reply p sealed tags))))) :
    Only (Silent C) (upper Λ T N C loads F z s) := by
  obtain ⟨b, s, c, l⟩ := s
  rcases z with (x | z | x | ⟨i, _ | _⟩) | σ
  · exact .map (.ite (fun _ => .map (.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _)) fun _ => trivial)
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (h₁ _ rfl).elim
  · exact .map (.ite (fun _ => trivial) fun _ => (silent_begin ..).map)
  · exact (h₂ _ _ _ _ rfl).elim
  · exact .ite (fun _ => trivial) fun _ _ => trivial
theorem more_logged {P : Pt → Option Digest} {l : Log} (lg : ∀ z f, P z = some f → (z, f) ∈ l) (s p z f) (e : morePrints N C g s p P z = some f) :
    (z, f) ∈ logAt N C g s p ++ l := by
  cases p <;> first | exact lg z f e | skip
  simp only [morePrints] at e
  split_ifs at e with c
  · cases e
    exact List.mem_append_left _ (List.mem_map.2 ⟨z.2.1, mem_toList.2 (mem_filter.2 c.2), by rw [← c.1]⟩)
  · exact List.mem_append_right _ (lg z f e)
theorem step_at (k : ∀ z, (∀ x, z ≠ .inl (.inr (.inr (.inl x)))) → Keeps (Λ := Λ) T N C loads F v Within z) (z) (x : Watching (Λ := Λ) T N F) (y)
    (h : Near' T N C F v g Within x y) : Exact (fun r r' => Clash r.2.1.2 ∨ r.1 = r'.1 ∧ Near' T N C F v g Within r.2 r'.2)
      (leftAt T N C loads F v g z x) (rightAt T N C loads F g z y) := by
  obtain ⟨⟨s, l⟩, o, m⟩ := x
  obtain ⟨⟨n, b, t⟩, u, o'⟩ := y
  obtain ⟨P, D, B, a, lg, tie⟩ := h
  dsimp only at lg tie
  have plain (h₁ : ∀ x, z ≠ .inl (.inr (.inr (.inl x)))) (h₂ : ∀ i p sealed tags, z ≠ .inl (.inr (.inr (.inr (i, .reply p sealed tags)))))
      (e₁ : logging T N C loads F z (s, l) = (fun r => (r.1, r.2, l)) <$> upper Λ T N C loads F z s)
      (e₂ : (simulator Λ T N C F).host z (n, b, t) = (simulated T N C F z (n, b, t)).via fun y => .ask (.inl y) .ret) :
      Exact (fun r r' => Clash r.2.1.2 ∨ r.1 = r'.1 ∧ Near' T N C F v g Within r.2 r'.2)
        (leftAt T N C loads F v g z ((s, l), o, m)) (rightAt T N C loads F g z ((n, b, t), u, o')) := by
    simp only [leftAt, rightAt, under]
    rw [e₁, e₂, lawWith_map, PMF.map_comp]; erw [sided_left]
    exact .map ((keeps_fit (k z h₁) a lg ((silent_upper s h₁ h₂).mono fun _ => Silent.hit) tie).mono (fun _ _ => .inr) le_rfl le_rfl)
  rcases z with (x | z | x | ⟨i, _ | ⟨p, sealed, tags⟩⟩) | σ
  iterate 2 exact plain nofun nofun rfl rfl
  · have e : t = (fit m P D B False).t.bare := tie.2.2.2.2.2.2.1
    simp only [leftAt, rightAt, under, logging, upper, front, simulator, lawWith_map, sided_right, fixed_look, PMF.pure_map, PMF.map_comp]
    rw [show lawWith (held N C v g) (prim (.G x)) (o, m) = _ from (PMF.bind_pure _).trans (held_G ..), PMF.pure_map]
    exact .pure (.inr ⟨by rw [e, a.look]; rfl, P, D, B, a, lg, tie⟩)
  · exact plain nofun nofun rfl rfl
  swap; · exact plain nofun nofun rfl rfl
  obtain ⟨n', c, cf, rec⟩ := s
  obtain ⟨n'', w, cf', rec'⟩ := u
  simp only [Tie] at tie
  obtain ⟨rfl, rfl, rfl, rfl, rfl, inside, rfl, blank, faces, log, core⟩ := tie
  let s := Λ.sid (c i).hist.1; let p' := p.cut N
  simp only [leftAt, rightAt, under, logging, simulator, lawWith_seq, held_watch, sided_right, sided_left, (faces i).2.1, a.fetch,
    PMF.pure_map, PMF.pure_bind, lawWith_map, PMF.map_comp]
  by_cases bad : Clash (logAt N C g s p' ++ l)
  · exact .map (.of_support fun _ _ _ _ => .inl bad)
  have hit : Only (Hit C g (morePrints N C g s p' P) (morePads N C g s p' D) (moreBase N C g s p' B))
      (upper Λ T N C loads F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) (n'', c, trim T N F cf', rec')) :=
    .map (.ite (fun _ => trivial) fun _ => (only_reply (fun _ => Silent.hit) _ _ _ _ (hit_hear ..)).map)
  refine .map ((keeps_fit (k _ (by nofun)) (a.more s p') (more_logged lg s p') hit ⟨rfl, rfl, rfl, rfl, rfl, inside, rfl, blank, faces, log, ?_⟩).mono
    (fun _ _ => .inr) le_rfl le_rfl)
  exact core.grow (.refl _) (a.grew s p') (fun _ => .inl) (fun x j r r' f e e' => by_contra fun ne =>
    bad ⟨_, more_logged lg s p' _ _ e, _, more_logged lg s p' _ _ e', rfl, rfl, ne, rfl⟩) id
theorem clash_stays (z) (x : Watching (Λ := Λ) T N F) (bad : Clash x.1.2) : ∀ r ∈ (leftAt T N C loads F v g z x).support, Clash r.2.1.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> simp only [logging] at hy
  case reply =>
    obtain ⟨l, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨a, ha, b, hb, e⟩ := bad
    exact ⟨a, List.mem_append_right _ ha, b, List.mem_append_right _ hb, e⟩
  all_goals obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact bad
end Graupel.Keygen.Quantum.Late
