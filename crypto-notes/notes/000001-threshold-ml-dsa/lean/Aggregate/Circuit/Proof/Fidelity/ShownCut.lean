import Aggregate.Circuit.Proof.Fidelity.TranscriptRound
import Aggregate.Circuit.Proof.Fidelity.WalkMain
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran
open Aggregate.Iop.Fields (K E4)

section Reread
variable {Y Row S : Type}

theorem reread_iop (q : FlatQ (List K) Y Row S) (cuts : List (List ℕ)) : (reread q cuts).iop = q.iop := by
  induction q generalizing cuts with
  | done o => rfl
  | send M parse k ih => simp only [reread, FlatQ.iop, ih]
  | commit i M parse k ih => simp only [reread, FlatQ.iop, ih]
  | chal C μ take k ih => simp only [reread, FlatQ.iop, ih]
  | read i t xs k ih => simp only [reread, FlatQ.iop, ih]

theorem reread_fair [Fintype Y] [Nonempty Y] {q : FlatQ (List K) Y Row S} (h : q.Fair)
    (cuts : List (List ℕ)) : (reread q cuts).Fair := by
  induction q generalizing cuts with
  | done o => trivial
  | send M parse k ih => exact fun m => ih m (h m) _
  | commit i M parse k ih => exact fun m => ih m (h m) _
  | chal C μ take k ih => exact ⟨h.1, fun c => ih c (h.2 c) _⟩
  | read i t xs k ih => exact fun m => ih m (h m) _

theorem unfill_filled (r : List (List K)) (rest : List (List ℕ)) :
    unfill (r.map List.length :: rest) (r.map fill) = r.flatten := by
  show (List.zipWith List.take _ _).flatten = _
  induction r with
  | nil => rfl
  | cons b r ih => simp only [List.map_cons, List.zipWith_cons_cons, List.flatten_cons, ih, fill,
      List.take_left']

theorem reread_step (ws : ℕ → ℕ → Row) (y : Y) (u : List (List K)) (q : FlatQ (List K) Y Row S)
    (cuts : List (List ℕ)) : (reread q cuts).step ws y (fun _ => u) =
      reread (q.step ws y fun _ => unfill cuts u) cuts.tail := by
  induction q with
  | done o => rfl
  | send M parse k ih => exact ih _
  | commit i M parse k ih => exact ih _
  | chal C μ take k ih => rfl
  | read i t xs k ih => exact ih _

theorem reread_ends (ws : ℕ → ℕ → Row) (u : List (List K)) (q : FlatQ (List K) Y Row S)
    (cuts : List (List ℕ)) : (reread q cuts).ends ws (fun _ => u) = q.ends ws fun _ => unfill cuts u := by
  induction q with
  | done o => rfl
  | send M parse k ih => exact ih _
  | commit i M parse k ih => exact ih _
  | chal C μ take k ih => rfl
  | read i t xs k ih => exact ih _

theorem reread_reads (ws : ℕ → ℕ → Row) (u : List (List K)) (q : FlatQ (List K) Y Row S)
    (cuts : List (List ℕ)) :
    (reread q cuts).reads ws (fun _ => u) = q.reads ws fun _ => unfill cuts u := by
  induction q with
  | done o => rfl
  | send M parse k ih => exact ih _
  | commit i M parse k ih => exact ih _
  | chal C μ take k ih => rfl
  | read i t xs k ih => exact congrArg (_ ∪ ·) (ih _)

theorem reread_walks (q : FlatQ (List K) Y Row S) (rs : List (List (List K) × Y)) (ws : ℕ → ℕ → Row)
    (z : List K) :
    ((reread q (rs.map fun a => a.1.map List.length)).walk ws
        (rs.map fun a => ((fun _ => a.1.map fill : ℕ → List (List K)), a.2))).ends ws (fun _ => [z]) =
      (q.walk ws (rs.map fun a => ((fun _ => a.1.flatten : ℕ → List K), a.2))).ends ws (fun _ => z) ∧
    (reread q (rs.map fun a => a.1.map List.length)).places ws
        (rs.map fun a => ((fun _ => a.1.map fill : ℕ → List (List K)), a.2)) (fun _ => [z]) =
      q.places ws (rs.map fun a => ((fun _ => a.1.flatten : ℕ → List K), a.2)) (fun _ => z) := by
  have one : unfill [] [z] = z := by simp [unfill]
  induction rs generalizing q with
  | nil => exact ⟨(reread_ends ws [z] q []).trans (by rw [one]; rfl),
      (reread_reads ws [z] q []).trans (by rw [one]; rfl)⟩
  | cons a rs ih =>
    simp only [List.map_cons, FlatQ.walk, FlatQ.places, reread_step, reread_reads, unfill_filled,
      List.tail_cons]
    exact ⟨(ih _).1, by rw [(ih _).2]⟩

theorem unfill_fill {r : List (List K)} (_h : ∀ b ∈ r, b.length ≤ 16) (rest : List (List ℕ)) :
    unfill (r.map List.length :: rest) (r.map fill) = r.flatten := unfill_filled r rest

theorem reread_walk (q : FlatQ (List K) Y Row S) (rs : List (List (List K) × Y)) (ws : ℕ → ℕ → Row)
    (z : List K) (_hl : ∀ a ∈ rs, ∀ b ∈ a.1, b.length ≤ 16) :
    ((reread q (rs.map fun a => a.1.map List.length)).walk ws
        (rs.map fun a => ((fun _ => a.1.map fill : ℕ → List (List K)), a.2))).ends ws (fun _ => [z]) =
      (q.walk ws (rs.map fun a => ((fun _ => a.1.flatten : ℕ → List K), a.2))).ends ws (fun _ => z) ∧
    (reread q (rs.map fun a => a.1.map List.length)).places ws
        (rs.map fun a => ((fun _ => a.1.map fill : ℕ → List (List K)), a.2)) (fun _ => [z]) =
      q.places ws (rs.map fun a => ((fun _ => a.1.flatten : ℕ → List K), a.2)) (fun _ => z) :=
  reread_walks q rs ws z

def TakesC (e : Trees K Row) (c : List (List (List K) × Y)) (last : List (List K)) (s : S)
    (q : FlatQ (List (List K)) Y Row S) : Prop :=
  let tr := c.map fun a => ((fun _ => a.1 : ℕ → List (List K)), a.2)
  (q.walk e.row tr).ends e.row (fun _ => last) = some s ∧
    ∀ a ∈ q.places e.row tr fun _ => last, e.seen a.1 a.2

theorem reread_takes {e : Trees K Row} {q : FlatQ (List K) Y Row S} {c : List (List (List K) × Y)}
    {last : List K} {s : S} (h : Walk.Takes e (c.map fun a => (a.1.flatten, a.2)) last s q) :
    TakesC e (c.map fun a => (a.1.map fill, a.2)) [last] s
      (reread q (c.map fun a => a.1.map List.length)) := by
  have w := reread_walks q c e.row last
  simp only [Walk.Takes, TakesC, List.map_map, Function.comp_def] at h ⊢
  rw [w.1, w.2]
  exact h

end Reread

def shape (m : Mach K) : List (List ℕ) × ℕ × ℕ × ℕ × Bool × Bool :=
  (m.log.map fun r => r.map List.length, m.pend.length, m.sq, m.j, m.called, m.drawn)

section Shapes
variable {R R' : Type} [Field R] [Algebra K R] [Field R'] [Algebra K R'] (X : Model K R)
  (X' : Model K R') {m m' : Mach K}

theorem shape_call (h : shape m = shape m') : shape (m.call X) = shape (m'.call X') := by
  simp only [shape, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, -, -, h6⟩ := h
  have hh : (m.log.headD []).map List.length = (m'.log.headD []).map List.length := by
    cases e : m.log <;> cases e' : m'.log <;> simp_all
  simp only [shape, Mach.call, h6]
  split_ifs <;> simp only [List.map_cons, List.map_nil, List.map_tail, h1, h2, hh, List.length_nil]

theorem shape_pend (h : shape m = shape m') : m.pend.length = m'.pend.length :=
  congrArg (·.2.1) h

theorem shape_absorb (h : shape m = shape m') (w w' : K) :
    shape (m.absorb X w) = shape (m'.absorb X' w') := by
  have step {a b : Mach K} (e : shape a = shape b) :
      shape { a with pend := a.pend ++ [w] } = shape { b with pend := b.pend ++ [w'] } := by
    simp only [shape, Prod.mk.injEq, List.length_append, List.length_singleton] at e ⊢
    exact ⟨e.1, by rw [e.2.1], e.2.2⟩
  unfold Mach.absorb
  rw [← shape_pend h]
  split_ifs
  exacts [step (shape_call X X' h), step h]

theorem shape_all (h : shape m = shape m') {ws ws' : List K} (hl : ws.length = ws'.length) :
    shape (m.absorbAll X ws) = shape (m'.absorbAll X' ws') := by
  induction ws generalizing m m' ws' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 hl.symm; exact h
  | cons w ws ih =>
    obtain _ | ⟨w', ws'⟩ := ws'
    · cases hl
    · exact ih (shape_absorb X X' h w w') (Nat.succ.inj hl)

theorem shape_boundary (h : shape m = shape m') : shape (m.boundary X) = shape (m'.boundary X') := by
  unfold Mach.boundary
  rw [← shape_pend h]
  split_ifs
  exacts [shape_call X X' h, h]

theorem shape_element (h : shape m = shape m') {e e' : List K} (hl : e.length = e'.length) :
    shape (m.element X e) = shape (m'.element X' e') := by
  unfold Mach.element
  rw [← shape_pend h]
  split_ifs
  exacts [shape_all X X' (shape_call X X' h) hl, shape_all X X' h hl]

theorem shape_foldl {ι : Type} (g g' : Mach K → ι → Mach K) (l : List ι)
    (hg : ∀ i a b, shape a = shape b → shape (g a i) = shape (g' b i)) (h : shape m = shape m') :
    shape (l.foldl g m) = shape (l.foldl g' m') := by
  induction l generalizing m m' with
  | nil => exact h
  | cons i l ih => exact ih (hg i _ _ h)

theorem shape_digests (h : shape m = shape m') (n : ℕ) {ws ws' : List K}
    (hl : ws.length = ws'.length) : shape (m.digests X n ws) = shape (m'.digests X' n ws') :=
  shape_foldl _ _ _ (fun _ _ _ e => shape_call X X' (shape_all X X' e (by simp [hl])))
    (shape_boundary X X' h)

theorem shape_op (h : shape m = shape m') (o : Op) {ws ws' : List K} (hl : ws.length = ws'.length) :
    shape (o.run X m ws) = shape (o.run X' m' ws') := by
  cases o with
  | k n => exact shape_all X X' h hl
  | e n => exact shape_foldl _ _ _ (fun _ _ _ e => shape_element X X' e (by simp [hl])) h
  | boundary => exact shape_boundary X X' h
  | list n => exact shape_foldl _ _ _ (fun _ _ _ e => shape_foldl _ _ _
      (fun _ _ _ e => shape_call X X' (shape_all X X' e (by simp))) e) (shape_boundary X X' h)
  | digests n => exact shape_digests X X' h n hl

theorem shape_absorbs (ops : List Op) (h : shape m = shape m') {ws ws' : List K}
    (hl : ws.length = ws'.length) : shape (absorbs X ops m ws) = shape (absorbs X' ops m' ws') := by
  induction ops generalizing m m' ws ws' with
  | nil => exact h
  | cons o os ih => exact ih (shape_op X X' h o (by simp [hl])) (by simp [hl])

theorem shape_squeeze (h : shape m = shape m') {n ws m₁} (h₁ : m.squeeze X n = some (ws, m₁)) :
    ∃ ws' m₁', m'.squeeze X' n = some (ws', m₁') ∧ shape m₁ = shape m₁' := by
  have hc := shape_call X X' h
  simp only [shape, Prod.mk.injEq] at h hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold Mach.squeeze at h₁ ⊢
  dsimp only at h₁ ⊢
  rw [← h2, ← h3, ← h4, ← h5]
  split_ifs at h₁ ⊢ <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h₁) <;>
    refine ⟨_, _, rfl, ?_⟩ <;> simp only [shape, Prod.mk.injEq]
  · exact ⟨hc.1, hc.2.1, by rw [hc.2.2.1], hc.2.2.2.1, hc.2.2.2.2.1, trivial⟩
  · simp only [h1, h2, and_self]
  · simp only [h1, h2, and_self]

theorem shape_squeezes {l : List ℕ} (h : shape m = shape m') {ws m₁}
    (h₁ : squeezes X l m = some (ws, m₁)) :
    ∃ ws' m₁', squeezes X' l m' = some (ws', m₁') ∧ shape m₁ = shape m₁' := by
  induction l generalizing m m' ws with
  | nil => obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h₁); exact ⟨[], m', rfl, h⟩
  | cons n l ih =>
    simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁
    obtain ⟨⟨a, m₀⟩, e₁, ⟨b, m₂⟩, e₂, e⟩ := h₁
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    obtain ⟨a', m₀', f₁, s₁⟩ := shape_squeeze X X' h e₁
    obtain ⟨b', m₂', f₂, s₂⟩ := ih s₁ e₂
    exact ⟨a' ++ b', m₂', by simp [squeezes, f₁, f₂], s₂⟩

theorem shape_ended (h : shape m = shape m') :
    m.ended.reverse.map (fun r => r.reverse.map List.length) =
      m'.ended.reverse.map fun r => r.reverse.map List.length := by
  simp only [shape, Prod.mk.injEq] at h
  have e (l : List (List (List K))) : l.reverse.map (fun r => r.reverse.map List.length) =
      ((l.map fun r => r.map List.length).map List.reverse).reverse := by
    simp [List.map_reverse, Function.comp_def]
  rw [e, e, Mach.ended, Mach.ended, h.2.2.2.2.2]
  split_ifs <;> simp only [List.map_tail, h.1]

end Shapes

variable {R Row S : Type} [Field R] [Algebra K R] (X : Model K R) (salt : ℕ → K) (tag : K)

theorem started_ok (w cap : List K) (h7 : cap.length % 7 = 0) :
    let m := started X salt tag w cap
    Reach X salt tag m ∧ m.ended = [] ∧ m.since = w ++ cap := by
  obtain ⟨a, b, c, -⟩ := (fed_all rounds_chain (Mach.init X salt tag) w).trans
    (fed_digests rounds_chain _ (n := cap.length / 7) (ws := cap) (by omega)) Reach.init
  exact ⟨a, b, c⟩

variable {X} in
theorem runs_shape {e : Trees K Row} {p : Iop Row S} {ss : List (Step K)} {m m₁ m' : Mach K} {s : S}
    (h : RunsQ X e p ss m s m') (hm : shape m = shape m₁) : shape m' = shape (dry ss m₁) := by
  induction h generalizing m₁ with
  | ret => exact hm
  | skip ws hl _ ih => exact ih (shape_absorbs X limbs _ hm (by simp [hl]))
  | msg ws hl _ ih => exact ih (shape_absorbs X limbs _ hm (by simp [hl]))
  | cap hl _ ih => exact ih (shape_digests X limbs hm _ (by simp [hl]))
  | more h₁ _ ih =>
    obtain ⟨_, _, f, s⟩ := shape_squeeze X limbs hm h₁
    rw [dry, f]; exact ih s
  | draw h₁ _ ih =>
    obtain ⟨_, _, f, s⟩ := shape_squeezes X limbs hm h₁
    rw [dry, f]; exact ih s
  | read _ _ ih => exact ih hm

theorem cuts_eq {y : Kind} {e : Trees K Row} {p : Iop Row S} {w cap : List K} {s : S} {m' : Mach K}
    (h : RunsQ X e p y.steps (started X salt tag w cap) s m') (hw : w.length = y.atCap)
    (hc : cap.length = y.len - y.atCap) :
    m'.ended.reverse.map (fun r => r.reverse.map List.length) = y.cuts := by
  refine shape_ended (runs_shape h ?_)
  rw [started, started, List.length_replicate, hc]
  exact shape_digests X limbs (shape_all X limbs (m := Mach.init X salt tag) (m' := Mach.init limbs 0 0)
    rfl (hw.trans List.length_replicate.symm)) _ (hc.trans List.length_replicate.symm)

end Aggregate.Iop.Fidelity.Shown
