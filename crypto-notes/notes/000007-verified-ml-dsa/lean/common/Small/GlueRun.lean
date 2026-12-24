import Small.Glue
import Small.WalkBase
import Small.X64
import Small.A64
/-! Runs of patterns. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

def Two (T : Target) : Prop := T = X64.target ∨ T = A64.target
/-- What holds at each instruction. -/
structure Good (c : Call) (m0 : Array Nat) (m : State) : Prop where
  regs : Sized m
  size : m.mem.size = m0.size
  fixed : Fixed c m0 m
def Pat.cost : Pat → Nat | .wipe .. | .burn .. => 2 ^ 67 | .unless .. => 3 | _ => 1
def costs (ps : List (Pat × List Nat)) : Nat := (ps.map (·.1.cost)).sum
/-- Wherever the patterns stand, they run from m, show their words, and end in Q. -/
def Tri (c : Call) (N : Next) (m0 : Array Nat) (ps : List (Pat × List Nat)) (m : State) (Q : State → Prop) : Prop :=
  ∀ pc L pc' L', eats (ps.map (·.1)) pc L = some (pc', L') → Chain c m0 pc L → m.ip = c.P.code + pc → Good c m0 m →
    ∃ n m', n ≤ costs ps ∧ Steps N n m ((shows c.P.code ps pc L).map .leak) m' ∧ m'.ip = c.P.code + pc' ∧ Chain c m0 pc' L' ∧
      Good c m0 m' ∧ Q m'

variable {c : Call} {N : Next} {m0 : Array Nat} {ps qs : List (Pat × List Nat)} {m : State} {P Q : State → Prop}
theorem Tri.nil (h : Q m) : Tri c N m0 [] m Q := fun _ _ _ _ e a b g => by
  cases e; exact ⟨0, m, Nat.le_refl _, .refl _, b, a, g, h⟩
theorem Tri.mono (h : Tri c N m0 ps m P) (k : ∀ m', Good c m0 m' → P m' → Q m') : Tri c N m0 ps m Q := fun pc L pc' L' e a b g =>
  have ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := h pc L pc' L' e a b g
  ⟨n, m', h1, h2, h3, h4, h5, k _ h5 h6⟩
theorem Tri.good (h : Good c m0 m → Tri c N m0 ps m Q) : Tri c N m0 ps m Q := fun pc L pc' L' e a b g => h g pc L pc' L' e a b g
theorem eats_append {ps qs : List Pat} {pc pc' : Nat} {L L' : Ops} (h : eats (ps ++ qs) pc L = some (pc', L')) :
    ∃ q l, eats ps pc L = some (q, l) ∧ eats qs q l = some (pc', L') := by
  induction ps generalizing pc L with
  | nil => exact ⟨_, _, rfl, h⟩
  | cons p ps ih =>
    rw [List.cons_append, eats] at h
    rw [eats]
    split at h
    · rw [force_eq] at h ⊢; exact ih h
    · cases h
theorem shows_append {b pc q : Nat} {L l : Ops} (h : eats (ps.map (·.1)) pc L = some (q, l)) :
    shows b (ps ++ qs) pc L = shows b ps pc L ++ shows b qs q l := by
  induction ps generalizing pc L with
  | nil => cases h; rfl
  | cons p ps ih =>
    rw [List.map_cons, eats] at h
    rw [List.cons_append, shows, shows]
    split at h
    · rename_i e; rw [force_eq] at h; simp only [e, ih h, List.append_assoc]
    · cases h
theorem Tri.append (h : Tri c N m0 ps m fun m' => Tri c N m0 qs m' Q) : Tri c N m0 (ps ++ qs) m Q := fun pc L pc' L' e a b g => by
  rw [List.map_append] at e
  obtain ⟨q, l, e1, e2⟩ := eats_append e
  obtain ⟨n, m1, h1, h2, h3, h4, h5, h6⟩ := h pc L q l e1 a b g
  obtain ⟨n', m2, k1, k2, k3, k4, k5, k6⟩ := h6 q l pc' L' e2 h4 h3 h5
  refine ⟨n + n', m2, ?_, (h2.trans k2).cast rfl ?_, k3, k4, k5, k6⟩
  · simp only [costs, List.map_append, List.sum_append] at *; omega
  · rw [shows_append e1, List.map_append]
theorem Tri.cons {p : Pat × List Nat} (h : Tri c N m0 [p] m fun m' => Tri c N m0 qs m' Q) : Tri c N m0 (p :: qs) m Q :=
  Tri.append (ps := [p]) h

/-- t, but for ip. -/
def Is (t m : State) : Prop := m.r = t.r ∧ m.mem = t.mem ∧ m.flag = t.flag
theorem Is.reg {t m : State} (h : Is t m) (r : Nat) : m.reg r = t.reg r := by rw [State.reg, h.1]; rfl
theorem reg_put {d v r : Nat} (h : m.r.size = 64) (hd : d < 64) : (m.set d v).reg r = if r = d then v else m.reg r := by
  show rd (wr m.r d v) r = _
  rw [rd_wr]; by_cases e : r = d <;> simp [e, h, hd, State.reg]
theorem toList_reg (h : m.r.size = 64) : m.r.toList = (List.range 64).map m.reg := by
  refine List.ext_getElem (by simp [h]) fun i a _ => ?_
  have : i < m.r.size := by simpa using a
  simp [State.reg, rd, this]
theorem Sized.put {d v : Nat} (h : Sized m) (hv : v < 2 ^ (if d < 32 then 64 else 128)) : Sized (m.set d v) := by
  refine ⟨by simp [State.set, wr, h.1], fun r => ?_⟩
  show rd (wr m.r d v) r < _
  rw [rd_wr]; split
  · rename_i e; rw [e.1]; exact hv
  · exact h.2 r
def Mop.sinks : Mop → Bool | .push .. | .call .. => true | _ => false
theorem eats_one {p : Pat} {pc : Nat} {L : Ops} : eats [p] pc L = p.eat pc L := by
  rw [eats]; split
  · rename_i e; rw [force_eq, e]; rfl
  · rename_i e; rw [e]
theorem shows_one {p : Pat} {w : List Nat} {b pc : Nat} {L : Ops} : shows b [(p, w)] pc L = p.shows (b + pc) w L := by
  rw [shows]; split <;> simp [shows]
theorem Dec.step' {pc n : Nat} {o : Mop} {t : State} {w : List Nat} (hN : Covers c N) (h : Dec c m0 pc o n)
    (ip : m.ip = c.P.code + pc) (hf : Fixed c m0 m)
    (sp : m.reg c.T.sp = t.reg c.T.sp ∨ o.sinks = true ∨ m.reg c.T.sp < t.reg c.T.sp ∧ t.reg c.T.sp ≤ c.top + c.over)
    (run : o.run c.rights { m with ip := c.P.code + (pc + n) } m.flag = some (t, w)) :
    Steps N 1 m [.leak ((c.P.code + pc) :: w)] t :=
  h.step hN ip hf run (sp.imp_right (.imp_left fun k => by cases o <;> first | rfl | cases k))
/-- An operation that does not jump. -/
theorem Tri.op (hN : Covers c N) {o : Mop} {w : List Nat} {t : State}
    (run : ∀ x, o.run c.rights { m with ip := x } m.flag = some ({ t with ip := x }, w))
    (sp : m.reg c.T.sp = t.reg c.T.sp ∨ o.sinks = true ∨ m.reg c.T.sp < t.reg c.T.sp ∧ t.reg c.T.sp ≤ c.top + c.over)
    (g : Good c m0 t) (h : ∀ m', Is t m' → Q m') : Tri c N m0 [(.op o, w)] m Q := fun pc L pc' L' e a b g0 => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rw [shows_one]
  rcases L with _ | ⟨⟨o', n⟩, l⟩
  · cases e
  · simp only [Pat.eat] at e
    split at e <;> cases e
    rename_i e; subst e
    exact ⟨1, { t with ip := c.P.code + (pc + n) }, Nat.le_refl _, a.1.step' hN b g0.fixed sp (run _), rfl, a.2,
      ⟨g.regs, g.size, g.fixed⟩, h _ ⟨rfl, rfl, rfl⟩⟩
/-- An operation that sets one register, other than sp; the flags stay, or are lost. -/
theorem Tri.set (hN : Covers c N) {o : Mop} {w : List Nat} {d v : Nat} {f : Option (Nat × Nat)}
    (run : ∀ x, o.run c.rights { m with ip := x } m.flag = some ({ m.set d v with flag := f, ip := x }, w))
    (hd : d ≠ c.T.sp ∧ d < 64) (hv : v < 2 ^ (if d < 32 then 64 else 128))
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = f → (∀ r, m'.reg r = if r = d then v else m.reg r) → Q m') :
    Tri c N m0 [(.op o, w)] m Q := .good fun g =>
  have e := fun r => reg_put (v := v) (r := r) g.regs.1 hd.2
  Tri.op (t := { m.set d v with flag := f }) hN run (.inl ((e _).trans (if_neg hd.1.symm)).symm)
    ⟨g.regs.put hv, g.size, g.fixed⟩ fun m' k => h m' k.2.1 k.2.2 fun r => (k.reg r).trans (e r)

end Small
