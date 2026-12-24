import ExactSeeds.Robust.Proof.FactsPaths
import ExactSeeds.Robust.Proof.Rules
/-! Where the attempts of an audit come from. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Place)
variable {X : Setup} {u v : X.G.Sight} {y : X.G.Dg × X.G.Coins} {a : ℕ} {m : X.Mem} {T : X.Tb} {z : X.Shut} {s s' : X.G.Seen}

/-- A round that refuses an attempt is no reveal. -/
theorem Closes.not_reveals (_ : X.InRun m T u) (h : X.Closes T u z) : ¬ u.Reveals X.t := by
  rintro ⟨k, a, g, q⟩
  obtain ⟨e, y, -, -, r, b, -, -, -, f, -⟩ := h
  rw [show u.said X.t e = .pass by simp only [Sight.said, q]] at f
  rcases refuses_step f with ⟨_, _, -, n⟩ | ⟨_, _, -, n⟩ | ⟨_, _, _, -, n⟩ <;> cases n

/-! ## What the forms of Table 2 read -/

/-- The part of what a party holds on an attempt that the places of Table 2 read. -/
def plainPart (s : X.G.Seen) : X.G.Seen :=
  { s with
    ct := [], wt := Classical.arbitrary _, z := 0
    got := fun | .plain c x => s.got (.plain c x) | .level .. => 0 | .opened .. => 0 }
theorem plainPart_pair (h : X.G.Hand) : (plainPart s).pair h = s.pair h := by
  funext c x n
  rcases c with _ | _ | _ <;> cases x <;> rfl
theorem plainPart_line (h : X.G.Hand) (c : Rg) (x : Place X.Γ.σ c) : (plainPart s).line X.A h c x = s.line X.A h c x := by
  rcases c with _ | _ | _ <;> cases x <;> rfl
theorem plainPart_known (c : Rg) (x : Place X.Γ.σ c) : (plainPart s).known c x = s.known c x := by
  rcases c with _ | _ | _ <;> cases x <;> rfl
theorem plainPart_part (h : X.G.Store) (cubic : Bool) (c : Rg) (x : Place X.Γ.σ c) (t : X.G.Sl) :
    (plainPart s).part X.A h cubic c x t = s.part X.A h cubic c x t := by
  have cross (k : X.G.Hand) : (plainPart s).cross k = s.cross k := by funext c x; simp only [Seen.cross, plainPart_pair]
  simp only [Seen.part, Seen.products, Seen.less, plainPart_pair, cross, plainPart_line, plainPart_known]
  rfl
theorem plain_congr (V : X.Vals) (e : plainPart s = plainPart s') (cubic : Bool) (c : Rg) (x : Place X.Γ.σ c) :
    V.plain s cubic c x = V.plain s' cubic c x := by
  simp only [Vals.plain, ← plainPart_part (s := s), ← plainPart_part (s := s'), e]
theorem plainPart_eq (h₁ : s.name = s'.name ∧ s.kept = s'.kept ∧ s.fresh = s'.fresh ∧ s.tag = s'.tag ∧ s.lay = s'.lay ∧ s.slot = s'.slot)
    (h₂ : s.gate = s'.gate ∧ s.doubt = s'.doubt ∧ s.c = s'.c) (h₃ : ∀ c w, s.got (.plain c w) = s'.got (.plain c w)) :
    plainPart s = plainPart s' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h₁
  obtain ⟨b₁, b₂, b₃⟩ := h₂
  simp only [plainPart, a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, b₃, h₃]

/-! ## The rounds of an audit -/

theorem audit_step {l} (h : u.task = .audit l) : u.step X.t = .levels 0 0 ∨ u.step X.t = .commit .first 0 0 ∨
    u.step X.t = .reveal .first 0 0 ∨ u.step X.t = .stop := by
  unfold Sight.step
  split <;> simp_all
theorem arm_audit {l} (h : u.task = .audit l) : ((u.arm X.t y).seen a).gate = (u.seen a).gate ∧
    ((u.arm X.t y).seen a).doubt = (u.seen a).doubt ∧ ((u.arm X.t y).seen a).c = (u.seen a).c := by
  refine ⟨?_, ?_, rfl⟩ <;> simp only [Sight.arm] <;> split
  · rename_i k; cases h.symm.trans k
  · rfl
  · rename_i k
    have := audit_step (u := { u with view := u.view ++ u.skips X.t, prev := u.g, g := y.1, last := fun c => (y.2 c).1 }) h
    simp [k] at this
  · rfl
/-- An audit keeps the gate, the places in doubt and the challenge of each attempt. -/
theorem after_audit {l} (p : X.After u v) (h : u.task = .audit l) : (v.seen a).gate = (u.seen a).gate ∧
    (v.seen a).doubt = (u.seen a).doubt ∧ (v.seen a).c = (u.seen a).c := by
  induction p with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @tail w _ p s ih =>
    obtain ⟨e, y, -, rfl⟩ := s
    have k : w.task = .audit l := (after_task p).trans h
    have q : w.au = true := au_iff.2 ⟨l, by simp only [Sight.key, k]⟩
    obtain ⟨a₁, a₂, a₃⟩ := ih
    unfold next Sight.next
    rw [← a₁, ← a₂, ← a₃]
    refine ⟨(arm_audit (l := l) (by exact k)).1.trans rfl, (arm_audit (l := l) (by exact k)).2.1.trans rfl, ?_⟩
    show (if w.au then ((w.seen a).ct, (w.seen a).c) else X.ch w e a).2 = _
    rw [if_pos q]
/-- Each attempt of an audit comes from a round of a run of the table, which stands directly before the first view of the audit. -/
theorem Leads.member (h : X.Leads m T v) (q : v.au = true) (l : a < v.count) : ∃ v₀ u s, X.Leads m T v₀ ∧ ReflTransGen (X.Steps T) v₀ v ∧
    X.InRun m T u ∧ X.Closes T u s ∧ X.Before m T u v₀ ∧ u.O = v.O ∧ (v.seen a).name = s.2.2.name ∧
    (∀ c w, (v.seen a).got (.plain c w) = s.2.2.got (.plain c w)) ∧
    (∀ V : X.Vals, ∀ cubic c w, V.plain (v.seen a) cubic c w = V.plain s.2.2 cubic c w) ∧
    ∀ k b (i : Fin 5) c w, i.val = a → ((v.test k b).covers i c w ↔ s.1.Left c w) := by
  obtain ⟨z, zs, g, n, t, p⟩ := h.inAudit q
  rw [path_count p, auditing_count] at l
  have e : (z :: zs).getD a z = (z :: zs)[a] := List.getD_eq_getElem _ _ l
  obtain ⟨u, k, c⟩ := n.2 _ (List.getElem_mem l)
  have b : X.Before m T u (auditing X.t z zs g) := .inr ⟨z, zs, g, n, t, rfl, _, List.getElem_mem l, c⟩
  have A := path_after p
  have task : v.task = .audit ((z :: zs).map (·.1)) := after_task A
  rw [← e] at c
  have got c w : (v.seen a).got (.plain c w) = ((z :: zs).getD a z).2.2.got (.plain c w) :=
    got_same A fun u' a₁ _ k => ((Grown.holds_lt ⟨_, n.first g, a₁⟩ k).2.2.2 ((after_key a₁).2.2.2.2.1.trans auditing_au)).2.2 c w rfl
  have rest := after_audit (a := a) A rfl
  have first := arm_audit (a := a) (y := g) (l := (z :: zs).map (·.1))
    (u := ⟨.audit ((z :: zs).map (·.1)), [], 0, 0, g.1, g.1, Classical.arbitrary _, fun a => ((z :: zs).getD a z).2.2⟩) rfl
  refine ⟨_, u, _, .audit n t, p, k, c, b, b.O.symm.trans (path_O p).symm, (after_names A a).1, got, fun V => plain_congr V
    (plainPart_eq (after_names A a) ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩ got), ?_⟩
  rintro k b i c w rfl
  simp only [Sight.test, task, e, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.mem_def, Option.some.injEq,
    exists_eq_left']
end ExactSeeds.Robust.Proof.Setup
