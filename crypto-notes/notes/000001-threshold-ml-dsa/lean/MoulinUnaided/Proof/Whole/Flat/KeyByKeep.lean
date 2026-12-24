import MoulinUnaided.Proof.Whole.Flat.KeyByTwo
import MoulinUnaided.Proof.Whole.Flat.KeyByUpBase
import MoulinUnaided.Proof.Whole.Flat.KeyPlanAfter
open MoulinUnaided.Whole.Lines.KeyPairs
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads)
open MoulinUnaided.Whole.CrsLayer (Watched watch shut)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern)
open MoulinUnaided.Whole.Lines.KeyPairs (Takes spare)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine (Digest Echo)
open MoulinUnaided.Engine.Shared.Sides (retask)
variable {G : Setup} {l : Places} {g : Table G} {nb : ℕ} {x z : Fin 128}

abbrev Ghost (G : Setup) := List (Party G × Digest (eng G)) × List (Fin 128 × Fin 128)
def added (o : List ℕ) : Option (Party G × Digest (eng G) × Option Echo) → List (Party G × Digest (eng G))
  | some (j, (⟨.make ρ⟩, l), some .four) => if o = [] then [] else [(j, ⟨.make ρ⟩, l)]
  | _ => []
theorem heard_eq (τ : Watched (eng G)) (o y) : τ.heard o y = (added o y ++ τ.1, τ.2) := by
  unfold Watched.heard added
  split
  · dsimp only; split_ifs <;> rfl
  · next h =>
    split
    · exact absurd rfl (h _ _ _)
    · rfl
theorem mem_added {o y} {e : Party G × Digest (eng G)} (h : e ∈ added o y) : ∃ a ∈ y, e.2.1 = a.2.1.1 ∧ ∃ ρ, e.2.1 = ⟨.make ρ⟩ := by
  unfold added at h
  split at h
  · split_ifs at h
    · cases h
    · cases List.mem_singleton.1 h; exact ⟨_, rfl, rfl, _, rfl⟩
  · cases h
def places (o : List (Party G × Digest (eng G))) (d : Digest (eng G)) : Fin 128 × Fin 128 :=
  match d.1.kind with | .make ρ => (spot G ρ, shut o ρ d) | _ => 0
def ghost : (y : Ask G) → Reply y → St G → St G → Ghost G → Ghost G
  | .move (.reply c ..), o, _, s', γ => (added o.2 (seen s')[c]? ++ γ.1, γ.2)
  | .move (.pass c _), o, s, _, γ => if o.1.isSome then (γ.1, γ.2 ++ [(seen s)[c]?.elim 0 fun y => places γ.1 y.2.1]) else γ
  | _, _, _, _, γ => γ
variable (l g nb) in
def haunted (y : Ask G) (u : St G × Ghost G) : PMF (Reply y × St G × Ghost G) :=
  (step l g nb true y u.1).map fun r => (r.1, r.2, ghost y r.1 u.1 r.2 u.2)
variable (x z) in
def Ours (e : Party G × Digest (eng G)) : Bool := decide (∃ ρ, e.2.1 = ⟨.make ρ⟩ ∧ Lines.KeyPairs.Takes G x z ρ)
variable (x z) in
structure Notes (gs : Gates G) (γ : Ghost G) (τ : Watched (eng G)) : Prop where
  opened : τ.1 = γ.1.filter (Ours x z)
  count : τ.2.1 = gs.count true
  length : γ.2.length = gs.length
  listed : ∀ r' ∈ τ.2.2, ∃ r y, gs.pick true r = some r' ∧ gs[r]? = some y ∧ y.makes ∧ ∀ c ∈ γ.2[r]?, c.2 ≠ z
  placed : ∀ (r : ℕ) (y : Passed G) ρ, gs[r]? = some y → y.task.kind = .make ρ →
    ∃ c, γ.2[r]? = some (spot G ρ, c) ∧ (c = spot G ρ ∨ c.castLE (by decide) ∉ pattern (eng G) ρ)
theorem shut_free (o) (ρ) (d : Digest (eng G)) : shut o ρ d = spot G ρ ∨ (shut o ρ d).castLE (by decide) ∉ pattern (eng G) ρ := by
  unfold shut
  rcases e : Option.filter _ _ with _ | c
  · exact .inl rfl
  · exact .inr (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2)
theorem shut_ours {o : List (Party G × Digest (eng G))} {ρ L} (h : Lines.KeyPairs.Takes G x z ρ) :
    shut (G := eng G) (o.filter (Ours x z)) ρ (⟨.make ρ⟩, L) = shut (G := eng G) o ρ (⟨.make ρ⟩, L) := by
  unfold shut
  rw [List.find?_filter]
  congr 4
  funext e
  simp only [Ours, decide_eq_true_eq, decide_eq_decide]
  exact and_iff_right_of_imp fun q => ⟨ρ, congrArg Prod.fst q, h⟩
variable {s : St G} {m : Marks G} {t : Bool → St G}
theorem Rel.seen (h : Rel l (Lines.KeyPairs.Takes G x z) s (m, t)) (c : ℕ) : let b := m.runs[c]?.elim false (·.1)
    ((Pairs.seen s)[c]? = none ∧ (Pairs.seen (t b))[c]? = none ∧ m.runs[c]? = none) ∨ ∃ j d e y, (Pairs.seen s)[c]? = some (j, d, e) ∧
      m.runs[c]? = some (b, j, d.1) ∧ (Pairs.seen (t b))[c]? = some (j, (y, d.2), e) ∧
      (∀ ρ, d.1 = ⟨.make ρ⟩ → y = d.1 ∧ b = decide (Lines.KeyPairs.Takes G x z ρ)) ∧ ∀ ρ, y = ⟨.make ρ⟩ → d.1 = ⟨.make ρ⟩ := by
  intro b
  cases e : s.2.1.runs[c]? with
  | none => exact .inl ⟨by simp [Pairs.seen, shown, e], by simp [Pairs.seen, shown, (h.past e).2], (h.past e).1⟩
  | some a =>
    obtain ⟨b', y, h₀, -, -, h₃, h₄⟩ := h.sided e
    obtain rfl : b' = b := by simp only [b, h₃, Option.elim]
    refine .inr ⟨a.party, a.dg.back, a.wait.bind (·.1), y.back, by simp [Pairs.seen, shown, e], h₃,
      by simp [Pairs.seen, shown, h₄, retask, Digest.back], fun ρ q => ?_, fun ρ q => ?_⟩
    · have q : a.dg.1.back = ⟨.make ρ⟩ := q
      rw [q] at h₀
      exact ⟨(Prod.mk.inj h₀).2.symm.trans q.symm, (Prod.mk.inj h₀).1.symm⟩
    · show a.dg.1.back = _
      rw [q] at h₀
      generalize a.dg.1.back = k at h₀
      obtain ⟨_ | _ | _⟩ := k <;> cases (Prod.mk.inj h₀).2
      rfl
variable {γ : Ghost G} {τ : Watched (eng G)}
theorem Notes.reply (n : Notes x z m.gates γ τ) (h : Rel l (Lines.KeyPairs.Takes G x z) s (m, t)) (c : ℕ) (o) :
    Notes x z m.gates (added o (seen s)[c]? ++ γ.1, γ.2) (if m.runs[c]?.elim false (·.1) then τ.heard o (seen (t true))[c]? else τ) := by
  have key : (if m.runs[c]?.elim false (·.1) then added o (seen (t true))[c]? else []) = (added o (seen s)[c]?).filter (Ours x z) := by
    obtain ⟨a, -, b⟩ | ⟨j, ⟨y', L⟩, e, y, a, -, b, k, k'⟩ := h.seen c
    · rw [a, b]; rfl
    by_cases q : ∃ ρ, y' = ⟨.make ρ⟩
    · obtain ⟨ρ, rfl⟩ := q
      obtain ⟨rfl, side⟩ := k ρ rfl
      split_ifs with w
      · rw [w] at b side
        rw [a, b]
        refine (List.filter_eq_self.2 fun u hu => decide_eq_true ?_).symm
        obtain ⟨_, ⟨⟩, r, -⟩ := mem_added hu
        exact ⟨ρ, r, of_decide_eq_true side.symm⟩
      · refine (List.filter_eq_nil_iff.2 fun u hu w' => w ?_).symm
        rw [a] at hu
        obtain ⟨_, ⟨⟩, r, -⟩ := mem_added hu
        obtain ⟨ρ', r', w'⟩ := of_decide_eq_true w'
        cases r.symm.trans r'
        exact side.trans (decide_eq_true w')
    · have e₁ : added o (seen s)[c]? = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by
        rw [a] at hu
        obtain ⟨_, ⟨⟩, r, ρ, r'⟩ := mem_added hu
        exact q ⟨ρ, r.symm.trans r'⟩
      rw [e₁]
      split_ifs with w
      · rw [w] at b
        refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
        rw [b] at hu
        obtain ⟨_, ⟨⟩, r, ρ, r'⟩ := mem_added hu
        exact q ⟨ρ, k' ρ (r.symm.trans r')⟩
      · rfl
  rw [heard_eq]
  split_ifs at key ⊢ <;> exact ⟨by rw [List.filter_append, ← key, ← n.opened] <;> rfl, n.count, n.length, n.listed, n.placed⟩
theorem Notes.gate (n : Notes x z m.gates γ τ) (h : Rel l (Lines.KeyPairs.Takes G x z) s (m, t)) {c : ℕ} {y} (e : m.runs[c]? = some y) :
    Notes x z (m.pass y.1 y.2.2).gates (γ.1, γ.2 ++ [(seen s)[c]?.elim 0 fun y => places γ.1 y.2.1])
      (if y.1 then τ.passed z (seen (t true))[c]? else τ) := by
  obtain ⟨-, -, b⟩ | ⟨j, ⟨y', L⟩, w, y'', a, e', b, k, k'⟩ := h.seen c
  · cases e.symm.trans b
  simp only [e, Option.elim, Option.some.injEq] at e' b k
  obtain ⟨u, hu, side, task⟩ : ∃ u : Passed G, (m.pass y.1 y.2.2).gates = m.gates ++ [u] ∧ u.side = y.1 ∧ u.task = y' :=
    ⟨_, rfl, rfl, congrArg (·.2.2) e'⟩
  rw [hu, a, Option.elim_some]
  have old (r') (q : r' ∈ τ.2.2) : ∃ r v, Gates.pick (m.gates ++ [u]) true r = some r' ∧ (m.gates ++ [u])[r]? = some v ∧ v.makes ∧
      ∀ c ∈ (γ.2 ++ [places γ.1 (y', L)])[r]?, c.2 ≠ z := by
    obtain ⟨r, v, p₁, p₂, p₃, p₄⟩ := n.listed r' q
    have lt := (List.getElem?_eq_some_iff.1 p₂).1
    exact ⟨r, v, (Gates.pick_append lt).trans p₁, (List.getElem?_append_left lt).trans p₂, p₃,
      by rwa [List.getElem?_append_left (n.length ▸ lt)]⟩
  have placed (r : ℕ) (v : Passed G) (ρ) (p : (m.gates ++ [u])[r]? = some v) (q : v.task.kind = .make ρ) : ∃ c, (γ.2 ++ [places γ.1 (y', L)])[r]? =
      some (spot G ρ, c) ∧ (c = spot G ρ ∨ c.castLE (by decide) ∉ pattern (eng G) ρ) := by
    by_cases lt : r < m.gates.length
    · rw [List.getElem?_append_left lt] at p
      rw [List.getElem?_append_left (n.length ▸ lt)]
      exact n.placed r v ρ p q
    obtain rfl : r = m.gates.length := by have := (List.getElem?_eq_some_iff.1 p).1; simp at this; omega
    rw [List.getElem?_concat_length] at p
    cases p
    rw [← n.length, List.getElem?_concat_length]
    exact ⟨_, by simp only [places, ← task, q], shut_free γ.1 ρ (y', L)⟩
  have len : (γ.2 ++ [places γ.1 (y', L)]).length = (m.gates ++ [u]).length := by simp [n.length]
  split_ifs with own
  swap
  · exact ⟨n.opened, by rw [Gates.count_append, if_neg (side ▸ own)]; exact n.count, len, old, placed⟩
  rw [own] at b
  refine ⟨n.opened, by rw [Gates.count_append, if_pos (side.trans own)]; exact congrArg (· + 1) n.count, len, fun r' q => ?_, placed⟩
  simp only [Watched.passed] at q
  split_ifs at q with new
  swap
  · exact old r' q
  rcases List.mem_cons.1 q with rfl | q
  swap
  · exact old r' q
  rw [b] at new
  obtain ⟨_, ⟨⟩, ρ, r, ne⟩ := new
  obtain rfl : y' = ⟨.make ρ⟩ := k' ρ r
  obtain rfl : y'' = ⟨.make ρ⟩ := r
  refine ⟨m.gates.length, u, by rw [Gates.pick_last, if_pos (side.trans own), n.count], List.getElem?_concat_length,
    by simp [Passed.makes, task], fun c q => ?_⟩
  rw [← n.length, List.getElem?_concat_length] at q
  cases q
  rwa [n.opened, shut_ours (of_decide_eq_true ((k ρ rfl).2.symm.trans own))] at ne
end MoulinUnaided.Whole.Marking.Spot.Pairs
