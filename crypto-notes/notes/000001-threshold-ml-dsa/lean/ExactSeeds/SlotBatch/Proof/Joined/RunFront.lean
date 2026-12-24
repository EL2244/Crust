import ExactSeeds.SlotBatch.Proof.Joined.RunRules
import ExactSeeds.SlotBatch.Proof.Joined.RunMessage
import ExactSeeds.SlotBatch.Proof.Joined.RunTwin
/-! The three acts of a run through the order of acts, on both sides. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SlotRuns.Engine (front parties wires closes speaks Mem Sight)
open Protocol (Local)
open ExactSeeds.Proof (challenges_eq chalOf)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {ρ : Rule} (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
  (φ : ℕ → ℕ) (i : G.H) (hid : G.Streams) (streams : J.State → G.H → G.Streams) (st : J.State) (m : G.Mem ρ)
  (x : Protocol.State Γ.N (Held ρ))

/-- Two lists of views stand side by side, and all of them go on from first views. -/
structure RunViews (l l' : List (Option (Bool × G.Sight))) : Prop where
  pairs : List.Forall₂ (fun u u' : Option (Bool × G.Sight) => match u, u' with
    | some u, some u' => u'.1 = u.1 ∧ Sights φ (image a.2 s) (st.party i).mem u.2 u'.2
    | none, none => True
    | _, _ => False) l l'
  walked : (∀ o ∈ l, ∀ y ∈ o, Walked H a s y.2) ∧ ∀ o ∈ l', ∀ y ∈ o, Walked H a s y.2
/-- True points and equal streams for a request with its slots. -/
def Fed (r : RunReq Γ.N) (l : G.Plan) : Prop :=
  Shared φ (st.party i).mem (st.party i).books r l (st.points a s i) (wires (Wire.value a.2 s x.values) m.named (some i))
    (streams st i) (hid.mix C m.streams) ∧ (streams st i).mac = (hid.mix C m.streams).mac
/-- The results of an act. -/
structure Did (y : G.Answer noRule × G.Mem noRule × Local Γ.N) (y' : G.Answer ρ × G.Mem ρ × Protocol.State Γ.N (Held ρ)) : Prop where
  answer : Answer.of J y'.1 = Answer.of J y.1
  mem : y'.2.1 = { m with runs := update m.runs i (y'.2.1.runs i) }
  views : RunViews H a s φ i st (y.2.1.runs i) (y'.2.1.runs i)
  ruled : Ruled H C a s φ (st.party i).mem.reqs i (st.party i).mind x y.2.2 y'.2.2

variable {H C a s φ i hid streams st m x}
theorem pairs_set {α β : Type} {P : α → β → Prop} {l l' o o'} (h : List.Forall₂ P l l') (k : P o o') (n : ℕ) :
    List.Forall₂ P (l.set n o) (l'.set n o') := by
  induction h generalizing n with
  | nil => exact .nil
  | cons r t ih => cases n; exacts [.cons k t, .cons r (ih _)]
theorem RunViews.set {l l'} (h : RunViews H a s φ i st l l') (n : ℕ) {o o' : Option (Bool × G.Sight)} (k : RunViews H a s φ i st [o] [o']) :
    RunViews H a s φ i st (l.set n o) (l'.set n o') := by
  refine ⟨?_, fun y l => (List.mem_or_eq_of_mem_set l).elim (h.walked.1 y) fun e => k.walked.1 y (by simp [e]),
    fun y l => (List.mem_or_eq_of_mem_set l).elim (h.walked.2 y) fun e => k.walked.2 y (by simp [e])⟩
  exact pairs_set h.pairs (List.forall₂_cons.1 k.pairs).1 n
theorem RunViews.append {l l' k k'} (h : RunViews H a s φ i st l l') (t : RunViews H a s φ i st k k') :
    RunViews H a s φ i st (l ++ k) (l' ++ k') :=
  ⟨List.rel_append h.pairs t.pairs, fun y l => (List.mem_append.1 l).elim (h.walked.1 y) (t.walked.1 y),
    fun y l => (List.mem_append.1 l).elim (h.walked.2 y) (t.walked.2 y)⟩
theorem RunViews.none : RunViews H a s φ i st [none] [none] := ⟨.cons trivial .nil, by simp, by simp⟩
theorem RunViews.some {b u u'} (h : Sights φ (image a.2 s) (st.party i).mem u u') (w : Walked H a s u) (w' : Walked H a s u') :
    RunViews H a s φ i st [some (b, u)] [some (b, u')] := 
  ⟨.cons ⟨rfl, h⟩ .nil, by simpa [-Bool.forall_bool] using w, by simpa [-Bool.forall_bool] using w'⟩
theorem RunViews.get {l l'} (h : RunViews H a s φ i st l l') (n : ℕ) : (∃ b u u', l[n]? = .some (.some (b, u)) ∧
    l'[n]? = .some (.some (b, u')) ∧ Sights φ (image a.2 s) (st.party i).mem u u' ∧ Walked H a s u ∧ Walked H a s u') ∨
    ((∀ y, l[n]? ≠ .some (.some y)) ∧ ∀ y, l'[n]? ≠ .some (.some y)) := by
  have e := h.pairs.length_eq
  by_cases k : n < l.length
  · have r := h.pairs.get k (e ▸ k)
    have w := h.walked.1 _ (List.getElem_mem k)
    have w' := h.walked.2 _ (List.getElem_mem (e ▸ k))
    simp only [List.getElem?_eq_getElem k, List.getElem?_eq_getElem (e ▸ k), List.get_eq_getElem] at r ⊢
    generalize l[n] = o at *
    generalize l'[n] = o' at *
    rcases o with _ | ⟨b, u⟩ <;> rcases o' with _ | ⟨b', u'⟩
    · simp
    · exact r.elim
    · exact r.elim
    · obtain ⟨rfl, r⟩ : b' = b ∧ _ := r
      exact .inl ⟨_, u, u', rfl, rfl, r, w _ rfl, w' _ rfl⟩
  · simp [List.getElem?_eq_none (not_lt.1 k), List.getElem?_eq_none (e ▸ not_lt.1 k)]

variable {Q : Type} {R : Q → Type} {cap : ℕ} (hR : RulesRenamed) (V : Γ.Valid) {p : Local Γ.N} {z : Protocol.State Γ.N (Held ρ)}
  {μ : G.Mem noRule} {μ' : G.Mem ρ} (e : μ' = { m with runs := update m.runs i (μ'.runs i) })
  (v : RunViews H a s φ i st (μ.runs i) (μ'.runs i)) (r : Ruled H C a s φ (st.party i).mem.reqs i (st.party i).mind x p z)
include e v r
theorem Did.put (n : ℕ) {o o'} (k : RunViews H a s φ i st [o] [o']) {y y'} (w : Answer.of J y' = Answer.of J y) :
    Did H C a s φ i st m x (y, μ.put i n o, p) (y', μ'.put i n o', z) := by
  refine ⟨w, ?_, ?_, r⟩
  · rw [e]; simp [Mem.put]
  · simpa only [Mem.put, update_self] using v.set n k
theorem twin_speaks {k' : ℕ} (F : G.Fits C k') (n : ℕ) {u u'} (k : Sights φ (image a.2 s) (st.party i).mem u u')
    (d : Fed C a s φ i hid streams st m x u.req u.plan) (came : (⟨H, Γ, G, noRule, C, 0, k', a, s, F⟩ : SlotRuns.Proof.Setup).Grown u)
    (w : u.Goes (image a.2 s) → Walked H a s u ∧ Walked H a s u') (o o') :
    Double (Did H C a s φ i st m x) (speaks (a, image a.2 s) (side H C a s streams st i) μ i n u o p)
      (speaks (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) (a, image a.2 s)
        (parties ρ C cap (fun y => pure (H y)) a s hid) μ' i n u' o' z) := by
  refine .pure ?_
  have g := k.like.goes (image a.2 s)
  have t : Engine.message a.2 (image a.2 s) _ _ u' i = Engine.message a.2 (image a.2 s) _ _ u i :=
    Sights.message (X := ⟨H, Γ, G, noRule, C, 0, k', a, s, F⟩) k d.1 came i
  refine Did.put e v r n ?_ ?_
  · simp only [g]
    split_ifs with c
    exacts [.some k (w c).1 (w c).2, .none]
  · have n : μ'.named = m.named ∧ μ'.streams = m.streams := by rw [e]; exact ⟨rfl, rfl⟩
    simp only [Answer.of, r.rest.1, n.1, n.2, t]
include hR V in
theorem twin_closes (n : ℕ) : Double (Did H C a s φ i st m x) (closes (side H C a s streams st i) μ i n p)
    (closes (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) (parties ρ C cap (fun y => pure (H y)) a s hid) μ' i n z) := by
  obtain ⟨o, p', o', z', k, k', -, r'⟩ := r.ready.one (C := C) J (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) cap hR V
    (x := .closeRun i n) rfl rfl
  simp only [closes, side, parties]
  rw [k, show Engine.memory ρ C cap _ a s (.closeRun i n) z = _ from k']
  exact .pure (Did.put e v (r.trans r') n .none rfl)
end ExactSeeds.SlotBatch.Joined.Proof
