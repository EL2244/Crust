import ExactSeeds.Robust.Proof.Join.BatchMove
/-! # The asks at the end of a batch -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

variable {Γ : Profile} {G : Engine Γ} {H : Bytes → Out} {cap : ℕ} {a : Rho × Mat} {s : Pair}

/-- The ask closes an attempt or drops an item of batch `n` at party `i`. -/
def Clears {ρ : Rule} (i : Fin Γ.N) (n : ℕ) : Robust.Ask Γ ρ → Prop
  | .closeAttempt j x | .drop j _ x => j = i ∧ x.1 = n
  | _ => False

theorem clears_unused {ρ : Rule} (i : G.H) (n : ℕ) (r : BatchReq Γ.N) (γ : Part → ℕ → Prop) :
    ∀ x ∈ (unused i n r γ : List (Robust.Ask Γ ρ)), Clears i n x := by
  intro x hx
  simp only [unused, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem unused_on {ρ ρ' : Rule} (φ : ℕ → ℕ) (i : G.H) (n : ℕ) (r : BatchReq Γ.N) (γ : Part → ℕ → Prop) :
    (unused i (φ n) r γ : List (Robust.Ask Γ ρ')) = (unused (ρ := ρ) i n r γ).map (onAsk φ) := by
  simp only [unused, List.map_append, List.map_map]
  rfl

theorem memory_clears {Q : Type} {R : Q → Type} {ρ : Rule} {hash : Bytes → Prog Q R Out} {i : G.H} {n : ℕ} {x : Robust.Ask Γ ρ}
    (hx : Clears i n x) {st st' : Robust.State Γ (Held ρ)} {o} (e : memory (G := G) ρ cap hash a s x st = pure (o, st')) :
    st'.signed = st.signed ∧ st'.given = st.given ∧ st'.batches = st.batches ∧ (st'.party i).runs = (st.party i).runs ∧
      (st'.party i).joined = (st.party i).joined := by
  cases x with
  | closeAttempt j x =>
    obtain ⟨rfl, -⟩ := hx
    simp only [memory, Robust.host] at e
    split_ifs at e <;> cases pure_inj e <;> simp [Local.close]
  | drop j k x =>
    obtain ⟨rfl, -⟩ := hx
    simp only [memory, Robust.host] at e
    split_ifs at e <;> cases pure_inj e <;> simp
  | _ => exact hx.elim
theorem rules_clears {J : Setup Γ G} {i : G.H} {n : ℕ} {x : Robust.Ask Γ noRule} (hx : Clears i n x) {reqs} {p p' : Local Γ} {o}
    (e : rules (J := J) H a s i reqs x p = pure (o, p')) : p'.runs = p.runs ∧ p'.joined = p.joined := by
  cases x with
  | closeAttempt j x =>
    obtain ⟨rfl, -⟩ := hx
    simp only [rules, memory, Robust.host] at e
    split_ifs at e <;> cases pure_inj e <;> simp [Local.close]
  | drop j k x =>
    obtain ⟨rfl, -⟩ := hx
    simp only [rules, memory, Robust.host] at e
    split_ifs at e <;> cases pure_inj e <;> simp
  | _ => exact hx.elim
theorem rules_verdict {J : Setup Γ G} {i : G.H} {n : ℕ} {reqs : List (BatchReq Γ.N)} {r} {p : Local Γ} (pass : Bool) (hi : i ∉ G.corrupt)
    (hr : reqs[n]? = some r) (hj : p.joined n = some true) :
    rules (J := J) H a s i reqs (.verdict i n pass) p = pure (.done, p.verdict n r pass) := by
  simp only [rules, memory, Robust.host, List.getElem?_map, hr, Option.map_some, hi, hj, not_false_eq_true, Bool.not_false, and_self,
    implies_true, if_true, map_pure, update_self]
theorem memory_verdict {Q : Type} {R : Q → Type} {ρ : Rule} {hash : Bytes → Prog Q R Out} {i : G.H} {b : ℕ} {pass : Bool}
    {st st' : Robust.State Γ (Held ρ)} {o} (e : memory (G := G) ρ cap hash a s (.verdict i b pass) st = pure (o, st')) :
    st'.signed = st.signed ∧ st'.given = st.given ∧ (o = .done → ∃ T, st.batches[b]? = some T ∧
      st'.batches = st.batches.set b { T with passed := T.passed || pass }) := by
  simp only [memory, Robust.host] at e
  split at e
  · split_ifs at e <;> cases pure_inj e
    · exact ⟨rfl, rfl, fun _ => ⟨_, ‹_›, rfl⟩⟩
    · exact ⟨rfl, rfl, fun z => by cases z⟩
  · cases pure_inj e; exact ⟨rfl, rfl, fun z => by cases z⟩

variable {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {E : Rho → Mat} {hid : G.Streams}
/-- The rules of the ideal game. -/
abbrev idealRules (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (cap : ℕ) (a : Rho × Mat) (s : Pair) :=
  memory (G := G) (Q := Empty ⊕ G.Hash) (R := Two (fun _ => Unit) Engine.Hash.Ans) (rule J h) cap (fun z => pure (H z)) a s

theorem below_clears {i : G.H} {n : ℕ} {x : Robust.Ask Γ (rule J h)} (hx : Clears i n x) {m : G.Mem (rule J h)} {st st' o}
    (e : idealRules J h H cap a s x st = pure (o, st')) (t) (T : Tape G) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.plain x)) ((m, st, t), T, ()) = .pure (.plain o, (m, st', t), T, ()) := by
  rw [ask, lawWith_call]
  cases x with
  | closeAttempt j x =>
    simp only [below, under, front, parties]
    unfold idealRules at e; erw [e]
    exact PMF.pure_map _ _
  | drop j k x =>
    simp only [below, under, front, parties]
    unfold idealRules at e; erw [e]
    exact PMF.pure_map _ _
  | _ => exact hx.elim
theorem below_verdict {i : G.H} {b : ℕ} {pass : Bool} (y : G.H → G.Wires) {m : G.Mem (rule J h)} {st st'}
    (e : idealRules J h H cap a s (.verdict i b pass) st = pure (.done, st')) (t) (T : Tape G) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.verdict i b pass y)) ((m, st, t), T, ()) = .pure (.plain .done,
      (if pass ∧ ¬ m.passed b then { m.name (some b) y with passed := update m.passed b True } else m, st', t), T, ()) := by
  rw [ask, lawWith_call]
  simp only [below, under, front, parties]
  unfold idealRules at e; erw [e]
  exact PMF.pure_map _ _
theorem below_fix (t : G.Streams) (key : G.H → G.Wires) {m : G.Mem (rule J h)} (hm : m.known = none) (st) (T : Tape G) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.fix t key)) ((m, st), T, ()) =
      .pure (.plain .done, ({ m.name none key with known := some t }, st), T, ()) := by
  rw [ask, lawWith_call]
  show PMF.map _ (lawWith _ (if m.known = none then _ else _) _) = _
  rw [if_pos hm, lawWith_pure, PMF.pure_map]

/-- The asks on what gave no output, on both sides. -/
theorem clears_both (rr : RulesRenamed) (hΓ : Γ.Valid) {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)} {i : G.H} {n : ℕ}
    (hn : n < reqs.length) (m : G.Mem (rule J h)) (t) (T : Tape G) (l : List (Robust.Ask Γ noRule)) (hl : ∀ x ∈ l, Clears i n x)
    (p : Local Γ) (st : Robust.State Γ (Held (rule J h))) (o₀) (hm : Minds φ reqs.length p (st.party i)) (hh : Stands φ reqs st) :
    ∃ p' o st', l.foldlM (fun q x => Prod.snd <$> rules (J := J a.2) H a s i reqs x q) p = pure p' ∧
      lawWith (below J h H E cap a s hid) ((l.map (onAsk φ)).foldlM (fun _ x => ask J h (.plain H E) (.plain x)) o₀)
        ((m, st, t), T, ()) = .pure (o, (m, st', t), T, ()) ∧
      Minds φ reqs.length p' (st'.party i) ∧ p'.runs = p.runs ∧ p'.joined = p.joined ∧ (∀ j, j ≠ i → st'.party j = st.party j) ∧
      st'.values = st.values ∧ st'.count = st.count ∧ st'.batches = st.batches ∧ st'.signed = st.signed ∧ st'.given = st.given := by
  induction l generalizing p st o₀ with
  | nil => exact ⟨p, o₀, st, rfl, rfl, hm, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have hb : Below i reqs.length x := by
      cases x <;> first | exact hx.elim | exact ⟨hx.1, hx.2 ▸ hn⟩
    have hx' : Clears i (φ n) (onAsk (ρ' := rule J h) φ x) := by
      cases x <;> first | exact hx.elim | exact ⟨hx.1, congrArg φ hx.2⟩
    obtain ⟨o, p₁, o', st₁, e, e', -, m₁, -, q1, q2, q3, -⟩ := rr Γ G (J a.2) (rule J h) H cap a s (Empty ⊕ G.Hash)
      (Two (fun _ => Unit) Engine.Hash.Ans) φ reqs i x p st hΓ hb hm hh fun b z => by subst z; exact hx.elim
    obtain ⟨c1, c2⟩ := rules_clears hx e
    obtain ⟨d1, d2, d3, -⟩ := memory_clears hx' e'
    obtain ⟨p', o₂, st', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) p₁ st₁
      (.plain o') m₁ (by unfold Stands; rw [d3]; exact hh)
    refine ⟨p', o₂, st', ?_, ?_, f3, f4.trans c1, f5.trans c2, fun j hj => (f6 j hj).trans (q1 j hj), f7.trans q2, f8.trans q3,
      f9.trans d3, f10.trans d1, f11.trans d2⟩
    · rw [List.foldlM_cons, e, map_pure, pure_bind, f1]
    · rw [List.map_cons, List.foldlM_cons, lawWith_seq, below_clears hx' e', PMF.pure_bind, f2]
end ExactSeeds.Robust.Join.Proof.Batching
