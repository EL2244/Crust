import Graupel.Adaptive.Quantum.Proof.SpareGate
/-! # The code imitating on two states that differ in the gate alone -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Spare
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
variable {Z σ τ α β γ : Type} {R : Z → Type} {E : Evaluator} (P : Setting E)

attribute [local irreducible] each
/-- Only the end of a corruption shows keys. -/
theorem keys_step (c : Code R E σ) (x : Call E) (m : Memory E) (s : σ) : Leaves (fun r => (x ≠ .finish → r.2.1.keys = m.keys) ∧
    ∀ p, (m.keys p).isSome → (r.2.1.keys p).isSome) (c.serve P x (m, s)) := by
  by_cases e : x = .finish
  · subst e
    simp only [Code.serve]
    split; swap; · exact ⟨fun _ => rfl, fun _ => id⟩
    split_ifs; swap; · exact ⟨fun _ => rfl, fun _ => id⟩
    exact leaves_map _ fun K => ⟨fun n => absurd rfl n, fun p u => by dsimp only; split_ifs; exacts [rfl, rfl, u]⟩
  refine leaves_weak (p := fun r => r.2.1.keys = m.keys) ?_ fun r u => ⟨fun _ => u, fun _ => u ▸ id⟩
  have note (m' : Memory E) (B a H μ l') : (c.note m' B a H μ l').keys = m'.keys := congrArg Prod.fst (view_note ..)
  cases x
  case finish => exact absurd rfl e
  case ora z =>
    rcases z with z | ⟨k, x⟩
    · cases z <;> exact leaves_map _ fun _ => rfl
    · simp only [Code.serve, Code.oracle]; split_ifs; swap; · exact leaves_map _ fun _ => rfl
      rcases x with _ | _ | ⟨_, _, u, _⟩
      exacts [leaves_map _ fun _ => rfl, leaves_map _ fun _ => rfl, by cases u <;> exact leaves_map _ fun _ => rfl]
  case bind j t =>
    show Memory.keys (Option.elim _ _ _) = _
    cases (m.slot j t).bind (·.B); · rfl
    simp only [Option.elim]; split_ifs <;> rfl
  all_goals simp only [Code.serve]
  all_goals repeat' first
    | exact rfl
    | exact note ..
    | refine leaves_map _ fun _ => ?_
    | refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
/-- The code with no step on the gate but the freeing of openers. -/
def mute : Code (Two Sums.Call.Reply Cell.Ans) E (Store E) := { imitating P with
  gate := fun _ _ _ _ _ => pure 0, value := fun _ s => pure (0, s), emit := fun _ _ _ s => pure ((fun _ => none, fun _ => none), s) }
theorem serve_mute (x : Call E) (e : ¬ x.isOra) (e' : ∀ j W, x ≠ .emit j W) (s) : (mute P).serve P x s = (imitating P).serve P x s := by
  have t (stem L o) (l : List Party) : ∀ s, (mute P).tests stem L o l s = (imitating P).tests stem L o l s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih => intro s; simp only [Code.tests, ih]; rfl
  obtain ⟨m, s⟩ := s
  cases x
  case ora => exact absurd rfl e
  case emit => exact absurd rfl (e' _ _)
  all_goals simp only [Code.serve, t]; try rfl
variable {H : (x : Sums.Call ⊕ Cell) → τ → PMF (Two Sums.Call.Reply Cell.Ans x × τ)}
theorem sim_maps (p : Below γ) {f : γ → α} {f' : γ → β} {post} {w : τ × τ} (e : w.1 = w.2) (h : ∀ c t, post (f c) (f' c) (t, t)) :
    (simJudge H H).J w (f <$> p) (f' <$> p) post := fun F F' l => by
  rw [lawWith_map, lawWith_map, avg_map, avg_map, e]; exact avg_le_avg fun c _ => l _ _ (h ..)
variable (T : Gate.State → Gate.State → Prop)
/-- Equal states below, and stores that differ in the gate alone. -/
def Apart (s s' : Store E) (w : τ × τ) : Prop := w.1 = w.2 ∧ s' = { s with gate := s'.gate } ∧ T s.gate s'.gate
variable {T}
theorem still_same {s s' : Store E} {p p' : Below α} (e : s' = { s with gate := s'.gate } → p' = p) :
    (simJudge H H).Still (fun _ => Apart T s s') 0 p p' := fun _ w r => by
  have := sim_maps (H := H) p (f := id) (f' := id) (post := fun a b w => a = b ∧ Apart T s s' w) r.1 fun _ _ => ⟨rfl, rfl, r.2⟩
  rwa [id_map, e r.2.1] at *
theorem moves_same {v n} {p : Store E → Below (α × Store E)}
    (h : ∀ s a, p { s with gate := a } = (fun r => (r.1, { r.2 with gate := a })) <$> p s) :
    Moves (simJudge H H) (fun _ _ => Apart T) v n p p := fun _ s s' w r => by
  have := sim_maps (H := H) (p s) (f := fun r => (r.1, { r.2 with gate := s.gate })) (f' := fun r => (r.1, { r.2 with gate := s'.gate }))
    (post := fun a b w => a.1 = b.1 ∧ Apart T a.2 b.2 w) r.1 fun _ _ => ⟨rfl, rfl, rfl, r.2.2⟩
  rwa [← h, ← h, ← r.2.1] at this
theorem goes_same {v n} {p : Store E → Below (Store E)} (h : ∀ s a, p { s with gate := a } = (fun r => { r with gate := a }) <$> p s) :
    Goes (simJudge H H) (fun _ _ => Apart T) v n p p := fun _ s s' w r => by
  have := sim_maps (H := H) (p s) (f := fun r => { r with gate := s.gate }) (f' := fun r => { r with gate := s'.gate })
    (post := Apart T) r.1 fun _ _ => ⟨rfl, rfl, r.2.2⟩
  rwa [← h, ← h, ← r.2.1] at this
section
variable (m : Memory E) (s : Store E) (a : Gate.State)
theorem send_gate (x j) : Store.send P { s with gate := a } m x j = (fun r => (r.1, { r.2 with gate := a })) <$> s.send P m x j := by
  unfold Store.send; dsimp only
  split_ifs <;> simp only [_root_.map_bind, Functor.map_map] <;> rfl
theorem toss_gate (y) : toss P m y { s with gate := a } = (fun r => { r with gate := a }) <$> toss P m y s := by
  unfold toss; dsimp only; split_ifs; swap; · rfl
  simp only [_root_.map_bind, map_pure]
end
theorem mute_follows (free : ∀ a b d i x o, T a b → T (a.free d i x o) (b.free d i x o)) :
    Follows (simJudge H H) (mute P) (mute P) (fun _ _ => Apart T) .zero := by
  refine {
    less := fun _ _ _ _ _ _ _ r => r, low := le_rfl, low' := le_rfl, up := fun _ _ _ _ => still_same fun _ => rfl
    commit := fun _ _ _ _ _ => still_same fun e => by rw [e]; rfl
    gate := fun _ _ _ _ _ _ _ => still_same fun _ => rfl, other := fun _ _ _ _ _ _ => still_same fun _ => rfl
    look := fun _ _ _ _ => still_same fun _ => rfl, value := fun _ _ => moves_same fun _ _ => rfl
    emit := fun _ _ _ _ => moves_same fun _ _ => rfl
    free := fun _ _ _ _ _ _ s s' _ r => Judge.ret _ ⟨r.1, by rw [r.2.1], free _ _ _ _ _ _ r.2.2⟩
    finish := fun _ _ k _ _ w r => still_same (fun _ => rfl) k w r, grow := fun _ _ _ _ _ _ r => r, frees := rfl
    edge := fun _ _ _ _ _ => moves_same fun _ _ => by simp only [mute, imitating, Functor.map_map]; rfl
    lot := fun _ _ _ _ _ => moves_same fun _ _ => by simp only [mute, imitating, Functor.map_map]
    fix := fun _ _ _ => moves_same fun _ _ => by simp only [mute, imitating, Functor.map_map]
    test := fun _ _ _ _ => moves_same fun _ _ => by simp only [mute, imitating, Functor.map_map]
    mark := fun _ _ => moves_same fun _ _ => by simp only [mute, imitating, Functor.map_map]
    coin := fun _ _ _ _ => moves_same fun s a => ?_, bare := fun _ _ _ _ _ => moves_same fun s a => ?_
    «unseal» := fun _ _ _ => moves_same fun s a => ?_, settle := fun _ _ _ => goes_same fun s a => ?_
    tell := fun _ _ => moves_same fun s a => ?_, close := fun _ _ _ _ => moves_same fun s a => ?_
    sync := fun _ _ _ => goes_same fun s a => ?_ }
  · simp only [mute, imitating, Store.coin, _root_.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rcases r with _ | _ | _ <;> simp only [Functor.map_map, map_pure]
  · simp only [mute, imitating, _root_.map_bind, Functor.map_map]
  · simp only [mute, imitating, Store.unseal, _root_.map_bind, Functor.map_map]; rfl
  · simp only [mute, imitating, Store.settle, _root_.map_bind, map_pure]; rfl
  · simp only [mute, imitating, send_gate, Functor.map_map]
  · simp only [mute, imitating, send_gate, _root_.map_bind, bind_map_left, map_pure]
  · simp only [mute, imitating, Store.sync]
    split_ifs
    all_goals simp only [_root_.map_bind, Functor.map_map]; try rfl
theorem tosses (m : Memory E) : ∀ (l : List (Task × ByParty Digest)) s s' w, Apart T s s' w →
    (simJudge H H).J w (l.foldlM (fun s y => toss P m y s) s) (l.foldlM (fun s y => toss P m y s) s') (Apart T)
  | [], _, _, _, r => Judge.ret _ r
  | y :: l, s, s', w, r => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Judge.bind _ (goes_same (v := m.view) (n := 0) (toss_gate P m · · y) 0 s s' w r) fun a b w r => tosses m l a b w r

/-! ## The message of step W1 -/
variable {S : Party × Party → Prop} {L : Gate.Edge → Option Key} {sent : List (Digest × Party)} {c : Cache}
theorem edges_sim (e : Party → Gate.Edge) : ∀ (l : List Party) (a b : Gate.State), Gate.Paired S L sent c a b →
    (∀ k ∈ l, b.value (e k) = a.value (e k)) →
    Sim (fun r r' => r.1 = r'.1 ∧ Gate.Paired S L sent c r.2 r'.2) (Gate.State.edges e l a) (Gate.State.edges e l b)
  | [], _, _, t, _ => .pure ⟨rfl, t⟩
  | k :: l, a, b, t, h => by
    have here := h k List.mem_cons_self
    refine Sim.bind (Rel := fun r r' => r.1 = r'.1 ∧ Gate.Paired S L sent c r.2 r'.2 ∧ ∀ k ∈ l, r'.2.value (e k) = r.2.value (e k)) ?_
      fun r r' u => .map ((edges_sim e l _ _ u.2.1 u.2.2).mono fun _ _ q => ⟨by rw [u.1, q.1], q.2⟩)
    rw [Gate.State.edge_eq, Gate.State.edge_eq, here]
    cases q : a.value (e k) with
    | some v => exact .pure ⟨rfl, t, fun j u => h j (List.mem_cons_of_mem _ u)⟩
    | none =>
      refine .map (.same _ fun v _ => ⟨rfl, t.enter q v, fun j u => ?_⟩)
      rw [Gate.enter_value q, Gate.enter_value (here.trans q), update_apply, update_apply, h j (List.mem_cons_of_mem _ u)]
set_option maxRecDepth 8000 in
theorem send_sim {a b : Gate.State} (t : Gate.Paired S L sent c a b) (cell) {d i} {I : Finset Party} (J : Finset Attempt) (mem : (d, i) ∈ sent)
    (near : ∀ k ∈ I.erase i, b.value (Gate.edgeOf d i k) = a.value (Gate.edgeOf d i k) ∧ b.value (Gate.edgeOf d k i) = a.value (Gate.edgeOf d k i))
    {w : τ × τ} (e : w.1 = w.2) : (simJudge H H).J w (a.send cell d i I J) (b.send cell d i I J)
      fun r r' w => r.1 = r'.1 ∧ w.1 = w.2 ∧ Gate.Paired S L sent c r.2 r'.2 := by
  have tail (r r' : ByAttempt Opener × Gate.State) (w : τ × τ) (u : r.1 = r'.1 ∧ w.1 = w.2 ∧ Gate.Paired S L sent c r.2 r'.2 ∧
      r.2.value = a.value ∧ r'.2.value = b.value) : (simJudge H H).J w
      ((fun t => ((r.1, t.1), t.2)) <$> sample (Gate.State.edges (fun j => Gate.edgeOf d j i) (I.erase i).sort r.2))
      ((fun t => ((r'.1, t.1), t.2)) <$> sample (Gate.State.edges (fun j => Gate.edgeOf d j i) (I.erase i).sort r'.2))
      fun r r' w => r.1 = r'.1 ∧ w.1 = w.2 ∧ Gate.Paired S L sent c r.2 r'.2 := fun F F' l => by
    rw [lawWith_map, lawWith_map, lawWith_sample, lawWith_sample, avg_map, avg_map, avg_map, avg_map]
    refine edges_sim _ _ _ _ u.2.2.1 (fun k m => ?_) _ _ fun x y q => l _ _ ⟨by simp only [u.1, q.1], u.2.1, q.2⟩
    rw [u.2.2.2.1, u.2.2.2.2]; exact (near k ((mem_sort _).1 m)).2
  have same : (∃ j ∈ I.erase i, b.value (Gate.edgeOf d i j) = none) ↔ ∃ j ∈ I.erase i, a.value (Gate.edgeOf d i j) = none :=
    exists_congr fun j => and_congr_right fun m => by rw [(near j m).1]
  unfold Gate.State.send; dsimp only
  by_cases open' : ∃ j ∈ I.erase i, a.value (Gate.edgeOf d i j) = none
  · rw [if_pos open', if_pos (same.2 open')]
    refine Judge.bind _ (sim_maps _ e fun u _ => ?_) tail
    refine ⟨rfl, rfl, { t with star := by simp only [t.star], waits := fun d' i' y q => ?_ }, rfl, rfl⟩
    by_cases z : d' = d ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := z
      obtain rfl : (I, fun a => if a ∈ J then some (u a) else none) = y := by simpa using q
      exact ⟨mem, fun j m => (near j m).1⟩
    · refine t.waits d' i' y ?_
      by_cases z' : d' = d
      · subst z'; simpa [update_of_ne fun q : i' = i => z ⟨rfl, q⟩] using q
      · simpa [update_of_ne z'] using q
  · rw [if_neg open', if_neg fun q => open' (same.1 q)]
    simp only [t.ask, ← t.freed, Gate.sum_congr' (s := b) (s' := a) fun j m => (near j m).1]
    exact Judge.bind _ (sim_maps _ e fun _ _ => ⟨rfl, rfl, t, rfl, rfl⟩) tail
/-- A request that is no oracle call, once the right gate holds the values that a message reads. -/
theorem serve_sim (x : Call E) (e : ¬ x.isOra) (m : Memory E) {s s' : Store E} {w : τ × τ} (r : Apart (Gate.Paired S L sent c) s s' w)
    (near : ∀ j W, x = .emit j W → (W.view P, j) ∈ sent ∧ ∀ k ∈ W.t.signers.erase j,
      s'.gate.value (Gate.edgeOf (W.view P) j k) = s.gate.value (Gate.edgeOf (W.view P) j k) ∧
      s'.gate.value (Gate.edgeOf (W.view P) k j) = s.gate.value (Gate.edgeOf (W.view P) k j)) :
    (simJudge H H).J w ((imitating P).serve P x (m, s)) ((imitating P).serve P x (m, s'))
      fun a b w => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Apart (Gate.Paired S L sent c) a.2.2 b.2.2 w := by
  by_cases e' : ∀ j W, x ≠ .emit j W
  · rw [← serve_mute P x e e', ← serve_mute P x e e']
    exact (mute_follows P fun _ _ _ _ _ _ t => t.free ..).serve x m 0 s s' w r
  obtain ⟨j, W, rfl⟩ : ∃ j W, x = .emit j W := by simpa using e'
  obtain ⟨mem, near⟩ := near j W rfl
  simp only [Code.serve]
  split; swap; · exact Judge.ret _ ⟨rfl, rfl, r⟩
  split_ifs; swap; · exact Judge.ret _ ⟨rfl, rfl, r⟩
  refine Judge.map _ (Judge.map _ (send_sim r.2.2 _ _ mem near r.1)
    (post := fun a b w => a.1 = b.1 ∧ Apart (Gate.Paired S L sent c) a.2 b.2 w) fun _ _ _ u => ⟨u.1, u.2.1, ?_, u.2.2⟩)
    fun _ _ _ u => ⟨by rw [u.1], rfl, u.2⟩
  rw [r.2.1]
end Graupel.Falls.Wide.Steady.Spare
