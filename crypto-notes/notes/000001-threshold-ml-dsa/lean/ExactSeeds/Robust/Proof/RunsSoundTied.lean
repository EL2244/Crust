import ExactSeeds.Robust.Proof.RunsSoundSteps
/-! # The values shown are those of the wires, in each state of the game -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sound
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)
open Runs (Scene laid grown madeOf KeptLaid keptLaid_new keptLaid_old)
open ExactSeeds.Proof.Runs (Laid Wired here)
open ExactSeeds.Proof (keptOf_join freshOf_join)
open ExactSeeds.Proof.Loop (zero_mem_nonce)

variable {E : Scene} {st st' : E.St}
/-- The slots of a fresh part are those of its values. -/
def FreshLaid (h : Held E.ρ) (y : Name) : Prop := Laid E.Γ.σ.fresh 32 (spotsY (h.fresh y)) (h.slot y .fresh)
/-- Parts and gates lie in range, the items of batches that went on are laid, and the values shown are those of the wires. -/
structure Tied (st : E.St) : Prop where
  kept : ∀ y, st.values.kept y ∈ (nonce 3).support ∧ (Going st y.1 → KeptLaid st.values y)
  fresh : ∀ y, st.values.fresh y ∈ (nonce 2).support ∧ (Going st y.1 → FreshLaid st.values y)
  gate : ∀ y p, 0 ≤ st.values.gate y p ∧ st.values.gate y p ≤ E.Γ.setting.B
  attempt : ∀ x, Going st x.1 → IsAttempt st x → Going st (st.values.parts x).1.1 ∧ Going st (st.values.parts x).2.1 ∧
    Laid E.Γ.σ.low 64 (spotsW (E.a.2.app (modq (st.values.nonce x)))) (st.values.slot x .low)
  seen : ∀ e ∈ st.seen, (∃ j, Has st j e.1) ∧ e.2.2.1 < e.1.attempts.length ∧ Shown st.values st.errors e
theorem Tied.start : Tied (E := E) (State.start (Held.empty E.ρ)) :=
  have no (b) : ¬ Going (State.start (Held.empty E.ρ) : E.St) b := fun ⟨_, h, _⟩ => by simp [State.start] at h
  ⟨fun _ => ⟨zero_mem_nonce 3, fun g => (no _ g).elim⟩, fun _ => ⟨zero_mem_nonce 2, fun g => (no _ g).elim⟩,
    fun _ _ => ⟨le_rfl, Int.natCast_nonneg _⟩, fun _ g => (no _ g).elim, fun _ h => nomatch h⟩
theorem Tied.wired (T : Tied st) {x} (g : Going st x.1) (i : IsAttempt st x) : Wired E.Γ.σ E.a.2 st.values x :=
  let ⟨a, b, c⟩ := T.attempt x g i
  ⟨c, by rw [Held.nonce, keptOf_join]; exact (T.kept _).2 a, by rw [Held.nonce, freshOf_join]; exact (T.fresh _).2 b⟩
theorem attempt_back (k : Keeps st st') {x : Name} (g : Going st x.1) (i : IsAttempt st' x) : IsAttempt st x := by
  obtain ⟨B, h, -⟩ := g
  obtain ⟨r, h', l⟩ := i
  rw [k.req (reqOf_eq h)] at h'
  cases h'
  exact ⟨_, reqOf_eq h, l⟩
theorem Shown.mono {h err err' e} (s : Shown (E := E) h err e) (k : ∀ {a d δ}, err a d = some δ → err' a d = some δ) :
    Shown h err' e := by
  obtain ⟨r, v, a, y | y | y⟩ := e
  exacts [s.imp fun _ s => ⟨k s.1, s.2⟩, s, s]
theorem Tied.quiet (T : Tied st) (k : Keeps st st') (q : Quiet st st') : Tied st' := by
  obtain ⟨e, back, new⟩ := q
  refine ⟨fun y => e ▸ (T.kept y).imp_right fun h g => h (back _ g), fun y => e ▸ (T.fresh y).imp_right fun h g => h (back _ g),
    e ▸ T.gate, fun x g i => ?_, fun y hy => ?_⟩
  · obtain ⟨a, b, c⟩ := T.attempt x (back _ g) (attempt_back k (back _ g) i)
    rw [e]
    exact ⟨k.going a, k.going b, c⟩
  · rw [e]
    rcases new y hy with h | ⟨⟨j, a⟩, b⟩
    · obtain ⟨⟨j, a⟩, b, c⟩ := T.seen y h
      exact ⟨⟨j, a.mono k⟩, b, c.mono k.errors⟩
    · exact ⟨⟨j, a.mono k⟩, b⟩
/-- The attempts and gates of a run come from batches that went on. -/
theorem live_attempt (K : Core E.C (hints E) st) {j r a} (h : Has st j r) (l : a < r.attempts.length) :
    Going st (r.name a).1 ∧ IsAttempt st (r.name a) :=
  let ⟨p, i, _⟩ := ((K.runs j).has h).attempt _ (List.mem_of_getElem? (name_of_lt l)); ⟨K.batches.passed p, i⟩
theorem live_gate (K : Core E.C (hints E) st) {j r v a g} (h : Has st j r) (s : spot (E.stepAt r v) = some (a, g)) :
    Going st (r.gates.getD g default).1 := by
  obtain ⟨_, _, _, _, _, _, -, l, -⟩ := shape_of (stepAt_hints r v).symm s
  rw [List.getD_eq_getElem _ _ l]
  exact K.batches.passed (((K.runs j).has h).gate _ (List.getElem_mem l)).2.1
theorem Shown.congr {h h' : Held E.ρ} {err r v a y} (s : Shown (E := E) h err (r, v, a, y))
    (e1 : h'.nonce (r.name a) = h.nonce (r.name a)) (e2 : h'.slots (r.name a) = h.slots (r.name a))
    (e3 : ∀ g, spot (E.stepAt r v) = some (a, g) → h'.gate (r.gates.getD g default) = h.gate (r.gates.getD g default)) :
    Shown h' err (r, v, a, y) := by
  rcases y with y | y | y
  · simpa only [Shown, e2] using s
  · simpa only [Shown, Scene.markV, e2] using s
  · obtain ⟨g, ⟨e, rfl⟩ | ⟨D, e, rfl⟩⟩ := s
    · exact ⟨g, .inl ⟨e, by unfold Scene.lowAt; rw [e1, e3 g (by rw [e]; rfl)]⟩⟩
    · exact ⟨g, .inr ⟨D, e, by unfold Scene.bandAt; rw [e3 g (by rw [e]; rfl)]⟩⟩
theorem Tied.went (T : Tied st) (V : E.Γ.Valid) (hC : #E.C ≤ E.Γ.f) (K : Core E.C (hints E) st) (k : Keeps st st') (w : Went st st') :
    Tied st' := by
  obtain ⟨b, B, named, kp, f, g, ω, ζ, m, hn, hk, hf, e, eb, es, ee⟩ := w
  have ne {c} (h : Going st c) : c ≠ b := fun x => MayGo.not_going m (x ▸ h)
  have here_b : st'.batches[b]? = some { B with going := true } := eb ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 m.1).1
  have back {c} (h : Going st' c) (n : c ≠ b) : Going st c :=
    let ⟨D, hD, q⟩ := h; (going_set m.1 (eb ▸ hD)).elim (fun x => ⟨D, x, q⟩) fun x => (n x.1).elim
  have old {x : Name} (g : Going st x.1) (i : IsAttempt st x) : st'.values.parts x = st.values.parts x ∧
      st'.values.nonce x = st.values.nonce x ∧ st'.values.slots x = st.values.slots x := by
    obtain ⟨a, c, -⟩ := T.attempt x g i
    rw [e]
    refine ⟨if_neg (ne g), by simp only [Held.nonce, laid, grown, here, if_neg (ne g), if_neg (ne a), if_neg (ne c)], funext fun P => ?_⟩
    cases P <;> simp only [Held.slots, laid, grown, here, if_neg (ne g), if_neg (ne a), if_neg (ne c)]
  have part (kind y) (hy : y ∈ partsOf B.req kind) : Going st' y.1 := by
    by_cases c : y.1 = b
    · exact ⟨_, c ▸ here_b, rfl⟩
    · exact k.going (K.batches.passed ((MayGo.joined m).passed V hC K.items ⟨_, reqOf_eq m.1, hy⟩ c))
  refine ⟨fun y => ?_, fun y => ?_, fun y p => ?_, fun x gx i => ?_, fun y hy => ?_⟩
  · rw [e]
    by_cases c : y.1 = b
    · obtain ⟨_, i⟩ := y
      subst c
      exact ⟨by simpa only [laid, grown, here, if_true] using hk i, fun _ => keptLaid_new⟩
    · exact ⟨by simpa only [laid, grown, here, if_neg c] using (T.kept y).1, fun h => keptLaid_old c ((T.kept y).2 (back h c))⟩
  · rw [e]
    by_cases c : y.1 = b
    · obtain ⟨_, i⟩ := y
      subst c
      exact ⟨by simpa only [laid, grown, here, if_true] using hf i, fun _ => ⟨_, _, fun j => by
        simp only [laid, grown, here, if_true]; rfl⟩⟩
    · exact ⟨by simpa only [laid, grown, here, if_neg c] using (T.fresh y).1, fun h => by
        simpa only [FreshLaid, laid, grown, here, if_neg c] using (T.fresh y).2 (back h c)⟩
  · rw [e]
    simp only [laid, grown, here]
    split_ifs
    exacts [Turns.gate_range (hn _) _ p, T.gate y p]
  · by_cases c : x.1 = b
    · obtain ⟨b', n⟩ := x
      obtain rfl : b' = b := c
      obtain ⟨r, hr, l⟩ := i
      replace l : n < r.attempts.length := l
      obtain rfl : B.req = r := by simpa [reqOf_eq here_b] using hr
      have ep : st'.values.parts (b', n) = B.req.attempts[n] := by
        rw [e, ← List.getD_eq_getElem _ default l]; exact if_pos rfl
      refine ⟨part .kept _ (ep ▸ List.mem_map_of_mem (List.getElem_mem l)), part .fresh _ (ep ▸ List.mem_map_of_mem (List.getElem_mem l)), ?_⟩
      rw [e, ← show (madeOf E B.req b' named st.values kp f g).nonces n = (laid E B.req b' named st.values kp f g ω ζ).nonce (b', n)
        from if_pos l]
      exact ⟨_, _, fun j => by simp only [laid, here, if_true]; rfl⟩
    · have i := attempt_back k (back gx c) i
      obtain ⟨e1, e2, e3⟩ := old (back gx c) i
      obtain ⟨a1, a2, a3⟩ := T.attempt x (back gx c) i
      rw [e1, e2, show st'.values.slot x .low = st.values.slot x .low from congrFun e3 .low]
      exact ⟨k.going a1, k.going a2, a3⟩
  · obtain ⟨⟨j, a⟩, l, s⟩ := T.seen y (es ▸ hy)
    obtain ⟨-, e2, e3⟩ := old (live_attempt K a l).1 (live_attempt K a l).2
    refine ⟨⟨j, a.mono k⟩, l, ee ▸ s.congr e2 e3 fun g q => ?_⟩
    rw [e]
    exact if_neg (ne (live_gate K a q))

/-- The reply to Low before a pass of check 2 is a value shown. -/
def Seconds (st : E.St) : Prop := ∀ j r u V a g, HasSent st j r (u ++ [.low V, .tick] ++ [.pass]) →
  stepAt (hints E) r (u ++ [.low V, .tick]) = .reveal .second a g → (r, u, a, .residues V) ∈ st.seen
theorem Seconds.step {T} (P : Seconds st) (h : Next E.C E.cap (hints E) T st st') : Seconds st' := fun j r u V a g s e =>
  h.keeps.seen ((h.sent_back s).elim (fun s => P j r u V a g s e) fun s => row_low.1 (s.2 _ a g e rfl).2.1)
/-- The three invariants hold in each state of positive chance. -/
theorem sure_play (V : E.Γ.Valid) (hC : #E.C ≤ E.Γ.f) {α : Type} (B : Completes.Driver E.Γ E.ρ α) :
    Sure (fun y => Core E.C (hints E) y.2 ∧ Seconds y.2 ∧ Tied y.2) (B.serve E.host (State.start (Held.empty E.ρ))) := by
  refine sure_serve (I := fun s : E.St => Core E.C (hints E) s ∧ Seconds s ∧ Tied s) (fun x s ⟨K, S, T⟩ y hy => ?_) B
    ⟨.start V hC _, fun j r u W a g ⟨x, hx, _⟩ => by simp [State.start] at hx, .start⟩
  rcases sure_of_leaves (host_next E.C E.cap _ E.pk E.vals (H := E.H) (fun _ => rfl) x s) y hy with e | n
  · exact e ▸ ⟨K, S, T⟩
  · exact ⟨K.step V hC n, S.step n, (host_kinds hC x s y hy).elim (T.quiet n.keeps) (T.went V hC K n.keeps)⟩
end ExactSeeds.Robust.Proof.Sound
