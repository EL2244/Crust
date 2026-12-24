import ExactSeeds.Robust.Proof.ProgressAccountsItems
import RobustTools.Proof.FormsRounds
import RobustTools.Proof.Verdict
import RobustTools.Proof.VeilsSpan
/-! Progress: the acts of honest holders in an account. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Quad Claim Checks Affine Lies veil)
open SeedEngine (Meets)
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight} {j : Y.G.H} {l : Y.G.Items ℕ} {c : Rg}
  {p : Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop} {st g : Y.G.Dg} {t : Y.G.accounts.Talk} {S : Y.G.accounts.Statement}
/-- No coin of the parts so far meets a node. -/
def Clear (t : Y.G.accounts.Talk) : Prop := ∀ y ∈ t, ∀ c, ¬ Meets (Y.G.node c) (y.2 c).2
theorem Clear.goes (h : Clear t) : ¬ Checks.Stops S t := fun ⟨c, n, _, l, k⟩ =>
  h _ (List.getElem_mem l) c (by simpa only [Checks.coin, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some] using k)
theorem Clear.snoc (h : Clear t) {r e a} (q : Y.T (.fold r g e) = some a) : Clear (t ++ [(e, a.2)]) := fun y hy =>
  (List.mem_append.1 hy).elim (h y) fun hy => by
    obtain rfl := List.mem_singleton.1 hy
    exact Y.calm.folds r g e a q
/-- Two walks from one digest through the same parts have the same coins. -/
theorem Walk.same {X : Setup} {T : X.Tb} {st g g' : X.G.Dg} {t t' : X.G.accounts.Talk} (k : Walk T st t g) (k' : Walk T st t' g')
    (e : t.map (·.1) = t'.map (·.1)) : t = t' ∧ g = g' := by
  induction k generalizing t' g' with
  | nil =>
    cases k' with
    | nil => exact ⟨rfl, rfl⟩
    | snoc => simp at e
  | snoc k q ih =>
    cases k' with
    | nil => simp at e
    | snoc k' q' =>
      simp only [List.map_append, List.map_cons, List.map_nil] at e
      obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
      obtain ⟨rfl, rfl⟩ := ih k' e₁
      obtain rfl := (List.cons.inj e₂).1
      cases q.symm.trans q'
      exact ⟨rfl, rfl⟩
/-- Each part follows from those before it by the rule. -/
def ByRule (next : Y.G.accounts.Talk → Y.G.accounts.Part) (t : Y.G.accounts.Talk) : Prop := ∀ k (l : k < t.length), t[k].1 = next (t.take k)
theorem ByRule.snoc {next} (k : ByRule next t) (a) : ByRule next (t ++ [(next t, a)]) := fun i l => by
  by_cases b : i < t.length
  · rw [List.getElem_append_left b, List.take_append_of_le_length b.le, k i b]
  · obtain rfl : i = t.length := by rw [List.length_append, List.length_singleton] at l; omega
    rw [List.getElem_concat_length rfl, List.take_left' rfl]
theorem runs_parts {next : Y.G.accounts.Talk → Y.G.accounts.Part} {o} (n : ℕ) : ∀ {g t}, Clear t → Walk Y.T st t g → ByRule next t →
    Runs (Checks.talk S (fun r g e => hashes Y.H Y.E (.fold r g e)) (fun s => pure (next s)) n g t) w o w' →
    w' = w ∧ ∃ t' g', o = some t' ∧ t'.length = t.length + n ∧ Walk Y.T st t' g' ∧ ByRule next t' := by
  induction n with
  | zero => exact fun _ k r h => ⟨h.2, _, _, h.1, rfl, k, r⟩
  | succ n ih =>
    intro g t cl k r h
    rw [Checks.talk, pure_bind] at h
    obtain ⟨a, w₁, h₁, h₂⟩ := runs_bind.1 h
    obtain ⟨q, rfl⟩ := runs_hashes.1 h₁
    rw [if_neg (cl.snoc q).goes] at h₂
    obtain ⟨e, t', g', e', l, k'⟩ := ih (cl.snoc q) (k.snoc q) (r.snoc _) h₂
    exact ⟨e, t', g', e', by rw [l, List.length_append, List.length_singleton]; omega, k'⟩
/-- The coordinator walks the chain of folds to its end. On the parts of a whole message whose calls the table holds, it finds this message. -/
theorem runs_talk {o} (h : Runs (Checks.talk S (fun r g e => hashes Y.H Y.E (.fold r g e))
      (fun s => pure ((t[s.length]?.map (·.1)).getD 0)) (Checks.depth S + 2) st []) w o w') :
    w' = w ∧ ∃ t' g, o = some t' ∧ t'.length = Checks.depth S + 2 ∧ Walk Y.T st t' g ∧
      (t.length = Checks.depth S + 2 → (∃ g, Walk Y.T st t g) → t' = t) := by
  obtain ⟨e, t', g, e', l, k, r⟩ := runs_parts _ (fun _ h => absurd h List.not_mem_nil) .nil (fun _ l => absurd l (Nat.not_lt_zero _)) h
  have l' := l.trans (Nat.zero_add _)
  refine ⟨e, t', g, e', l', k, fun len ⟨_, k'⟩ => (k.same k' (List.ext_getElem (by simp [l', len]) fun i a b => ?_)).1⟩
  rw [List.length_map] at a b
  rw [List.getElem_map, List.getElem_map, r i a]
  dsimp only
  rw [List.length_take, min_eq_left a.le, List.getElem?_eq_getElem b]
  rfl
/-- A prover walks it to its end too, with the parts of its rule. -/
theorem path_parts {next : Y.G.accounts.Talk → Y.G.accounts.Part} {o} (n : ℕ) : ∀ {g t}, Clear t → Walk Y.T st t g → ByRule next t →
    Path Y.T (Checks.talk S (fun r g e => call (R := Hash.Ans) (Hash.fold r g e)) (fun s => pure (next s)) n g t) o →
    ∃ t' g', o = some t' ∧ t'.length = t.length + n ∧ Walk Y.T st t' g' ∧ ByRule next t' := by
  induction n with
  | zero => exact fun _ k r h => ⟨_, _, h, rfl, k, r⟩
  | succ n ih =>
    intro g t cl k r h
    rw [Checks.talk, pure_bind] at h
    obtain ⟨a, h₁, h₂⟩ := path_bind.1 h
    have q := path_call.1 h₁
    rw [if_neg (cl.snoc q).goes] at h₂
    obtain ⟨t', g', e', l, k'⟩ := ih (cl.snoc q) (k.snoc q) (r.snoc _) h₂
    exact ⟨t', g', e', by rw [l, List.length_append, List.length_singleton]; omega, k'⟩
theorem Vouched.mono {s s' : Y.G.H → Y.G.Dg → Prop} (h : Vouched Y.T s j st S t) (k : ∀ d, s j d → s' j d) : Vouched Y.T s' j st S t :=
  let ⟨a, b, sm, c, d⟩ := h; ⟨a, b, sm, c, k sm d⟩
/-- An honest member gives its account, on the statement that the coordinator forms, and signs its summary. -/
theorem asks_account (P : J.Paused m u w) (hj : j ∉ Y.X.C) (ne : m.trail j ≠ []) (k : Current J m j p) {y}
    (est : Y.T (.claim j (fun c => (m.items j p c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2))
      (m.claim Y.X.A Y.X.t j (m.items j p))) = some st) (a : Asks (.account j (m.items j p)) w y w') :
    (∃ t, y = .proved (some t) ∧ Vouched Y.T w'.m.signed j st (m.claim Y.X.A Y.X.t j (m.items j p)) t) ∧ Base m w' ∧ Apart ∅ w w' := by
  obtain ⟨h, eL, -⟩ := a
  have et : w.m.trail j = m.trail j := (P.mirror j hj).trail
  obtain ⟨eS, eH⟩ := claim_congr (l := m.items j p) et
  have has : ∀ c, ∀ y ∈ m.items j p c, w.m.Has Y.X.t j c y := fun c y hy => (eH c y).2 (items_has k c y hy)
  have cap : Capped (w.m.claim Y.X.A Y.X.t j (m.items j p)) := eS ▸ items_capped P k
  have firm (st t) : Acc.Firm w.m (summary j st (w.m.claim Y.X.A Y.X.t j (m.items j p)) t) := eS ▸ (summary_admits P (items_has k)).1
  have B := P.base
  obtain ⟨m', st', tl', L'⟩ := w'
  obtain rfl : L' = w.L := eL
  unfold real front at h
  dsimp only at h
  rw [if_pos ⟨et ▸ ne, has, cap⟩] at h
  obtain ⟨st', est', h₀⟩ := path_bind.1 h
  clear h
  rw [← eS, ← et] at est
  obtain rfl : st = st' := Option.some.inj (est.symm.trans (path_call.1 est'))
  rw [← eS]
  split at h₀
  · rename_i t e
    cases h₀
    obtain ⟨t, x, S, rfl, e', told⟩ := B.proved j st t e
    obtain ⟨-, -, rfl⟩ := Hash.claim.inj (Y.calm.apart _ _ _ _ e' est rfl)
    exact ⟨⟨t, rfl, told⟩, B, .refl _ _⟩
  obtain ⟨_, h₄, h₃⟩ := path_bind.1 h₀
  clear h₀
  obtain ⟨o, h₁, rfl⟩ := path_map.1 h₄
  clear h₄
  have sound := Acc.claim_sound (hand := fun c => (w.held j,
    Engine.masks j st (w.m.claim Y.X.A Y.X.t j (m.items j p)) c (cells (Y.μ.mix w.m.streams) j c)))
    (fun z hz => (B.good.trail j z hz).2.2.2.2) has fun _ => rfl
  unfold Checks.prove at h₁
  erw [if_pos sound] at h₁
  obtain ⟨t, g, rfl, len, wk, parts⟩ := path_parts _ (fun _ h => absurd h List.not_mem_nil) .nil (fun _ l => absurd l (Nat.not_lt_zero _)) h₁
  obtain ⟨sm, h₂, h₅⟩ := path_bind.1 h₃
  cases h₅
  have told : Vouched Y.T (update w.m.signed j (update (w.m.signed j) sm True)) j st (w.m.claim Y.X.A Y.X.t j (m.items j p)) t :=
    ⟨len.trans (Nat.zero_add _), ⟨g, wk⟩, sm, path_call.1 h₂, by simp only [update_self]⟩
  have old (i d o) (e : w.m.proved i d = some o) : ∃ t x S, o = some t ∧ Y.T (.claim i x S) = some d ∧
      Vouched Y.T (update w.m.signed j (update (w.m.signed j) sm True)) i d S t := by
    obtain ⟨t, x, S, e₁, e₂, e₃⟩ := B.proved i d o e
    refine ⟨t, x, S, e₁, e₂, e₃.mono fun d' s => ?_⟩
    by_cases e₁ : i = j
    · subst e₁
      by_cases e₂ : d' = sm
      · simp only [e₂, update_self]
      · simpa only [update_self, update_of_ne e₂] using s
    · simpa only [update_of_ne e₁] using s
  refine ⟨⟨t, rfl, told⟩, { B with good := B.good.notes _ _, signed := fun i d s => ?_, proved := fun i d o e => ?_ },
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, rfl, rfl⟩⟩
  · by_cases e : i = j ∧ d = sm
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, path_call.1 h₂, rfl, firm st t, fun c => RobustTools.Proof.trueAccount Y.G.accounts.toChecks _ t _ (Acc.fine Y.X).1 cap.1
        (len.trans (Nat.zero_add _)) parts sound c⟩
    · refine B.signed i d ?_
      by_cases e₁ : i = j
      · subst e₁
        simpa only [update_self, update_of_ne fun e₂ : d = sm => e ⟨rfl, e₂⟩] using s
      · simpa only [update_of_ne e₁] using s
  · by_cases e₁ : i = j
    · subst e₁
      by_cases e₂ : d = st
      · subst e₂
        simp only [update_self] at e
        exact ⟨t, _, _, (Option.some.inj e).symm, est, told⟩
      · exact old i d o (by simpa only [update_self, update_of_ne e₂] using e)
    · exact old i d o (by simpa only [update_of_ne e₁] using e)
/-- The point of `i` on the form of a summary, plus its veil. -/
def valueAt (w : Desk Y) (y : Y.G.Summary) (sm : Y.G.Dg) (i : Y.G.H) (c : Rg) : Y.G.K c :=
  y.Δ c (w.held i, cells (Y.μ.mix w.m.streams) i c) +
    veil (Y.G.ptsK c) ((Y.G.slotsK c).a 0) y.j ((Y.μ.mix w.m.streams).veil y.j sm c) i
/-- An honest holder answers on an admitted summary if the prover is corrupt or has signed it. -/
theorem asks_answer (b : Base m w) {i} (hi : i ∉ Y.X.C) {y : Y.G.Summary} (ad : w.m.Admits y) {o} (a : Asks (.answer i y) w o w') :
    w' = w ∧ ∃ sm, Y.T (.summary y) = some sm ∧
      o = if y.j ∈ Y.X.C ∨ w.m.signed y.j sm then .value (valueAt w y sm i) else .refused := by
  obtain ⟨h, eL, -⟩ := a
  obtain ⟨m', st', tl', L'⟩ := w'
  obtain rfl : L' = w.L := eL
  unfold real front at h
  dsimp only at h
  rw [if_pos ⟨b.known, hi, ad⟩] at h
  obtain ⟨sm, h₁, h₂⟩ := path_bind.1 h
  clear h
  by_cases q : y.j ∈ Y.X.C ∨ w.m.signed y.j sm
  · rw [if_pos q] at h₂
    cases h₂
    exact ⟨rfl, sm, path_call.1 h₁, (if_pos q).symm⟩
  · rw [if_neg q] at h₂
    cases h₂
    exact ⟨rfl, sm, path_call.1 h₁, (if_neg q).symm⟩
/-- These values lie on one polynomial, whose value at the point of the prover is the form on its store. -/
theorem value_shares {y : Y.G.Summary} (ad : w.m.Admits y) (sm) (c : Rg) : (Y.G.ptsK c).Shares ((Y.G.ptsK c).x y.j) Set.univ Y.Γ.f
    (valueAt w y sm · c) (y.Δ c (w.held y.j, cells (Y.μ.mix w.m.streams) y.j c)) ∧
    valueAt w y sm y.j c = y.Δ c (w.held y.j, cells (Y.μ.mix w.m.streams) y.j c) := by
  have own : valueAt w y sm y.j c = y.Δ c (w.held y.j, cells (Y.μ.mix w.m.streams) y.j c) := by
    rw [valueAt, RobustTools.Proof.veil_self, add_zero]
  obtain ⟨g, d, e⟩ : Lies (Y.G.ptsK c) Set.univ Y.Γ.f (valueAt w y sm · c) :=
    (RobustTools.Proof.affineLies _ _ _ _ (Y.G.ptsK c) _ _ _ (y.Δ c) (fun l => (w.held l, cells (Y.μ.mix w.m.streams) l c)) (ad c)
      ⟨fun _ q => Acc.held_lies q, lies_cells _ c⟩).add (RobustTools.Proof.Veil.lies _)
  exact ⟨⟨g, d, (e _ trivial).trans own, e⟩, own⟩
end ExactSeeds.Robust.Proof.Progress
