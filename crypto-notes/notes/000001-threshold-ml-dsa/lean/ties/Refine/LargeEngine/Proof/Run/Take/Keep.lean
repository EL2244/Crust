import Refine.LargeEngine.Proof.Run.Take.Read
/-! Slices on a vector, and its cut into points. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

theorem set₂ {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {x : α} {y : β} (h : List.Forall₂ R a b) (p : R x y) (i : ℕ) :
    List.Forall₂ R (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons q h ih => cases i <;> simp only [List.set_cons_zero, List.set_cons_succ] <;> [exact .cons p h; exact .cons q (ih _)]
theorem took_matches {α : Type} {o : core.result.Result Unit Abort} {t : Text} {y : Except Abort (α × Bits)} {R : α → Prop} (h : Took o t y R) :
    Matches (fun _ x => Reads t x.2 ∧ R x.1) o y := by
  rcases y with e | y
  · obtain rfl : o = .Err e := h; exact rfl
  · obtain ⟨rfl, h⟩ : o = .Ok () ∧ _ := h; exact h

/-! ## Points that stand -/
section
variable {P : Plan} {x : List Vector} {p q : ℕ → Prop}
theorem filled_mono (h : Filled P x p) (e : ∀ i < P.nodes.val.length, q i → p i) : Filled P x q :=
  ⟨h.1, fun i hi => (h.2 i hi).imp_left fun c => ⟨c.1, fun d => c.2 (e i (h.1 ▸ hi) d)⟩⟩
theorem filled_set (h : Filled P x p) {i : ℕ} {g : Grid} (hp : g.planes = coords (nodeAt P i).ring) (hc : g.count = (nodeAt P i).count.val) :
    Filled P (x.set i (some ((nodeAt P i).ring, g))) fun j => p j ∨ j = i := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  have hj : j < x.length := by simpa using hj
  by_cases c : j = i
  · rw [c] at hj ⊢
    exact .inr ⟨g, by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]; rfl, hp, hc⟩
  · have e : (x.set i (some ((nodeAt P i).ring, g))).getD j none = x.getD j none := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
    simpa only [StandsAt, e, c, or_false] using h.2 j hj
/-- One more vector is cut off. -/
def cutNext (P : Plan) (ρ : Ring) (g : Grid) (y : List Vector × ℕ) (i : ℕ) : List Vector × ℕ :=
  (y.1.set i (some (ρ, g.part y.2 (nodeAt P i).count.val)), y.2 + (nodeAt P i).count.val)
theorem filled_cut {ρ : Ring} {g : Grid} {nodes : List ℕ} (h : Filled P x p) (hg : g.planes = coords ρ) (hn : ∀ i ∈ nodes, (nodeAt P i).ring = ρ) :
    Filled P (cutInto P ρ g nodes x) fun j => p j ∨ j ∈ nodes := by
  suffices ∀ a, Filled P (nodes.foldl (cutNext P ρ g) (x, a)).1 fun j => p j ∨ j ∈ nodes from this 0
  induction nodes generalizing x p with
  | nil => exact fun _ => filled_mono h fun _ _ c => by simpa using c
  | cons i l ih =>
    obtain rfl := hn i (by simp)
    exact fun a => filled_mono (ih (filled_set h (g := g.part a _) hg rfl) (fun j hj => hn j (by simp [hj])) _) fun _ _ c => by
      simpa [or_assoc] using c
end

/-! ## States within the slices of a reply -/
/-- Only points and frames have changed. -/
def Same (r r' : run.Run) : Prop := r' = { r with points := r'.points, turns := r'.turns }
theorem Same.trans {a b c : run.Run} (h : Same a b) (h' : Same b c) : Same a c := by rw [Same, h', h]
structure On (r : run.Run) (s : Party) : Prop where
  plan : r.plan = s.plan
  me : r.me.val = s.me
  round : r.round.val = s.round
  drafts : List.Forall₂ (fun a b => AreData a.val b) r.drafts.val s.drafts
  ready : s.Ready
  live : ¬ s.Passed
theorem On.same {r r' : run.Run} {s : Party} (h : On r s) (e : Same r r') : On r' s := by
  rw [e]; exact ⟨h.plan, h.me, h.round, h.drafts, h.ready, h.live⟩
/-- After some calls the vectors that p names stand. -/
structure At (s : Party) (r : run.Run) (t : Text) (z : Taking) (calls : ℕ) (p : ℕ → Prop) : Prop where
  points : AreData r.points.val z.1
  text : Reads t z.2
  turns : TurnsOk s.plan.terms r.turns ∧ r.turns.val.length ≤ 16 * calls
  filled : Filled s.plan z.1 p
theorem At.mono {s r t z calls calls' p q} (h : At s r t z calls p) (hc : calls ≤ calls') (e : ∀ i < s.plan.nodes.val.length, q i → p i) :
    At s r t z calls' q := ⟨h.points, h.text, ⟨h.turns.1, h.turns.2.trans (by omega)⟩, filled_mono h.filled e⟩
def Done (r : run.Run) (s : Party) (y : Except Abort Taking) (calls : ℕ) (p : ℕ → Prop) {α : Type} (a : α)
    (o : core.result.Result α Abort) (r' : run.Run) (t' : Text) : Prop := Same r r' ∧ Matches (fun b z => b = a ∧ At s r' t' z calls p) o y
theorem Done.mono {r s y calls calls' p q} {α : Type} {a : α} {o r' t'} (h : Done r s y calls p a o r' t') (hc : calls ≤ calls')
    (e : ∀ i < s.plan.nodes.val.length, q i → p i) : Done r s y calls' q a o r' t' := by
  obtain ⟨b, z, rfl, rfl, h1, h2⟩ | ⟨e, rfl, rfl⟩ := matches_cases h.2
  exacts [⟨h.1, h1, h2.mono hc e⟩, ⟨h.1, rfl⟩]
/-- The first i turns of a fold whose turns make the vectors news. -/
def Sofar {ι : Type} (r : run.Run) (s : Party) (f : Taking → ι → Except Abort Taking) (l : List ι) (news : ι → List ℕ) (z : Taking)
    (calls : ℕ) (p : ℕ → Prop) (i : ℕ) (r' : run.Run) (t' : Text) (z' : Taking) : Prop :=
  Same r r' ∧ (l.take i).foldlM f z = .ok z' ∧ At s r' t' z' (calls + i) fun j => p j ∨ ∃ x ∈ l.take i, j ∈ news x
section
variable {ι : Type} {r r' r'' : run.Run} {s : Party} {f : Taking → ι → Except Abort Taking} {l : List ι} {news : ι → List ℕ} {z z' : Taking}
  {calls i : ℕ} {p : ℕ → Prop} {t t' t'' : Text}
theorem Sofar.zero (h : At s r t z calls p) : Sofar r s f l news z calls p 0 r t z := ⟨rfl, rfl, h.mono le_rfl fun _ _ c => by simpa using c⟩
theorem Sofar.next {α : Type} {a : α} {o} (h : Sofar r s f l news z calls p i r' t' z') (hi : i < l.length) (hd : Done r' s (f z' l[i])
    (calls + i + 1) (fun j => (p j ∨ ∃ x ∈ l.take i, j ∈ news x) ∨ j ∈ news l[i]) a o r'' t'') :
    (o = .Ok a ∧ ∃ y, Sofar r s f l news z calls p (i + 1) r'' t'' y) ∨
      ∃ e, o = .Err e ∧ ∀ c q, Done r s (l.foldlM f z) c q () (.Err e) r'' t'' := by
  obtain ⟨b, y, rfl, e, rfl, h2⟩ | ⟨x, rfl, e⟩ := matches_cases hd.2
  · refine .inl ⟨rfl, y, h.1.trans hd.1, (foldlM_next hi h.2.1).trans e, h2.mono le_rfl fun j _ c => ?_⟩
    rw [List.take_succ_eq_append_getElem hi] at c
    simpa only [or_assoc, or_and_right, exists_or, List.mem_append, List.mem_singleton, exists_eq_left] using c
  · exact .inr ⟨x, rfl, fun _ _ => ⟨h.1.trans hd.1, by rw [foldlM_error hi h.2.1 e]; exact rfl⟩⟩
theorem Sofar.done (h : Sofar r s f l news z calls p l.length r' t' z') :
    Done r s (l.foldlM f z) (calls + l.length) (fun j => p j ∨ ∃ x ∈ l, j ∈ news x) () (.Ok ()) r' t' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.take_length] at h2 h3
  exact ⟨h1, by rw [h2]; exact ⟨rfl, h3⟩⟩
end

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
theorem keep_spec (r : run.Run) (nodes : Slice Usize) (x : Planes Self (UScalar ty)) (g : Grid) (pts : List Vector) (hx : Holds ρ x g)
    (hp : AreData r.points.val pts) (hl : pts.length = r.plan.nodes.val.length) (hn : ∀ i ∈ nats nodes.val, i < r.plan.nodes.val.length)
    (hs : ((nats nodes.val).map fun i => (nodeAt r.plan i).count.val).sum ≤ g.count) : run.Run.keep H r nodes x ⦃ r' =>
      r' = { r with points := r'.points } ∧ AreData r'.points.val (cutInto r.plan ρ g (nats nodes.val) pts) ⦄ := by
  have := Calls.words64 H.BaseInst
  have := Build.umax
  have := hx.caps
  unfold run.Run.keep run.Run.keep_loop
  refine index_loop _ (fun i (y : run.Run × Usize) => let z := ((nats nodes.val).take i).foldl (cutNext r.plan ρ g) (pts, 0)
    y.1 = { r with points := y.1.points } ∧ AreData y.1.points.val z.1 ∧ y.2.val = z.2 ∧ z.1.length = pts.length ∧
      z.2 = (((nats nodes.val).take i).map fun i => (nodeAt r.plan i).count.val).sum) _ _ _ _ (by simp) ⟨rfl, hp, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨r', a⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    have hi : i.val < nodes.val.length := by simpa using hi
    have hi' : i.val < (nats nodes.val).length := by simpa using hi
    have en : (nats nodes.val)[i.val] = nodes.val[i.val].val := by simp [nats]
    have lt := hn _ (List.getElem_mem hi')
    have room := (((List.take_sublist (i.val + 1) _).map fun i => (nodeAt r.plan i).count.val).sum_le_sum fun _ _ => Nat.zero_le _).trans hs
    simp only [List.take_succ_eq_append_getElem hi', List.foldl_append, List.map_append, List.sum_append, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, en] at lt room ⊢
    generalize List.foldl (cutNext r.plan ρ g) (pts, 0) _ = z at *
    dsimp only at h1 h2 h3
    have ep : r'.plan = r.plan := by rw [h1]
    simp only [run.Run.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, ep]
    rw [Build.sidx _ _ hi, bind_tc_ok, Build.idx _ _ lt, bind_tc_ok, ← Build.nodeAt_lt lt]
    step with Calls.Planes.part_spec H.BaseInst x g hx as ⟨y, hy⟩
    step with Calls.Held.hold_spec H as ⟨d, _, hd⟩
    have := h2.length_eq
    step as ⟨_, back, _, hb⟩
    step as ⟨n, hn⟩
    rw [← Build.nodeAt_lt lt] at hn
    subst hn
    step as ⟨a', ha⟩
    refine ⟨_, rfl, by rw [h1], ?_, by simp [cutNext]; omega, by simp [cutNext, h4], by simp [cutNext, h5]⟩
    simpa [hb, cutNext, AreData] using set₂ h2 ((hd _).2 (h3 ▸ hy)) _
  · rintro it it' ⟨r', a⟩ e ⟨h1, h2, -⟩
    simp only [run.Run.keep_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem turns_spec {r : run.Run} {s : Party} {t : Text} {z : Taking} {calls : ℕ} {p : ℕ → Prop} (hO : On r s) (hA : At s r t z calls p)
    (κ : supply.Kind) (shift : Usize) (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (hg : g.planes = coords ρ)
    (hu : InUse s.plan.terms ρ κ) (hκ : κ ≠ .Gate) (hs : shift.val < 2 ^ 62) (hc : calls < 2 ^ 50) :
    supply.Turns.take H.BaseInst r.turns (r.plan.terms, r.me) (κ, shift) t x ⦃ o turns t' x' =>
      Matches (fun _ y => Reads t' y.2 ∧ Holds ρ x' y.1) o (takeSlices s.plan.terms ρ s.me κ shift.val g z.2) ∧
        TurnsOk s.plan.terms turns ∧ turns.val.length ≤ 16 * (calls + 1) ⦄ := by
  have ht := hO.ready.plan.1.terms
  have := hA.turns.2
  rw [hO.plan, ← hO.me]
  refine spec_mono ((handed_holds.2 H.BaseInst ρ _ κ shift ht (informs_holds _ ht).1 hu hκ hs).2 r.turns r.me t z.2 x g hA.turns.1 (by omega)
    (hO.me ▸ hO.ready.plan.2.1) hA.text hx hg) ?_
  rintro ⟨o, turns, t', x'⟩ ⟨h1, h2, h3⟩
  exact ⟨took_matches h1, h2, h3.trans (by omega)⟩
/-- The end of the calls that take slices and cut. -/
def slices (r : run.Run) (κ : supply.Kind × Usize) (t : Text) (x : Planes Self (UScalar ty)) (nodes : Slice Usize) :
    Result (core.result.Result Unit Abort × run.Run × Text) := do
  let (o, turns, t', x') ← supply.Turns.take H.BaseInst r.turns (r.plan.terms, r.me) κ t x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch o
  match cf with
  | .Continue _ =>
    let r' ← run.Run.keep H { r with turns := turns } nodes x'
    ok (.Ok (), r', t')
  | .Break residual =>
    let o' ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (o', { r with turns := turns }, t')
theorem slices_spec {r : run.Run} {s : Party} {t : Text} {z : Taking} {calls : ℕ} {p : ℕ → Prop} (hO : On r s) (hA : At s r t z calls p)
    (κ : supply.Kind) (shift : Usize) (x : Planes Self (UScalar ty)) (g : Grid) (nodes : Slice Usize) (hx : Holds ρ x g)
    (hg : g.planes = coords ρ) (hu : InUse s.plan.terms ρ κ) (hκ : κ ≠ .Gate) (hs : shift.val < 2 ^ 62) (hc : calls < 2 ^ 50)
    (hn : ∀ i ∈ nats nodes.val, i < s.plan.nodes.val.length ∧ (nodeAt s.plan i).ring = ρ)
    (hl : ((nats nodes.val).map fun i => (nodeAt s.plan i).count.val).sum ≤ g.count) : slices H r (κ, shift) t x nodes ⦃ o r' t' =>
      Done r s (s.sliced ρ κ shift.val g (nats nodes.val) z) (calls + 1) (fun j => p j ∨ j ∈ nats nodes.val) () o r' t' ⦄ := by
  unfold slices Party.sliced
  step with turns_spec H hO hA κ shift x g hx hg hu hκ hs hc as ⟨o, turns, t', x', h1, h2, h3⟩
  obtain ⟨a, y, rfl, e, h4, h5⟩ | ⟨a, rfl, e⟩ := matches_cases h1 <;> rw [e]
  · simp only [branchOk, bind_tc_ok]
    obtain ⟨e1, e2⟩ := takeSlices_shape e
    step with keep_spec H { r with turns := turns } nodes x' y.1 z.1 h5 hA.points (hO.plan ▸ hA.filled.1)
      (fun i hi => hO.plan ▸ (hn i hi).1) (hO.plan ▸ e2 ▸ hl) as ⟨r', k1, k2⟩
    rw [hO.plan] at k2
    have et : r'.turns = turns := by rw [k1]
    exact ⟨by rw [Same, et]; exact k1, rfl, k2, h4, et ▸ ⟨h2, h3⟩, filled_cut hA.filled (e1.trans hg) fun i hi => (hn i hi).2⟩
  · simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.LargeEngine.Reply
