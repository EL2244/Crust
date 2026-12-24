import Graupel.Adaptive.Whole.Proof.GatesSteps
/-! # The gate's keys are drawn late, and commitments become a box -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Whole (sided costs_map costs_add costs_call costs_each costs_ite costs_elim costs_sample)
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)
namespace Entry

theorem link_start {P : Setting E} (h : 1 ≤ P.n) : Link P .start .start ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) := by
  refine ⟨good_start h, rfl, fun z _ => by cases z <;> rfl, fun p h o => ?_, fun _ c => absurd rfl c, fun _ _ _ _ => rfl⟩
  rcases o with ⟨_, _, _, a, _⟩ | ⟨_, _, _, _, a, _⟩ <;> cases a
theorem entry (h : 1 ≤ n) (B : Caller E) : Gate.late.chance ((gated F n N rel).run B) ≤ (Commit.real _).chance ((committed F n N rel).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (gated F n N rel) (Gate.lateHost call) .start (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws S.νO fun _ => unif (Commit.Value S)) (committed F n N rel) (Commit.realHost S) (fun _ => .new) (fun b _ => b) B
  rw [Gate.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let Both (a : Dealt × Memory E × Unit) (b : Dealt × Memory E × Gate.State) (w : WL × WR) : Prop :=
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Link ⟨F, n, N, .above a.1.1.table⟩ a.2.1 b.2.2 w
  have first : j.J ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated F n N rel).first ())
      ((committed F n N rel).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j) (T := fun _ w => ∀ T : Table, Link ⟨F, n, N, T⟩ .start .start w) (fun _ _ _ _ r => r)
      (fun z => still_family ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩ (readL _ (by nofun)) (readTop z) (fun _ => open_plain (by nofun)) _) 0 _ fun _ => link_start h
    refine j.bind s ?_
    rintro κ _ w ⟨rfl, r⟩
    exact j.draw _ fun a _ => j.ret ⟨rfl, rfl, rfl, r _⟩
  have host (x a b w) (r : Both a b w) : j.J w ((gated F n N rel).host x a) ((committed F n N rel).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨κ, m, s⟩ := a; obtain ⟨_, _, s'⟩ := b; obtain ⟨rfl, rfl, r⟩ := r
    exact j.map (leaves_post (j_serve κ x r) (serve_step _ _ x m ())) fun _ _ _ r => ⟨r.2.1, rfl, r.2.2.1, r.2.2.2 r.1⟩
  have last (o a b w) (r : Both a b w) : j.J w ((gated F n N rel).last o a) ((committed F n N rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨κ, m, s⟩ := a; obtain ⟨_, _, s'⟩ := b; obtain ⟨rfl, rfl, r⟩ := r
    exact j.map (Judge.Still.forges less st_up _ o _ 0 w r) fun _ _ _ r => r.1 ▸ rfl
  refine j.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · simp only [show a.1 = b.1 from e, decide_true, Bool.and_true, le_refl]

/-! ## Counts -/
variable {w : Gate.Call → ℕ}
theorem costs_table (z : Table') : Proof.Whole.Costs (sided w 0) (table (R := Gate.Call.Reply) z) 0 := costs_call _ le_rfl
theorem still_of {α : Type} {p : Prog _ RL α} {c : ℕ} (h : Proof.Whole.Costs (sided w 0) p c) :
    (countJudge (sided w 0)).Still (· ≤ ·) c p p := fun k n l => spent_of h (leaves_true _) (by omega) fun a m _ v => ⟨a, rfl, by omega⟩
theorem moves_of {α : Type} {p : Unit → Prog _ RL (α × Unit)} {c : ℕ} {v} (h : Proof.Whole.Costs (sided w 0) (p ()) c) :
    Moves (countJudge (sided w 0)) (fun k _ _ _ n => k ≤ n) v c p p :=
  fun k _ _ n l => spent_of h (leaves_true _) (by omega) fun a m _ v => ⟨a, rfl, by omega⟩
theorem goes_of {p : Unit → Prog _ RL Unit} {c : ℕ} {v} (h : Proof.Whole.Costs (sided w 0) (p ()) c) :
    Goes (countJudge (sided w 0)) (fun k _ _ _ n => k ≤ n) v c p p :=
  fun k _ _ n l => spent_of h (leaves_true _) (by omega) fun a m _ v => ⟨a, by omega⟩
theorem each_zero {α : Type} {k : ℕ} {f : Fin k → Prog _ RL α} (h : ∀ i, Proof.Whole.Costs (sided w 0) (f i) 0) :
    Proof.Whole.Costs (sided w 0) (each k f) 0 := costs_each (n := 0) h
theorem serve_gate {Q σ : Type} {R : Q → Type} (c : Code R E σ) (g P) (x : Call E) (e : ¬ x.isOra) (s) :
    Code.serve P { c with gate := g } x s = c.serve P x s := by
  have t (stem L o) (l : List Party) : ∀ s, Code.tests { c with gate := g } stem L o l s = c.tests stem L o l s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih => intro s; simp only [Code.tests, ih]
  obtain ⟨m, s⟩ := s
  cases x
  case ora => exact absurd rfl e
  all_goals simp only [Code.serve, t]; try rfl
theorem costs_prf (x) : Proof.Whole.Costs (sided w 0) (tools.prf x) 0 := by
  rcases x with _ | _ | _; exacts [costs_map (costs_table _), trivial, costs_table _]
theorem costs_read (z) : Proof.Whole.Costs (sided w 0) (tools.read z) 0 := costs_prf _
theorem costs_pad (k x S i) : Proof.Whole.Costs (sided w 0) (tools.pad k x S i) 0 :=
  costs_map (each_zero fun _ => by split_ifs; exacts [costs_prf _, trivial])
theorem costs_nonce (P : Setting E) (u : At E) (v) : Proof.Whole.Costs (sided w 0) (u.nonce P tools.read v) 0 :=
  costs_add (m := 0) (costs_read _) fun _ => costs_add (m := 0) (costs_read _) fun _ => trivial
/-- With the oracle of the gate answered by gate at the price o, where a message costs b. -/
theorem follows (P : Setting E) (κ : Dealt) {o b : ℕ} (gate) (hg : ∀ d i k a s, Proof.Whole.Costs (sided w 0) (gate d i k a s) o)
    (edge : ∀ e, w (.edge e) = 0) (free : ∀ d i a o, w (.free d i a o) = 0) (send : ∀ d i P I r, w (.send d i P I r) ≤ b) :
    Follows (countJudge (sided w 0)) { plain P κ tools with gate := gate } { plain P κ tools with gate := gate } (fun k _ _ _ n => k ≤ n)
      ⟨0, o, 0, 0, b, 0, 0⟩ := by
  have z {α : Type} {p : Prog _ RL α} {c : ℕ} (h : Proof.Whole.Costs (sided w 0) p 0) : Proof.Whole.Costs (sided w 0) p c := h.mono zero_le
  have up (z) : Proof.Whole.Costs (sided w 0) (tools.up z) 0 := costs_table _
  refine ⟨fun _ _ _ _ _ _ => le_trans, zero_le, zero_le, fun _ _ _ _ => still_of (up _), fun _ _ _ _ _ => still_of (z (costs_table _)),
    fun _ _ _ _ => moves_of (z (costs_map (costs_table _))), fun _ _ _ _ _ _ _ => still_of (hg ..), fun _ _ _ _ _ _ => still_of (z (costs_table _)),
    fun _ _ _ _ _ => moves_of (z (costs_map (costs_prf _))), fun _ e => moves_of (z (costs_map (costs_call _ (edge e).le))),
    fun _ _ _ _ => still_of (z (costs_read _)),
    fun _ _ _ _ _ => moves_of (z (costs_add (m := 0) (costs_read _) fun _ => costs_map (costs_table _))),
    fun _ _ _ => moves_of (z (costs_add (m := 0) (costs_nonce ..) fun _ => costs_add (m := 0) (costs_pad ..) fun _ =>
      costs_add (m := 0) (costs_read _) fun _ => costs_add (m := 0) (costs_table _) fun _ => trivial)),
    fun _ _ _ _ _ => moves_of (z (costs_map (costs_read _))), fun _ _ _ => moves_of (z (costs_map (costs_read _))),
    fun _ _ _ _ => moves_of (costs_map (costs_table _)), fun _ _ _ => goes_of trivial,
    fun _ _ _ _ _ => goes_of (costs_map (costs_map (costs_call _ (free ..).le))),
    fun _ _ _ W => moves_of (Proof.Whole.costs_le (n := 0) (m := b) ?_ (fun _ => costs_map (costs_call _ (send ..))) (zero_add b).le),
    fun _ _ => moves_of (z (costs_add (m := 0) (costs_map (costs_read _)) fun _ => costs_map (costs_pad ..))),
    fun _ _ _ _ => moves_of (z ?_), fun _ _ => moves_of trivial, fun _ _ _ => goes_of trivial,
    fun v i k _ _ n l => spent_of (costs_each (n := 0) fun _ => costs_elim (costs_sample _) fun _ => trivial) (leaves_true _) (by omega)
      fun a m _ v => ⟨a, rfl, by omega⟩, fun _ _ _ _ _ _ => id, rfl⟩
  · exact each_zero fun _ => by split_ifs; exacts [costs_read _, trivial]
  exact costs_add (m := 0) (costs_add (m := 0) (costs_nonce ..) fun _ => costs_add (m := 0) (costs_read _) fun _ =>
      costs_add (m := 0) (costs_read _) fun _ => costs_add (m := 0) (up _) fun _ => trivial) fun _ => costs_add (m := 0) (costs_pad ..) fun _ =>
    costs_add (m := 0) (costs_add (m := 0) (each_zero fun _ => up _) fun _ =>
      costs_add (m := 0) (costs_read _) fun _ => costs_add (m := 0) (costs_read _) fun _ => trivial) fun _ =>
    costs_add (m := 0) (costs_pad ..) fun _ => trivial
theorem sends (B : Caller E) {q m : ℕ} (h : ∀ i, Law.Calls Call.isOra (B i) q) (h' : Sends Call.isOra B m) :
    Law.Calls Gate.Call.isSend ((gated F n N rel).run B ()) m := by
  have := vault_costs F n N rel (ν := Table'.law) (up := fun z => table (.top z)) (s₀ := ()) (ok := fun _ => True) (w := fun x => x.isSend.toNat) ⟨0, 0, 0, 0, 1, 0, 0⟩ (fun k _ _ _ n => k ≤ n)
    (fun _ _ _ _ => still_of (costs_table _)) (fun P κ => follows P κ (plain P κ tools).gate (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ le_rfl)))
      (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => le_rfl) (fun _ => le_rfl) fun i => costs_of_two (a := 0) (b := 1) (h i) (h' i)
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)
theorem asks (B : Caller E) {q : ℕ} (h : ∀ i, Law.Calls Call.isOra (B i) q) : Law.Calls Gate.Call.isAsk ((gated F n N rel).run B ()) q := by
  let w (x : Gate.Call) := x.isAsk.toNat
  have u (z) : (countJudge (sided w 0)).Still (· ≤ ·) 0 (tools.up z) (tools.up z) := still_of (costs_table _)
  have less : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  refine (costs_run (gated F n N rel) (w := fun x => (Call.isOra x).toNat) (w' := w) (fun k _ n => k ≤ n) (b := 0) (K := q)
    (fun _ _ _ _ => le_trans) (fun x k s c l => ?_) (fun o s c l => ?_)
    (fun i => (Proof.Whole.costs_of_calls (d := 1) (h i) fun _ => (one_mul _).ge).mono (one_mul _).le) () ?_).calls fun _ => le_rfl
  · let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
    by_cases e : x.isOra
    · have f := follows (w := w) P s.1 (o := 1) (b := 0) (plain P s.1 tools).gate (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ le_rfl)))
        (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => le_rfl
      exact Spent.bind (f.serve x s.2.1 k () () c (by simpa [Rates.of, e] using l)) fun _ _ ⟨_, v⟩ => v.2.2
    · have f := follows (w := w) P s.1 (o := 0) (b := 0) (fun _ _ _ _ _ => pure 0) (fun _ _ _ _ _ => trivial)
        (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => le_rfl
      have := f.serve (P := P) x s.2.1 k () () c (by simp only [Rates.of]; split_ifs <;> omega)
      rw [serve_gate _ _ _ _ e] at this
      exact Spent.bind this fun _ _ ⟨_, v⟩ => v.2.2
  · exact costs_map (Spent.costs (Judge.Still.forges less u _ o _ 0 c (by omega)))
  · exact Spent.bind (Judge.Still.start less u (0 + q) _ (by omega)) fun _ _ ⟨_, v⟩ _ _ => v.2
end Entry
theorem gates (bound : Gate.Bound) : Gates := fun _ F n N rel B h _ _ q m a b =>
  (bound _ q m (Entry.asks F n N rel B a) (Entry.sends F n N rel B a b)).trans (add_le_add_left (Entry.entry F n N rel h B) _)
end Graupel.Falls.Wide
