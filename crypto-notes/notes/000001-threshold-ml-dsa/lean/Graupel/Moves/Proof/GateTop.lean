import Graupel.Moves.Proof.GateBound
import Graupel.Moves.Proof.GateSteps
import Graupel.Moves.Proof.MemoryTie
import Graupel.Moves.Proof.NatVault
/-! # Across resharing: the gate's keys are drawn late, and commitments become a box -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided costs_map costs_add costs_call costs_each costs_elim)
variable {E : Evaluator} {L : Line}
namespace Entry
variable {P P' : Setting E} {m m' : Memory E L} {s : Gate.State} {w : WL L × WR L}

theorem unowned (h : Early m) (p k) : ¬ Owner P m p k := by
  obtain ⟨_, _, -, -, rfl⟩ := h
  rintro (⟨_, _, _, a, _⟩ | ⟨_, _, _, _, a, _⟩) <;> cases a
/-- Before the change the relation does not read the table. -/
theorem Link.early (l : Link P m s w) (h : Early m) : Link P' m s w :=
  ⟨h.good, l.2.1, fun z _ => l.2.2.cells z fun p k o => (unowned h p k o).elim, fun p k o => (unowned h p k o).elim, l.2.2.fresh,
    fun p a b _ => l.2.2.unread p a b (unowned h p)⟩
theorem step_bad (s : Step P m m') (h : m.bad) : m'.bad := by cases s <;> first | exact h | simp [h]
variable (S : Source) (F : Primitives E) (rel : Bool)
/-- The relation between the two layers. -/
def Joint (b : Bool) (κ : Up.Keys engine) (ρ : Dealing L) (m : Memory E L) (U : Given L) (s : Gate.State × Given L) (w : WL L × WR L) : Prop :=
  U = s.2 ∧ Tied ρ.1 m ∧ (¬ b → Early m) ∧ Link (setting F κ) m s.1 w
theorem steps : Steps F j (fun z => table (.top z)) (fun z => table (.deal z)) plain (fun _ => True) (fun z => box (.ora (.inl z)))
    (fun z => table (.deal z)) sealing (fun _ => True) (fun _ => Joint (L := L) F) (fun m _ _ => m.bad)
    (Ordered (fun b _ => indB b) fun b _ => indB b) 0 fun _ => 0 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ z k w r => j.mono (st_up z k w r.2.2.2) fun _ _ _ e => ⟨e.1, r.1, r.2.1, r.2.2.1, e.2⟩,
    fun _ _ _ _ _ z k w r => j.mono (st_deal z k w r.2.2.2) fun _ _ _ e => ⟨e.1, r.1, r.2.1, r.2.2.1, e.2⟩, ?_, ?_,
    fun _ _ _ _ _ _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.early (r.2.2.1 nofun)⟩,
    fun _ name _ _ _ m _ _ _ r => ⟨r.1, r.2.1.dealt name, fun c => absurd rfl c,
      (r.2.2.2.early (r.2.2.1 nofun)).keep (m' := m.dealt name) (fun _ _ => id) rfl (.dealt _ name (r.2.2.1 nofun).held)⟩,
    fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  · rintro x - b κ ρ m U ⟨s, _⟩ w e - ⟨rfl, t, early, l⟩
    by_cases ok : ∀ r i t u y, x = .read r (.coins i t u y) → i ∈ (m.book r).marked
    · have early' : Leaves (fun a => ¬ b → Early a.2.1) ((plain (setting F κ) (κ, ρ.2.share)).serve (setting F κ) x (m, U)) := by
        cases b
        exacts [leaves_weak (serve_early _ _ (e.resolve_left nofun) (early nofun) U) fun _ h _ => h,
          leaves_weak (leaves_true _) fun _ _ c => absurd rfl c]
      exact j.mono (leaves_post (j_serve (κ, ρ.2.share) x ok l) (leaves_and (serve_step _ _ x m U) (leaves_and (t.serve _ _ x U) early')))
        fun _ _ _ r => .inr ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.1.2.1, r.1.2.2, r.2.2.2.2 r.1.1⟩
    · push Not at ok
      obtain ⟨r, i, _, u, y, rfl, out⟩ := ok
      exact Sim.all fun a q _ _ => .inl (lawWith_leaves (P := fun a : _ × Memory E L × Given L => a.2.1.bad)
        (leaves_map _ fun _ => by simp [out]) _ a q)
  · rintro y r - κ ρ m U s w ⟨g1, g2⟩ ⟨e, t, -, l⟩
    have k : keeper y r.1 = y.kept r.1 := by cases y <;> rfl
    obtain ⟨h, q⟩ := stored_held m y r.1
    refine ⟨e, t.stored g1 ?_, fun c => absurd rfl c, l.keep (q ▸ fun _ _ => id) (q ▸ rfl) (.stored _ y _ fun p d => t.none.1 ?_)⟩
    · rw [k]; cases d : y.kept r.1 <;> rw [d] at g2
      exacts [g2.1, g2.2.2.1]
    · rw [← k, d] at g2; exact g2.1
theorem entry (n : ∀ c : L.Place, 0 < L.t c) (B : Asker L S E) :
    Gates.late.chance ((gated L S F rel).run B) ≤ (Commit.real _).chance ((committed L S F rel).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (gated L S F rel) (Gates.lateHost call) .start
    (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws Falls.Wide.Entry.S.νO fun _ => unif (Commit.Value Falls.Wide.Entry.S)) (committed L S F rel)
    (Commit.realHost Falls.Wide.Entry.S) (fun _ => .new) (fun b _ => b) B
  rw [Gates.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let P₀ : Setting E := ⟨F, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
  have := vault_sim S rel (ν := Table'.law) (ν' := Table'.law) (s₀ := fun _ => none) (s₀' := (.start, fun _ => none))
    (Lost := fun m _ _ => m.bad) (steps F)
    ⟨fun _ x m s t d r q => step_bad (lawWith_leaves (serve_step _ _ x m s) t r q) d, fun _ _ _ _ d _ _ => d, fun _ _ _ _ d _ _ => d,
      fun _ _ _ _ => id, fun o m _ _ d => by simp [Memory.Clean, d, indB]⟩
    (I := Link P₀ .start .start) st_up (fun _ _ _ l => ⟨rfl, tied_start, fun _ => early_start n, l.early (early_start n)⟩) B
    (t := (fun _ => none, .start, fun _ => none)) (t' := (fun _ => none, fun _ => .new, fun _ => none))
    ⟨good_start n, rfl, fun z _ => by cases z <;> rfl, fun p k o => (unowned (early_start n) p k o).elim, fun _ c => absurd rfl c,
      fun _ _ _ _ => rfl⟩
  simp only [decide_true, Bool.and_true]
  exact this

/-! ## Counts -/
variable {v : Gates.Call → ℕ}
theorem costs_table (z : Table' L) : Whole.Costs (sided v 0) (table (R := Gates.Call.Reply) z) 0 := costs_call _ le_rfl
theorem still_of {α : Type} {p : Prog _ (RL L) α} {c : ℕ} (h : Whole.Costs (sided v 0) p c) :
    (countJudge (sided v 0)).Still (· ≤ ·) c p p := fun k n l => spent_of h (leaves_true _) (by omega) fun a m _ v => ⟨a, rfl, by omega⟩
theorem turns_of {α : Type} {p : Given L → Prog _ (RL L) (α × Given L)} {c : ℕ} {u : View L} (h : ∀ U, Whole.Costs (sided v 0) (p U) c) :
    Turns (countJudge (sided v 0)) (fun k _ _ _ n => k ≤ n) u c p p :=
  fun k _ _ n l => spent_of (h _) (leaves_true _) (by omega) fun a m _ v => ⟨a, rfl, by omega⟩
theorem goes_of {p : Given L → Prog _ (RL L) (Given L)} {c : ℕ} {u : View L} (h : ∀ U, Whole.Costs (sided v 0) (p U) c) :
    Goes (countJudge (sided v 0)) (fun k _ _ _ n => k ≤ n) u c p p :=
  fun k _ _ n l => spent_of (h _) (leaves_true _) (by omega) fun a m _ v => ⟨a, by omega⟩
theorem each_zero {α : Type} {k : ℕ} {f : Fin k → Prog _ (RL L) α} (h : ∀ i, Whole.Costs (sided v 0) (f i) 0) :
    Whole.Costs (sided v 0) (each k f) 0 := costs_each (n := 0) h
theorem costs_given (U : Given L) (c z) : Whole.Costs (sided v 0) (U.read (R := Gates.Call.Reply) c z) 0 :=
  costs_elim (costs_table _) fun _ => trivial
theorem costs_pad (U : Given L) (x i) : Whole.Costs (sided v 0) (U.pad (R := Gates.Call.Reply) P x i) 0 :=
  costs_map (each_zero fun _ => by split_ifs; exacts [costs_given .., trivial])
theorem costs_nonce (u : At E L) (y) : Whole.Costs (sided v 0) (u.nonce P (fun z => table (R := Gates.Call.Reply) (.place z)) y) 0 :=
  costs_add (m := 0) (costs_table _) fun _ => costs_add (m := 0) (costs_table _) fun _ => trivial
/-- An oracle call of the gate costs at most o, and a message at most b. -/
theorem follows (κ : Dealt L) {o b : ℕ} (ask : ∀ d i k a, v (.inl (.ask d i k a)) ≤ o) (edge : ∀ e, v (.inl (.edge e)) = 0)
    (free : ∀ d i a o, v (.inl (.free d i a o)) = 0) (send : ∀ d i P I r, v (.inl (.send d i P I r)) ≤ b) (enter : ∀ y, v (.inr y) = 0) :
    Follows (countJudge (sided v 0)) (plain P κ) (plain P κ) (fun k _ _ _ n => k ≤ n) ⟨0, o, 0, 0, b, 0, 0⟩ := by
  have z {α : Type} {p : Prog _ (RL L) α} {c : ℕ} (h : Whole.Costs (sided v 0) p 0) : Whole.Costs (sided v 0) p c := h.mono zero_le
  refine ⟨fun _ _ _ _ _ _ => le_trans, zero_le, zero_le, fun _ _ _ _ => still_of (costs_table _), fun _ _ _ _ _ => still_of (z (costs_table _)),
    fun _ _ _ _ => turns_of fun _ => costs_map (costs_table _), fun _ _ _ _ _ _ _ => still_of (costs_call _ (ask ..)),
    fun _ _ _ _ _ _ => turns_of fun _ => z (costs_map (costs_given ..)), fun _ e => turns_of fun _ => z (costs_map (costs_call _ (edge e).le)),
    fun _ _ _ _ => still_of (z (costs_table _)), fun _ _ _ _ => goes_of fun _ => trivial,
    fun _ _ _ => goes_of fun _ => z (costs_map (costs_call _ (enter _).le)),
    fun _ _ _ _ _ => turns_of fun _ => z (costs_add (m := 0) (costs_table _) fun _ => costs_map (costs_table _)),
    fun _ _ _ => turns_of fun _ => z (costs_add (m := 0) (costs_nonce ..) fun _ => costs_add (m := 0) (costs_pad ..) fun _ =>
      costs_add (m := 0) (costs_table _) fun _ => costs_add (m := 0) (costs_table _) fun _ => trivial),
    fun _ _ _ _ _ => turns_of fun _ => z (costs_map (costs_table _)), fun _ _ _ => turns_of fun _ => z (costs_map (costs_table _)),
    fun _ _ _ _ => turns_of fun _ => costs_map (costs_table _), fun _ _ _ => goes_of fun _ => trivial,
    fun _ _ _ _ _ => goes_of fun _ => costs_map (costs_call _ (free ..).le),
    fun _ _ _ W => turns_of fun _ => Whole.costs_le (n := 0) (m := b) ?_ (fun _ => costs_map (costs_call _ (send ..))) (zero_add b).le,
    fun _ _ => turns_of fun _ => z (costs_add (m := 0) (costs_map (costs_table _)) fun _ => costs_map (costs_pad ..)),
    fun _ _ _ _ => turns_of fun _ => z ?_, fun _ _ => turns_of fun _ => trivial, fun _ _ _ => goes_of fun _ => trivial,
    fun _ _ _ _ _ _ => id, rfl⟩
  · exact each_zero fun _ => by split_ifs; exacts [costs_table _, trivial]
  exact costs_add (m := 0) (costs_add (m := 0) (costs_nonce ..) fun _ => costs_add (m := 0) (costs_table _) fun _ =>
      costs_add (m := 0) (costs_table _) fun _ => costs_add (m := 0) (costs_table _) fun _ => trivial) fun _ =>
    costs_add (m := 0) (costs_pad ..) fun _ => costs_add (m := 0) (costs_add (m := 0) (each_zero fun _ => costs_table _) fun _ =>
      costs_add (m := 0) (costs_table _) fun _ => costs_add (m := 0) (costs_table _) fun _ => trivial) fun _ =>
    costs_add (m := 0) (costs_pad ..) fun _ => trivial
theorem costs {u : Gate.Call → Bool} {o b : ℕ} (ask : ∀ d i k a, (u (.ask d i k a)).toNat ≤ o) (edge : ∀ e, u (.edge e) = false)
    (free : ∀ d i a o, u (.free d i a o) = false) (send : ∀ d i P I r, (u (.send d i P I r)).toNat ≤ b) {B : Asker L S E} {q n : ℕ}
    (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B n) : Law.Calls (onBelow u) ((gated L S F rel).run B ()) (o * q + b * n) := by
  have := vault_costs S F rel (ν := Table'.law) (up := fun z => table (.top z)) (cell := fun z => table (.deal z)) (code := plain)
    (s₀ := fun _ => none) (ok := fun _ => True) (w := fun x => (onBelow u x).toNat) ⟨0, o, 0, 0, b, 0, 0⟩ (fun k _ _ _ n => k ≤ n)
    (fun _ _ _ _ => still_of (costs_table _)) (fun _ _ _ _ => still_of (costs_table _))
    (fun κ => follows κ ask (fun e => congrArg Bool.toNat (edge e)) (fun d i a o => congrArg Bool.toNat (free d i a o)) send fun _ => rfl)
    (fun _ => le_rfl) (priced_le S (a := o) (b := b) h h' le_rfl (by simp))
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)
end Entry
/-- The gate's keys are drawn late, and commitments become a box. -/
theorem gates : Gated := fun L S _ F rel B n q m a b => by
  have asks := Entry.costs S F rel (u := Gate.Call.isAsk) (o := 1) (b := 0) (fun _ _ _ _ => le_rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) a b
  have sends := Entry.costs S F rel (u := Gate.Call.isSend) (o := 0) (b := 1) (fun _ _ _ _ => le_rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) a b
  exact (Gates.bound _ q m (Law.calls_mono asks (by omega)) (Law.calls_mono sends (by omega))).trans
    (add_le_add_left (Entry.entry S F rel (fun c => (n c).1) B) _)
end Graupel.Reshare.Moves.Wide
