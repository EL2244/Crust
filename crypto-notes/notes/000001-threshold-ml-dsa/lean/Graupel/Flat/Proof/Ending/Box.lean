import Graupel.Flat.Proof.Ending.Down
/-! # Flat Graupel: the two worlds of the box that draws points and sets them anew -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest put_ne)
open Graupel.Proof.Sign.Table (via_digest)
open Graupel.Proof.Signer.W.Chain.Dither (writes_at writes_off sorted_injective)
open Graupel.Proof.Hops.Core (muOf length_muOf support_fixed avg_bind' avg_mul)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis yields_tested)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
open Graupel.Proof.Sign.SetAt (own_of calls_digest)
open Graupel.LastMessage.End (val_proj pure_decide)
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {α : Type} (C : Caps)

/-! ## The game over the box, at a fixed table -/
def box (new : Bool) : (x : Boxed) → ℕ × Cover → Common.P (Redraw.Call.Reply Out x × ℕ × Cover) :=
  Proof.Hops.Core.Anew.low C.tries eGate new
theorem fixed_under (g : Tables) (new) (p : Prog Below Below.Ans α) (t) :
    fixed g (p.serve (Hop.under Inner.Ans (box C new)) t) = down C g new t p := by
  refine (fixed_serve ..).trans (congrArg (lawWith · p t) (funext fun y => funext fun t => ?_))
  rcases y with (y | p) | z
  · simp only [Hop.under, box, Proof.Hops.Core.Anew.low, low, seen]
    cases t.2 y <;> rfl
  · simp only [Hop.under, box, Proof.Hops.Core.Anew.low, low]
    split_ifs <;> rfl
  · rfl
theorem boxes : Boxes := fun C law new B => by
  refine ⟨_, by rw [boxed, Proof.Hops.Core.Anew.game_eq, comp_on, chance_on]; rfl, fun g => ?_⟩
  refine ((fixes _ _ _ Both _ _ Both.Ans bothLaw _ _ _ B).1 g).trans ((Proof.Hops.Core.avg_map (plainsOn C law)
    (fun k => (k.1, (k, outset), 0, fun _ => none)) _).trans (congrArg _ (funext fun k => ?_)))
  refine (val_proj (h' := late C g new k) (fun s : Late => ((k, s.1), s.2)) (fun x s => ?_) _ _ onset).trans
    (congrArg (val _ · _ _) (funext fun o => funext fun s => ?_))
  · refine (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans ?_)
    rw [late, PMF.map_comp, PMF.map_comp]; rfl
  · have y := (yields_tested (ev := down (α := Bool) C g new s.2) (yields_boxed C g new s.2 s.1.2) k.1.pk []
      (s.1.2 · = none) o).map (· && decide (Fine k))
    refine (congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans
      (down_of C g new y))).trans (PMF.pure_bind ..)))).trans ?_
    show PMF.pure (decide _ && decide (Fine k)) true = _
    rw [← Bool.decide_and, pure_decide, ends, event]
    by_cases f : Fine k <;> simp only [f, and_true, and_false, if_true, if_false]

/-! ## Counts -/
def isAsk : Boxed → Bool | .ask _ => true | .set _ => false
abbrev asks : Below → Bool := onBelow isAsk
theorem asks_read (set y) : Law.Calls asks (read asking set y) 1 := by
  unfold read; cases set y; exacts [calls_one _, trivial]
theorem asks_first (set o) : Law.Calls asks (firstPick (read asking set) o) 16 :=
  calls_add (n := 16 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (asks_read ..)) fun _ => trivial
variable (k : Plain)
theorem asks_fixes (x b set) : Law.Calls asks ((boxing C k).fixes x b set) 16 := by
  rintro (_ | _) _
  · exact fun _ _ => trivial
  · refine fun gk _ o _ => calls_add (p := firstPick _ o) (n := 16) (m := 0) (asks_first ..) fun c => ?_
    cases c
    exacts [fun _ _ => trivial, fun _ _ _ _ => trivial]
theorem asks_unmarked (d μ W set gk) : Law.Calls asks (unmarked k asking d μ W set gk) 32 := by
  unfold unmarked
  refine calls_add (p := each 16 _) (n := 16 * 1) (m := 16) (calls_each fun _ => calls_one _) fun o =>
    calls_add (p := firstPick _ o) (n := 16) (m := 0) (asks_first ..) fun c => ?_
  cases c
  exacts [trivial, fun _ _ => trivial]
attribute [local irreducible] unmarked in
theorem calls_opens (d μ W set) : Law.Calls asks ((boxing C k).opens d μ W set) 32 :=
  calls_ite trivial (calls_add (n := 0) (m := 32) ⟨le_rfl, fun _ => trivial⟩ fun gk => asks_unmarked k d μ W set gk)
theorem calls_tells (d r set) : Law.Calls asks ((boxing C k).tells d r set) 32 := by
  refine calls_ite trivial (calls_add (p := pick ..) (n := 32) (m := 0) (calls_add (p := each 16 _) (n := 16 * 1) (m := 16)
    (calls_each fun _ => asks_read ..) fun _ => asks_first ..) fun c => ?_)
  cases c
  exacts [trivial, fun _ _ => trivial]
theorem calls_closes (x d set) : Law.Calls asks ((boxing C k).closes x d set) 0 := by
  have c (p : PMF x.Symbols) (m) :
      Law.Calls asks (closing C x d (fun _ => (·, set) <$> sample p) m set : Prog Below Below.Ans _) 0 := by
    unfold closing; cases d.held
    · trivial
    · simp only [Option.elim]; split_ifs
      exacts [fun _ _ _ _ => trivial, fun _ _ => trivial]
  exact calls_ite (fun _ _ => c _ _) (c _ _)
theorem calls_tested (set pk P o) : Law.Calls asks (tested (read asking set) pk [] P o) 5 := by
  cases o
  · trivial
  · exact calls_add (n := 3) (m := 2) (calls_add (n := 2) (m := 1) (calls_digest (asks_read set) ..) fun _ =>
      calls_add (m := 0) (asks_read ..) fun _ => trivial) fun _ => calls_add (n := 1) (m := 1) (asks_read ..) fun _ =>
        Law.calls_map.2 (asks_read ..)
/-- The calls that an attempt may still make at each stage. -/
def ahead : Stage Try → ℕ | .fixed _ => 66 | .opened .. => 32 | _ => 0
def rest (t : Tries PlainBlock Try) : ℕ := (C.tries - t.used.length) * 82 + load ahead t + 5
theorem serve_spends (x) (s : Board) (n : ℕ) (hx : ¬ x.isOra) (h : rest C s.1 ≤ n) :
    Law.Spends asks ((boxing C k).serve C k.1.pk x s) n fun r m => rest C r.2.1 ≤ m := by
  obtain ⟨t, s⟩ := s
  have paid {β ρ : Type} {p : Prog Below Below.Ans β} {j n : ℕ} (c : Law.Calls asks p j) {f : β → ρ × Board}
      (e : ∀ b, rest C (f b).2.1 + j ≤ n) (l : j ≤ n) : Law.Spends asks (f <$> p) n fun r m => rest C r.2.1 ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c l fun b _ l => by have := e b; omega)
  have put (τ a) := load_put ahead t τ a
  dsimp only [rest] at h
  cases view C t x with
  | ora z => exact (hx rfl).elim
  | more nb =>
    rw [serve_more]
    refine paid (j := 0) ?_ (fun b => by cases b <;> exact h) (Nat.zero_le _)
    show Law.Calls asks (fresh C (fun _ => idealBlock) nb _ s) 0
    unfold fresh; split_ifs; exacts [fun _ _ _ _ => trivial, trivial]
  | fix y b e =>
    have := e.2.2.2
    rw [serve_fix _ _ _ _ e]
    refine paid (asks_fixes C k y b s) (fun r => ?_) (by omega)
    have := put y.τ (.fixed r.2)
    show (C.tries - (t.used.length + 1)) * 82 + load ahead (t.put y.τ (.fixed r.2)) + 5 + 16 ≤ n
    simp only [ahead] at this; omega
  | opens τ msg W d e =>
    have a (x) := put τ x
    rw [e] at a
    have := a .over
    rw [serve_opens _ _ _ _ e]
    refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest (asks_read s) ..) (by omega) fun μ j l => ?_)
    simp only [ahead] at this
    refine paid (calls_opens C k d μ W s) (fun r => ?_) (by omega)
    have := a (.opened μ r.2.1)
    show (C.tries - t.used.length) * 82 + load ahead (t.put τ (.opened μ r.2.1)) + 5 + 32 ≤ j
    simp only [ahead] at this; omega
  | tell τ y μ d e f =>
    have a (x) := put τ x
    rw [e] at a
    have := a .over
    simp only [ahead] at this
    rw [serve_tell _ _ _ _ e f]
    refine paid (calls_tells C k d y s) (fun r => ?_) (by omega)
    have := a (toldOf μ r)
    show (C.tries - t.used.length) * 82 + load ahead (t.put τ (toldOf μ r)) + 5 + 32 ≤ n
    cases r <;> simp only [ahead, toldOf, Option.elim] at this ⊢ <;> omega
  | close y μ d e =>
    rw [serve_close _ _ _ _ e]
    refine paid (calls_closes C k y d s) (fun r => ?_) (Nat.zero_le _)
    have := put y.τ .over
    show (C.tries - t.used.length) * 82 + load ahead (t.put y.τ .over) + 5 + 0 ≤ n
    simp only [ahead] at this; omega
  | refused u e => rw [serve_refused _ _ _ _ e]; exact h
variable (law : Mat → PMF (Vec 6 Fq))
theorem profile : (toBox C law).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with z | _ | _ <;> try cases hx
  refine ⟨reading asking z s.2.2, (Functor.map_map ..).trans (Functor.map_map ..), fun _ => ?_⟩
  rcases z with (y | _) | z
  · show Weigh _ _ (read asking s.2.2 y) _
    unfold read; cases s.2.2 y; exacts [weigh_below rfl (le_max_left ..), trivial]
  all_goals exact weigh_side _ (le_max_right ..)
theorem owned (B) : (toBox C law).Own Call.isOra asks B (own C) := by
  refine own_of (toBox C law) _ _ (fun s => rest C s.2.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C s.1 x s.2 n hx h))
    (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold rest; omega))) B
  show (C.tries - 0) * 82 + load ahead Tries.start + 5 ≤ own C
  rw [load_start _ rfl, own]; omega
/-- Reading the true hash in place of fresh values costs one redraw. -/
theorem redrawn : Redrawn := fun C law B n few => by
  have pos : 0 ≤ eGate := by unfold eGate; positivity
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (toBox C law) Call.isOra isAsk _ (profile C law)).1
    ⟨((plainsOn C law).support_nonempty.some, outset)⟩ B _ (own C) (owned C law B) ((Pass.meets _ _ _ _ _).1 B n few)
  have := Rule.redraws fixes Bytes GateKey Out ((toBox C law).run B) _ C.tries eGate true pos
    (by convert pass using 2 with x; cases x <;> rfl)
  simp only [Near, Gains.under, Gains.counted, max_self, one_mul, zero_add, add_zero, Nat.cast_one, Bool.not_true] at this
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (Proof.Sign.chance_nonneg ..) (by positivity))).1 this
end Graupel.Flat.Signer.End
