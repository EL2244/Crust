import Graupel.Turns.Crew.Proof.FollowPlan
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: the wrapper's code over Graupel's game, at one table -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (serve_then)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β Q σ : Type} {R : Q → Type}

/-! ## Code that lists what it hashes -/
theorem eval_listing (g : (x : Q) → R x) (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) (hidden : (c : PrfCall) → Prog Q R c.Ans)
    (q : Secrets) (c : Graupel.Code E α) (l) : let ans := told F C (fun z => eval g (ora z)) (fun c => eval g (hidden c)) q
    eval g (c.serve (listing F.toPrimitives C ora hidden q) l) = (eval ans c, hashesOf (Hop.asked ans c) ++ l) := by
  intro ans
  induction c generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask x k ih =>
    refine (eval_bind g (listing F.toPrimitives C ora hidden q x l) _).trans ?_
    rcases x with z | y | ⟨j, y⟩
    · simp only [listing, eval_map, ih]; simp [Hop.asked, hashesOf, ans, told]
    · simp only [listing, eval_pure, ih]; simp [Hop.asked, hashesOf, ans, told]
    · have : eval g (keyed F.toPrimitives C hidden q j y) = ans (.prf j y) := by
        simp only [keyed, ans, told]; split_ifs <;> rfl
      simp only [listing, eval_map, ih, this]; simp [Hop.asked, hashesOf]
theorem noDraw_only {Q' : Type} {R' : Q' → Type} {P : Q → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α}
    (n : NoDraw p) (o : Only P p) (hr : ∀ x s, P x → NoDraw (h x s)) (s : σ) : NoDraw (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact n
  | ask z k ih => exact noDraw_bind (p := h z s) (hr z s o.1) fun v => ih v.1 (n v.1) (o.2 v.1) v.2
theorem noDraw_listing {ora : (z : Graupel.Oracle) → Prog Q R z.Ans} {hidden : (c : PrfCall) → Prog Q R c.Ans}
    (a : ∀ z, NoDraw (ora z)) (b : ∀ c, NoDraw (hidden c)) (q : Secrets) (x : Call E) (l) :
    NoDraw (listing F.toPrimitives C ora hidden q x l) := by
  rcases x with z | y | ⟨j, y⟩
  · exact noDraw_map _ (a z)
  · trivial
  · refine noDraw_map _ ?_
    unfold keyed; split_ifs; exacts [trivial, b _]

/-! ## Means under Graupel's game -/
variable (C) (g : (c : Cells) → c.Ans)
abbrev Under (F : Primitives E) (Z : Sizes) := Low F Z × List (HashInput E)
/-- The mean of X after the wrapper's code p. -/
def under (p : Below F Z α) (s : Under F Z) (X : α → Under F Z → ℝ≥0∞) : ℝ≥0∞ :=
  avg (fixed g (p.serve (lowHost F Z C) s)) fun y => X y.1 y.2
theorem under_pure (a : α) (s : Under F Z) (X) : under C g (pure a) s X = X a s := avg_pure ..
theorem under_bind (p : Below F Z α) (f : α → Below F Z β) (s X) :
    under C g (p >>= f) s X = under C g p s fun a s => under C g (f a) s X := by
  unfold under; rw [serve_then, fixed_bind]; exact Key.avg_bind' ..
theorem under_map (p : Below F Z α) (f : α → β) (s X) : under C g (f <$> p) s X = under C g p s fun a => X (f a) := by
  unfold under; rw [Proof.Text.serve_map, fixed_map, avg_map]; rfl
theorem under_mono {p : Below F Z α} {s X X'} (h : ∀ a s, X a s ≤ X' a s) : under C g p s X ≤ under C g p s X' :=
  avg_le_avg fun _ _ => h ..
/-- A call that is no step of a party. -/
def Calm : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private → Prop | .inl (.oracle _) | .inr _ => True | _ => False
/-- The answers to such calls. -/
def calm : (y : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private) → Two Move.Reply Private.Ans y
  | .inl (.oracle z) => oraOf g z | .inl (.step ..) => none | .inl (.corrupt _) => none | .inl (.ideal ..) => none
  | .inr z => g (.inr (.inl z))
theorem under_calm {p : Below F Z α} (n : NoDraw p) (o : Only Calm p) (s X) : under C g p s X = X (eval (calm g) p) s := by
  induction p with
  | ret a => exact avg_pure ..
  | draw q k ih => exact n.elim
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | z <;> first | exact o.1.elim | exact ih _ (n _) (o.2 _)
/-- Draws of a calm program stay draws. -/
theorem under_draw (q : PMF β) (k : β → Below F Z α) (s X) : under C g (.draw q k) s X = avg q fun b => under C g (k b) s X :=
  Key.avg_bind' ..
theorem calm_ask (z) : Only Calm (ask (F := F) (Z := Z) z) := only_call trivial
theorem calm_read (z) : Only Calm (read (F := F) (Z := Z) z) := only_call trivial
@[simp] theorem eval_asks (z) : eval (calm g) (ask (F := F) (Z := Z) z) = oraOf g z := rfl
@[simp] theorem eval_read (z) : eval (calm g) (read (F := F) (Z := Z) z) = g (.inr (.inl z)) := rfl
theorem calm_copied (p : Secrets) (c : Graupel.Code E α) (l) : Only Calm (copied (F := F) (Z := Z) C p c l) := by
  unfold copied
  induction c generalizing l with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b l
  | ask x k ih =>
    refine Only.bind (p := listing F.toPrimitives C ask _ p x l) ?_ fun r => ih r.1 r.2
    rcases x with z | y | ⟨j, y⟩
    · exact (calm_ask z).map
    · trivial
    · refine Only.map ?_
      unfold keyed; split_ifs <;> trivial
theorem under_copied (p : Secrets) {c : Graupel.Code E α} (n : NoDraw c) (l) (s : Under F Z) (X) : let on0 := told F C (oraOf g) (fun c => zero c.2) p
    under C g (copied C p c l) s X = X (eval on0 c, hashesOf (Hop.asked on0 c) ++ l) s := by
  intro on0
  rw [under_calm C g (p := copied C p c l) (noDraw_serve n (noDraw_listing (ora := ask) (hidden := fun c => pure (zero c.2))
    (fun _ _ => trivial) (fun _ => trivial) p) l) (calm_copied C p c l)]
  exact congrArg (X · s) (eval_listing ..)
/-- One step of Graupel's game. -/
theorem under_pass {d : Low F Z} {i r x} (ok : Out.Allowed F.toPrimitives _ _ d i r x) (l X) : under C g (pass i r x) (d, l) X =
    avg (fixed g ((Out.moved (d.state i) r x).serve (listing F.toPrimitives C oraCell prfCell (d.state i : State E).secrets) l))
      fun y => X y.1.1 (Out.after F.toPrimitives _ _ d i r x y.1, y.2) := by
  unfold pass
  refine (under_map ..).trans ((congrArg (avg · _) (fixed_bind g (lowHost F Z C (.inl (.step i r x)) (d, l)) _)).trans
    ((Key.avg_bind' ..).trans ?_))
  refine (congrArg (fun p => avg (fixed g p) _) ((Out.hosting_step _ _ _ oraCell ..).trans (if_pos ok))).trans ?_
  refine (congrArg (avg · _) (fixed_map ..)).trans ((avg_map ..).trans ?_)
  exact congrArg _ (funext fun y => avg_pure ..)
theorem under_step {d : Low F Z} {i r x} (ok : Out.Allowed F.toPrimitives _ _ d i r x) (n : NoDraw (Out.moved (d.state i : State E) r x))
    (l X) : let ans := told F C (oraOf g) (cellOf g) (d.state i : State E).secrets; let p := Out.moved (d.state i : State E) r x
    under C g (pass i r x) (d, l) X =
      X (eval ans p).1 (Out.after F.toPrimitives _ _ d i r x (eval ans p), hashesOf (Hop.asked ans p) ++ l) := by
  intro ans p
  rw [under_pass C g ok, fixed_eval g (noDraw_serve n (noDraw_listing (ora := oraCell) (hidden := prfCell)
    (fun _ _ => trivial) (fun _ _ => trivial) _) l), avg_pure,
    eval_listing]
  rfl
/-- The right host as such a mean. -/
theorem right_eq (x : Move (scheme F Z)) (t : Right F Z) (X) : avg (fixed g (rightHost F Z C x t)) X =
    under C g (hosting F Z (answer C) (fun r x s _ => act C r x s) x t.1) t.2 fun y s => X (y.1, y.2, s) := by
  rw [rightHost, fixed_map, avg_map]; rfl

/-! ## The caps -/
theorem attempts_finite (w : Log (scheme F Z)) : (attempts F Z w).Finite := by
  let f : Event (scheme F Z) → Set (Digest × Attempt)
    | .step _ _ (.inl c) .. => {x | ∃ y ∈ Crew.asked c, x.1 = y.2.2.1} | _ => ∅
  refine ((List.finite_toSet w.events).biUnion (t := f) fun _ _ => Set.toFinite _).subset ?_
  rintro x ⟨i, run, c, S, msg, I, ⟨o, n, m⟩, e, -⟩
  exact Set.mem_biUnion m ⟨_, e, rfl⟩
theorem attempts_add (w : Log (scheme F Z)) (e) : attempts F Z w ⊆ attempts F Z (w.add e) :=
  fun _ ⟨i, run, c, S, msg, I, ⟨o, n, m⟩, h⟩ => ⟨i, run, c, S, msg, I, ⟨o, n, List.mem_cons_of_mem _ m⟩, h⟩
theorem blocks_add (w : Log (scheme F Z)) (e) : blocks F Z w ≤ blocks F Z (w.add e) := Nat.le_add_left ..
variable {C} {table handle c u γ} {d : Low F Z}
/-- Graupel's game allows a step that adds no more blocks and attempts than the step by turns. -/
theorem allowed_of (h : Logs F Z C table handle c u γ d) {i r x x'} (ok : Allowed F Z c.log i r x)
    (b : Graupel.blocks F.toPrimitives _ _ (d.log.add (.step i r x' Graupel.Output.refused [])) ≤
      blocks F Z (c.log.add (.step i r x (Output.other .refused) [])))
    (a : Graupel.attempts F.toPrimitives _ _ (d.log.add (.step i r x' Graupel.Output.refused [])) ⊆
      attempts F Z (c.log.add (.step i r x (Output.other .refused) [])))
    (s : x'.isLeft → x.isLeft) : Out.Allowed F.toPrimitives _ _ d i r x' :=
  ⟨fun v => ok.1 ((h.corrupt.1 i).2 ((h.corrupt.2 i).1 v)), ⟨b.trans ok.2.1.1,
    (Set.ncard_le_ncard a (attempts_finite _)).trans ok.2.1.2⟩, fun l t v => let ⟨t', v⟩ := h.started i r t v; ok.2.2 (s l) t' v⟩
end Graupel.Turns.Crew.Follow
