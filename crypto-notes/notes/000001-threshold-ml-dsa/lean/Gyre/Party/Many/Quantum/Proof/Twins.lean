import Gyre.Party.Many.Quantum.Proof.Pass
import Gyre.Party.Many.Proof.Marks
import Gyre.Party.Quantum.Proof.Twins
/-! # Twins are collisions among the looks of a relay -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Prog Function
open scoped ENNReal
open Gyre.Engine (Setup)
open Gyre.Keyed (Digest Nil Path)
open Gyre.Keyed.Typed (drawing)
open Gyre.Records (Seeds Book)
open Gyre.Records.Typed (In)
open Gyre.Party.Bridge (Costs joined InTab path_serve path_up path_any)
open Gyre.Party.Lifted (Seen looks_grow path_looks path_via costs_via costs_serve costs_map)
variable {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β σ : Type}
variable [Width] (z : Seeds p.N (primitives p κ K))
abbrev Full (p : Setup) (κ : Fixed) (K : ℕ) := (Desk p × Records.Typed.State p (primitives p κ K)) × Book p.N (primitives p κ K)
def Full.start : Full p κ K := ((.empty, ⟨[], [], [], [], []⟩), .empty)
variable (H E) in
abbrev below := joined (V' := fun x : Label × Input => x.1.Out) (Records.Typed.answer enc (mat E) su H E z.public)
variable (H E Ends) in
/-- The translator, the parties and the service, over the typed and the private table. -/
def whole (x : Move p) (u : Full p κ K) : Prog (Point p (primitives p κ K)) Point.Out (x.Reply × Full p κ K) := (fun r => (r.1.1, r.1.2, r.2)) <$>
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (answerQ κ K wd H E Ends z.public x u.1.1).serve (below H E z) u.1.2).serve (drawing (realSvc z)) u.2
def probe (b : Bool) (y : Point p (primitives p κ K)) : Prog (Probe (Point p (primitives p κ K)) ⊕ Empty) (Two (fun c => c.point.Out) Nil) y.Out :=
  if b then call (R := Two (fun c : Probe (Point p (primitives p κ K)) => c.point.Out) Nil) (.inl (.ask y))
  else call (R := Two (fun c : Probe (Point p (primitives p κ K)) => c.point.Out) Nil) (.inl (.look y))
variable (H E Ends) in
abbrev relayW : Relay (Move.Reply (p := p)) fun c : Probe (Point p (primitives p κ K)) => c.point.Out :=
  ⟨Full p κ K, Empty, Nil, fun e => e.elim, .start, fun x u => (whole H E Ends z x u).via (probe (isHash x))⟩
theorem whole_hash (y : Label × Input) (u : Full p κ K) : ∃ f : Prog (Point p (primitives p κ K)) Point.Out y.1.Out,
    Law.Plain (fun _ => true) f 2 ∧ whole H E Ends z (.hash y) u = (·, u) <$> f := by
  obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (K := K) (wide := wd) y u.1.1
  have one (r) : ∃ t : Prog (Point p (primitives p κ K)) Point.Out y.1.Out, Law.Plain (fun _ => true) t 1 ∧
      (((f r).via fun x => call (R := Inner p κ K) (.inl x)).serve (below H E z) u.1.2).serve (drawing (realSvc z)) u.2 = (fun v => ((v, u.1.2), u.2)) <$> t := by
    rcases a r with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
    · exact ⟨pure v, trivial, rfl⟩
    · by_cases hx : ∃ n i t e, x = .nonce n i t e
      · obtain ⟨n, i, t, e, rfl⟩ := hx; exact ⟨pure (m (0 : Digest)), trivial, rfl⟩
      · refine ⟨m <$> call (R := Point.Out) (.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
        cases x <;> first | rfl | exact (hx ⟨_, _, _, _, rfl⟩).elim
  choose t pl e' using one
  refine ⟨call (R := Point.Out) (.inr y) >>= t, ⟨rfl, two_pos, pl⟩, ?_⟩
  simp only [whole, answerQ, e, serve_map, serve_seq, serve_call, Functor.map_map, _root_.map_bind]
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  show _ <$> (((f r).via _).serve (below H E z) u.1.2).serve (drawing (realSvc z)) u.2 = _
  rw [e', Functor.map_map]; rfl
omit [Width] in
theorem plain_probe {f : Prog (Point p (primitives p κ K)) Point.Out α} {k} {o : Probe (Point p (primitives p κ K)) → Bool} (ho : ∀ x, o (.ask x) = true)
    (h : Law.Plain (fun _ => true) f k) : Law.Plain (Sum.elim o fun _ => true) (f.via (probe true)) k := by
  induction f generalizing k with
  | ret => trivial
  | draw => exact h.elim
  | ask x g ih => exact ⟨ho _, h.2.1, fun r => ih r (h.2.2 r)⟩
def wAll (p : Setup) (κ : Fixed) (K : ℕ) : Wt p κ K := { wServed p κ K with
  w := Sum.elim (Sum.elim (fun _ => 1) Records.Typed.Tally.hon) fun _ => 1
  cP := 1, cI := 2, hAP := le_rfl, hP := fun _ => le_rfl }
theorem relayW_fits {P : Prog (Move p) Move.Reply α} {a F G} (h : Sends P a F G) {o : Probe (Point p (primitives p κ K)) → Bool} (ho : ∀ x, o (.ask x) = true) :
    (relayW H E Ends z).Fits isHash o (fun _ => true) P 2 (2 * own p a F) := by
  refine fits_of_own _ (fun x u hx => ?_) (own_sends (I := fun u : Full p κ K => DeskOK u.1.1) (cH := 2) (cD := unitCost (wAll p κ K))
    (cO := moveCost (wAll p κ K)) (fun x u hx hu => ?_) P a F _ _ good_empty h ?_)
  · cases x
    case hash y =>
      obtain ⟨f, pl, e⟩ := whole_hash (H := H) (E := E) (Ends := Ends) z y u
      exact ⟨_, plain_probe ho pl, by show (whole H E Ends z (.hash y) u).via _ = _; rw [e, via_map]⟩
    all_goals cases hx
  · have sc : Costs (wAll p κ K).w (answerQ κ K wd H E Ends z.public x u.1.1) (weigh 2 (unitCost (wAll p κ K)) (moveCost (wAll p κ K)) x)
        fun r => DeskOK r.2 := by
      rw [answerQ_move hx]; exact sc_answerM (W := wAll p κ K) κ K wd H E Ends z.public x u.1.1 hu
    refine costs_via (w := fun _ => 1) (fun y => ?_) (costs_map (costs_serve (w := fun x => (Sum.isRight x).toNat)
      (φ := fun r : x.Reply × Desk p × Records.Typed.State p (primitives p κ K) => DeskOK r.2.1) (fun y b => ?_) (costs_map
      (costs_serve (w := (wAll p κ K).w) (fun y s => ?_) sc _)) _))
    · rw [hx]; exact ⟨le_rfl, fun _ => trivial⟩
    · rcases y with y | y; exacts [fun _ => trivial, ⟨le_rfl, fun _ => trivial⟩]
    · rcases y with y | y
      · refine costs_via (fun w => ?_) (Costs.of_calls (Records.Typed.Tally.asks_answer _ _ _ _ _ z.public y s))
        rcases w with w | w <;> exact ⟨le_rfl, fun _ => trivial⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold own callsOf
    have a₁ : unitCost (wAll p κ K) ≤ 2 * (2 ^ 23 + 32 * p.N) := by simp only [unitCost, frameCost, wAll, wServed]; omega
    have a₂ : moveCost (wAll p κ K) ≤ 2 * (2 ^ 23 + 32 * p.N) := by simp only [moveCost, wAll, wServed]; omega
    nlinarith [Nat.mul_le_mul_right F a₁, Nat.mul_le_mul_right a a₂]
omit [Width] in
theorem spread_digest : Collide.Spread (W := Unit) Point.law (fun _ => digestAt (p := p) (π := primitives p κ K)) (1 / 2 ^ 512) := by
  intro _ x y w ne
  have off (e : ∀ v, digestAt x v = .inr x) : (Point.law x).toOuterMeasure {v | digestAt x v = digestAt y w} ≤ .ofReal (1 / 2 ^ 512) := by
    rw [Set.eq_empty_of_forall_notMem (s := {v | digestAt x v = digestAt y w}) fun v k => by
      rw [Set.mem_setOf, e] at k; unfold digestAt at k; split at k <;> first | exact ne (Sum.inr.inj k) | cases k]
    simp
  have dig {i : Fintype Digest} (d : Digest ⊕ Point p (primitives p κ K)) :
      (@unif Digest i _).toOuterMeasure {v | Sum.inl v = d} ≤ .ofReal (1 / 2 ^ 512) := by
    rcases d with d | d
    · have := Gyre.Keyed.Typed.Lifted.unif_one (p := p) (π := Bridge.prims κ) (.inl d)
      simp only [Sum.inl.injEq] at this ⊢; convert this
    · simp
  rcases x with x | ⟨l, x⟩
  · cases x <;> first | exact off fun _ => rfl | exact dig _
  · cases l <;> first | exact off fun _ => rfl | exact dig _
def Tidy (F : Tab (Point.Out (p := p) (π := primitives p κ K))) (u : Full p κ K) : Prop := Marked wd F u.1.1 ∧ Named (fun x => F (.inl x)) u.1.2
theorem tidy_step (F) (x : Move p) (u : Full p κ K) (hu : Tidy F u) :
    Path (fun _ => True) (fun c v => match c, v with | .inl c, v => Seen F c v | .inr e, _ => e.elim)
    (fun r => Tidy F r.2) ((relayW H E Ends z).answer x u) := by
  by_cases hx : isHash x
  · cases x
    case hash y =>
      obtain ⟨f, -, e⟩ := whole_hash (H := H) (E := E) (Ends := Ends) z y u
      show Path _ _ _ ((whole H E Ends z (.hash y) u).via _)
      rw [e, via_map]; exact (path_any _).map fun _ _ => hu
    all_goals cases hx
  show Path _ _ _ ((whole H E Ends z x u).via (probe (isHash x)))
  rw [Bool.eq_false_iff.2 hx, whole, answerQ_move (Bool.eq_false_iff.2 hx)]
  refine path_via (ans := fun y v => F y = some v) (f := probe false) (fun y => ⟨trivial, fun _ h => h⟩)
    (Gyre.Keyed.Path.map (mid := fun r => Tidy F (r.1.2, r.2)) ?_ fun _ h => h)
  refine (path_serve (I := fun _ => True) (ans' := InTab F) (fun y b _ => ?_)
    (P := fun r : x.Reply × Desk p × Records.Typed.State p (primitives p κ K) => Marked wd F r.2.1 ∧ Named (fun x => F (.inl x)) r.2.2)
    (Gyre.Keyed.Path.map (mid := fun r => (True ∧ Marked wd F r.1.2) ∧ Named (fun x => F (.inl x)) r.2) (path_serve (I := Named fun x => F (.inl x)) (ans' := Tells F)
      (fun y s hs => ?_) ((kp_answerM z.public x).out _ hu.1) hu.2) fun _ h => ⟨h.1.2, h.2⟩) trivial).imp fun _ h => h.1
  · rcases y with y | y; exacts [fun _ => ⟨trivial, trivial⟩, ⟨trivial, fun _ a => ⟨a, trivial⟩⟩]
  · rcases y with y | y
    · refine path_up ?_ (ans := InTab fun x => F (.inl x)) (fun _ _ => trivial) fun _ _ => id
      rcases y with y | y
      · cases y <;> first | exact ⟨trivial, hs⟩ | exact ⟨trivial, fun _ a => ⟨a, hs⟩⟩ | exact ⟨trivial, fun _ _ => ⟨trivial, hs⟩⟩
      · exact (named _ z.public (.inr y) s hs).imp fun _ h => ⟨trivial, h⟩
    · exact ⟨trivial, fun _ a => ⟨a, hs⟩⟩
theorem twins_le {P : Prog (Move p) Move.Reply α} {a F G n} {e : ℝ} (he : 0 ≤ e) (h : Sends P a F G) (l : 2 * own p a F ≤ n)
    (rule : Collide.Resists isHash P 2 n (1 / 2 ^ 512) e) :
    mean (lazy Point.law (P.serve (whole H E Ends z) .start) fun _ => none) (fun r => Common.ind (Twin κ r.2.1.2 ∨ r.2.1.1.twin)) ≤ .ofReal e := by
  have r := rule Unit _ _ _ (.pure ()) Point.law (fun _ => digestAt) (fun _ => relayW H E Ends z) spread_digest
    fun _ => (relayW_fits z h fun _ => rfl).mono le_rfl l
  refine le_trans ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) he).2 r)
  rw [← mean_ind_eq]
  let c : Prog (Probe (Point p (primitives p κ K))) (fun c => c.point.Out) (α × Full p κ K) :=
    (P.serve (relayW H E Ends z).answer .start).via fun | .inl x => call x | .inr e => e.elim
  have e₁ : P.serve (whole H E Ends z) .start = Prod.fst <$> c.serve Collide.answer [] := by
    have (c : Prog (Probe (Point p (primitives p κ K))) (fun c => c.point.Out) (α × Full p κ K)) (L) :
        Prod.fst <$> c.serve Collide.answer L = c.via fun x : Probe (Point p (primitives p κ K)) => call (R := Point.Out) x.point := by
      induction c generalizing L with
      | ret => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b L)
      | ask x k ih => exact congrArg (Prog.ask _) (funext fun b => ih b _)
    rw [this, via_via, via_serve]
    congr 1; funext x u
    show _ = ((whole H E Ends z x u).via _).via _
    rw [via_via]
    have idv {γ : Type} (w : Prog (Point p (primitives p κ K)) Point.Out γ) : w.via call = w := by
      induction w with
      | ret => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
      | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
    refine (idv _).symm.trans (congrArg (via · _) (funext fun y => ?_))
    cases isHash x <;> rfl
  have e₂ : (fun _ => ()) <$> (relayW H E Ends z).run P = (fun _ => ()) <$> c := by
    rw [Relay.run, aside]
    erw [Gyre.Keyed.Typed.Lifted.aside_empty]
    rw [via_map, Functor.map_map]
    congr 2; funext x; cases x <;> rfl
  have _ : ∀ y : Point p (primitives p κ K), Countable y.Out := by
    rintro (y | y)
    · cases y <;> infer_instance
    · infer_instance
  refine Late.averaged' _ _ _ _ _ fun g => ?_
  rw [e₁, Late.Chain.fixed_map, mean_map]
  show _ ≤ mean ((PMF.pure ()).bind fun _ => fixed g (_ >>= _)) _
  rw [PMF.pure_bind]
  show _ ≤ mean (fixed g (((fun _ => ()) <$> (relayW H E Ends z).run P).serve Collide.answer [] >>= fun r => pure _)) _
  rw [e₂, serve_map, bind_map_left, bind_pure_comp, Late.Chain.fixed_map, mean_map]
  refine mean_ind_mono _ fun y hy hc => (@decide_eq_true_iff _ (_)).2 ?_
  let T : Tab (Point.Out (p := p) (π := primitives p κ K)) := fun x => if ∃ e ∈ y.2, e.1 = x then some (g x) else none
  have val := (looks_grow g c [] y hy).2 (by simp)
  have t : Tidy T y.1.2 := path_looks g (F := T) (post := fun r => Tidy T r.2)
    (path_via (ans := fun c v => match c, v with | .inl c, v => Seen T c v | .inr e, _ => e.elim) (by rintro (x | e); exacts [⟨trivial, fun _ h => h⟩, e.elim])
      ((path_serve (ans' := fun _ _ => True) (fun x u hu => (tidy_step z T x u hu).imp fun _ h => ⟨trivial, h⟩) (path_any P)
        ⟨⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun h => by cases h⟩, fun _ _ h => by simp [Full.start] at h⟩).imp fun _ h => h.2)) [] y hy
    fun e he => by simp only [T, if_pos (show ∃ e' ∈ y.2, e'.1 = e.1 from ⟨e, he, rfl⟩), val e he]
  obtain ⟨x, x', v, v', ne, a₁, a₂, k⟩ := hc.elim (twin_collides t.2) t.1.2
  simp only [T] at a₁ a₂
  split at a₁; swap; · cases a₁
  split at a₂; swap; · cases a₂
  rename_i b₁ b₂
  obtain ⟨w, hw, rfl⟩ := b₁; obtain ⟨w', hw', rfl⟩ := b₂
  cases a₁; cases a₂
  exact ⟨w, hw, w', hw', ne, by rw [val w hw, val w' hw']; exact k⟩
end Gyre.Party.Many.Lifted
