import Rime.Mldsa87.Proof.KeyGeneration.KemAct
import Rime.Mldsa87.Proof.KeyGeneration.KemFrame
import Rime.Mldsa87.Proof.KeyGeneration.KemSpec
import Rime.Proof.Oracle.Lifted.Base
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
abbrev Enc (T : Signer G) := G.W.kem.EK → Party G → Party G → Low T (G.W.kem.CT × Key)
def kemBy (e : Enc T) : (y : KemAsk G ⊕ Ora T ⊕ Cell G) → Low T (Two KemAsk.Reply (Below T) y)
  | .inl (.key m) => (fun d => some (G.W.kem.gen d).1) <$> cell (.kem m)
  | .inl (.dec m ct) => (fun d => some (G.W.kem.dec (G.W.kem.gen d).2 ct)) <$> cell (.kem m)
  | .inl (.enc m a j) => cell (.kem m) >>= fun d => some <$> e (G.W.kem.gen d).1 a j
  | .inr z => call z
def mid (e : Enc T) (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T) (boxFirst T) (fun x s => (kemAnswer C' ld x s).via (kemBy e)) (boxLast c)
def encCell (lv : ℕ) : Enc T := fun k a j => cell (.enc a j) >>= fun m =>
  if 4 ≤ lv then (fun u => ((G.W.kem.enc k m).1, u)) <$> cell (.key a j) else pure (G.W.kem.enc k m)
theorem boxed_eq (lv : ℕ) (c : Win) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (boxFirst T) (answer C' ld lv) (boxLast c) := rfl
theorem side_via {Q : Type} {R : Q → Type} {r : (y : Q ⊕ Ora T ⊕ Cell G) → Prog Z V (Two R (Below T) y)} (p : Low T α) :
    (kemSide p).via r = p.via fun z => r (.inr z) := by
  unfold kemSide; rw [via_via]; congr 1; funext z; exact Common.via_call ..
theorem side_by (e : Enc T) (p : Low T α) : (kemSide p).via (kemBy e) = p := (side_via p).trans (via_call p)
theorem starOf_eq (s : Box' T) (a : Party G) : starOf s a = got (starAt s a) := by
  unfold starOf starAt must
  split_ifs
  · cases s.star with
    | none => rfl
    | some ms =>
      change (discard (got (s.made (ms a))) >>= fun _ => pure (ms a)) = got (if (s.made (ms a)).isSome then some (ms a) else none)
      cases s.made (ms a) <;> rfl
  · rfl
theorem helps_low {ρ ρ' : Route T V} {lv lv' : ℕ} {s : Box' T} {σ : Sent G} (n : Near' ρ ρ' lv lv' s) (l : lv < 5)
    (root : ∀ a, ρ (.inr (.root a)) = ρ' (.inr (.root a)))
    (sent : ∀ a j, (s.sent a j).map (·.2.2) = (σ a j).map (·.2.2))
    (pair : ∀ a j W i, Like ρ ρ' id (pairOf lv s a j W i) (pairOf lv' (put σ s) a j W i)) : Helps ρ ρ' lv lv' s σ := by
  have a := n.three; have b := three' n; have l' : lv' < 5 := by have := n.level 5 (by decide) (by decide); omega
  have key (i) : Like ρ ρ' id (keyOf lv s i) (keyOf lv' (put σ s) i) := .ite (by omega) (fun c => by omega) fun _ =>
    Like.both ((like_starOf σ _).both fun _ => .ite (by omega) (fun _ => .up (by simp [cell, root])) fun c => by omega)
      fun _ => .up (via_base n _)
  refine ⟨fun i j => by simpa using congrArg (·.isSome = true) (sent i j), fun i => ⟨id, fun _ => rfl, key i⟩,
    fun i u => .ite (by omega) (fun c => by omega) fun _ => (key i).map fun _ => rfl, fun i j u => (Like.must .rfl).both fun _ =>
      .ite (by omega) (fun c => by omega) fun _ => Like.map ?_ fun _ => rfl⟩
  have e := sent i j
  unfold pairKeyOf
  change Like _ _ _ (got (s.sent i j) >>= _) (got (σ i j) >>= _)
  cases h : s.sent i j <;> cases h' : σ i j <;> simp only [h, h', Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e
  · rfl
  · change Like _ _ _ (if _ then _ else _) (if _ then _ else _)
    refine .ite (by omega) (fun c => by omega) fun _ => .ite (by omega) (fun c => by omega) fun _ => ?_
    rw [e]; exact (pair ..).both fun _ => (Like.up (via_base n _)).both fun _ => .up (via_base n _)
abbrev Whole (T : Signer G) := (z : Ora T ⊕ Cell G) → Below T z
def byTable (g : Whole T) : Route T Nothing := fun z => pure (g z)
theorem fixed_table (g : Whole T) (p : Low T α) : fixed (fun _ => ()) (p.via (byTable g)) = fixed g p := fixed_via _ g (fun _ => rfl) p
def filled (g : Whole T) (lv : ℕ) (σ : Sent G) : Sent G := fun a j =>
  (σ a j).map fun x => (x.1, if 4 ≤ lv then g (.inr (.key a j)) else x.2.1, x.2.2)
def fill' (g : Whole T) (lv : ℕ) (s : Box' T) : Box' T := put (filled g lv s.sent) s
variable {g : Whole T} {lv : ℕ} (h : lv = 3 ∨ lv = 4) (s : Box' T)
include h
theorem near_low : Near' (byTable g) (byTable g) lv 3 s := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by omega, fun _ _ _ => by omega⟩
theorem pair_low (a j W i) : Like (byTable g) (byTable g) id (pairOf lv s a j W i) (pairOf 3 (fill' g lv s) a j W i) := by
  unfold pairOf
  change Like _ _ _ (got (s.sent a j) >>= _) (got ((s.sent a j).map _) >>= _)
  cases s.sent a j
  · rfl
  · rcases h with rfl | rfl <;> rfl
theorem helps_fill : Helps (byTable g) (byTable g) lv 3 s (filled g lv s.sent) :=
  helps_low (near_low h s) (by omega) (fun _ => rfl) (fun a j => by unfold filled; cases s.sent a j <;> rfl) (pair_low h s)
theorem tries_low : Like (byTable g) (byTable g) (putBoth (filled g lv s.sent)) (act C' ld lv s .tries) (act C' ld 3 (fill' g lv s) .tries) :=
  (Like.must .rfl).both fun _ => (like_starOf _ _).both fun _ => (Like.got _).both fun _ => .ite (by omega) (fun _ => by omega) fun _ =>
    .ite (by omega) (fun _ => by omega) fun _ => (like_dealOf _ (near_low h s) ..).both fun _ => (Like.up rfl).both fun _ =>
      (like_triesOf C' (near_low h s) ..).both fun _ => .pure rfl
def midAct (e : Enc T) (s : Box' T) (x : Op T) : Act T (x.Value × Box' T) := OptionT.mk ((kemAct C' ld s x).run.via (kemBy e))
abbrev fillBoth (g : Whole T) (lv : ℕ) (r : β × Box' T) : β × Box' T := (r.1, fill' g lv r.2)
theorem mid_ek (m W) : Like (byTable g) (byTable g) (fillBoth g lv) (act C' ld lv s (.ek m W)) (midAct C' ld (encCell lv) (fill' g lv s) (.ek m W)) := by
  simp only [act, midAct, kemAct, must, kemOf, show 3 ≤ lv by omega, ↓reduceIte, update_self]
  change Like _ _ _ _ (OptionT.mk (Prog.via _ (OptionT.run (if s.kem m = none ∧ (s.made m).isSome then _ else _))))
  split_ifs <;> rfl
theorem mid_dec (m ct) : Like (byTable g) (byTable g) (fillBoth g lv) (act C' ld lv s (.dec m ct)) (midAct C' ld (encCell lv) (fill' g lv s) (.dec m ct)) := by
  simp only [act, midAct, kemAct, must, kemOf, show 3 ≤ lv by omega, ↓reduceIte]
  change Like _ _ _ _ (OptionT.mk (Prog.via _ (OptionT.run (if (∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m) ∧ (s.kem m).isSome then _ else _))))
  by_cases c : ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m
  · rw [if_pos c]
    cases s.kem m
    · rw [if_neg fun e => by simpa using e.2]; rfl
    · rw [if_pos ⟨c, rfl⟩]; rfl
  · rw [if_neg c, if_neg fun e => c e.1]; rfl
theorem mid_take (j i W ct) : Like (byTable g) (byTable g) (fillBoth g lv) (act C' ld lv s (.take j i W ct))
    (midAct C' ld (encCell lv) (fill' g lv s) (.take j i W ct)) := by
  have e : (fun a => decide (Honest a ∧ ((fill' g lv s).sent a j).map (·.1) = some ct)) =
      fun a => decide (Honest a ∧ (s.sent a j).map (·.1) = some ct) := funext fun a => by
    simp only [fill', put, filled, Option.map_map]; rfl
  simp only [act, midAct, kemAct, must, kemOf, show 3 ≤ lv by omega, ↓reduceIte, starOf_eq, e, show starAt (fill' g lv s) j = starAt s j from rfl,
    show (fill' g lv s).kem = s.kem from rfl]
  cases starAt s j with
  | none => rfl
  | some n =>
    change Like _ _ _ ((got (s.kem n) >>= _) >>= _) _
    dsimp only
    cases s.kem n
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]; rfl
    by_cases c : Honest i
    · simp only [c, not_true, and_false, ↓reduceIte]; rfl
    simp only [c, not_false_eq_true, Option.isSome_some, and_self, ↓reduceIte]
    cases (parties G).find? fun a => Honest a ∧ (s.sent a j).map (·.1) = some ct with
    | none => rfl
    | some a =>
      have u := (pair_low (g := g) h { s with taken := j :: s.taken } a j W (number i)).map
        (g := fillBoth g lv) (k := (·, { s with taken := j :: s.taken })) fun _ => rfl
      refine u.trans ?_
      simp only [OptionT.run_map, OptionT.run_mk, Hop.via_map, side_by]; rfl
theorem mid_send (a j W y) : Like (byTable g) (byTable g) (fillBoth g lv) (act C' ld lv s (.send a j W y))
    (midAct C' ld (encCell lv) (fill' g lv s) (.send a j W y)) := by
  have e : (fill' g lv s).sent a j = none ↔ s.sent a j = none := by simp [fill', put, filled]
  simp only [act, midAct, kemAct, must, kemOf, show 3 ≤ lv by omega, show ¬ 6 ≤ lv by omega, ↓reduceIte, starOf_eq, e,
    show starAt (fill' g lv s) = starAt s from rfl, show (fill' g lv s).kem = s.kem from rfl, show (fill' g lv s).taken = s.taken from rfl]
  cases starAt s a with
  | none => rfl
  | some m =>
  cases starAt s j with
  | none => rfl
  | some n =>
    change Like _ _ _ ((got (s.kem n) >>= _) >>= _) _
    dsimp only
    cases s.kem n
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]; rfl
    by_cases c : a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ y.length = (sent a j).length
    swap
    · simp only [c, and_false, ↓reduceIte]; rfl
    simp only [Option.isSome_some, true_and, if_pos c]
    let k := G.W.kem.enc (G.W.kem.gen (g (.inr (.kem n)))).1 (g (.inr (.enc a j)))
    let s' : Box' T := { s with sent := update s.sent a (update (s.sent a) j (some (k.1, if 4 ≤ lv then 0 else k.2, W))) }
    have q : update (filled g lv s.sent) a (update (filled g lv s.sent a) j (some (k.1, if 4 ≤ lv then g (.inr (.key a j)) else k.2, W))) =
        filled g lv s'.sent := by
      funext a' j'
      by_cases u : a' = a
      · subst u
        by_cases w : j' = j
        · subst w; simp only [s', filled, update_self, Option.map_some]; split_ifs <;> rfl
        · simp [s', filled, update_of_ne w]
      · simp [s', filled, update_of_ne u]
    have r : Like (byTable g) (byTable g) (fillBoth g lv) (do
        let p ← pairOf lv s' a j W (number a)
        let z ← if a = ld ∧ C' ∈ sent ld j then y.set (slot C' ld j) <$> dealOf lv s' m (.seed C') else pure y
        let x := hide z (← up (base (.h (.pad p)))); pure (((k.1, x), ← up (base (.h (.tag p x)))), s'))
        (sendRest C' ld (fill' g lv s) m a j W y (k.1, if 4 ≤ lv then g (.inr (.key a j)) else k.2)) := by
      simp only [sendRest, fill', put, q]
      exact (pair_low h s' ..).both fun _ => .ite .rfl
        (fun _ => ((like_dealOf _ (near_low h s') ..).map fun _ => rfl).both fun _ => (Like.up rfl).both fun _ => (Like.up rfl).both fun _ => .pure rfl)
        fun _ => (Like.up rfl).both fun _ => (Like.up rfl).both fun _ => .pure rfl
    refine r.trans ?_
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Hop.via_bind]
    rcases h with rfl | rfl <;> exact congrArg (Prog.via _) (side_by ..).symm
omit h in
theorem map_on {p : PMF α} {f f' : α → β} (u : ∀ a ∈ p.support, f a = f' a) : p.map f = p.map f' :=
  bind_congr_on fun a e => congrArg PMF.pure (u a e)
omit h in
theorem mid_refuse {x : Op T} (u : Like (byTable g) (byTable g) (fillBoth g lv) (act C' ld lv s x) (midAct C' ld (encCell lv) (fill' g lv s) x)) :
    (fixed g (refuse C' ld lv s x)).map (fillBoth g lv) = fixed g ((kemRefuse C' ld (fill' g lv s) x).via (kemBy (encCell lv))) := by
  rw [← fixed_table, ← fixed_table g (Prog.via ..), ← fixed_map]
  congr 1
  unfold refuse kemRefuse
  by_cases c : s.lost ∨ s.won
  · rw [if_pos c, if_pos (show (fill' g lv s).lost ∨ (fill' g lv s).won from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ ((fill' g lv s).lost ∨ (fill' g lv s).won) from c), Hop.via_map, Hop.via_map, Hop.via_map]
    erw [← u]
    rw [Functor.map_map, Functor.map_map]
    congr 1; funext r; cases r <;> rfl
omit h in
theorem stepped_sent {x : Op T} {s' : Box' T} (u : Stepped ld lv s x s') (n : ∀ a j W y, x ≠ .send a j W y) : s'.sent = s.sent := by
  rcases u with rfl | ⟨-, -, rfl | u⟩
  · rfl
  · rfl
  cases x
  case send => exact (n _ _ _ _ rfl).elim
  case take => exact u.1.sent
  case star => rw [u.1]
  case deal => exact u.1.sent
  case tries => obtain ⟨-, r, rfl⟩ := u; rfl
  all_goals exact u.sent
theorem mid_step (x : Op T) : (fixed g (answer C' ld lv x s)).map (fillBoth g lv) =
    fixed g ((kemAnswer C' ld x (fill' g lv s)).via (kemBy (encCell lv))) := by
  have plain (u : Like (byTable g) (byTable g) (putBoth (filled g lv s.sent)) (act C' ld lv s x) (act C' ld 3 (fill' g lv s) x))
      (n : ∀ a j W y, x ≠ .send a j W y) : (fixed g (answer C' ld lv x s)).map (fillBoth g lv) = fixed g (answer C' ld 3 x (fill' g lv s)) := by
    rw [← fixed_table g (answer _ _ 3 ..)]
    erw [← answer_like C' ld (near_low h s) u]
    rw [fixed_map, fixed_table]
    exact map_on fun r e => by
      rw [fillBoth, fill', stepped_sent ld s (Lifted.leaves_fixed g (answer_steps C' ld lv s x) r e) n]
  cases x
  case ek => exact mid_refuse C' ld s (mid_ek C' ld h s ..)
  case dec => exact mid_refuse C' ld s (mid_dec C' ld h s ..)
  case send => exact mid_refuse C' ld s (mid_send C' ld h s ..)
  case take => exact mid_refuse C' ld s (mid_take C' ld h s ..)
  case tries => exact (plain (tries_low C' ld h s) nofun).trans (congrArg _ (side_by ..).symm)
  all_goals exact (plain (act_like C' ld (near_low h s) (helps_fill h s) _ trivial) nofun).trans (congrArg _ (side_by ..).symm)
omit h in
theorem count_below (c : ∀ x, Countable (T.A x)) (z : Ora T ⊕ Cell G) : Countable (Below T z) := by
  rcases z with (x | _ | x | _) | x
  · cases x
    case draw x => cases x <;> infer_instance
    case dealDraw x => cases x <;> infer_instance
    all_goals infer_instance
  · infer_instance
  · exact c x
  · infer_instance
  · cases x
    case seed x => cases x <;> infer_instance
    case draw x => cases x <;> infer_instance
    case deal x => cases x <;> infer_instance
    case own x => cases x <;> infer_instance
    case both x => cases x <;> infer_instance
    all_goals infer_instance
omit h in
theorem Cpl.graph (p : PMF α) (f : α → β) : Cpl p (p.map f) (fun a b => b = f a) ∧ Cpl (p.map f) p fun b a => b = f a :=
  ⟨fun F F' u => by rw [avg_map]; exact avg_le_avg fun a _ => u _ _ rfl,
    fun F F' u => by rw [avg_map]; exact avg_le_avg fun a _ => u _ _ rfl⟩
theorem boxed_mid (n : ∀ x, Countable (T.A x)) (c : Win) (B : Caller T) :
    (boxed C' ld lv T c).chance B = (mid C' ld (encCell lv) c).chance B := by
  have := count_below n
  have first (g : Whole T) : (fixed g (boxFirst T)).map (fillBoth g lv) = fixed g (boxFirst T) := by
    rw [← fixed_map]; rfl
  rw [boxed_eq]
  refine le_antisymm (on_le _ (fun g s t => t = fill' g lv s) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => r ▸ le_rfl) B)
    (on_le _ (fun g t s => t = fill' g lv s) (fun g F F' u => ?_) (fun g x t s F F' r u => ?_) (fun g a t s r => r ▸ le_rfl) B)
  · conv_rhs => rw [← first]
    exact (Cpl.graph _ _).1 _ _ fun a b e => e ▸ u _ _ _ rfl
  · rw [r, ← mid_step C' ld h]; exact (Cpl.graph _ _).1 _ _ fun a b e => e ▸ u _ _ _ rfl
  · conv_lhs => rw [← first]
    exact (Cpl.graph _ _).2 _ _ fun a b e => e ▸ u _ _ _ rfl
  · rw [r, ← mid_step C' ld h]; exact (Cpl.graph _ _).2 _ _ fun a b e => e ▸ u _ _ _ rfl
end Rime.Mldsa87.Keygen.Kem
