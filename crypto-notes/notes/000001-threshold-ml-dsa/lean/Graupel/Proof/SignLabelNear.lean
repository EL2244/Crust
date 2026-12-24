import Graupel.LockHides.Proof.Count
import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Layer.Box.Spec
import Graupel.Proof.SignLabelWide
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops
open Graupel.Lock (fixed_serve with_bind with_map with_call own_of)
variable {X Y S Q α : Type} {R : Q → Type} {P : X → Prop} {ε : ℝ}

theorem with_each {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {t : σ}
    (e : ∀ i, lawWith h (f i) t = .pure (v i, t)) : lawWith h (each n f) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun a => PMF.pure (a, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, with_bind, e, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => e i.succ]
    exact congrArg (fun a => PMF.pure (a, t)) (Fin.cons_self_tail v)
theorem fixed_second {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V α) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := fixed_via (fun _ => rfl) p
variable [Fintype Y] [Nonempty Y] (m : ℕ) (new : Bool)
theorem tied_write {n : ℕ} (T : X → Option Y) {pts : Fin n → X} (inj : Injective pts) :
    Tied (fun y' y => Redraw.write T (List.ofFn pts) y = paint T pts y') (unif (Fin n → Y))
      (unif (Fin (List.ofFn pts).length → Y)) := by
  have key (l : List X) (h : l.length = n) (e : ∀ i, l.get i = pts (i.cast h)) :
      Tied (fun y' y => Redraw.write T l y = paint T pts y') (unif (Fin n → Y)) (unif (Fin l.length → Y)) := by
    subst h
    obtain rfl : l.get = pts := funext e
    exact fun F F' u => Tied.refl _ F F' fun y _ a => a ▸ u y y (write_paint T l (List.nodup_iff_injective_get.2 inj) y)
  exact key _ List.length_ofFn fun i => List.get_ofFn ..
variable (ε) in
def low : (x : Redraw.Call X S) → Sheet X Y → Prog X (fun _ => Y) (Redraw.Call.Reply Y x × Sheet X Y)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Y)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq : Redraw.game (X := X) (S := S) Y new m ε = Game.on (fun _ : X => unif Y)
    (pure ((), 0, fun _ => none)) (low ε m new) fun b _ => pure b := by
  unfold Redraw.game Hop.box; congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
variable (P) in
def route (x : X) : X ⊕ X := if P x then .inr x else .inl x
def flat : (c : X ⊕ X) → Two (fun _ => Y) (fun _ => Y) c → Y | .inl _, y => y | .inr _, y => y
variable (P) in
def Kept (s : Sheet X Y) (t : Sheet X Y × Sheet X Y) : Prop :=
  s.1 = t.1.1 ∧ t.2.1 ≤ s.1 ∧ ∀ x, s.2 x = if P x then t.2.2 x else t.1.2 x
theorem relay_tied (g : (c : X ⊕ X) → Two (fun _ => Y) (fun _ => Y) c) (a : Act Y S P ε) (s t) (k : Kept P s t) :
    Tied (Both (Kept P)) (lawOf m new (fun x => flat (route P x) (g (route P x))) a s)
      (fixed g (Law.nest (relay m) (under (fun _ => Y) (low ε m new)) a t)) := by
  obtain ⟨c, U⟩ := s
  obtain ⟨⟨_, T⟩, j, T'⟩ := t
  obtain ⟨rfl, le, k⟩ := k
  dsimp only at le k
  generalize hG : (fun x => flat (route P x) (g (route P x))) = G
  have gin {x} (h : P x) : G x = g (.inr x) := hG ▸ congrArg (fun c => flat c (g c)) (if_pos h)
  have gout {x} (h : ¬ P x) : G x = g (.inl x) := hG ▸ congrArg (fun c => flat c (g c)) (if_neg h)
  let H := fun y t => fixed g (under (fun _ => Y) (low (S := S) ε m new) y t)
  have low1 (x : X) (t) : lawWith H (askLow x) t = .pure (look (fun x => g (.inr x)) t.2 x, t) := by
    refine (with_call ..).trans ((fixed_second ..).trans ((fixed_map ..).trans ?_))
    exact (congrArg _ (fixed_peek (other := call) rfl t.2)).trans (PMF.pure_map ..)
  have side {x : X} (h : ¬ P x) (t) : lawWith H (peek T askSide x) t = .pure (look G U x, t) := by
    unfold peek look; rw [k x, if_neg h, gout h]; cases T x; exacts [with_call .., rfl]
  have inside {x : X} (h : P x) : look (fun x => g (.inr x)) T' x = look G U x := by unfold look; rw [k x, if_pos h, gin h]
  rw [Law.nest, fixed_map, fixed_serve]
  show Tied _ _ (PMF.map _ (lawWith H _ _))
  cases a with
  | ask x =>
    rw [relay, with_map]
    split_ifs with h
    · rw [low1, inside h, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, le, k⟩
    · rw [side h, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, le, k⟩
  | side x h => rw [relay, with_map, side h, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, le, k⟩
  | put x y h =>
    refine PMF.pure_map .. ▸ .pure ⟨rfl, rfl, le, fun z => ?_⟩
    by_cases e : z = x
    · subst e; simp [h]
    · simp [e, k z]
  | count => exact PMF.pure_map .. ▸ .pure ⟨rfl, rfl, le, k⟩
  | set a =>
    rw [relay, lawOf]
    by_cases room : c + a.w < m
    swap; · rw [if_neg room, if_neg room, Lock.with_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, le, k⟩
    have ok : j < m ∧ ∀ x, (a.listed.map fun z => x ∈ z.1) True ≤ .ofReal ε :=
      ⟨by omega, fun x => by simpa only [Plan.listed, PMF.map_comp, comp_def, List.mem_ofFn] using a.rare x⟩
    have e : H (.inl (.set a.listed)) (j, T') = a.p.bind fun z => (unif (Fin (List.ofFn (a.pts z)).length → Y)).map fun y =>
        (some (List.ofFn (a.pts z), z), j + 1, if new then Redraw.write T' _ y else T') := by
      refine (fixed_second ..).trans ?_
      rw [low, if_pos ok]; exact PMF.bind_map ..
    rw [if_pos room, if_pos room, lawWith, e, PMF.bind_bind, PMF.map_bind]
    refine .same fun z => ?_
    rw [PMF.bind_map, PMF.map_bind]
    refine (tied_write T' (a.inj z)).bind fun y' y w => ?_
    dsimp only [comp]
    rw [with_map, with_each fun i => low1 .., PMF.pure_map, PMF.pure_map]
    cases new
    · exact .pure ⟨congrArg (fun v => some (z, v)) (funext fun i => (inside (a.inside z i)).symm), rfl,
        show j + 1 ≤ c + a.w + 1 by omega, k⟩
    · simp only [if_true, w, look, paint_at _ (a.inj z), Option.getD_some]
      refine .pure ⟨rfl, rfl, by dsimp only; omega, fun x => ?_⟩
      split_ifs with h
      · unfold paint; simp only [k x, if_pos h]
      · exact (paint_off _ _ fun i (u : a.pts z i = x) => h (u ▸ a.inside z i)).trans ((k x).trans (if_neg h))
variable (T : Tools) (code : (x : Q) → Prog (Act Y S P ε) Act.Reply (R x))
include T
theorem staged_eq (B : Caller R) : (staged m new code).chance B = (Redraw.game Y new m ε).chance ((above m code).run B) := by
  have : ∀ c : X ⊕ X, Countable (Two (fun _ => Y) (fun _ => Y) c) := fun | .inl _ | .inr _ => inferInstanceAs (Countable Y)
  have law (c : X ⊕ X) : (laws (fun _ => unif Y) (fun _ => unif Y) c).map (flat c) = unif Y := by cases c <;> exact PMF.map_id _
  rw [game_eq, comp_on]
  refine on_tied T.tables (route P) (fun x => flat _) (fun x y e => ?_) (fun x => law _) (Kept P)
    (fun g => .pure ⟨rfl, rfl, le_rfl, fun x => (ite_self _).symm⟩) (fun g x s t k => ?_) (fun g a s t _ => rfl) B
  · unfold route at e; split_ifs at e <;> cases e <;> rfl
  · have e : Law.nest (above m code).host (under (fun _ => Y) (low ε m new)) x t =
        (code x).serve (Law.nest (relay m) (under (fun _ => Y) (low ε m new))) t := (Law.serve_serve ..).symm
    rw [fixed_staged]
    exact (congrArg (fixed g) e).trans (fixed_serve ..) ▸ with_tied _ (relay_tied m new g) _ s t k
def marked : Redraw.Call X S → Bool | .ask _ => true | .set _ => false
omit T [Fintype Y] [Nonempty Y] in
theorem relay_spends (p : Prog (Act Y S P ε) Act.Reply α) (quiet : Law.Calls Act.isAsk p 0) (s : Sheet X Y) (k : ℕ)
    (h : m - s.1 ≤ k) : Law.Spends (onBelow marked) (p.serve (relay m) s) k fun r j => m - r.2.1 ≤ j := by
  induction p generalizing s k with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (quiet b hb) s k h
  | ask a f ih =>
    refine Law.spends_bind.2 (Law.Spends.imp (P := fun r j => m - r.2.1 ≤ j) ?_ fun r j u => ih _ (Law.calls_mono (quiet.2 _) (Nat.sub_le ..)) _ _ u)
    cases a with
    | ask x => cases quiet.1
    | side x => exact Law.spends_map.2 (by unfold peek; cases s.2 x; exacts [⟨Nat.zero_le _, fun _ => h⟩, h])
    | put => exact h
    | count => exact h
    | set a =>
      rw [relay]; split_ifs with room
      swap; · exact h
      refine ⟨Nat.zero_le _, fun | none => h | some z => Law.spends_map.2 ?_⟩
      have := a.few
      exact Law.spends_of_calls (calls_each (n := 1) fun i => calls_one _) (by simp [marked]; omega)
        fun _ _ l => by simp [marked] at l ⊢; omega
theorem staged_near (o : Q → Bool) (pos : 0 ≤ ε) (ora : ∀ x, o x → ∃ y k, code x = k <$> call (Act.ask y))
    (quiet : ∀ x, ¬ o x → Law.Calls Act.isAsk (code x) 0) {n : ℕ} (le : m ≤ n) (B : Caller R) (v : Gains) (b : v.Bounds o B) :
    Near ((staged m false code).chance B) ((staged m true code).chance B) (v.freshX 1 n m ε) (v.freshE 1 n m ε) := by
  have prof : (above m code).Profile o marked (max · 1) := fun x (s : Sheet X Y) hx => by
    obtain ⟨y, k, e⟩ := ora x hx
    let r : Low X Y S Y := if P y then askLow y else peek s.2 askSide y
    have w (j) : Weigh marked j r (max j 1) := by
      unfold r; split_ifs
      · exact weigh_below rfl (le_max_left ..)
      · unfold peek; cases s.2 y; exacts [weigh_side _ (le_max_right ..), trivial]
    have e' : (code x).serve (relay m) s = (·, s) <$> k <$> r := by
      rw [e, serve_map, serve_call, relay, Functor.map_map, Functor.map_map]
    exact ⟨k <$> r, e', fun j => weigh_map _ (w j)⟩
  have own : (above m code).Own o (onBelow marked) B n := own_of (above m code) _ _ (fun s : Sheet X Y => m - s.1) _ (fun _ => le)
    (fun x s k hx => relay_spends m _ (quiet x hx) s k) (fun _ _ _ => trivial) B
  have pass := (T.passes _ _ _ _ _ _ _ _ (above m code) o _ _ prof).1 ⟨(0, fun _ => none)⟩ B v n own b
  have := T.redraws X S Y ((above m code).run B) (v.under (max · 1) n) m ε false pos
    (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under, staged_eq m _ T] using this
end Graupel.Proof.Sign.Labels
