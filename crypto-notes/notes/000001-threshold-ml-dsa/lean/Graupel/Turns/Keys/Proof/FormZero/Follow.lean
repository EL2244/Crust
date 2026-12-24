import Graupel.Turns.Crew.Proof.FollowAll
import Graupel.Turns.Crew.Proof.OneSet
import Graupel.Turns.Crew.Proof.Pass.Ends
import Graupel.Turns.Keys.Proof.FormZero.FollowGames
import Graupel.Turns.Keys.Proof.FormZero.FollowKept
/-! # After key generation, form 0 by turns: the wrapper in Graupel's game follows the last game -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late wrapping wrapped random advCollision
open Graupel.Turns.Crew.Follow hiding leftVal rightVal right_one run_le around random_eq collision_eq tied_first
open Graupel.Turns.Crew.Pass (Farther Both)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
open Graupel.Proof.Text (map_twice map_then leaves_then leaves_serve serve_along)
open scoped ENNReal
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-! ## After the change -/
abbrev leftRun (g : (c : Cells) → c.Ans) := val (fun x s => fixed g (Dealt.kept (aware (leftHost F Z C)) (noting F Z Opens) x s))
  fun f s => fixed g (Ghost.last F Z call (Pass.passing F Z) (f, s.2) (s.1.2.1, s.1.2.2.1)) true
abbrev won := ending F Z C (Crew.toGraupel F Z C).last fun a s => (judge F Z Out.cell a s).via up
abbrev found := ending F Z C (fun (_ : Forgery Crew.types) g => pure ((g.2.hashed ×ˢ g.2.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))
  fun a _ => pure (hit F a)
abbrev jointRun (g : (c : Cells) → c.Ans) := val (fun x s => fixed g (Law.nest (upper F Z C) (ground F Z C) x s))
  fun f s => fixed g (won F Z C f s) true + fixed g (found F Z C f s) true
variable (g : (c : Cells) → c.Ans) (l : List Mask) (k : Keys)
abbrev leftVal (p : Run' F Z) (s : Left F Z × Pass.Noted) : ℝ≥0∞ := leftRun F Z C g p ((k, s.1.1, s.1.2, true, l), s.2)
abbrev rightVal (p : Run' F Z) (t : Farther F Z) : ℝ≥0∞ := jointRun F Z C g p ((t.1, true, l), (k, t.2.1), t.2.2)
theorem left_ask (x f s) : leftVal F Z C g l k (.ask x f) s =
    avg (fixed (shifted l g) (leftAt F Z C k x s)) fun y => leftVal F Z C g l k (f y.1) y.2 := by
  have late := (congrFun (congrFun (aware_eq (leftHost F Z C)) x) (s.1.1, s.1.2, true, l)).trans (listed_late ..)
  refine (val_ask ..).trans ?_
  rw [Dealt.kept, late, map_twice, leftAt, fixed_map, fixed_map, avg_map, avg_map, fixed_routed]
  rfl
theorem right_ask (x f t) : rightVal F Z C g l k (.ask x f) t =
    avg (fixed (shifted l g) (rightAt F Z C k x t)) fun y => rightVal F Z C g l k (f y.1) y.2 := by
  obtain ⟨f, a, b, late⟩ : ∃ f : (y : _ ⊕ Private) → Crew.Below F Z (Two Move.Reply Private.Ans y), (∀ y, f (.inl y) = call (Sum.inl y)) ∧
      (∀ z, f (.inr z) = moved Crew.read l z) ∧ upper F Z C x (t.1, true, l) = (fun r => (r.1, r.2, true, l)) <$>
        (Crew.hosting F Z (Crew.answer C) (fun r x s _ => act C r x s) x t.1).via f := by
    rcases x with (_ | _) | _ | _ | _ <;> refine ⟨_, ?_, ?_, rfl⟩ <;> exact fun _ => rfl
  refine (val_ask ..).trans ?_
  rw [Law.nest, late, Proof.Text.serve_map, Proof.Text.serve_via, serve_along (h := fun y t => (lowAt F Z C k y t).via (routed l))
    (fun t : Pass.Lower F Z => ((k, t.1), t.2)) ?_ _ t.2, ← Hop.via_serve, map_twice, map_twice, rightAt, fixed_map, fixed_map, avg_map,
    avg_map, fixed_routed]
  · rfl
  rintro (m | _ | _ | ⟨x, n⟩) t <;> simp only [a, b]
  · refine (serve_call ..).trans (Eq.symm ((congrArg _ (Hop.via_map ..)).trans ((map_twice ..).trans ?_)))
    exact congrArg _ (hashing_via ..)
  · rfl
  · rfl
  · show (moved Crew.read l (.own x n)).serve _ _ = _ <$> (_ <$> ownCell (.own x n)).via (routed l)
    rw [Hop.via_map, ownCell, via_call]
    simp only [routed, moved]
    cases l.find? _ <;> rfl
theorem kept_grows (x : Move (Crew.scheme F Z)) (t : Farther F Z) : Leaves (t.1.2.hashed ⊆ ·.2.1.2.hashed) (rightAt F Z C k x t) := by
  obtain ⟨⟨w, u⟩, d⟩ := t
  refine leaves_then (P := (u.hashed ⊆ ·.1.2.2.hashed)) (leaves_serve
    (P := fun y : _ × Config (Crew.scheme F Z) × Crew.Side E => u.hashed ⊆ y.2.2.hashed) ?_ _ _) fun _ h => h
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact leaves_then (answer_grows z w.state u) fun _ h => h
  · rw [Crew.hosting_step]
    split_ifs
    · refine leaves_then (P := (u.hashed ⊆ ·.2.hashed)) ?_ fun _ h => h
      cases Crew.input Z (w.state i : State E).secrets x
      exacts [List.Subset.refl _, act_grows ..]
    · exact List.Subset.refl _
  · exact List.Subset.refl _
  · exact x.elim
theorem right_one (p : Run' F Z) : ∀ t : Farther F Z, ¬ Apart F.toPrimitives t.1.2.hashed → 1 ≤ rightVal F Z C g l k p t := by
  induction p with
  | ret f =>
    refine fun t h => le_of_le_of_eq ?_ (val_ret ..).symm
    exact le_add_left ((congrArg (PMF.pure · true) (hit_true F h)).trans (PMF.pure_apply_self _)).ge
  | draw q f ih => exact fun t h => le_of_le_of_eq ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t h)) (val_draw ..).symm
  | ask x f ih =>
    intro t h
    rw [right_ask]
    refine (avg_const _ 1).ge.trans (avg_le_avg fun r m => ih r.1 r.2 fun a => h ?_)
    have sub := mem_fixed (kept_grows F Z C k x t) _ r m
    exact fun x hx y hy => a x (sub hx) y (sub hy)
variable {F Z C g l} {table : Table} {handle : Digest}
theorem run_le (p : Run' F Z) : ∀ s t, Both C (shifted l g) table handle s t → leftVal F Z C g l k p s ≤ rightVal F Z C g l k p t := by
  induction p with
  | ret f =>
    intro s t h
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm)
    refine le_add_right ?_
    have apart : Apart F.toPrimitives s.1.2.2.hashed := fun x hx y hy => h.tied.hashed.2 x (h.tied.hashed.1 hx) y (h.tied.hashed.1 hy)
    rw [Ghost.last, if_pos apart, via_self]
    exact (Pass.ends oneSet f s t h :)
  | draw q f ih => exact fun s t h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s t h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro s t h
    rw [left_ask, right_ask]
    exact sim_kept (sim_all Follow.oracles openings approvings others pure_step keeps oneSet x) s t _ _ h (fun r s' t' h' => ih r s' t' h')
      (fun _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le) fun r t' no => right_one F Z C g l k (f r) t' no

/-! ## The change -/
theorem hits_bare {s w : Party → State E} (id : ∀ i, (s i).secrets.id = i) (h : ∀ i ∉ C, w i = bare C (s i)) (q) :
    Hits F C w q ↔ Hits F C s q := by
  refine and_congr_right fun hi => ?_
  rw [h _ hi]
  refine and_congr_right fun e => ?_
  have all (j) (m : j ∈ q.session.crew.erase q.session.party ∨ j ∈ q.session.signers \ q.session.crew) : j ∈ C := by_contra fun n =>
    m.elim (fun m => (e.subset ⟨j, n, .inl ⟨m, rfl⟩⟩).elim) fun m => (e.subset ⟨j, n, .inr ⟨m, rfl⟩⟩).elim
  refine iff_of_eq (congrArg _ (Prod.ext (congrArg xorAll (funext fun j => ?_)) (congrArg xorAll (funext fun j => ?_)))) <;>
    simp only [bare, bareSecrets, id] <;> split_ifs with m n <;> first | rfl | exact (n (all j (by tauto))).elim
/-- The first states after the change are related. -/
theorem tied_first (g) {p q T} (sound : Sound F Z C handle (idle Z table p) { Late.start with touched := T } Ghost.start)
    (copies : ∀ i ∉ C, idle (E := E) Z table q i = bare C (idle Z table p i)) :
    Tied F Z C g table handle (early F Z C table p, { Late.start with touched := T }, Ghost.start)
      ((early F Z C table q, { Crew.Side.start with touched := T }), ⟨⟨table, C.toList.map .corrupt⟩, idle Z table p, ()⟩, []) := by
  have no {τ O RO} {S : Scheme τ O RO} (D : List τ.Id) {i r x y n} : Event.step (S := S) i r x y n ∉ D.map .corrupt := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  refine ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨early_corrupt F Z C table p, fun i => ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by
      cases e; exact Finset.mem_toList.1 a, fun m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩⟩⟩,
      fun _ _ _ _ _ m => (no _ m).elim, fun _ _ _ ⟨_, _, m⟩ => (no _ m).elim, ?_, fun _ ⟨_, _, _, _, ⟨_, _, m⟩, _⟩ => (no _ m).elim,
      fun _ _ _ _ _ m => (no _ m).elim, nofun, nofun, nofun⟩, sound, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, copies,
    fun _ _ _ => trivial, ⟨rfl, rfl, rfl, rfl⟩, ⟨List.Subset.refl _, nofun⟩, nofun, nofun, nofun⟩
  refine le_of_eq_of_le (List.sum_eq_zero fun n m => ?_) (Nat.zero_le _)
  obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m'
  rfl
variable (F Z C) in
/-- The states before the change. The wrapper's copies hold the table φ table, no share and no key of an honest pair. -/
def Before (φ : Table → Table) (s : Dealt.Held (Crew.scheme F Z) ((Late × Ghost E) × Bool × List Mask) Release.Entry)
    (t : Upper F Z × Ground F Z) : Prop := ∃ k table p, ∃ q : Holds, ∃ l, (∀ i, (q i).2.1 = 0 ∧ ∀ j ∉ C, (q i).2.2 j = 0) ∧
  s = ((k, early F Z C table p, (.start, .start), false, l), []) ∧
  t = (((early F Z C (φ table) q, .start), false, l), (k, ⟨⟨table, C.toList.map .corrupt⟩, idle Z table p, ()⟩, []), [])
theorem before_oracle (φ) : ∀ x s t (G G' : _ → ℝ≥0∞), x.isOracle → Before F Z C φ s t → (∀ r s t, Before F Z C φ s t → G (r, s) ≤ G' (r, t)) →
    avg (fixed g (Dealt.kept (aware (leftHost F Z C)) (noting F Z Opens) x s)) G ≤
      avg (fixed g (Law.nest (upper F Z C) (ground F Z C) x t)) G' := by
  rintro ((z | q) | _ | _ | _) _ _ G G' hx ⟨k, table, p, q, l, u, rfl, rfl⟩ le <;> first
    | exact (avg_pure ..).trans_le ((le _ _ _ ⟨_, _, _, _, _, u, rfl, rfl⟩).trans_eq (avg_pure ..).symm) | cases hx
theorem after_change (d : Change) (p) {s t} (h : Before F Z C id s t) :
    leftRun F Z C g p ((dealt F Z C).moved (turning F Z C fun t u => ({ u.1 with touched := t }, u.2)) d s).2 ≤
      jointRun F Z C g p (turned F Z C d t.1, ((below F Z C).moved (fun _ u => u) d t.2).2) := by
  obtain ⟨k, table, p', q, l, u, rfl, rfl⟩ := h
  have copies (i) (hi : i ∉ C) : (turned F Z C d ((early F Z C table q, .start), false, l)).1.1.state i =
      bare C (((dealt F Z C).changed d k (early F Z C table p')).state i) := by
    refine congrArg₂ (fun x y => (⟨⟨i, Z.f + 1, Z.N, d.table table, handleAt F Z d table, x, y⟩, fun _ => .idle, fun _ => none⟩ : State E))
      ((add_zero _).trans (u i).1) (funext fun j => ?_)
    by_cases m : j ∈ C
    · exact (if_pos (.inr m)).trans ((if_pos m).trans (if_pos (.inr m))).symm
    · exact (if_neg (not_or.2 ⟨hi, m⟩)).trans (((u i).2 j m).trans (if_neg m).symm)
  have same := congrArg (fun P : Mask → Prop => l.filter fun x => decide (P x))
    (funext fun x => propext (hits_bare (F := F) (fun _ => rfl) copies x))
  refine (run_le _ p (_, []) (_, (_, []), []) ⟨tied_first (table := d.table table) (p := fun _ => (_, _, _))
    (q := fun _ => (_, _, _)) _ (sound_early F Z C d k table p' l) copies, fun _ _ => rfl, nofun⟩).trans_eq ?_
  exact congrArg (fun n : List Mask => jointRun F Z C g p (((_, { Crew.Side.start with touched := n.map fun q => (q.session, q.attempt) }),
    true, n), _)) same.symm
theorem worth_add {Q T : Type} {R : Q → Type} (h) (f f' : α → T → ℝ≥0∞) (p : Prog Q R α) (s) :
    val h (worth fun a s => f a s + f' a s) p s = val h (worth f) p s + val h (worth f') p s := by
  simp only [val, ← Key.avg_add, worth]
  exact congrArg _ (funext fun r => by split_ifs <;> simp)
theorem _root_.Graupel.Turns.Keys.FormZero.follows : Follows := fun E F Z o C A => by
  refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) ((collision_eq ..).trans (around ..)) ((random_eq ..).trans (around ..))).symm
  rw [add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine (Dealt.chance_playing ..).trans_le (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_)
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  refine key (lazy_le Cells.dist _ _ _ 1 0 fun g => ?_)
  rw [one_mul, add_zero, Hop.play, begun_eq, map_then, fixed_bind, bind_true]
  refine le_trans ?_ (add_le_add (joint_le ..) (joint_le ..))
  rw [← Key.avg_add]
  refine avg_le_avg fun y m => le_of_le_of_eq ?_ (worth_add ..)
  obtain ⟨p, e⟩ := mem_fixed (leaves_dealer F Z _) _ _ m
  obtain ⟨k, s⟩ := y
  obtain rfl : s = idle Z k.table p := e
  refine ((fixed_run ..).trans (congrArg (val _ · _ _) (funext fun a => funext fun s => fixed_ended ..))).trans_le
    (staged_le (Before F Z C (IdealKeygen.fill 0)) (Before F Z C id) (before_oracle _) ?_ (before_oracle _) ?_ _ _ _
      ⟨_, _, p, fun _ => (_, 0, _), [], fun i => ⟨rfl, fun j m => by simp only [Dealt.hide, if_neg m]; rfl⟩, rfl, rfl⟩)
  · rintro c _ _ ⟨k, table, p, q, l, u, rfl, rfl⟩
    exact ⟨rfl, fun _ _ => ⟨rfl, _, _, p, q, l, u, rfl, rfl⟩⟩
  · rintro d s t q h pass
    exact ⟨by obtain ⟨k, table, p, q, l, u, rfl, rfl⟩ := h; exact pass, after_change d q h⟩
end Graupel.Turns.Keys.FormZero.Wrap
