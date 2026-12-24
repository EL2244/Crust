import Sylvanite.Spec.Math.Passwords.Sealed.Defs
import Sylvanite.Proof.Math.Passwords.Sealed.Alike
import Sylvanite.Proof.Math.Passwords.Yard.Plays
import Sylvanite.Proof.Math.Passwords.Yard.Costs
/-! The layer with the veil over the hall plays the game of YardSealed; its costs. -/
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α ι : Type} {shape : Bytes → Option Shape} {rates : Rate × Rate} {tenant : Bytes}
  {tested : Bytes → Bool} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

omit [Raid.Channel] in
theorem filterMap_drop {β γ δ} {a : List (Option β)} {b : List (Option γ)} {f : Option β → Option δ} {g : Option γ → Option δ}
    (l : a.length = b.length) (h : ∀ j : ℕ, f a[j]?.join = g b[j]?.join) (n) :
    (a.drop n).filterMap f = (b.drop n).filterMap g := by
  rw [List.filterMap_eq_flatMap_toList, List.filterMap_eq_flatMap_toList, List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp [l]) fun j x y => ?_
  simp only [List.length_map, List.length_drop] at x y
  have := h (n + j)
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simpa using congrArg Option.toList this

omit [Raid.Channel] in
theorem drawn_eq {s s' : State K St SK} {w w' : Ways K St} {t t'} (h : Rel tenant s w t) (h' : Rel tenant s' w' t') :
    s.drawn s' = w.fresh w' := by
  rw [State.drawn, Ways.fresh, h.jobs.len]
  refine filterMap_drop h'.jobs.len (fun j => ?_) _
  rcases h'.jobs.each j with ⟨a, b⟩ | ⟨_, _, _, a, b, c⟩ <;> rw [a, b]
  · rfl
  · cases c <;> rfl

theorem veiled_over (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (real q) {s : State K St SK} {w t} (v) (h : Rel tenant s w t) :
    Over (hall shape rates true @win) (fun o o' t => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Rel tenant o.2.1 o'.2.1 t)
      (veiled shape rates tenant tested real q (s, v)) (Ways.veiled shape tenant tested real false q (w, v)) t := by
  have st (q) : Over (hall shape rates true @win) (Step tenant) (s.step shape rates tenant q) (w.step shape tenant q) t :=
    (echoes (win := @win) (win' := fun _ _ => False) hs fun _ _ _ _ _ => False.elim).step q s w t h
  cases q
  case enrol c d a pw =>
    simp only [veiled, Ways.veiled, steer, Bool.false_eq_true, if_false]
    refine Over.bind (Φ := fun x y u => x = y ∧ u = t) (Over.own (.query _ fun _ _ => .pure ⟨rfl, rfl⟩)) ?_
    rintro x _ _ ⟨rfl, rfl⟩
    refine (st _).bind ?_
    rintro ⟨o, s'⟩ ⟨_, w'⟩ u ⟨rfl, h'⟩
    exact .pure ⟨rfl, by simp only [drawn_eq h h'], h'⟩
  case renew c d i =>
    refine (st _).map fun _ _ _ y => ⟨y.1, ?_, y.2⟩
    have := Obl.forall₂_get h.renewals i
    dsimp only
    generalize s.renewals[i]? = a, w.renewals[i]? = b at this
    rcases this with @⟨_, _, @⟨n, ⟨_, _, _, _ | _ | _⟩, e⟩ | _⟩ | _
    · obtain ⟨-, e₁, -, -, e₂, -⟩ := e
      simp only [Option.join_some, Option.filter, known, e₂, Option.elim, Option.not_isNone]
      split <;> simp [*]
    · obtain ⟨-, e₁, -, _, -, -, -, e₂⟩ := e
      simp [known, Option.filter, e₁, e₂]
    · obtain ⟨-, e₁, -, _, -, -, -, e₂, -⟩ := e
      simp [known, Option.filter, e₂]
    all_goals rfl
  case answer d j src clash =>
    refine (st _).map fun _ _ _ y => ⟨by rw [y.1], ?_, y.2⟩
    have : s.jobs[j]?.join.any (·.2.mark = .other) = w.jobs[j]?.join.any (·.number = none) := by
      rcases h.jobs.each j with ⟨a, b⟩ | ⟨_, _, _, a, b, c⟩ <;> rw [a, b]
      · rfl
      · cases c <;> simp [Errand.number] <;> split <;> simp
    simp only [this, y.1]
  all_goals exact (st _).map fun _ _ _ y => ⟨y.1, rfl, y.2⟩

/-- The veil adds one draw. -/
def veiling_costs {a : Price} {x y} (z : a.rand = 0) (e : ∀ c n k k' j j', x (.call (.enrol c n k k')) = x (.call (.enrol c n j j')))
    (c : (cast shape tenant).Costs a x y K St SK) (real twin) : (veiling shape tenant tested real twin).Costs a x y K St SK where
  I s := c.I s.1
  init := c.init
  step q s h := by
    have st {β P f n} {p : Acts Loud Loud.Ans K St SK β} (y : Spa a x P p n) : Spa a x P (steer twin f p) n := by
      unfold steer; split
      · refine SP.subst (fun b => ?_) y
        unfold aim; split
        · exact (Spa.game a x _).mono (fun _ _ => trivial) (e ..).le
        · exact SP.ask _
      · exact y
    obtain ⟨w, v⟩ := s
    cases q
    case enrol =>
      exact SP.bind (m := 0) (P := fun _ => True) ((Spa.own (SP.ask _)).mono (fun _ _ => trivial) z.le) fun _ _ =>
        (st (c.step (.enrol ..) w h)).bind (fun _ y => SP.pure' y) le_rfl
    case renew => exact (st (c.step _ w h)).map fun _ y => y
    all_goals exact (c.step _ w h).map fun _ y => y

theorem veiling_bounds {Leak} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard) (real twin)
    (p : Affords T hard (fun _ => 1) lazyPrice) {A : Adv M Leak _ _ α} {b m}
    (hb : Op.weights.Bounds A b) (hm : Calls A (Sum.elim Op.fee fun _ => 0) m) :
    Loud.weights.Bounds ((veiling shape tenant tested real twin).full T hard A) (b.playing m) := by
  have calls {x y n} (c : (cast shape tenant).Costs {} x y T.CK T.St T.SK)
      (e : ∀ c n k k' j j', x (.call (.enrol c n k k')) = x (.call (.enrol c n j j'))) (h : Calls A (Sum.elim y fun _ => 0) n) :
      Calls ((veiling shape tenant tested real twin).full T hard A) (Sum.elim x fun _ => 0) n :=
    (veiling_costs rfl e c real twin).full (v := fun _ => 0) Affords.zero h
  refine ⟨((veiling_costs rfl (fun _ _ _ _ _ _ => rfl) (costs shape tenant _ (u := 0) (x := fun _ => 0) ?_ Op.fee ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..)
      real twin).full (v := Sum.elim M.cost fun _ => 1) p
      ((Cost.add hb.hash hm).mono_weight (by rintro (_ | _ | _) <;> simp))).mono_weight (by rintro (_ | _ | _) <;> simp),
    calls (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) (fun _ _ _ _ _ _ => rfl) hb.keys,
    calls (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) (fun _ _ _ _ _ _ => rfl) hb.thefts,
    calls (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) (fun _ _ _ _ _ _ => rfl) hb.own,
    calls (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) (fun _ _ _ _ _ _ => rfl) hb.calls, hb.pos⟩
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) | (simp [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; done) |
        (simp only [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; rename_i pw; cases pw <;> simp; done) |
        (simp only [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; rename_i pw _; cases pw <;> simp))
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.fee, Op.runs, lazyPrice]

end Sylvanite.Pw.Yard
