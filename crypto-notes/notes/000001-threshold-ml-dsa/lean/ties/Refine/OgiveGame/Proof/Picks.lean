import Refine.OgiveGame.Proof.Holds
import Refine.OgiveGame.Proof.Bytes
import Ogive.Proof.Shared.Eval
/-! # Steering and picks on a table -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Common Common.Hop
open _root_.Ogive (Hash Key Listed picks eval_pick eval_picks)
variable {f : Shape} {Y : Setup f} {Z : Type} (g : Y.Tables) (a : Rho × Mat) (t : Vec 6 Fq)

theorem group_t : (Y.group a t).t = t := by simp [Group.t, Setup.group]
theorem steer_is (mu : Bytes) (w : Vec 6 Fq) (y : Vec 5 ℤ) :
    Option.Rel PickIs (@Group.steer (Y.group a t) (shake g) mu (w + a.2.app (modq y)))
      (eval g (Y.Γ.ρ.steer f _root_.Ogive.fips a.2 t mu w y)) := by
  have r : eval g (Y.Γ.ρ.steer f _root_.Ogive.fips a.2 t mu w y) =
      let C := Rime.cells a.2 Y.ρ.hid (w + a.2.app (modq y)); let ct (j : Fin 8) := take 48 (g (.inl (mu ++ w1Encode (C.w1 j))))
      let c (j : Fin 8) := sampleInBall (g (.inl (ct j)))
      (Y.Γ.ρ.choose f t C c).map fun j => ⟨ct j, c j⟩ := by
    simp only [_root_.Ogive.Row.steer, _root_.Ogive.Row.pickOn, eval_bind, eval_each, eval_map, eval_pure, Ogive.eval_fips,
      Ogive.inputs, model]
  have e (C c) : (if (Y.group a t).τ.form = .three then
      AllLive.Row.choose ⟨.stock, 0, 0, 0, 0, 0, (Y.group a t).τ.row.hid, 0, 0, [], 0, []⟩ t C c
      else Rime.choose (Y.group a t).τ.row.hid t C c) = Y.Γ.ρ.choose f t C c := by
    rcases f with _ | _ | _
    exacts [if_pos rfl, if_neg (by simp [Setup.group, Setup.τ, formOf]), if_neg (by simp [Setup.group, Setup.τ, formOf])]
  have k {o : Option (Fin 8)} {u : Fin 8 → Pick} {v} (k : ∀ j, PickIs (u j) (v j)) : Option.Rel PickIs (o.map u) (o.map v) := by
    cases o; exacts [.none, .some (k _)]
  rw [r, Group.steer]
  simp only [fips_shake, group_t, e]
  exact k fun j => ⟨rfl, rfl, by rw [take, List.length_take, List.length_ofFn]; rfl⟩
variable {g} {φ : Fns} {n : ℕ} (R : Reads φ n g) [S : Shake] (hS : S = shake g) {l : Listing} {L : Listed Z} {d : Hash} {coin : Fin f.groups → Key}
  (hd : l.d1 = bits d) (hc : l.coin = joined coin) (hmu : l.mu = L.mu) (hw : l.attempts.map (·.w) = L.places.map (·.w))
include R hS hd hc hmu hw
/-- The pick of one place. -/
theorem pick_is {k : ℕ} (hk : k < L.places.length) (hk' : k < 2 ^ 16) :
    Option.Rel (fun p y => PickIs p y.2 ∧ L.places[k]? = some y.1) (l.pick φ (Y.group a t) k)
      (eval g (_root_.Ogive.pick a.2 t d L coin k).run) := by
  subst hS
  have len : l.attempts.length = L.places.length := by simpa using congrArg List.length hw
  have w : (l.attempts[k]!).w = L.places[k].w := by
    have := congrArg (·[k]?) hw
    simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (len ▸ hk), getElem!_pos l.attempts k (len ▸ hk)] using this
  have sh : lateShift φ (Y.group a t) (joined coin) (bits d) k = g (.inr (.inl (.shift coin d k))) := R.1 (.shift coin d k) hk'
  rw [eval_pick, List.getElem?_eq_getElem hk, Listing.pick, Ogive.pick, hd, hc, hmu, w, sh, Option.bind_some]
  generalize (g (.inr (.inl (.shift coin d k))) : Option (Vec 5 ℤ)) = o
  rcases o with _ | y
  · exact .none
  have : Option.Rel PickIs (@Group.steer (Y.group a t) (shake g) L.mu (L.places[k].w + (Y.group a t).A.app (modq y))) _ :=
    steer_is g a t L.mu L.places[k].w y
  simp only [Option.bind_eq_bind, Option.bind_some]
  revert this
  generalize @Group.steer (Y.group a t) (shake g) L.mu _ = p
  generalize eval g (Y.Γ.ρ.steer f _ _ _ _ _ _) = p'
  rintro (h | _)
  exacts [.some ⟨h, rfl⟩, .none]
/-- The picks of the next m places. -/
theorem picks_is {start m : ℕ} (h : start + m ≤ L.places.length) (h' : L.places.length ≤ 2 ^ 16) :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ PickIs x.2 y.2.2 ∧ L.places[y.1]? = some y.2.1)
      ((List.range' start m).filterMap fun k => (l.pick φ (Y.group a t) k).map (k, ·)) (eval g (picks a.2 t d L coin start m)) := by
  rw [eval_picks]
  induction m generalizing start with
  | zero => exact .nil
  | succ m ih =>
    have := pick_is a t R hS hd hc hmu hw (k := start) (by omega) (by omega)
    rw [List.range'_succ, List.filterMap_cons, List.filterMap_cons]
    revert this
    generalize l.pick φ _ start = p
    generalize eval g (_root_.Ogive.pick a.2 t d L coin start).run = p'
    rintro (h₁ | _)
    exacts [.cons ⟨rfl, h₁⟩ (ih (by omega)), ih (by omega)]
omit R hS hd hc
/-- The numbers of the places with a pick read mu and the opened sums alone. These are the numbers that found gives. -/
theorem found_places (A : Mat) (start m : ℕ) :
    (eval g (picks A t d (⟨0, l.mu, l.attempts.map (⟨0, 0, 0, ·.w, 0⟩), ()⟩ : Listed Unit) coin start m)).map (·.1) =
      (eval g (picks A t d L coin start m)).map (·.1) := by
  simp only [eval_picks, List.map_filterMap, Option.map_map]
  congr 1; funext k
  have := congrArg (·[k]?) hw
  simp only [List.getElem?_map] at this
  simp only [eval_pick, List.getElem?_map, hmu]
  revert this
  rcases l.attempts[k]? with _ | x <;> rcases L.places[k]? with _ | y <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Option.bind_none, Option.bind_some, imp_self, false_imp_iff]
  intro e
  rw [e]
  rcases (g (.inr (.inl (.shift coin d k))) : Option (Vec 5 ℤ)) with _ | u
  · rfl
  · simp only [Option.bind_some, Option.map_map]; rfl
end Refine.Ogive.Play
