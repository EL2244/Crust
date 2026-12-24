import Sylvanite.Spec.Code.Pw.Host
import Sylvanite.Spec.Code.Final.Suites
import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Spec.Math.Passwords.BridgeDefs
import Sylvanite.Spec.Math.Final.TransferFamily
/-!
`clip` reads results of 2^20 bytes or more as errors, and `clip_refines` shows that a scheme that refines one with
short results (`Brief`) still refines it when clipped. `coinsOf` gives the entry points of the core with their seeds
taken from the tape.
-/
open Aeneas Aeneas.Std PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {Leak : Type} {S S' : Scheme Bytes H Leak} {O : Bytes → Block}
def short (b : Bytes) : Bool := b.length < 2 ^ 20

/-- The scheme with results of 2^20 bytes or more read as errors. `clip_refines` shows that there are none. -/
@[reducible] def clip (S : Scheme Bytes H Leak) : Scheme Bytes H Leak :=
  { S with
    blindEval := fun k t r => Prod.map id (·.filter short) <$> S.blindEval k t r
    blind := fun k t xs => Prod.map id (·.filter (short ·.1)) <$> S.blind k t xs
    finalize := fun st r => Prod.map (Prod.map id (·.filter (·.all short))) id <$> S.finalize st r }

/-- Under `O`, responses, requests and outputs are short. -/
structure Brief (S : Scheme Bytes H Leak) (O : Bytes → Block) : Prop where
  eval : ∀ k t r, ∀ o ∈ ((S.blindEval k t r).eval O).support, ∀ y ∈ o.2, short y
  blind : ∀ k t xs, ∀ o ∈ ((S.blind k t xs).eval O).support, ∀ y ∈ o.2, short y.1
  finalize : ∀ st r, ∀ o ∈ ((S.finalize st r).eval O).support, ∀ y ∈ o.1.2, y.all short

theorem map_fix {α} {p : PMF α} {f : α → α} (h : ∀ a ∈ p.support, f a = a) : p.map f = p :=
  (map_congr_support p h).trans (map_id p)

theorem filter_fix {α} {o : Option α} {p : α → Bool} (h : ∀ y ∈ o, p y) : o.filter p = o := by
  cases o with
  | none => rfl
  | some y => simp [h y rfl]

theorem coupled_support {α β} {r : α → β → Prop} {p p'} (h : Coupled r p p') {a} (ha : a ∈ p.support) :
    ∃ b ∈ p'.support, r a b := by
  obtain ⟨c, rfl, rfl, hc⟩ := h
  obtain ⟨x, hx, rfl⟩ := (mem_support_map_iff _ _ _).1 ha
  exact ⟨_, (mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩, hc x hx⟩

def clip_refines (ρ : S.Refines S' O) (h : Brief S' O) : (clip S).Refines S' O :=
  { ρ with
    blindEval := fun a b t r e => by
      rw [Comp.eval_map, ρ.blindEval a b t r e]
      exact map_fix fun o ho => Prod.ext rfl (filter_fix (h.eval _ _ _ o ho))
    blind := fun a b t xs e => by
      rw [Comp.eval_map, map_fix fun o ho => ?_]
      · exact ρ.blind a b t xs e
      obtain ⟨o', ho', -, r⟩ := coupled_support (ρ.blind a b t xs e) ho
      refine Prod.ext rfl (filter_fix fun y hy => ?_)
      rw [show o.2 = some y from hy] at r
      generalize e' : o'.2 = z at r
      cases r with | some r => exact r.1 ▸ h.blind _ _ _ o' ho' _ e'
    finalize := fun a b r e => by
      rw [Comp.eval_map, map_fix fun o ho => ?_]
      · exact ρ.finalize a b r e
      obtain ⟨o', ho', x, -⟩ := coupled_support (ρ.finalize a b r e) ho
      exact Prod.ext (Prod.ext rfl (filter_fix fun y hy => h.finalize _ _ o' ho' y
        ((congrArg Prod.snd x).symm.trans hy))) rfl }

theorem of_filter {α} {o : Option α} {p : α → Bool} : ∀ y ∈ o.filter p, p y :=
  fun _ h => (Option.filter_eq_some_iff.1 h).2

open Code in
/-- The entry points `c` with their seeds taken from the tape. -/
noncomputable def coinsOf (c : Calls) (S : Scheme Bytes H Leak) (hs : S.seed = bytes num(digestBytes)) (O) :
    Coins (clip (c.scheme S)) O where
  nGen := num(digestBytes)
  nEval := 0
  nBlind := num(digestBytes)
  gen s := plain ((slice s).map c.generate)
  eval k t r _ := Prod.map id (·.filter short) (plain (on₂ (c.blindEval k) t r))
  validate pk r := plain (c.validateOn pk (some r))
  blind k t x rnd := Prod.map id (·.filter (short ·.1)) (c.blindOn k t [x] rnd)
  finalize st r := Prod.map id (·.filter (·.all short)) <| match slice r with
    | some r => (value (c.finalize st r)).elim (none, none) fun o => plain (some (.ok o.1))
    | none => (some true, none)
  gen_law := by rw [← hs]; rfl
  eval_law k t r := by rw [Coins.const_map]; rfl
  validate_law _ _ := rfl
  blind_law k t x := by
    rw [← hs, Comp.eval_map]; simp only [Calls.scheme, Comp.eval_map, Comp.eval_coin, map_comp]; rfl
  finalize_law st r := by
    rw [Comp.eval_map, map_comp]
    refine (pure_map ..).trans (congrArg _ ?_)
    cases slice r with
    | none => rfl
    | some r => dsimp only; cases value (c.finalize st r) <;> rfl
  eval_short _ _ _ _ o h := by simpa [short] using of_filter o h
  blind_short _ _ _ _ o h := by simpa [short] using of_filter o h
  finalize_short _ _ o h y hy := by simpa [short] using List.all_eq_true.1 (of_filter o h) y hy

end Sylvanite.Impl.Pw
