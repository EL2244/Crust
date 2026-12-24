import ExactSeeds.SlotBatch.Proof.LayoutValues
/-! # The values of rows and the rules of the engine do not read the layout -/
noncomputable section
namespace ExactSeeds.SlotBatch
open Classical Finset Function Common
open SeedEngine (Setting Kind CheckRing)
open SeedEngine.Setting
open scoped BigOperators

variable {G : Setting} [G.Chosen] {P P' : G.Program}
omit [G.Chosen] in
theorem sum_only {R : Type} [AddCommMonoid R] (t : G.σ) (x : R) : ∑ s, only t x s = x := by simp [only]
theorem sum_extend {K ι : Type} [CommRing K] (s : Finset ι) (u : List K) (y : ι → List Bool → K) :
    SeedEngine.extend u (fun x => ∑ i ∈ s, y i x) = ∑ i ∈ s, SeedEngine.extend u (y i) := by
  induction u generalizing y with
  | nil => rfl
  | cons a u ih => simp only [SeedEngine.extend, ih, mul_sum, sum_add_distrib]
theorem sum_linear {k : Kind G.H G.σ} (ws : List (G.Wire k)) (o a e) :
    ∑ s, P.linear ws (only s 1) o a e = P.linear ws 1 o a e := by
  induction ws with
  | nil => simp [Program.linear]
  | cons w ws ih =>
    simp only [Program.linear, List.map_cons, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [ih, ← sum_mul]
    simp [only]
/-- The value of the row of a form. -/
theorem formRow_value {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) (φ : G.Form k) (y : G.σ → k.P) (a e) :
    (P.formRow ι φ y none a e).value = ι.factor * ι.emb (P.form φ 1 none a e - ∑ s, y s) := by
  simp only [Row.value, Program.formRow, Program.form, List.map_map, ← mul_sum, ← map_sum, sum_sub_distrib, sum_linear,
    Pi.one_apply, one_mul]
  rw [add_sub_assoc, map_add, mul_add, map_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun t _ => ?_))
  simp only [comp_apply, map_mul, mul_assoc]

namespace Relaid
variable (h : Relaid P P')
include h
theorem when_prog (p) : P'.when (.prog p) = P.when (.prog p) := by
  obtain ⟨_, _, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.when, a, b, h.round]
theorem replies : P'.replies = P.replies := by funext v p; simp only [Program.replies, Program.reply, h.when_prog]
theorem reply_nbit (v j t i) : P'.reply v (.nbit j t i) = P.reply v (.nbit j t i) := by
  simp only [Program.reply, Program.when, h.dealing]
theorem reply_kbit (v j t i) : P'.reply v (.kbit j t i) = P.reply v (.kbit j t i) := by
  simp only [Program.reply, Program.when, h.dealing, h.tied]
theorem reply_note (v j t) : P'.reply v (.note j t) = P.reply v (.note j t) := by
  simp only [Program.reply, Program.when, h.dealing, h.tied]
theorem reply_part (v j i) : P'.reply v (.part j i) = P.reply v (.part j i) := by
  simp only [Program.reply, Program.when, h.dealers, h.tied, h.layers]
theorem reply_coin (v b) : P'.reply v (.coin b) = P.reply v (.coin b) := by
  simp only [Program.reply, Program.when, h.linked, h.tied]
theorem chi : P'.chi = P.chi := by funext v; simp only [Program.chi, h.tied]
theorem eta : P'.eta = P.eta := by
  funext j v l
  cases l <;> simp only [Program.eta, Program.hatted, Program.lam, h.chi, h.weight, h.factor, h.pub, h.before, h.tied, h.replies]
theorem leafBit (j W v l) : P'.leafBit j none W v l = P.leafBit j none W v l := by
  cases l <;> simp only [Program.leafBit, h.bit, h.before, h.tied, h.replies, h.reply_nbit, h.reply_kbit]
theorem partWire : P'.partWire = P.partWire := by funext j o W v i; simp only [Program.partWire, h.reply_part]
theorem stage : P'.stage = P.stage := by
  funext j o W v i
  simp only [Program.stage, Program.goal, h.under, h.order, h.chi, h.reply_note, h.partWire, h.tied]
theorem linkRow (W v l) : (P'.linkRow none W v l).value = (P.linkRow none W v l).value := by
  cases l with
  | place | claim => rfl
  | coin b => simp only [Program.linkRow, h.linked, h.reply_coin]
  | layer j i => simp only [Program.linkRow, h.dealers, h.layers, h.stage, h.partWire]
  | leaves j =>
    have e (σ : G.Leaf → G.σ) (y : G.Leaf → G.K.Λ) (u) :
        ∑ s, SeedEngine.extend u (fun x => ((P.leafAt j x).map fun l => only (σ l) (y l) s).getD 0) =
          SeedEngine.extend u fun x => ((P.leafAt j x).map y).getD 0 := by
      rw [← sum_extend]
      refine congrArg _ (funext fun x => ?_)
      cases P.leafAt j x <;> simp [sum_only]
    simp only [Program.linkRow, Row.value, h.dealers, h.layers, h.stage, h.leafAt, h.eta, h.leafBit]
    split_ifs
    · simp only [sum_sub_distrib, e]
    · rfl
theorem row (c W v l) : (P'.row c none W v l).value = (P.row c none W v l).value := by
  cases l with
  | place p =>
    obtain ⟨_, _, a, b, k⟩ := h.cases p
    rcases e : P.into (G.sort p) c with _ | ι <;> cases k <;> simp only [Program.row, a, b, h.into, e]
    all_goals rename_i k
    all_goals simp only [formRow_value, Pi.add_apply, sum_add_distrib, sum_only, h.form, h.maskValue, h.replies, h.before,
      h.round, k W.toHand]
  | claim n =>
    rcases e : P.into (G.claimSort n) c with _ | ι <;> rcases h.claim n with ⟨a, b⟩ | ⟨j, φ, φ', a, b, k⟩ <;>
      simp only [Program.row, a, b, h.into, e]
    simp only [formRow_value, h.form, h.replies, h.before, h.depth, k W.toHand]
  | coin | layer | leaves => cases c <;> first | exact h.linkRow .. | rfl
theorem separates : P'.Separates = P.Separates := by simp only [Program.Separates, h.values, h.pair, h.scale, h.row]
theorem meets (m : P.Meets) : P'.Meets := fun g x e c j φ' a b => by
  rcases h.claim c with ⟨-, n⟩ | ⟨_, φ, _, k, k', -⟩
  · cases n.symm.trans b
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (k'.symm.trans b))
    simpa only [h.allowed, h.stands, h.holds] using m g x e c _ φ (h.values ▸ a) k
variable {M : G.Matching}
theorem splits : P'.Splits M = P.Splits M := by simp only [Program.Splits, h.matched]
theorem ordered : P'.Ordered M = P.Ordered M := by simp only [Program.Ordered, h.values, h.matched, h.truth]
theorem unread (m : P.Unread M) : P'.Unread M := by
  refine ⟨fun g g' a b => ?_, by simpa only [h.opens, h.sealed] using m.2⟩
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := m.1 g g' (h.values ▸ a) b
  refine ⟨by simpa only [h.opens, h.truth] using m₁, fun e e' p S t ws c r => ?_, by simpa only [h.privately, h.own] using m₃,
    fun p j value x e d r => ?_, by simpa only [h.early] using m₅⟩
  · obtain ⟨_, _, a, b, k⟩ := h.cases p
    rw [r] at b
    subst b
    cases k
    rw [h.summed]
    exact m₂ e e' p _ _ _ _ a
  · obtain ⟨_, _, a, b, k⟩ := h.cases p
    rw [r] at b
    subst b
    cases k
    rw [h.own]
    exact m₄ p _ _ x e d a
theorem cancels (m : P.Cancels M) : P'.Cancels M := fun g g' x named r a b c => by
  have := m g g' x named r (h.values ▸ a) b c
  simp only [h.run, h.opens, h.round, h.truth, h.summed, h.depth, h.holds, h.gap, h.late, h.wire] at this ⊢
  refine fun d => ⟨(this d).1, fun e => ?_⟩
  obtain ⟨m₁, m₂, m₃, m₄⟩ := (this d).2 e
  refine ⟨m₁, m₂, m₃, fun _ s o' u' hu => ?_⟩
  obtain ⟨o, u, k, -, -, w⟩ := h.outputs s o' u' hu
  rw [w, w]
  exact m₄ (fun p l => ((h.loose p).1 l).elim) s o u k
end Relaid

/-- With no loose place, equal matched pieces give equal streams. So the rule on loose masks holds. -/
theorem apart_of {M : G.Matching} {X : G.Profile} (shape : P.Shape X) (m : P.Splits M) (loose : ∀ p, ¬ P.Loose p) : P.Apart M := by
  intro unsealed g g' e _ ⟨b₁, b₂, b₃, b₄⟩ c
  have k : pick (g'.t G.plus) g.t = g'.t := funext fun U => by
    have := congrFun b₁ U
    unfold pick
    split_ifs with d
    · rw [d]
    · simpa only [known, if_neg d, Option.some.injEq] using this
  have top := (m g.t).1 (g'.t G.plus) ((congrArg _ k).trans b₂.symm) fun p hp =>
    (congrArg (M.piece · p) k).trans (c p hp (loose p)).symm
  have t : g.t = g'.t := by
    rw [← k, top]
    exact funext fun U => by unfold pick; split_ifs with d; exacts [d ▸ rfl, rfl]
  have same {k : Kind G.H G.σ} {w : G.Wire k} {l : Prop} (n : ¬ l) (p : P.Placed l w) :
      P.wire w none g e = P.wire w none g' e := by
    have z (s l) : w.lasting s l e = none := Option.not_isSome_iff_eq_none.1 fun d => n (p.2 s l e d).1
    simp only [Program.wire, t, b₃, b₄, z, Option.map_none]
  have all {k : Kind G.H G.σ} {φ : G.Form k} {T T' : G.Wire k → Prop} (a : φ.All T) (f : ∀ w, T w → T' w) : φ.All T' :=
    ⟨fun x hx => ⟨f _ (a.1 x hx).1, f _ (a.1 x hx).2.1, (a.1 x hx).2.2⟩, fun w hw => f _ (a.2 w hw)⟩
  refine ⟨fun p => ?_, fun c j φ r => all (shape.claims c j φ r).2.1 fun w a => same id a.1,
    fun j hj l hl i => same id (((shape.dealers j hj).2.2.2.1 l hl).2 i).1, fun ι => same id (shape.sides ι)⟩
  have fit := (shape.places p).1
  unfold Program.Fitted at fit
  have mask : P.masked p none g = P.masked p none g' := by simp only [Program.masked, t]
  split
  · rename_i r; rw [r] at fit
    exact ⟨all fit.2.2.1 fun w => same fun d => unsealed d.1, mask⟩
  · rename_i r; rw [r] at fit
    exact ⟨all fit.2.2.1 fun w => same fun d => unsealed d.1, mask⟩
  · rename_i r; rw [r] at fit
    exact fun w hw => same id (fit.2.2.1 w hw)
  · rename_i r
    exact fun x => by simp only [Program.truth, r, mask, Program.own, Program.mine, t, b₄]
  · trivial
end ExactSeeds.SlotBatch
