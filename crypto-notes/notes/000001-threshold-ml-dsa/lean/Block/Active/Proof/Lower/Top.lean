import Block.Active.Proof.Lower.Tosses
import Block.Engine.Main
/-! # An orderly forger in the network is a forger against the scheme -/
set_option maxRecDepth 4096
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Moulin Classical Function Block Block.Joined
open MoulinUnaided.Joined (serve_calls via_calls Cnt)
open MoulinBlock.Engine (Rules Crs Face Mid Top Mode World inTop inIdeal Consistent prior honestPart)
open MoulinBlock.Engine.Shared (Naming hybrid trapdoors)
export Block.Joined (setup_ok rules_ok layouts_fit)
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

attribute [local irreducible] Prog.Same layout handed redrawn in
theorem draw_right (ok : Z.Ok C) : (draw Q Z C R).Right layout := fun v a u out coins w T _ hc => by
  by_cases h : Taken w.1.shared.1.1 v a.t
  · rw [draw, if_pos h, Joined.draw_right engine_gives ok (named v a.t) a u out coins w T trivial hc]
    exact congrArg _ (funext fun u' => congrArg (lazyT _ · T) (if_pos h).symm)
  · rw [draw, if_neg h]
    exact (PMF.bind_const ..).symm.trans (congrArg _ (funext fun u' => congrArg (lazyT _ · T) (if_neg h).symm))
/-- The later protocol reads dealt points at receivers alone. -/
theorem blind (v) (e : Engine.Outputs (Z.setup C R)) (y : Engine.Party (Z.setup C R) → Engine.Dealt) (w) :
    (rest Q Z C R).enter v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } w = (rest Q Z C R).enter v e w := by
  have key (sh) (i) : (Z.member e.t.new i).elim 0 (fun j => dealtOf e.t sh (if j ∈ e.t.new then e.given j else y j)) =
      (Z.member e.t.new i).elim 0 fun j => dealtOf e.t sh (e.given j) := by
    cases h : Z.member e.t.new i with
    | none => rfl
    | some j => exact congrArg (dealtOf e.t _) (if_pos (Finset.mem_filter.1 (Finset.mem_of_min h)).1)
  have (v : Entry) : handed v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } = handed v e := by simp only [handed, key]
  show (rest Q Z C R).enter v _ w = _
  simp only [this]
omit p in
theorem netToScheme : NetToScheme := fun Q Z C R ν n B ok hν h1 h2 =>
  (Engine.realizes_shared_drawn _ _ _ (draw Q Z C R) (rules n) ν B (setup_ok ok) hν (rules_ok layouts_fit n) (draw_right ok)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
      ((Lower.tosses B h1 h2).trans (joined_translatesBorn Q Z C R _)) _) (Real.exp_pos _).le) _)

namespace Lower
section
omit p
variable {E : Engine.Setup} {F : Face E} {e : Top F → Bool} {k : ℕ} (hd : ∀ x l, e (.draw x l) = false)
include hd
attribute [local irreducible] Engine.family Engine.elt Engine.below in
theorem cnt_trapdoors (ν : Naming E) : Cnt e (trapdoors ν : Mid F _) 0 := by
  unfold trapdoors
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
theorem cnt_shared (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) 0) (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E)
    (S π j own back) (x : Engine.Move F) (hg : ∀ i v, x = .pass i v → ∀ a u out, Cnt e (inTop F (F.box (some v) (.final a u out))) k)
    (hx : ∀ y, x = .base y → F.outer y → (e (.base y)).toNat ≤ k) (w : World E) :
    Cnt e (Engine.Shared.answer ρ S (hybrid ρ S π j own back) x w) k := by
  obtain ⟨s, h⟩ | ⟨r, h⟩ := shared_cases ρ S (hybrid ρ S π j own back) x w <;> rw [h]
  swap; · trivial
  refine cnt_mode hd hb ρ s x (fun i v h w a => ?_) hx w
  show Cnt e ((if _ then _ else _ : F.W → _) v) k
  split
  · unfold World.finalCall
    split
    · split
      exacts [hg _ _ h _ _ _, trivial]
    · trivial
  · simp only [Engine.Shared.real, Engine.real]
    cases w.entry ρ _ a
    exacts [trivial, .call (by rw [he]; exact Nat.zero_le _)]
end
variable (a b : Bool) {ν : Naming (Z.setup C R)}
def onCall : (face Q Z C R).Q → Bool | .inl x => Joined.onScheme a b x | .inr (_, .toss ..) => false | .inr (_, .final ..) => b
attribute [local irreducible] Engine.crs trapdoors Engine.Shared.answer layout names
theorem ideal_calls {β : Type} {q : Mid (face Q Z C R) β} {m}
    (h : Cnt (fun | .base y => onCall a b y | _ => false) q m) : Law.Calls (onBelow (onCall a b)) (inIdeal q) m :=
  via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
theorem simulator_calls (n : ℕ) (x : Play Q Z C R) (t) {k : ℕ} (hk : (∀ c r h o, x ≠ .reply c r h o) → (counts a b x).toNat ≤ k) :
    Law.Calls (onBelow (onCall a b)) ((Engine.Shared.simulator (α := Forgery τ) ν (rules n)).host x t) k :=
  ideal_calls a b (.map _ (cnt_shared (F := face Q Z C R) (e := fun | .base y => onCall a b y | _ => false) (fun _ _ => rfl)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ x
    (fun _ _ h _ _ _ => by subst h; exact ⟨hk nofun, fun _ => trivial⟩)
    (fun y h o => by subst h; cases y; exacts [hk nofun, nomatch o]) _))
theorem tossing_calls (n : ℕ) (x : Play Q Z C R) (t) :
    Law.Calls (onBelow (onCall a b)) ((tossing Q ν n).host x t) (counts a b x).toNat := by
  cases x with
  | reply c r h o =>
    refine Hop.calls_le (n := 0) (m := b.toNat) (simulator_calls a b n _ t fun h => absurd rfl (h _ _ _ _)) (fun y => ?_) (by simp [counts])
    exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
  | _ => exact simulator_calls a b n _ t fun _ => le_rfl
theorem reduce_calls {B : Net Q ν} {k} (hA : ∀ i, Law.Calls (counts a b) (B i) k) (n i) :
    Law.Calls (Joined.onScheme a b) (reduce n B i) k := by
  unfold reduce Joined.translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (translator_calls a b) (via_calls (c := onCall a b) (fun x => ?_) (Law.calls_map.2
    (serve_calls (c := onBelow (onCall a b)) (fun x T => ?_) ?_ _))) _)
  · rcases x with x | ⟨_, _ | _⟩ <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · exact Hop.calls_le (n := 0) (m := k) (ideal_calls a b ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (tossing_calls a b n) (hA y.1) _) (fun _ => trivial) le_rfl) (by omega)
end Lower
omit p in
attribute [local irreducible] reduce Law.Calls in
theorem netCounted : NetCounted := fun _ _ _ _ _ n _ a b _ h i => Lower.reduce_calls a b h n i
end MoulinBlock.Active
