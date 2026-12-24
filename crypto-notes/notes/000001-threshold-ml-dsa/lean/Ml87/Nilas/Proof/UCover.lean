import Ml87.Nilas.Proof.UGroups
import Ml87.Nilas.Proof.UCloses
import Ml87.Nilas.Proof.UStartsFrame
-- A copy of `Nilas.Proof.UCover` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The union over the group of the run that wins -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- Each run passed its tests, and none has a number from the next on. -/
def Sound (G : State P I) : Prop := (∀ ℓ, G.next ≤ ℓ → G.runs ℓ = none) ∧ ∀ ℓ r, G.runs ℓ = some r → r.Good P
theorem sound_step (x : Move P I) (s : Held P I) (h : Sound s.2) : Leaves (fun y => Sound y.2.2) (boxHost P I U x s) :=
  ((moved_boxHost x s fun ℓ r e => not_le.1 fun c => by rw [h.1 ℓ c] at e; cases e).and (above_boxHost x s h.1)).mono
    fun y ⟨⟨_, m⟩, a⟩ => ⟨a, fun ℓ r e => by
      cases k : s.2.runs ℓ with
      | none => exact (m.new ℓ r e k).2.2.2.2.2
      | some q =>
        obtain ⟨q', e', -, gd, -⟩ := m.old ℓ q k
        cases e.symm.trans e'; exact gd (h.2 ℓ q k)⟩
theorem toBoxApart_eq (n : ℕ) (𝒜 : Adversary P I) : (toBoxApart P I U n).run 𝒜 = fun _ =>
    (fun y => decide (afterApart U y)) <$> aside Point.law ((Plan.first P I n).via (routeOwn P I U) >>=
      fun y => (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U)) := by
  funext i
  rw [← aside_map]
  simp only [Layer.run, toBoxApart, verdictApart, Hop.via_map, _root_.map_bind]
  rfl
theorem groups_cover (n : ℕ) (𝒜 : Adversary P I) : (lateBox P U ∅).chance ((toBoxApart P I U n).run 𝒜) ≤
    ∑ g ∈ groups n, (lateBox P U ∅).chance (groupCaller P I U n g 𝒜) := by
  have l : Leaves (fun z : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop => Sound z.1.2.2)
      ((Plan.first P I n).via (routeOwn P I U) >>= fun y =>
        (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U)) :=
    Leaves.bind (P := fun y => Sound y.2.2) (leaves_via (X := fun y : ((Rho × Mat) × List I.PK) × Held P I => Sound y.2.2)
      (leaves_seq _ fun _ => leaves_seq _ fun _ => by exact ⟨fun _ _ => rfl, nofun⟩) _) fun y k =>
      Leaves.bind (Leaves.serve (B := fun s : Held P I => Sound s.2) _ sound_step _ _ k)
        fun r k' => (leaves_via (before_state r.1 r.2) _).mono fun _ e => e ▸ k'
  rw [toBoxApart_eq]
  refine box_union_on _ _ _ _ _ _ (Plan.leaves_aside _ ((run_keys U n 𝒜).and l)) _ _ (afterGroup U) fun y ky e => ?_
  obtain ⟨⟨a, b, c, d, e, ℓ, hℓ, p, win, r, hr, hp', hv⟩, tw, list⟩ := e
  obtain ⟨_, -, k, hk, -⟩ := id win
  have hp : p < n := ky.1 ▸ (List.getElem?_eq_some_iff.1 hk).1
  have gd := ky.2.2 ℓ r hr
  obtain ⟨o, ho, hh⟩ : ∃ o, r.opened = some o ∧ r.h = y.2.2.1.h := by
    unfold Run.vouch at hv
    split at hv
    next o _ ho _ => exact ⟨o, ho, congrArg Vouch.h (Option.some.inj hv)⟩
    · cases hv
  have key : (r.L.key r.i).isSome := by
    obtain ⟨-, -, places, mem⟩ := (gd.2.2 o ho).1
    have := places _ mem
    have := gd.1.2.2.2.2
    rw [Committee.key, if_neg (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  exact ⟨(p, rank r.L r.i), Finset.mem_product.2 ⟨Finset.mem_range.2 hp, rank_mem gd.1 key⟩, a, b, c, d, e, tw, win,
    if_pos (list ℓ r hr hh ▸ ⟨gd.1, r.i, key, rfl⟩), ℓ, hℓ, r, hr, hp', rfl, hv⟩
theorem grp_stays (J pick start) (x : Move P I) {d : Desk P I U} {g} (e : d.grp = some g) :
    Leaves (fun y => y.2.grp = some g) (host P I J pick start x d) := by
  by_cases c : Move.isOffer' x
  swap
  · exact (calm_host _ _ _ x c d).mono fun _ k => k.2.1.trans e
  cases x with
  | offer p L i =>
    refine (made_host _ _ _ p L i d).mono fun y ⟨_, k⟩ => ?_
    rw [e, if_neg fun c : some g = none ∧ _ => nomatch c.1] at k
    split_ifs at k
    exacts [k.2, k.2.2]
  | _ => exact c.elim
/-- A group whose rank is above `R` has no signature to use. -/
theorem shown_nil {R : ℕ} {𝒜 : Adversary P I} (h : Ranked R 𝒜) (n : ℕ) {g : ℕ × ℕ} (hg : ¬ g.2 ≤ R) (a : Rho × Mat) :
    Leaves (·.2.2 = []) ((toCoreU P I U n (some g) 0 𝒜).out a) := by
  refine Leaves.map _ (Plan.leaves_aside _ (Leaves.bind (P := fun y => y.2.grp = some g)
    (leaves_seq _ fun _ => leaves_seq _ fun _ => by exact rfl) fun y k => Leaves.bind ((served_leaves (h y.1) _ y.2).and
      (Leaves.serve (B := fun d : Desk P I U => d.grp = some g) _ (fun x _ e => grp_stays _ _ _ x e) _ _ k)) fun r c => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_))
  refine if_neg fun ⟨ok, j, key, e⟩ => hg ?_
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 key
  rw [c.2] at e
  exact (Option.some.inj e).trans_le ((rank_le_count hk).trans (c.1 ok k))
end Nilas.U
