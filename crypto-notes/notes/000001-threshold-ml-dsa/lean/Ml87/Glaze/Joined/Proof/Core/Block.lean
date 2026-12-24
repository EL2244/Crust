import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Joined.Proof.Core.RealStep
import Ml87.Glaze.Joined.Proof.Core.MidStep
-- A copy of `Glaze.Joined.Proof.Core.Block` at the constants of ML-DSA-87.
/-! # The views of a block, and the weights of the game and of the middle host on them -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder.Inter Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} (κ : T.Known) (k : Key) (ball : Dig → Out) (mk : T.Marks)

/-- The view of a block that has started. -/
abbrev Page (T : Test) := T.Blk T.View
/-- The call is allowed on the view. -/
def Page.Open (V : T.Page) (n : ℕ) (x : T.Act) : Prop := n < T.size V.1.team ∧ V.1.Allows n (V.2 n).toShot x
/-- The view when the block starts. -/
def Page.first (A : T.Team) (e : T.Entries) (ω : T.Toss) : T.Page := (⟨A, e, ω, False⟩, fun _ => T.fresh k ball A)
/-- Each attempt has a view that calls can reach, and one at most has released. -/
def Page.Ok (V : T.Page) : Prop := (∀ n, (V.2 n).Ok k ball V.1.team V.1.released) ∧ ∀ n m, (V.2 n).last ≠ none → (V.2 m).last ≠ none → n = m
/-- The replies that a call can have. -/
def Leaf : Option T.Page → T.Call → Type
  | none, .start .. => T.Toss
  | some V, .act _ n x => {s : x.Sample // V.Open n x ∧ (V.2 n).Legal V.1.team x s} ⊕ PLift (¬ V.Open n x)
  | _, _ => Unit
def leafReply : (z : Option T.Page) → (x : T.Call) → Leaf z x → T.Full x.Reply
  | _, .key, _ => T.bareFull k.pub
  | none, .start .., ω => T.bareFull (some ω)
  | some _, .start .., _ => T.bareFull none
  | none, .act .., _ => T.bareFull none
  | some V, .act _ n x, .inl s => (V.2 n).reply k V.1.team x s.1
  | some _, .act .., .inr _ => T.bareFull none
def leafMove : (z : Option T.Page) → (x : T.Call) → Leaf z x → Option T.Page
  | z, .key, _ => z
  | none, .start _ A e, ω => some (Page.first k ball A e ω)
  | some V, .start .., _ => some V
  | none, .act .., _ => none
  | some V, .act _ n x, .inl s => some (V.1.after x, update V.2 n ((V.2 n).move k ball V.1.team x s.1))
  | some V, .act .., .inr _ => some V
variable (T) in
abbrev tree : Tree T.Call fun x => T.Full x.Reply where
  Z := Option T.Page
  Ok z := ∀ V, z = some V → V.Ok k ball
  I := Leaf
  reply := leafReply k
  move := leafMove k ball
  inj := by
    rintro (_ | V) (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩)
    · exact fun _ _ _ => rfl
    · exact fun ω ω' h => Option.some.inj (congrArg (·.1.1) h)
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · rintro (s | s) (s' | s') h
      · exact congrArg _ (Subtype.ext (View.reply_injective x h))
      · exact (s'.down s.2.1).elim
      · exact (s.down s'.2.1).elim
      · exact congrArg _ (Subsingleton.elim ..)
  keep := by
    rintro (_ | V) (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩) i h
    · exact h
    · rintro _ ⟨⟩
      exact ⟨fun _ => View.ok_fresh _, fun _ _ a => absurd rfl a⟩
    · exact h
    · exact h
    · exact h
    obtain s | s := i
    swap; · exact h
    rintro _ ⟨⟩
    obtain ⟨ok, one⟩ := h V rfl
    refine ⟨fun m => ?_, fun m m' a a' => ?_⟩
    · by_cases e : m = n
      · subst e; simp only [update_self]; exact (ok m).move s.2.1.2 s.1 s.2.2
      · simp only [update_of_ne e]; exact (ok m).mono Or.inl
    · have old (j) (e : j ≠ n) (c : (update V.2 n ((V.2 n).move k ball V.1.team x s.1) j).last ≠ none) : (V.2 j).last ≠ none := by rwa [update_of_ne e] at c
      have new (j) (e : j ≠ n) (c : (V.2 j).last ≠ none) (d : (update V.2 n ((V.2 n).move k ball V.1.team x s.1) n).last ≠ none) : False := by
        rw [update_self] at d
        have r := ((ok j).last c).1
        have l := (ok n).last_none s.2.1.2
        cases x
        case release π => exact s.2.1.2.1 r
        all_goals exact d l
      by_cases e : m = n <;> by_cases e' : m' = n
      · rw [e, e']
      · exact (new m' e' (old m' e' a') (e ▸ a)).elim
      · exact (new m e (old m e a) (e' ▸ a')).elim
      · exact one m m' (old m e a) (old m' e' a')
/-- The weights of one attempt of a block in the game. -/
abbrev Page.realAt (V : T.Page) (n : ℕ) : Weigh T.Slot := (V.2 n).real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n)
/-- The weights of a block in the game: the toss, and the attempts side by side. -/
def realB : Option T.Page → Weigh (Option (T.Blk T.Slot))
  | none => fun g => g none
  | some V => fun g => T.toss V.1.team V.1.tossed * prodF (fun n : Fin (T.size V.1.team) => V.realAt κ k mk n) fun z => g (some (V.1, pad {} z))
/-- The mass of the toss and of the planned values. -/
def Head.tilt (p : T.Head) (z : Fin (T.size p.team) → T.Plan) : ℝ≥0∞ := T.tilted p.team p.entries (fun n => (z n).pick.map (·.2)) (p.tossed, fun n => (z n).v)
/-- The weights of a block in the middle host. -/
def midB : Option T.Page → Weigh (Option (T.Blk T.Plan))
  | none => fun g => g none
  | some V => fun g => prodF (fun n : Fin (T.size V.1.team) => (V.2 n).mid κ k V.1.team) fun z => V.1.tilt z * g (some (V.1, pad {} z))
variable {κ k ball mk}
instance : Nonempty T.Slot := ⟨{}⟩
instance : Nonempty T.Plan := ⟨{}⟩
theorem realB_eq (V : T.Page) (g) : realB κ k mk (some V) g =
    T.toss V.1.team V.1.tossed * prodF (fun n : Fin (T.size V.1.team) => V.realAt κ k mk n) fun z => g (some (V.1, pad {} z)) := rfl
theorem midB_eq (V : T.Page) (g) : midB κ k (some V) g =
    prodF (fun n : Fin (T.size V.1.team) => (V.2 n).mid κ k V.1.team) fun z => V.1.tilt z * g (some (V.1, pad {} z)) := rfl
theorem pad_lt {σ : Type} {K : ℕ} (d : σ) (z : Fin K → σ) (n : Fin K) : pad d z n = z n := dif_pos n.2
theorem pad_update {σ : Type} {K : ℕ} (d : σ) (z : Fin K → σ) (n : Fin K) (t : σ) : pad d (update z n t) = update (pad d z) n t := by
  funext m
  by_cases e : m = n
  · rw [e, update_self, pad_lt, update_self]
  · rw [update_of_ne e, pad, pad]
    split_ifs with h
    · rw [update_of_ne fun c => e (congrArg Fin.val c)]
    · rfl
theorem pad_const {σ : Type} {K : ℕ} (d : σ) : pad d (fun _ : Fin K => d) = fun _ => d := funext fun _ => dite_eq_ite.trans (ite_self _)
/-- A family over the attempts, after a change at one of them. -/
theorem family_update {α β : Type} {K : ℕ} (f : ℕ → α → β) (v : ℕ → α) (n : Fin K) (w : α) :
    (fun j : Fin K => f j (update v n w j)) = update (fun j : Fin K => f j (v j)) n (f n w) := by
  funext j
  by_cases e : j = n
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne fun c => e (Fin.ext c)]
/-- The sum over the moves of one factor of a product. -/
theorem prod_after {σ I : Type} {K : ℕ} {P : Fin K → σ → Prop} {Λ : Fin K → Weigh σ} (S : ∀ n, Sums (P n) (Λ n)) (n : Fin K) (d : σ) (c : I → Prop) {P' : I → σ → Prop}
    {Λ' : I → Weigh σ} (S' : ∀ i, Sums (P' i) (Λ' i)) (H : I → (Fin K → σ) → ℝ≥0∞) :
    ∑' i, (if c i then prodF (update Λ n (Λ' i)) (H i) else 0) =
      prodF (update Λ n fun φ => φ d) fun z => ∑' i, if c i then Λ' i fun t => H i (update z n t) else 0 := by
  have all {Λ₀ : Weigh σ} (S₀ : Sums (fun _ => True) Λ₀) (j) : Sums (fun _ => True) (update Λ n Λ₀ j) := by
    by_cases e : j = n
    · rwa [e, update_self]
    · rw [update_of_ne e]; exact (S j).imp fun _ _ => trivial
  have S₀ := prodF_sums (all (Sums.point (s := d) trivial))
  rw [S₀.tsum]
  refine tsum_congr fun i => ?_
  split_ifs
  · rw [prodF_split (all ((S' i).imp fun _ _ => trivial)) n d, update_idem, update_self]
  · exact S₀.zero.symm
theorem rest_sums {σ : Type} {K : ℕ} {P : Fin K → σ → Prop} {Λ : Fin K → Weigh σ} (S : ∀ n, Sums (P n) (Λ n)) (n : Fin K) (d : σ) :
    Sums (fun _ => True) (prodF (update Λ n fun φ => φ d)) := by
  refine (prodF_sums (P := fun _ _ => True) fun j => ?_).imp fun _ _ => trivial
  by_cases e : j = n
  · rw [e, update_self]; exact .point trivial
  · rw [update_of_ne e]; exact (S j).imp fun _ _ => trivial
/-- The states of a block with the view `V`. -/
def Page.Holds {σ : Type} (shot : σ → T.Shot) (d : σ) (V : T.Page) (s : Option (T.Blk σ)) : Prop :=
  ∃ z : Fin (T.size V.1.team) → σ, (∀ n, shot (z n) = (V.2 n).toShot) ∧ s = some (V.1, pad d z)
theorem real_holds (V : T.Page) : Sums (V.Holds (·.toShot) {}) (realB κ k mk (some V)) := by
  have := ((prodF_sums fun n : Fin (T.size V.1.team) => (V.2 n).real_sums κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n)).map (P' := V.Holds (·.toShot) {}) (fun _ => 1)
    (fun z => some (V.1, pad {} z)) fun z h => ⟨z, h, rfl⟩).smul (T.toss V.1.team V.1.tossed)
  simp only [one_mul] at this
  exact this
theorem mid_holds (V : T.Page) : Sums (V.Holds (·.toShot) {}) (midB κ k (some V)) :=
  (prodF_sums fun n : Fin (T.size V.1.team) => (V.2 n).mid_sums κ k V.1.team).map _ (fun z => some (V.1, pad {} z)) fun z h => ⟨z, h, rfl⟩
section Unit
variable {σ : Type} {F : Type → Type} {pub : Public} {shot : σ → T.Shot} {bare : {α : Type} → α → F α} {start : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ))}
  {run : T.Head → ℕ → (x : T.Act) → σ → PMF (F (Option x.Ans) × σ)} {d : σ} {V : T.Page} {b : ℕ} {x : T.Act}
theorem unit_start (A e) (G) : mean (T.unit pub shot bare start run (.start b A e) none) G =
    mean (start A e) fun r => G (bare (some r.1), some (⟨A, e, r.1, False⟩, r.2)) := by rw [unit, mean_map]
theorem unit_shut {n} (h : ¬ V.Open n x) {s} (hs : V.Holds shot d s) : T.unit pub shot bare start run (.act b n x) s = pure (bare none, s) := by
  obtain ⟨z, e, rfl⟩ := hs
  refine if_neg fun c => h ⟨c.1, ?_⟩
  have : V.1.Allows n (shot (pad d z n)) x := c.2
  rwa [show pad d z n = z ⟨n, c.1⟩ from dif_pos c.1, e] at this
theorem unit_open {n : Fin (T.size V.1.team)} (h : V.Open n x) {z : Fin (T.size V.1.team) → σ} (e : shot (z n) = (V.2 n).toShot) (G) :
    mean (T.unit pub shot bare start run (.act b n x) (some (V.1, pad d z))) G = mean (run V.1 n x (z n)) fun y => G (y.1, some (V.1.after x, pad d (update z n y.2))) := by
  rw [unit, if_pos ⟨h.1, by dsimp only; rw [pad_lt, e]; exact h.2⟩, mean_map]
  simp only [pad_update, pad_lt]
end Unit
theorem after_open {V : T.Page} {b n x} (h : V.Open n x) (F) : (T.tree k ball).after (some V) (.act b n x) F =
    (V.2 n).after k ball V.1.team x fun r w => F r (some (V.1.after x, update V.2 n w)) := by
  refine ((Sum.inl_injective.tsum_eq (f := fun i : Leaf (some V) (.act b n x) => F (leafReply k _ _ i) (leafMove k ball _ _ i)) ?_).symm.trans ?_)
  · rintro (s | s) _
    exacts [⟨s, rfl⟩, (s.down h).elim]
  · refine (tsum_subtype {s | V.Open n x ∧ (V.2 n).Legal V.1.team x s} fun s =>
      F ((V.2 n).reply k V.1.team x s) (some (V.1.after x, update V.2 n ((V.2 n).move k ball V.1.team x s)))).trans (tsum_congr fun s => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq, h, true_and]
theorem after_shut {V : T.Page} {b n x} (h : ¬ V.Open n x) (F) : (T.tree k ball).after (some V) (.act b n x) F = F (T.bareFull none) (some V) :=
  tsum_eq_single (L := .unconditional (Leaf (some V) (.act b n x))) (.inr ⟨h⟩) fun | .inl s, _ => (h s.2.1).elim | .inr _, e => (e rfl).elim
theorem tsum_one (f : Unit → ℝ≥0∞) : ∑' i, f i = f () := (tsum_fintype _).trans (Fintype.sum_unique _)
theorem after_start (b A e) (F) : (T.tree k ball).after none (.start b A e) F = ∑' ω, F (T.bareFull (some ω)) (some (Page.first k ball A e ω)) := rfl
theorem after_key (z) (F) : (T.tree k ball).after z .key F = F (T.bareFull k.pub) z := by cases z <;> exact tsum_one _
theorem after_again (V b A e) (F) : (T.tree k ball).after (some V) (.start b A e) F = F (T.bareFull none) (some V) := tsum_one _
theorem after_early (b n x) (F) : (T.tree k ball).after none (.act b n x) F = F (T.bareFull none) none := tsum_one _
theorem real_steps : (T.tree k ball).Steps (T.realUnit κ k ball mk) (realB κ k mk) := by
  refine ⟨fun | none => .point trivial | some V => (real_holds V).imp fun _ _ => trivial, ?_⟩
  rintro z (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩) G ok
  · rw [after_key]; exact congrArg _ (funext fun s => mean_pure' ..)
  · obtain _ | V := z
    · rw [after_start]
      refine (unit_start ..).trans ?_
      rw [mean_map]
      refine tsum_congr fun ω => congrArg _ ?_
      refine Eq.trans ?_ (congrArg (prodF · _) (funext fun n => funext fun g => (View.real_fresh A g).symm))
      refine Eq.trans ?_ (prodF_point (ι := Fin (T.size A)) (fun _ => ({} : T.Slot)) _).symm
      exact congrArg (fun f => G (T.bareFull (some ω), some (⟨A, e, ω, False⟩, f))) (pad_const _).symm
    · rw [after_again]
      exact (real_holds V).congr fun s ⟨_, _, e⟩ => e ▸ mean_pure' ..
  obtain _ | V := z
  · rw [after_early]; exact mean_pure' ..
  by_cases h : V.Open n x
  swap
  · rw [after_shut h]
    exact (real_holds V).congr fun s hs => by rw [realUnit, unit_shut h hs, mean_pure']
  obtain ⟨n, rfl⟩ : ∃ m : Fin (T.size V.1.team), m.val = n := ⟨⟨n, h.1⟩, rfl⟩
  have S := fun n : Fin (T.size V.1.team) => (V.2 n).real_sums κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n)
  rw [after_open h]
  refine Eq.trans ?_ (View.after_mul x (T.toss V.1.team V.1.tossed) fun r w => prodF (update (fun j : Fin (T.size V.1.team) => V.realAt κ k mk j) n
    (w.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n))) fun z => G (r, some (V.1.after x, pad {} z))).symm |>.trans
    (congrArg _ (funext₂ fun r w => congrArg _ (congrArg (prodF · _) (family_update (fun j (v : T.View) => v.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed j)) V.2 n w).symm)))
  refine congrArg (T.toss V.1.team V.1.tossed * ·) (((prodF_sums S).congr fun z hz => unit_open h (hz n) G).trans ?_)
  rw [View.after, prod_after S n {} _ fun _ => View.real_sums .., prodF_split S n {}]
  refine congrArg _ (funext fun z => ?_)
  simp only [update_self, update_idem]
  exact View.real_step ((ok V rfl).1 n) h.2 fun y => G (y.1, some (V.1.after x, pad {} (update z n y.2)))
theorem tilt_keeps (p : T.Head) (z : Fin (T.size p.team) → T.Plan) (n) {s t : T.Plan} (e : t.pick = s.pick ∧ t.v = s.v) : p.tilt (update z n t) = p.tilt (update z n s) := by
  simp only [Head.tilt, apply_update (fun _ (y : T.Plan) => y.pick.map (·.2)), apply_update (fun _ (y : T.Plan) => y.v), e.1, e.2]
theorem mid_blank (A) (π : PMF Picks) {K : ℕ} (G) : prodF (fun _ : Fin K => View.mid κ k A { plan := π }) G =
    mean (each K fun _ => π) fun q => ∑' v : Fin K → ℤ, G fun n => { pick := (q n).1, values := (q n).2, v := v n } := by
  refine (prodF_eq (H := Picks × ℤ) (fun _ q => π q.1) (fun _ q => ({ pick := q.1.1, values := q.1.2, v := q.2 } : T.Plan))
    (fun n φ => tsum_congr fun q => by simp [View.flat, View.values, View.nonces, View.ahead, View.planned, ind]) _).trans ?_
  rw [← (Equiv.arrowProdEquivProdArrow _ (fun _ => Picks) fun _ => ℤ).symm.tsum_eq, ENNReal.tsum_prod', mean]
  refine tsum_congr fun q => ?_
  rw [each_apply, ← ENNReal.tsum_mul_left]
  rfl
theorem mid_first (A e ω) (g) : midB κ k (some (Page.first k ball A e ω)) g = mean (each (T.size A) fun _ => T.picks k ball A) fun q => ∑' v : Fin (T.size A) → ℤ,
    T.tilted A e (fun n => (q n).1.map (·.2)) (ω, v) * g (some (⟨A, e, ω, False⟩, pad {} fun n => ({ pick := (q n).1, values := (q n).2, v := v n } : T.Plan))) :=
  mid_blank A (T.picks k ball A) _
theorem mid_covers : (T.tree k ball).Covers (T.midUnit κ k ball) (midB κ k) := by
  refine ⟨fun | none => .point trivial | some V => (mid_holds V).imp fun _ _ => trivial, ?_⟩
  rintro z (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩) G ok
  · rw [after_key]; exact (congrArg _ (funext fun s => mean_pure' ..)).ge
  · obtain _ | V := z
    · rw [after_start]
      refine le_of_le_of_eq ?_ (unit_start ..).symm
      rw [fixed_planning, mean_bind]
      simp only [mid_first, mean_map]
      simp only [mean, ← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_comm.trans (tsum_congr fun q => ?_)).le
      rw [ENNReal.tsum_prod']; rfl
    · rw [after_again]
      exact ((mid_holds V).congr fun s ⟨_, _, e⟩ => e ▸ mean_pure' ..).ge
  obtain _ | V := z
  · rw [after_early]; exact (Eq.ge (mean_pure' ..))
  by_cases h : V.Open n x
  swap
  · rw [after_shut h]
    exact ((mid_holds V).congr fun s hs => by rw [midUnit, unit_shut h hs, mean_pure']).ge
  obtain ⟨n, rfl⟩ : ∃ m : Fin (T.size V.1.team), m.val = n := ⟨⟨n, h.1⟩, rfl⟩
  have S := fun n : Fin (T.size V.1.team) => (V.2 n).mid_sums κ k V.1.team
  rw [after_open h]
  refine (congrArg _ (funext₂ fun r w => congrArg (prodF · fun z => V.1.tilt z * G (r, some (V.1.after x, pad {} z)))
    (family_update (fun _ (v : T.View) => v.mid κ k V.1.team) V.2 n w))).trans_le ?_
  rw [View.after, prod_after S n {} _ fun _ => View.mid_sums .., midB_eq, midUnit, (prodF_sums S).congr fun z hz => congrArg (V.1.tilt z * ·) (unit_open h (hz n) G), prodF_split S n {}]
  refine (rest_sums S n {}).mono fun z _ => ?_
  simp only [update_self, update_idem]
  refine (View.mid_step ((ok V rfl).1 n) h.2 fun y => V.1.tilt (update z n y.2) * G (y.1, some (V.1.after x, pad {} (update z n y.2)))).trans ((S n).mono fun s _ => ?_)
  rw [← mean_mul]
  exact mean_mono _ fun y hy => by rw [tilt_keeps V.1 z n (View.mid_keeps hy)]

/-! ## Sums over the attempts -/
variable (κ k mk) in
/-- A potential for each attempt, beside the masses of the others. -/
def Page.spread (φ : ℕ → T.View → ℝ≥0∞) (V : T.Page) : ℝ≥0∞ :=
  T.toss V.1.team V.1.tossed * ∑ n : Fin (T.size V.1.team), (∏ j ∈ univ.erase n, V.realAt κ k mk j fun _ => 1) * φ n (V.2 n)
theorem spread_update (V : T.Page) (n : Fin (T.size V.1.team)) (x : T.Act) (φ : ℕ → T.View → ℝ≥0∞) (w : T.View) :
    Page.spread κ k mk φ (V.1.after x, update V.2 n w) = T.toss V.1.team V.1.tossed * ((∏ j ∈ univ.erase n, V.realAt κ k mk j fun _ => 1) * φ n w +
      (∑ m ∈ univ.erase n, (∏ j ∈ (univ.erase m).erase n, V.realAt κ k mk j fun _ => 1) * φ m (V.2 m)) *
        w.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n) fun _ => 1) := by
  have other (j : Fin (T.size V.1.team)) (e : j ≠ n) : update V.2 n w j = V.2 j := update_of_ne (fun c => e (Fin.ext c)) ..
  refine congrArg (T.toss V.1.team V.1.tossed * ·) ?_
  show ∑ m : Fin (T.size V.1.team), (∏ j ∈ univ.erase m, (update V.2 n w j).real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed j) fun _ => 1) * φ m (update V.2 n w m) = _
  rw [← add_sum_erase _ _ (mem_univ n), update_self, sum_mul]
  refine congrArg₂ _ (congrArg (· * _) (prod_congr rfl fun j hj => by rw [other j (ne_of_mem_erase hj)])) (sum_congr rfl fun m hm => ?_)
  have ne := ne_of_mem_erase hm
  rw [other m ne, ← mul_prod_erase _ _ (mem_erase.2 ⟨ne.symm, mem_univ n⟩), update_self, prod_congr rfl fun j hj => by rw [other j (ne_of_mem_erase hj)]]
  ring
theorem spread_at (V : T.Page) (n : Fin (T.size V.1.team)) (φ : ℕ → T.View → ℝ≥0∞) :
    V.spread κ k mk φ = T.toss V.1.team V.1.tossed * ((∏ j ∈ univ.erase n, V.realAt κ k mk j fun _ => 1) * φ n (V.2 n) +
      (∑ m ∈ univ.erase n, (∏ j ∈ (univ.erase m).erase n, V.realAt κ k mk j fun _ => 1) * φ m (V.2 m)) * V.realAt κ k mk n fun _ => 1) := by
  have := spread_update (κ := κ) (k := k) (mk := mk) V n (.score (T.watched V.1.team) 0) φ (V.2 n)
  rw [update_eq_self] at this
  exact this
theorem after_add (v : T.View) (A x) (F G : Act.Full x → T.View → ℝ≥0∞) :
    v.after k ball A x (fun r w => F r w + G r w) = v.after k ball A x F + v.after k ball A x G := by
  simp only [View.after, ← ENNReal.tsum_add]
  exact tsum_congr fun s => by split_ifs <;> simp
/-- A call keeps the mass of an attempt. -/
theorem mass_keeps {V : T.Page} (ok : V.Ok k ball) {n x} (h : V.Open n x) :
    (V.2 n).after k ball V.1.team x (fun _ w => w.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n) fun _ => 1) = V.realAt κ k mk n fun _ => 1 := by
  have := View.real_step (κ := κ) (mk := mk V.1.team V.1.entries V.1.tossed n) (ok.1 n) h.2 fun _ => 1
  simp only [mean_const] at this
  exact this.symm
/-- If the potential of the called attempt falls, so does the sum. -/
theorem spread_fall {V : T.Page} (ok : V.Ok k ball) {n x} (h : V.Open n x) (φ : ℕ → T.View → ℝ≥0∞)
    (fall : (V.2 n).after k ball V.1.team x (fun _ => φ n) ≤ φ n (V.2 n)) :
    (V.2 n).after k ball V.1.team x (fun _ w => Page.spread κ k mk φ (V.1.after x, update V.2 n w)) ≤ V.spread κ k mk φ := by
  obtain ⟨n, rfl⟩ : ∃ m : Fin (T.size V.1.team), m.val = n := ⟨⟨n, h.1⟩, rfl⟩
  simp only [spread_update, View.after_mul, after_add]
  rw [mass_keeps ok h, spread_at V n]
  gcongr
/-- The mass of a block after a call on one attempt. -/
theorem realB_update (V : T.Page) (n : Fin (T.size V.1.team)) (x : T.Act) (w : T.View) :
    realB κ k mk (some (V.1.after x, update V.2 n w)) (fun _ => 1) = T.toss V.1.team V.1.tossed *
      ((∏ j ∈ univ.erase n, V.realAt κ k mk j fun _ => 1) * w.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n) fun _ => 1) := by
  have S (V : T.Page) := fun n : Fin (T.size V.1.team) => (V.2 n).real_sums κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n)
  have := prodF_prod (S (V.1.after x, update V.2 n w)) fun _ _ => 1
  simp only [prod_const_one] at this
  refine congrArg (T.toss V.1.team V.1.tossed * ·) (this.trans ?_)
  show ∏ j : Fin (T.size V.1.team), (update V.2 n w j).real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed j) (fun _ => 1) = _
  rw [← prod_erase_mul _ _ (mem_univ n), update_self, prod_congr rfl fun j hj => by rw [update_of_ne fun c => ne_of_mem_erase hj (Fin.ext c)]]
/-- An event on some attempt. -/
theorem realB_some (V : T.Page) (E : T.Head → ℕ → T.Slot → Prop) (none : ∀ n, ¬ E V.1 n {}) :
    realB κ k mk (some V) (fun s => ind (∃ p z n, s = some (p, z) ∧ E p n (z n))) ≤ V.spread κ k mk fun n v =>
      v.real κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n) fun s => ind (E V.1 n s) := by
  have S := fun n : Fin (T.size V.1.team) => (V.2 n).real_sums κ k V.1.team (mk V.1.team V.1.entries V.1.tossed n)
  refine mul_le_mul_right (((prodF_sums S).mono (g' := fun z => ∑ n : Fin (T.size V.1.team), ∏ j, if j = n then ind (E V.1 n (z j)) else 1) fun z _ => ?_).trans_eq ?_) _
  · by_cases c : ∃ p y n, some (V.1, pad {} z) = some (p, y) ∧ E p n (y n)
    · obtain ⟨p, y, n, ⟨⟩, c⟩ := c
      have l : n < T.size V.1.team := by_contra fun l => none n (by rwa [pad, dif_neg l] at c)
      refine (ind_le_one _).trans (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (mem_univ ⟨n, l⟩)))
      rw [prod_ite_eq', if_pos (mem_univ _), ind_pos (by rwa [pad, dif_pos l] at c)]
    · exact (ind_neg c).trans_le zero_le
  · rw [(prodF_sums S).sum]
    refine sum_congr rfl fun n _ => ?_
    rw [prodF_prod S fun j s => if j = n then ind (E V.1 n s) else 1, ← prod_erase_mul _ _ (mem_univ n)]
    simp only [if_true]
    exact congrArg (· * _) (prod_congr rfl fun j hj => by simp only [if_neg (ne_of_mem_erase hj)])
theorem spread_first (A e ω) (φ : ℕ → T.View → ℝ≥0∞) :
    (Page.first k ball A e ω).spread κ k mk φ = T.toss A ω * ∑ n : Fin (T.size A), φ n (T.fresh k ball A) := by
  simp only [Page.spread, Page.realAt, Page.first, View.real_fresh, prod_const_one, one_mul]
  rfl

/-! ## From the start of a block -/
variable {σ : Type} {F : Type → Type} {pub : Public} {shot : σ → T.Shot} {bare : {α : Type} → α → F α} {start : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ))}
  {run : T.Head → ℕ → (x : T.Act) → σ → PMF (F (Option x.Ans) × σ)}
/-- A block keeps its size. -/
theorem started_stays {α : Type} (u : Prog T.Call (fun x => F x.Reply) α) (z : T.Blk σ) :
    mean (lawWith (T.unit pub shot bare start run) u (some z)) (fun r => started r.2) = T.size z.1.team := by
  refine (mean_congr _ fun r hr => ?_).trans (mean_const ..)
  refine lawWith_inv (Inv := fun s => started s = T.size z.1.team ∧ s ≠ none) (fun x s hs r hr => ?_) u ⟨rfl, Option.some_ne_none _⟩ r hr |>.1
  obtain _ | y := s
  · exact (hs.2 rfl).elim
  cases x with
  | key => rwa [(PMF.mem_support_pure_iff ..).1 hr]
  | start => rwa [(PMF.mem_support_pure_iff ..).1 hr]
  | act b n x =>
    rw [unit] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨hs.1, Option.some_ne_none _⟩
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
/-- A quantity `X` of a run that is zero until the block starts, and then at most `ε` for each attempt. -/
theorem from_start {ε : ℝ≥0∞} (X : Prog T.Call (fun x => F x.Reply) Unit → Option (T.Blk σ) → ℝ≥0∞) (ret : ∀ a, X (.ret a) none = 0)
    (draw : ∀ (β : Type) (l : PMF β) f, X (.draw l f) none = mean l fun b => X (f b) none) (key : ∀ f, X (.ask .key f) none = X (f (bare pub)) none)
    (act : ∀ b n x f, X (.ask (.act b n x) f) none = X (f (bare none)) none) (first : ∀ b A e f, X (.ask (.start b A e) f) none ≤ T.size A * ε)
    (u : Prog T.Call (fun x => F x.Reply) Unit) : X u none ≤ ε * mean (lawWith (T.unit pub shot bare start run) u none) fun r => started r.2 := by
  induction u with
  | ret a => exact (ret a).trans_le zero_le
  | draw l f ih => rw [draw, lawWith, mean_bind, ← mean_mul]; exact mean_mono _ fun b _ => ih b
  | ask x f ih =>
    rw [lawWith, mean_bind]
    cases x with
    | key => rw [key, unit, mean_pure']; exact ih _
    | act b n x => rw [act, unit, mean_pure']; exact ih _
    | start b A e =>
      rw [unit, mean_map]
      simp only [started_stays, mean_const]
      exact (first ..).trans_eq (mul_comm ..)
end Glaze.Game.Joined.Test
