import Rime.Proof.Functions
import Rime.Proof.OpenSessions.RenewOffer
noncomputable section
namespace Rime.Sess.Renew
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {K : Kept ℓ W}

theorem mean_ite0 (p : PMF α) (c : Prop) [Decidable c] (F : α → ℝ≥0∞) :
    mean p (fun x => if c then F x else 0) = if c then mean p F else 0 := by split <;> simp
theorem xorPair_invol (m : Key × Dig) : Involutive (xorPair · m) := fun x => by simp [xorPair]
abbrev dvOf : Strings → Option Pair := gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1)
theorem mean_dv (J : Pair → ℝ≥0∞) : mean (unif Strings) (fun s => if (dvOf s).isSome then J ((dvOf s).getD 0) else 0) =
    rate ((unif Strings).map dvOf) (·.isSome) * mean dvLaw J := by
  rw [dvLaw, sampLaw, mean_map, ← mean_given, mean_map]
  exact congrArg _ (funext fun s => by congr)
variable (W) in
def Pass (P : Place) (p : Index ℓ → Key × Dig) (s : Strings) : Prop := (∀ j, (nonceOf (W := W) P (p j)).isSome) ∧ (dvOf s).isSome
variable (P : Place) (mask : Index ℓ → Key × Dig)
def masked (z : Rest ℓ) (j : Index ℓ) : Key × Dig := xorPair (z j).1 (mask j)
theorem given_pass : ∃ c, ∀ J : (Index ℓ → Key × Dig) → Late ℓ → ℝ≥0∞,
    (mean (unif (Rest ℓ)) fun z => mean (unif Strings) fun s => mean (unif (Fin 160 → B 8)) fun r =>
      if Pass W P (masked mask z) s then J (masked mask z) (fun j => (z j).2, r, (dvOf s).getD 0) else 0) =
    c * mean (pairsLaw W P) fun p => mean (lateLaw ℓ) (J p) := by
  refine ⟨rate (unif (Key × Dig)) (fun x => (nonceOf (W := W) P x).isSome) ^ (ℓ.K + 4) *
    rate ((unif Strings).map dvOf) (·.isSome), fun J => ?_⟩
  rw [mean_unif_pi]
  refine (mean_unif_invol (fun j x => xorPair x (mask j)) (fun j => xorPair_invol _) fun p => mean (unif (Index ℓ → B 8)) fun u =>
    mean (unif Strings) fun s => mean (unif (Fin 160 → B 8)) fun r =>
      if Pass W P p s then J p (u, r, (dvOf s).getD 0) else 0).trans ?_
  rw [mul_assoc, ← mean_mul, ← each_unif, pairsLaw]
  unfold pairLaw
  rw [← mean_each_given]
  refine congrArg _ (funext fun p => ?_)
  by_cases h : ∀ j, (nonceOf (W := W) P (p j)).isSome = true
  · rw [if_pos h]
    simp only [Pass, h, implies_true, true_and, mean_ite0, lateLaw, mean_bind, mean_map]
    rw [← mean_mul]
    refine congrArg _ (funext fun u => ?_)
    rw [mean_comm (unif (Fin 160 → B 8)) dvLaw, ← mean_dv]
  · rw [if_neg h]; simp only [Pass, h, false_and, if_false, mean_const]
variable (W) in
def side (w : (Index ℓ → Key × Dig) → Wraps ℓ) (N : ℝ≥0∞)
    (G : (Index ℓ → Key × Dig) → Late ℓ → Seed → Key → Dig → Wraps ℓ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rest ℓ)) fun z => mean (unif Coins) fun c => if Pass W P (masked mask z) c.1 then
    mean (unif (Dig × Wraps ℓ)) fun v => G (masked mask z) (fun j => (z j).2, c.2.2.2, (dvOf c.1).getD 0) c.2.1 c.2.2.1 v.1
      (w (masked mask z) + v.2) else N
theorem pass_again (w : (Index ℓ → Key × Dig) → Wraps ℓ) (N : ℝ≥0∞)
    (G : (Index ℓ → Key × Dig) → Late ℓ → Seed → Key → Dig → Wraps ℓ → ℝ≥0∞) : side W P mask w N G =
    side W P mask w N fun _ _ sd rnd cm sw => mean (pairsLaw W P) fun p => mean (lateLaw ℓ) fun z => G p z sd rnd cm sw := by
  obtain ⟨c, hc⟩ := given_pass (W := W) P mask
  have e G : side W P mask w N G = (mean (unif Seed) fun sd => mean (unif Key) fun rnd => mean (unif (Dig × Wraps ℓ)) fun v =>
      c * mean (pairsLaw W P) fun p => mean (lateLaw ℓ) fun z => G p z sd rnd v.1 v.2) +
      mean (unif (Rest ℓ)) fun z => mean (unif Coins) fun c => if Pass W P (masked mask z) c.1 then 0 else N := by
    have s (c : Prop) [Decidable c] (x y : ℝ≥0∞) : (if c then x else y) = (if c then x else 0) + if c then 0 else y := by
      split <;> simp
    have t (u : Wraps ℓ) (F : Dig → Wraps ℓ → ℝ≥0∞) : mean (unif (Dig × Wraps ℓ)) (fun v => F v.1 (u + v.2)) =
        mean (unif (Dig × Wraps ℓ)) fun v => F v.1 v.2 :=
      mean_unif_equiv ((Equiv.refl Dig).prodCongr (Equiv.addLeft u)) fun v => F v.1 v.2
    simp only [side, ← hc]
    refine (congrArg _ (funext fun z => (congrArg _ (funext fun c => s ..)).trans (mean_add ..))).trans ((mean_add ..).trans ?_)
    refine congrArg₂ (· + ·) ?_ rfl
    simp only [t, ← mean_ite0 (unif (Dig × Wraps ℓ)), mean_unif_prod (α := Strings), mean_unif_prod (α := Seed), mean_unif_prod (α := Key) (β := Fin 160 → B 8)]
    simp only [mean_comm (unif (Fin 160 → B 8)) (unif (Dig × Wraps ℓ)), mean_comm (unif Strings) (unif Seed), mean_comm (unif Strings) (unif Key),
      mean_comm (unif Strings) (unif (Dig × Wraps ℓ)), mean_comm (unif (Rest ℓ)) (unif Seed), mean_comm (unif (Rest ℓ)) (unif Key),
      mean_comm (unif (Rest ℓ)) (unif (Dig × Wraps ℓ))]
  rw [e, e]; simp only [mean_const]
variable {C' : PieceSet (setting ℓ W)} (m : Sim ℓ W V) (grp : Group (setting ℓ W)) (a : Share (setting ℓ W))
def highs (A : Mat) (p : Index ℓ → Key × Dig) (j : Index ℓ) : High := encodeHigh (image A ((nonceOf (W := W) P (p j)).getD 0))
theorem ev_commit (o : Off ℓ) (z : Rest ℓ) (salt : Key) (S : Set ℓ W) (F : Option (Tok ℓ W) × Kept ℓ W → ℝ≥0∞) :
    let P := placeOf ℓ a.i S.1
    ev g (commit m C' grp a (fill o z) salt S) K F = ev g (look m (.tau grp.gid a.i o.u salt S)) K fun r =>
      ev g (each (M := M ℓ W V) _ fun k => ask m (.nonce r.1 k)) r.2 fun y => mean (fixed g (m.coins a.i r.1)) fun c =>
        if Pass W P (masked y.1 z) c.1 then ev g (if Hidden C' a.i S then m.close (.cm grp.gid a.i S) c.2.1 y.2.next
          else look m (.cm grp.gid a.i S c.2.1)) { y.2 with next := y.2.next + 1 } fun v =>
          F (some ⟨fill o z, S, y.1, masked y.1 z, fun j => (nonceOf (W := W) P (masked y.1 z j)).getD 0,
            highs (W := W) P grp.A (masked y.1 z), (dvOf c.1).getD 0, c.2.2.1, c.2.2.2, c.2.1, y.2.next, v.1.1,
            (fun j => (highs (W := W) P grp.A (masked y.1 z) j).wrap) + v.1.2, 0⟩, v.2)
        else F (none, y.2) := by
  intro P
  unfold commit
  simp only [ev_bind, ev_up]
  refine congrArg _ (funext fun r => congrArg _ (funext fun y => congrArg _ (funext fun ⟨s, sd, rnd, co⟩ => ?_)))
  refine (ev_ite ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ev_pure ..)
  rw [ev_bind, ev_number]
  by_cases h : Hidden C' a.i S <;> simp only [h, if_true, if_false, ev_bind, ev_pure] <;> rfl
variable (b : (x : Pt ℓ W) → Prog Z V x.Ans) (f : Bytes → Prog Z V Out)
abbrev Other (ℓ : Line) (W : World ℓ.n) := Option (Tok ℓ W × Option (Cont ℓ))
theorem commit_again (o : Off ℓ) (salt : Key) (S : Set ℓ W) (N : Kept ℓ W → ℝ≥0∞) (Θ : Dig → Wraps ℓ → Kept ℓ W → Other ℓ W → ℝ≥0∞) :
    (mean (unif (Rest ℓ)) fun z => ev g (commit (written b f) C' grp a (fill o z) salt S) K fun r =>
      r.1.elim (N r.2) fun k => Θ k.cm k.sw r.2 (some (k, none))) =
    mean (unif (Rest ℓ)) fun z => ev g (commit (written b f) C' grp a (fill o z) salt S) K fun r =>
      r.1.elim (N r.2) fun k => mean (tokLaw C' grp.A a.i (some (k, none))) (Θ k.cm k.sw r.2) := by
  simp only [ev_commit, Option.elim_some, Option.elim_none, tokLaw]
  by_cases h : Hidden C' a.i S
  swap
  · simp only [h, if_false, mean_pure]
  simp only [h, if_true, mean_bind, mean_map]
  refine (mean_comm ..).trans (.trans (congrArg _ (funext fun r => ?_)) (mean_comm ..).symm)
  refine (mean_comm ..).trans (.trans (congrArg _ (funext fun y => ?_)) (mean_comm ..).symm)
  let P := placeOf ℓ a.i S.1
  have := pass_again (W := W) P y.1 (fun p j => (highs (W := W) P grp.A p j).wrap) (N y.2) fun p z sd rnd cm sw =>
    Θ cm sw { y.2 with next := y.2.next + 1 } (some (⟨fill o fun j => (xorPair (p j) (y.1 j), z.1 j), S, y.1, p,
      fun j => (nonceOf (W := W) P (p j)).getD 0, highs (W := W) P grp.A p, z.2.2, rnd, z.2.1, sd, y.2.next, cm, sw, 0⟩, none))
  have c (x n K) (F : (Dig × Wraps ℓ) × Kept ℓ W → ℝ≥0∞) : ev g ((written b f).close (.cm grp.gid a.i S) x n) K F =
      mean (unif (Dig × Wraps ℓ)) fun v => F (v, K) := (ev_up ..).trans (by rw [fixed_sample]; rfl)
  have d : fixed g ((written b f).coins a.i r.1) = unif Coins := fixed_sample ..
  have e (z : Rest ℓ) : (fun j => (xorPair (masked y.1 z j) (y.1 j), (z j).2)) = z := funext fun j => by
    exact Prod.ext (xorPair_invol (y.1 j) (z j).1) rfl
  simp only [c, d]
  simp only [side, e] at this
  refine .trans ?_ (this.trans ?_)
  · rfl
  · refine congrArg _ (funext fun z => congrArg _ (funext fun c => ite_congr rfl (fun _ => ?_) fun _ => rfl))
    simp only [late, paired, fill, P]; unfold highs; rfl
theorem keeps_commit (u salt S) : Keeps C' (.commit u salt S : Req ℓ W) := by
  intro Z V g b f grp a room K ⟨o, t⟩ ⟨o', t'⟩ Φ Φ' h H
  obtain rfl : o = o' := h.1
  rcases o with _ | o
  · refine idle H h (none, [], false, K) (fun o ho t _ => ?_) fun o ho => ?_ <;>
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho <;> exact ev_pure ..
  by_cases c : o.u = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit
  swap
  · refine idle H h (none, [], false, K) (fun o ho t _ => ?_) fun o ho => ?_ <;>
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho <;> exact (ev_ite ..).trans ((if_neg c).trans (ev_pure ..))
  have e (m : Sim ℓ W V) Φ z t : after C' g m grp a room (.commit u salt S) K Φ ⟨some (fill o z), t⟩ =
      ev g (commit m C' grp a (fill o z) salt S) K fun r => r.1.elim (Φ (none, [.commit], false, r.2) ⟨none, t⟩) fun k =>
        ev g (offer m grp a) r.2 fun y => Φ (some (k.cm, k.sw, digests o.cell, y.1.u), [.offer, .commit], false, y.2)
          ⟨some y.1, some (k, none)⟩ := by
    refine (ev_ite ..).trans ((if_pos c).trans ((ev_bind ..).trans (congrArg _ (funext fun ⟨k, K⟩ => ?_))))
    rcases k with _ | k
    · exact ev_pure ..
    · exact (ev_bind ..).trans (congrArg _ (funext fun _ => ev_pure ..))
  simp only [mean_linkLaw, offerLaw, mean_map, mean_pure, if_true, Bool.false_eq_true, if_false, e]
  let Θ (cm : Dig) (sw : Wraps ℓ) (K : Kept ℓ W) (t : Other ℓ W) := ev g (offer (written b f) grp a) K fun y =>
    Φ (some (cm, sw, digests o.cell, y.1.u), [.offer, .commit], false, y.2) ⟨some y.1, t⟩
  let N (K : Kept ℓ W) := mean (tokLaw C' grp.A a.i t) fun t => Φ (none, [.commit], false, K) ⟨none, t⟩
  refine (mean_mono _ fun z _ => mix_ev (Ψ := fun r : Option (Tok ℓ W) × Kept ℓ W => r.1.elim (N r.2) fun k => Θ k.cm k.sw r.2 (some (k, none))) ?_).trans ?_
  · rintro ⟨_ | k, K⟩
    · exact le_rfl
    · exact (mean_const ..).le
  rw [commit_again]
  refine mean_mono _ fun z _ => ev_mono ?_
  rintro ⟨_ | k, K⟩
  · have := H (none, [.commit], false, K) ⟨none, t⟩ ⟨none, t'⟩ ⟨rfl, h.2⟩
    simp only [mean_linkLaw, offerLaw, mean_pure, if_true, Bool.false_eq_true, if_false] at this
    exact this
  · exact offer_le b f H (o := none) (like_refl C' a.i ⟨none, some (k, none)⟩)
      fun u K => (some (k.cm, k.sw, digests o.cell, u), [.offer, .commit], false, K)
end Rime.Sess.Renew
