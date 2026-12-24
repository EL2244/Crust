import Refine.GlazeNamed.Proof.Own.Trial
import Refine.GlazeNamed.Proof.Game.Base
import Refine.Glaze.Proof.Centred.Rate
/-! # Rate and Install -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical Finset
open Common (Bytes q Mat Rho Dig fixed)
open Fips204 (real)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables}

theorem ora_table (z : Named.Ora₇) : Common.fixed (publicly g) (Named.ora₇ z) = .pure (g (.inr z)) := rfl
theorem rate_eq {r d n} (F : Filed g r d (Y.Δ.row n)) (row : Y.Δ.row n ∈ rows) (cen : (Y.Δ.row n).Centred) (pr : Prints r (Y.Δ.row n)) (file : Bytes) {A a}
    (hA : SameMatrix A (a, 0)) (bd : Dig) (tried : Tried g r (Y.Δ.row n) bd) (balls : Balls g (Y.Δ.row n) (Y.Δ.steering n file) a bd) :
    ∃ y pd, Centred.rate (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file))) r (str bd) = some y ∧
      fixed (publicly g) (Named.rate (Y.Δ.row n) (Y.Δ.steering n file) a bd) = .pure pd ∧ y.map (·.2) = pd.map str := by
  have hg (x : Bytes) : hashed g x = real.out x :=
    List.ofFn_injective ((F.hash x).trans (by rw [Fips204.Xof.h]; exact congrArg _ (funext fun _ => rfl)))
  choose y z e1 e2 e3 e4 using fun t : Fin 4096 => trial_eq hg row cen pr file (str bd) t hA (tried t) (balls t)
  have c := Centred.counts _ r (str bd) (fun t => if h : t < 4096 then y ⟨t, h⟩ else (false, [])) fun t h => by rw [dif_pos h]; exact e1 ⟨t, h⟩
  have bar : r.bar.val = (Y.Δ.row n).bar := pr.fields.2.2.2.2.2.2.2.2.2.2.2.2.2
  have count : (List.range 4096).countP (fun t => (if h : t < 4096 then y ⟨t, h⟩ else (false, [])).1) = #{t | (z t).1} := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      List.toFinset_filter, List.toFinset_finRange]
    exact congrArg card (filter_congr fun t _ => by simp only [Function.comp, dif_pos t.2]; exact e3 t)
  have picks : ((List.range 4096).flatMap fun t => (if h : t < 4096 then y ⟨t, h⟩ else (false, [])).2.take 48) =
      (List.ofFn fun t => (z t).2).flatMap (·.getD (.replicate 48 0)) := by
    rw [← List.map_coe_finRange_eq_range, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun t _ => by simp only [dif_pos t.2]; exact e4 t
  have game := fixed_each₅ (publicly g) 4096 (fun t => Named.ora₇ (.trial bd [65, (Y.Δ.row n).bits, (Y.Δ.row n).T', (Y.Δ.row n).dev₁, (Y.Δ.row n).dev₂,
    (Y.Δ.row n).dev₀] t) >>= Named.trial (Y.Δ.row n) (Y.Δ.steering n file) a) z fun t => by
      rw [fix_bind, ora_table, PMF.pure_bind, e2]
  dsimp only at c
  rw [count, bar, show (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file))).P.lambda / 4 = 48 from
    (by decide : Fips204.ml65.lambda / 4 = 48), picks,
    ← F.picks] at c
  rw [c, Named.rate, fix_bind, game, PMF.pure_bind]
  by_cases b : (Y.Δ.row n).bar ≤ #{t | (z t).1}
  · rw [if_pos b, if_neg (by omega), fix_map]
    exact ⟨_, _, rfl, PMF.pure_map _ _, rfl⟩
  · rw [if_neg b, if_pos (by omega)]
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem sameInstall : SameInstall := by
  intro Y g r d n p A A' a list file kept pass σ bd row pr num f65 eA hA rho listed rules F same none'
  obtain ⟨fr, fn, -, -, -, fc, -, f2, f0, -⟩ := pr.fields
  have cell := (rows_near σ row).2.2.2.2.2.2.2.1.1
  obtain ⟨fmt, _, _, _, _, _, _, _⟩ := p
  obtain rfl : fmt = .MlDsa65 := f65
  obtain rfl := eq_of_heq eA
  rw [Centred.install, Named.install]
  by_cases len : file.length = 619072
  swap
  · rw [if_pos len, if_neg fun h => len h.1]; exact ⟨_, _, rfl, rfl, rfl⟩
  rw [if_neg (not_not.2 len)]
  dsimp only at rho ⊢
  have cen : r.dev0.val = 0 ↔ ¬ σ.Centred := by rw [f0, Row.Centred, not_not, Nat.cast_eq_zero]
  rw [fn, ← num]
  by_cases ok : σ.Centred ∧ ∃ S, Y.Δ.listed S n
  swap
  · rw [if_pos (by rw [cen, listed]; tauto), if_neg fun h => ok h.2]; exact ⟨_, _, rfl, rfl, rfl⟩
  rw [if_neg (by rw [cen, listed, fr]; exact fun h => h.elim (· ok.1) (·.elim (· ok.2) (· rfl))), if_pos ⟨len, ok⟩, rho, ← F.basis, fix_bind, ora_table,
    PMF.pure_bind]
  have named (pd : Dig) : Common.fixed (publicly g) ((fun x => some (n, x)) <$> Named.ora₇ (.name σ bd pd)) = .pure (some (n, g (.inr (.name σ bd pd)))) := by
    rw [fix_map]; exact PMF.pure_map _ _
  rcases pass with _ | pd
  · obtain ⟨tried, balls⟩ := none' rfl
    obtain ⟨y, pd, e1, e2, e3⟩ := rate_eq F row ok.1 pr file hA bd tried (rules ▸ balls)
    rw [Option.map_eq_none_iff.1 same, f2, fc, cell]
    dsimp only
    rw [e1, Option.elim_none, fix_bind, rules]
    erw [e2]
    rw [PMF.pure_bind]
    rcases y with _ | y <;> rcases pd with _ | pd <;> try cases e3
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · refine ⟨_, _, rfl, named pd, ?_⟩
      show some _ = some (Centred.steeringName r d (str bd) y.2)
      rw [show y.2 = str pd from Option.some.inj e3, ← F.names, num]
  · obtain ⟨x, e1, e2⟩ := Option.map_eq_some_iff.1 same
    rw [e1]
    refine ⟨_, _, rfl, named pd, ?_⟩
    show some _ = some (Centred.steeringName r d (str bd) x.2.2)
    rw [e2, ← F.names, num]

theorem filedMet : FiledMet := by
  intro Y r d σ bd pr
  choose g₀ hg using fun z : Y.Point => (Streams.laws₈ Y.N z).support_nonempty
  let dig (l : String) (parts : List Bytes) : Dig := string 64 (stream cshake l parts) 0
  have sd (l parts) : str (dig l parts) = digest cshake l parts := rfl
  have full (x : Dig) : x ∈ (Common.unif Dig).support := by simp [Common.unif]
  let g : Y.Tables := fun
    | .inl (.inl (.inl x)) => real.out x
    | .inr (.basis rho file) => dig "glaze/basis" [str rho, file]
    | .inr (.picks l) => dig "glaze/rate-picks" [(List.ofFn l).flatMap (·.getD (.replicate 48 0))]
    | .inr (.name _ bd pd) => dig "glaze/steer-name" [Centred.record r d, str bd, str pd]
    | .inr (.trial b l t) => (trialOf (stream cshake "glaze/rate" [str bd, Centred.rowName r, two t])).getD (g₀ (.inr (.trial b l t)))
    | z => g₀ z
  refine ⟨g, fun z => ?_, ⟨fun x => congrArg _ (funext fun _ => rfl), fun _ _ => sd .., fun _ => sd .., fun _ _ => ?_⟩, fun h t => ?_⟩
  · rcases z with ((x | z) | z) | z
    · exact (show real.out x ∈ (Common.unif Common.Out).support by simp [Common.unif])
    · exact hg _
    · exact hg _
    cases z with
    | trial b l t =>
      show Option.getD _ _ ∈ _
      rcases e : trialOf _ with _ | x
      · exact hg (.inr (.trial b l t))
      obtain ⟨⟨W, m⟩, hW, rfl⟩ := Option.map_eq_some_iff.1 e
      refine mem_given (by simp [Common.unif]) fun a j => ?_
      have l : W.length = 7 * 128 := draws_length hW
      have := a.isLt; have := j.isLt
      obtain ⟨u, v, e⟩ := Rotation.draws_mem hW _ (List.getElem_mem (n := 128 * a + j) (by dsimp only; omega))
      dsimp only [Option.getD_some]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact words_big e
    | view => exact hg _
    | _ => exact full _
  · rw [nameBytes, Centred.steeringName, pr.fields.2.1]; rfl
  · exact (Option.some_get (h t)).symm.trans (congrArg some (Option.get_eq_getD _))

end Refine.Glaze.Play
