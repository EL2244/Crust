import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairBase
-- A copy of `Moulin.Proof.Engine.RedrawPairRest`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem joint_of_map {β β' γ : Type} {T : β → β' → Prop} {p : PMF β} {p' : PMF β'} (ν : PMF γ) (f : γ → β) (f' : γ → β')
    (hp : p = ν.map f) (hp' : p' = ν.map f') (h : ∀ a ∈ ν.support, T (f a) (f' a)) : Joint p p' T := by
  subst hp hp'; exact Joint.map ((Joint.refl ν).mono fun a ha _ _ e => e ▸ h a ha)
theorem joint_blurred {β : Type} (C : Ctx ρ H U base coins takes) {p : U.σ → PMF (β × U.σ)}
    (hp : ∀ w c, p (coins w c) = (p w).map fun r => (r.1, coins r.2 c)) {z z' : U.σ} (hz : Blurred U base coins z z') :
    Joint (p z) (p z') fun r r' => r.1 = r'.1 ∧ Blurred U base coins r.2 r'.2 := by
  obtain ⟨c, rfl, hc⟩ := hz
  have h0 := hp z (base z)
  rw [(C.law.set z []).2.2.1] at h0
  refine joint_of_map (p z) (fun r => r) (fun r => (r.1, coins r.2 c)) (PMF.map_id _).symm (hp z c) fun r hr => ⟨rfl, c, rfl, ?_⟩
  rw [h0, PMF.mem_support_map_iff] at hr
  obtain ⟨r', -, rfl⟩ := hr
  simp only [(C.law.set _ _).1, hc]
theorem four_law (C : Ctx ρ H U base coins takes) (w : World G) (μ : Mode F) (d : Digest G) (z : U.σ)
    (hd : w.fours.lookup d.near = none) : lawU H U (w.four μ d) z = if (base z).length < G.R then
      (unif Coin).map (fun g => ((g, { w with fours := (d.near, g) :: w.fours }),
        coins z ((d.1.to.getD 0, μ.points w d, g) :: (base z))))
    else .pure ((0, { w with fours := (d.near, 0) :: w.fours }), coins z (base z)) := by
  unfold World.four
  rw [hd]
  simp only [lawU_map, lawU_inTop, C.law.toss]
  split_ifs with hR
  · rw [PMF.map_comp]; rfl
  · rw [PMF.pure_map, (C.law.set z []).2.2.1]; rfl
theorem four_joint (C : Ctx ρ H U base coins takes) {w w' : World G} (hl : Linked ρ i u u' w w') {z z' : U.σ}
    (hz : Blurred U base coins z z') (μ μ' : Mode F) (d : Digest G) :
    Joint (lawU H U (w.four μ d) z) (lawU H U (w'.four μ' d) z') fun r r' => r.1.1 = r'.1.1 ∧
      Linked ρ i u u' r.1.2 r'.1.2 ∧ Blurred U base coins r.2 r'.2 := by
  cases hd : w.fours.lookup d.near with
  | some g =>
    have hd' : w'.fours.lookup d.near = some g := by rw [hl.fours, hd]
    unfold World.four; rw [hd, hd']; exact .pure ⟨rfl, hl, hz⟩
  | none =>
    have hd' : w'.fours.lookup d.near = none := by rw [hl.fours, hd]
    obtain ⟨c, rfl, hc⟩ := hz
    have hb : base (coins z c) = c := (C.law.set z c).1
    have hl' (g : Coin) :
        Linked ρ i u u' { w with fours := (d.near, g) :: w.fours } { w' with fours := (d.near, g) :: w'.fours } :=
      { hl with fours := by simp only [hl.fours] }
    rw [four_law C w μ d z hd, four_law C w' μ' d _ hd', hb]
    simp only [hc]
    split_ifs with hR
    · refine joint_of_map (unif Coin) _ _ rfl rfl fun g _ => ⟨rfl, hl' g, (d.1.to.getD 0, μ'.points w' d, g) :: c, ?_, ?_⟩
      · simp only [(C.law.set z _).2.1]
      · simp only [(C.law.set z _).1, List.length_cons, hc]
    · exact .pure ⟨rfl, hl' 0, c, by simp only [(C.law.set z _).2.1], by simp only [(C.law.set z _).1, hc]⟩
theorem onward_of {β : Type} {r r' : β} {z z' : World G × U.σ} (e : r = r') (h : Sim ρ i u u' U base coins z z') :
    Onward ρ i u u' U base coins (r, z) (r', z') := Or.inl ⟨e, h⟩
variable {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (hs : Sim ρ i u u' U base coins y y')
include C hs
theorem pair_base (x : F.Q) : Joint (step ρ s π i u H U b (.base x) y) (step ρ s π i u' H U b' (.base x) y')
    (Onward ρ i u u' U base coins) := by
  simp only [step, lawMove, answer]
  split_ifs with hx
  · simp only [lawU_map, PMF.map_comp]
    erw [lawU_base, lawU_base]
    refine Joint.map ((joint_blurred C (p := fun z => distM H (U.answer x z)) (fun w c => C.law.outer x w c hx) hs.2).mono ?_)
    intro r _ r' _ t
    exact onward_of (by simp only [t.1]) ⟨hs.1, t.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
theorem pair_coin (e : Echo) (d : Digest G) : Joint (step ρ s π i u H U b (.coin e d) y)
    (step ρ s π i u' H U b' (.coin e d) y') (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [step, lawMove, answer, hl.tag, Option.isSome_map, hl.nearTagged, hl.coin]
  split_ifs with h1 h2
  · simp only [lawU_map, PMF.map_comp]
    refine Joint.map ((four_joint C hl hs.2 _ _ d).mono ?_)
    intro r _ r' _ t
    exact onward_of (by simp only [t.1]) ⟨t.2.1, t.2.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
omit C in
theorem pair_audit (c : ℕ) : Joint (step ρ s π i u H U b (.audit c) y) (step ρ s π i u' H U b' (.audit c) y')
    (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [step, lawMove, answer, lawU_pure, PMF.pure_map]
  cases ha : y.1.runs[c]? with
  | none => simp only [hl.none ha, Option.filter_none, Option.elim_none]; exact .pure (onward_of rfl hs)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    have hk := t.kept
    simp only [ha', Option.filter_some]
    cases hκ : a.kept with
    | some κ =>
      have hκ' : a'.kept.isSome = true := by rw [hk, hκ]; rfl
      rw [if_neg (by simp), if_neg (by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using hκ')]
      exact .pure (onward_of rfl hs)
    | none =>
      have hκ' : a'.kept = none := by rw [hκ] at hk; simpa using hk
      rw [if_pos (by simp), if_pos (by simp [hκ'])]
      exact .pure (onward_of (by simp only [Option.elim_some]; rw [t.same]) ⟨hl.drop ha ha', hs.2⟩)
omit C in
theorem pair_look : Joint (step ρ s π i u H U b .look y) (step ρ s π i u' H U b' .look y')
    (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [step, lawMove, answer, lawU_pure, PMF.pure_map]
  refine .pure (onward_of ?_ hs)
  refine (hl.map (fun a => (a.party, a.dg, a.wait.bind (·.1))) fun c a a' t => ?_).symm
  show (a'.party, a'.dg, a'.wait.bind (·.1)) = (a.party, a.dg, a.wait.bind (·.1))
  have e := t.echo
  rw [t.seat, t.dg]; congr 2
  cases h1 : a.wait <;> cases h2 : a'.wait <;> simp_all
end Moulin.Engine.Redraw
