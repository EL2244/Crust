import Gyre.Keyed.Witness.TypedStores
import Gyre.Keyed.Witness.Wins
/-! # Control: a forger that may search for a signature wins against the parties with typed inputs -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed.Witness (P4)
variable {p : Setup} {π : Primitives} (H : Bytes → Out) (E : Rho → Mat)

/-- The clause of the win on a forged signature. -/
def Forges (NG N : ℕ) (y : Digest × Bytes × Sig) (s : State p π) : Prop := ∃ k ∈ s.disk.find? (·.name = y.1),
  Accepts H E k.rho k.t y.2.1 y.2.2 ∧ #p.C + #{j | (j, (k.rho, k.t), y.2.1) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2.2)).sum ≤ N
theorem length_eraseDups {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons]
      have := List.length_filter_le (fun b => !b == a) l
      have := ih _ (by simp at h; omega) (l.filter fun b => !b == a) rfl
      simp at h ⊢; omega
theorem load_bounds (s : State p π) : s.born.length ≤ load s ∧ (s.first.map (·.2.2.2)).sum ≤ load s := by
  refine ⟨(length_eraseDups _).trans ((List.length_filterMap_le ..).trans ?_), List.sum_le_sum fun _ _ => Nat.le_succ _⟩
  rw [List.length_reverse, load]
  induction s.first with
  | nil => rfl
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
attribute [local irreducible] keyPrepare keyFinish in
/-- Control: with no bound on its work, a forger meets the clause on a forged signature with a positive chance, on the real service. -/
theorem winnable (Γ : Suite) (enc mat) : ∃ (𝒜 : Adversary P4 toy) (NG N : ℕ),
    0 < chance P4.C False fun keys => (fun r => Forges H E NG N r.1 r.2) <$> aside In.law (served enc mat Γ H E 𝒜 keys) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Circuit.Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := Engine.Witness.key_fits
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  have hκ := hΨ (fun _ => Engine.Witness.low) k
  rw [hk₀] at hκ
  obtain ⟨c, V, n, h⟩ := stores_then (H := H) (E := E) hκ ho
  rw [hF E k] at h
  obtain ⟨z, hz, ha⟩ : ∃ z ∈ (dist (seeds toy (n := P4.N))).support, Apart (toyKeys P4.N) z.public := by
    by_contra no
    have := toy_clash (p := P4) Engine.Witness.roomy_four.1
    have e : mean (dist (seeds toy (n := P4.N))) (fun z => Common.ind (¬ Apart (toyKeys P4.N) z.public)) = 1 :=
      (mean_congr _ fun z hz => ind_pos fun a => no ⟨z, hz, a⟩).trans (mean_const _ 1)
    rw [clash_eq, e, show P4.N = 4 from rfl] at this
    norm_num at this
  obtain ⟨σ, hσ⟩ : ∃ σ, Accepts H E k.2.2 (image (E k.2.2) k.key) [] σ := by
    have hs : Online.Short k.key := ⟨by simp [k, KeyDraw.key, Common.size], by simp [k, KeyDraw.key, Common.size]⟩
    obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E k.2.2) hs 0 (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) [])
    have := Online.passOut_valid (a := (k.2.2, E k.2.2)) hs (Online.forward hs Online.inRange_zero h).1
    rw [accepts_eq] at this
    refine ⟨σ, ?_⟩
    unfold Accepts; erw [accepts_eq]
    exact congrArg PMF.pure (by injection this)
  let 𝒜 := storer enc H E (toyKeys P4.N) () c V ((fun o => ((o.names.headD 0).1, [], σ)) <$> order (.status 0))
  obtain ⟨r₀, hr₀⟩ := (lawWith (host False (tableT c) z) (served enc mat Γ H E 𝒜 z.public) .empty).support_nonempty
  have won : Forges H E n n r₀.1.1 r₀.1.2 := by
    have hr := hr₀
    rw [served, lawWith_serve] at hr
    obtain ⟨r, hr', e₀⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [← e₀]
    refine h (fun _ _ _ => trivial) (toy_perfect.sound hz) ⟨(toy_sound _).1, (toy_sound _).2⟩ ha (Q := fun r => Forges H E n n r.1 r.2.1)
      (fun u ⟨⟨x, hx, px⟩, ⟨a, ha, pa⟩, key, none', few⟩ r hr => ?_) r hr'
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have := order_sure (P := fun y => y.2.1 = u.1 ∧ y.1.names = (u.1.disk.filter (·.party = 0)).map fun k => (k.name, k.rho, k.t)) (by
      simp only [drive, Move.proc, Option.mem_def.1 hx, px]; exact .pure ⟨rfl, rfl⟩) y hy
    obtain ⟨b, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.2 ⟨ha, by simpa using pa⟩ :
      a ∈ u.1.disk.filter (·.party = 0)))
    have hb : b ∈ u.1.disk := (List.mem_filter.1 (e ▸ List.mem_cons_self)).1
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨b, hb, by simp⟩ : (u.1.disk.find? (·.name = b.name)).isSome)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (key d (List.mem_of_find?_eq_some hd))
    rw [Forges, this.1, this.2, e]
    exact ⟨d, hd, by rw [e1, e2]; exact hσ, by simp only [none', List.not_mem_nil, filter_false, card_empty]; decide,
      (load_bounds _).1.trans few, (load_bounds _).2.trans few⟩
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (h := fun x b => dist (service P4.C False False z x b)) (ν := In.law) (g := tableT c)
    (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none) nofun _ r₀ (by
      rwa [show Keyed.Witness.beside _ (tableT c) = host False (tableT c) z by funext x b; cases x <;> rfl])
  refine ⟨𝒜, n, n, ?_⟩
  rw [Keyed.chance_eq]
  refine ENNReal.toReal_pos (Engine.Witness.mean_ne_zero hz ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
  refine Engine.Witness.mean_ne_zero (a := (Forges H E n n r₀.1.1 r₀.1.2, r₀.2))
    (mem_lawWith_map.2 ⟨(r₀.1, r₀.2), mem_lawWith_map.2 ⟨_, hT, rfl⟩, rfl⟩) ?_
  rw [ind_pos won]; exact one_ne_zero
end Gyre.Keyed.Typed.Witness
