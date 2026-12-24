import Refine.Nilas.Witness.HostRun
import Refine.Nilas.Proof.All
/-! # The proof of the run through the host -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function

theorem mem_of_coupled {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) {x : α}
    (hx : x ∈ p.support) : ∃ y ∈ q.support, R x y := by
  by_contra h
  have := c (fun u => ind (u = x)) (fun y => ind (R x y)) (fun _ => ind_le_one _) fun u y r => by
    by_cases e : u = x
    · subst e; rw [eq_true r, eq_self]
    · rw [eq_false e, ind_false]; exact zero_le
  rw [one_mul, add_zero, mean_congr q (g' := fun _ => 0) (fun y hy => by
    rw [eq_false fun r => h ⟨y, hy, r⟩, ind_false]), mean_const] at this
  refine hx (le_zero_iff.1 (le_trans ?_ this))
  exact le_trans (by simp) (ENNReal.le_tsum (f := fun u => p u * ind (u = x)) x)

theorem seedKey_length (s : Coins) : (seedKey s).length = 2592 := by
  simp only [seedKey, List.length_append, List.length_ofFn, List.length_replicate]
def apartCalls (row : ShortLived.Row) : Calls ⟨2, row, laxApart, .MlDsa87⟩ where
  toOutside := outsideWith _ (fun g a => { laxAnswers 2 row g a with keygen := fun _ s => some (seedKey s, []) })
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by
    have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
    · obtain rfl := Option.some.inj h; simp only [seedKey_length, List.length_nil]; omega
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega
  mat a _ := a.2
  own _ := rfl
  keys _ s := ⟨fix 32 (seedKey s), _, rfl, fun _ _ => ⟨rfl, fun x hx => by
    obtain rfl := Option.some.inj hx; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩
  vouch _ _ _ _ _ _ _ := rfl
  stock _ _ _ _ _ _ _ v := of_decide_eq_true v (.inr rfl)
  wider _ _ _ _ _ v := decide_eq_true fun _ => of_decide_eq_true v (.inl rfl)

theorem hostRuns : HostRuns := fun row ok => by
  refine ⟨⟨apartCalls row⟩, fun C g a c₀ c₁ ha ne => ?_⟩
  obtain rfl : ShortLived.rows[0] = row := Option.some.inj ok
  have made (seed) : madeOf C g seed = some (seedKey seed, []) := by
    have e : PMF.pure (some (seedKey seed, [])) = PMF.pure (madeOf C g seed) :=
      (C.keys g seed).choose_spec.choose_spec.1
    have := congrArg PMF.support e
    rw [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at this
    exact this.symm
  have apart (seed) : rhoOf C g seed ≠ a.1 := fun e => ha (by
    have := (((C.keys g seed).choose_spec.choose_spec.2 (0, 0) fun c => ha (e.symm.trans c)).2 _ (made seed)).1
    rw [← e, rhoOf, ← this]
    exact fix_append _ _)
  obtain ⟨ps, e, k, good⟩ := enrol_all C g a claim [c₀, c₁] fun c _ => apart c.1
  simp only [List.map_cons, List.map_nil, keyFrom, made, Option.map_some, Option.getD_some] at k
  have pk : ps.map Party.key = [seedKey c₀.1, seedKey c₁.1] :=
    (List.map_map (g := Prod.fst) (f := fun x : Party => (x.key, x.kept))).symm.trans (congrArg (List.map Prod.fst) k)
  refine ⟨ps, e, fun r hr => ?_⟩
  obtain ⟨v, hv, e1, rel⟩ := mem_of_coupled (run_follows C g a ps (fun x => follows claim _ C g a ps x ok good) _
    ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩ ⟨keysOf ps, [], fun _ => none, 0, []⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩) hr
  rw [k, pk] at hv
  obtain ⟨h1, h2, h3⟩ := model_run rfl rfl (by decide) (by decide) (by decide)
    (seedKey_length _) (seedKey_length _)
    (fun c => ne (List.ofFn_injective (List.append_cancel_right (List.append_cancel_left c)))) _ _ (fun p hp msg σ hσ => by
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals
        obtain ⟨rnd, -, hσ⟩ := (PMF.mem_support_bind_iff _ _ _).1 hσ
        cases (PMF.mem_support_pure_iff _ _).1 hσ; rfl) v hv
  exact ⟨e1 ▸ h1, rel.sound, by rw [rel.log, List.length_map, h2], e1 ▸ h3⟩
end Refine.Nilas.Code
