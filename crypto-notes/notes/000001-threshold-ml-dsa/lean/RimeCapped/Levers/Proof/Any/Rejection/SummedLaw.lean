import RimeCapped.Levers.Proof.Any.Rejection.Facts
import Common.Tools.Ratio
import Common.Tools.Ring
import RimeCapped.Levers.Proof.Prices.Cosets
/-! # The sum of the nonces of a team, and the law that waits for it -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

theorem onCoset_one {ρ : Row} (u : Centre) (I : ρ.Places) (w : Vec 6 Fq) : onCoset (ρ := ρ.summed 1) 0 A u I w = onCoset 0 A u I w := by
  simp only [onCoset, summed, var, var1, byRow, Nat.cast_one, one_mul]
theorem shift_sum {ρ : Row} {ι : Type} (c : Challenge) (s : Finset ι) (x : ι → Centre) : ρ.shift c (∑ l ∈ s, x l) = ∑ l ∈ s, ρ.shift c (x l) :=
  Prod.ext (by simp only [shift, turn, Prod.fst_sum, scale_sum, smul_sum]) (by simp only [shift, turn, Prod.snd_sum, scale_sum, smul_sum])
/-- The values outside the list stay. -/
theorem takeAll_other (E : Engine G.ρ) : ∀ (l : List (Name G)) V a, ∀ r ∈ (E.takeAll l V a).support, ∀ n ∉ l, r.2 n = a n
  | [], _, _, r, hr, _, _ => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | m :: l, V, a, r, hr, n, hn => by
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [List.mem_cons, not_or] at hn
    exact (takeAll_other E l _ _ r' hr' n hn.2).trans (update_of_ne hn.1 ..)
/-- The sum of ideal nonces on their cosets lies under one Gaussian, at the factor e₁ for each. -/
theorem takeAll_le (P : Peel) (F : Fit G κ ℓ) (good : Good G.ρ κ A) (I : G.ρ.Places) (c : Challenge) (w : Name G → Vec 6 Fq) (x : Name G → Centre) :
    ∀ (l : List (Name G)) V a (ψ : Pair → ℝ≥0∞), l ≠ [] → l.Nodup → (∀ n ∈ l, V n = .flagged I (w n) c (x n)) →
      mean ((idealReads A).engine.takeAll l V a) (fun r => ψ r.1) ≤ .ofReal κ.e1 ^ l.length *
        mean (onCoset (ρ := G.ρ.summed l.length) 0 A (l.map fun n => -G.ρ.shift c (x n)).sum I (l.map w).sum) ψ
  | [], _, _, _, h, _, _ => absurd rfl h
  | n :: l, V, a, ψ, _, nd, hV => by
    have e : (idealReads A).engine.take (V n) (a n) = onCoset 0 A (-G.ρ.shift c (x n)) I (w n) := by rw [hV n List.mem_cons_self]; rfl
    rw [Engine.takeAll, mean_bind, e]
    simp only [mean_map]
    by_cases h : l = []
    · subst h
      simp only [Engine.takeAll, mean_pure, add_zero, List.length_singleton, pow_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [onCoset_one]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 F.row.1.one_le_e1)
    · obtain ⟨hn, nd⟩ := List.nodup_cons.1 nd
      refine (mean_mono _ fun y _ => takeAll_le P F good I c w x l _ _ (fun z => ψ (y + z)) h nd fun m hm => ?_).trans ?_
      · rw [update_of_ne (ne_of_mem_of_not_mem hm hn)]; exact hV m (List.mem_cons_of_mem _ hm)
      · rw [mean_mul, List.length_cons, pow_succ, mul_assoc]
        refine mul_le_mul_right ?_ _
        have := (P G.ρ κ F.row.1 F.row.2.2.1 A good l.length (List.length_pos_of_ne_nil h) I (-G.ρ.shift c (x n))
          (l.map fun n => -G.ρ.shift c (x n)).sum (w n) (l.map w).sum).mean_le ψ
        simpa only [mean_bind, mean_map, List.map_cons, List.sum_cons] using this
/-- The refined point of an attempt. -/
def Shared.point (t : Shared G) (n : Name G) : Vec 6 Fq := ((t.log.attempts n).map (·.val.w)).getD 0
theorem release_le (P : Peel) (F : Fit G κ ℓ) (good : Good G.ρ κ A) (W : Wf key t) {n u T I} (h : (Plan.release n u T I).Valid key t) (a)
    (ψ : Pair → ℝ≥0∞) : mean ((idealReads A).engine.takeAll (members T) t.view a) (fun r => ψ r.1) ≤
      .ofReal κ.e1 ^ #T.S.honest * mean (summedLaw A key t T I) ψ := by
  have := takeAll_le P F good I T.val t.point (fun n => key.rest n.1 T.S) (members T) t.view a ψ
    (List.ne_nil_of_length_pos (length_members T ▸ (honest_nonempty F T.S).card_pos)) (members_nodup T) fun m hm => by
      obtain ⟨p, q⟩ := mem_members.1 hm
      obtain ⟨u', a, -, b, -⟩ := W.release_view h _ p
      rw [q] at a b
      rw [b, Shared.point, a]; rfl
  rw [length_members] at this
  simp only [members, List.map_map, comp_def, sum_map_toList] at this
  rw [summedLaw, shift_sum, ← sum_neg_distrib]
  exact this

/-! ## An aimed team keeps its record and the points of its members -/
theorem point_put {n : Name G} {u u' : Try G} {t' : Shared G} (h : t.log.attempts n = some u)
    (h' : t'.log.attempts = update t.log.attempts n (some u')) (e : u'.val.w = u.val.w) (m : Name G) : t'.point m = t.point m := by
  rw [Shared.point, h', Shared.point]
  by_cases c : m = n
  · subst c; rw [update_self, h]; exact e
  · rw [update_of_ne c]
theorem aimed_stays (W : Wf key t) {c : Core.Call G} {p : Plan G c} (V : p.Valid key t) {t' : Shared G} (L : p.Leads key κ g t t')
    {m T I y} (hT : t.log.teams m = some T) (hA : T.aim = some (I, y)) :
    t'.log.teams m = some T ∧ summedLaw A key t' T I = summedLaw A key t T I := by
  suffices H : t'.log.teams m = some T ∧ ∀ l ∈ T.S.honest, t'.point (l, T.num l) = t.point (l, T.num l) from
    ⟨H.1, congrArg (onCoset (ρ := G.ρ.summed #T.S.honest) 0 A _ I) (sum_congr rfl H.2)⟩
  cases p with
  | calm => obtain rfl := L; exact ⟨hT, fun _ _ => rfl⟩
  | hash => obtain ⟨_, rfl⟩ := L; exact ⟨hT, fun _ _ => rfl⟩
  | draw i s join =>
    obtain ⟨l, keys, rfl⟩ := L
    refine ⟨?_, fun l hl => ?_⟩
    · rw [Shared.drawn, drawn_teams]
      rcases join with _ | x
      · exact hT
      · exact (update_of_ne (fun e => by rw [e, W.next_team] at hT; cases hT) ..).trans hT
    · obtain ⟨u, hu, -⟩ := (W.member m T hT).2.2 l hl
      rw [Shared.point, Shared.drawn, drawn_attempts, update_of_ne (fun e => by rw [e, W.next_none] at hu; cases hu), Shared.point, hu]
      simp only [Option.map_some, Option.getD_some]
      split_ifs <;> rfl
  | drop => obtain rfl := L; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | refine => obtain ⟨_, rfl⟩ := L; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | unkept => obtain rfl := L; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | refuse => obtain rfl := L; obtain ⟨_, _, _, V, -⟩ := V; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | flag => obtain ⟨_, rfl⟩ := L; exact ⟨hT, fun _ _ => point_put V.1.1 rfl (by rfl) _⟩
  | answer => obtain rfl := L; obtain ⟨⟨_, V⟩, -⟩ := V; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | release => obtain rfl := L; obtain ⟨⟨_, V⟩, -⟩ := V; exact ⟨hT, fun _ _ => point_put V.1 rfl (by rfl) _⟩
  | reveal n aim u v =>
    obtain ⟨k, r, o, rfl⟩ := L
    have keep (l) (hl : l ∈ T.S.honest) : (t.shown n u k r).point (l, T.num l) = t.point (l, T.num l) := by
      obtain ⟨u', _, a, -, -, s⟩ := W.aimed m T I y hT hA l hl
      refine congrArg (fun z : Option (Try G) => (z.map (·.val.w)).getD 0) (update_of_ne (f := t.log.attempts) (fun e => ?_) _)
      rw [e, V.1] at a
      obtain rfl := Option.some.inj a
      have := V.2.1
      generalize u.stage = st at s this
      cases st <;> simp at s this
    unfold Shared.revealed
    rcases hz : t.log.aims n u aim with _ | z
    · exact ⟨hT, keep⟩
    · obtain ⟨-, a, -, -, -, b⟩ := aims_eq.1 hz
      simp only [Option.elim_some]
      split_ifs
      · exact ⟨hT, keep⟩
      · rcases chosen g z v.I k r o with _ | p
        · exact ⟨hT, keep⟩
        refine ⟨(update_of_ne (fun e => ?_) ..).trans hT, keep⟩
        rw [← e, hT] at a
        rw [← Option.some.inj a, hA] at b; cases b
end RimeCapped.Levers.Any.Teams
