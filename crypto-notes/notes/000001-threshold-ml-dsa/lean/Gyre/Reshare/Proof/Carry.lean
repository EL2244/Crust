import Gyre.Engine.Proof.Carry
import Gyre.Reshare.Proof.CarryDefs
import Gyre.Reshare.Proof.Sum
import Gyre.Reshare.Proof.Said
/-! # A win under one record carries to the middle game -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {Z Z' α β γ : Type} {V : Z → Type} {V' : Z' → Type}

variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem hostReal_next (π : Record p) (ω₁ ω₂ : Coins p) (mv : Move p) (s : State p) :
    Leaves (fun y => Next Γ H E ω₁ s y.2.1) (hostReal (Γ := Γ) H E π ω₁ ω₂ mv (s, ())) :=
  leaves_via _ (leaves_mono (fun y h => ⟨mv, y.1, h⟩) (leaves_self _))
theorem shifted_law (π : Record p) (ω₁ ω₂ : Coins p) (z : Ask p) :
    (Ask.law z).map (shifted (Γ := Γ) H E π ω₁ ω₂ z) = Ask.law z := by
  rcases z with z | z
  · exact unif_map_equiv _
  · exact unif_map_equiv _
theorem Name.Fit.root {n : Name p} (h : n.Fit) : n.root.Fit := by
  induction n with
  | born => exact h
  | moved _ _ _ _ _ ih => exact ih h.1
theorem Name.root_born (n : Name p) : ∃ c r M V rho t, n.root = .born c r M V rho t := by
  induction n with
  | born => exact ⟨_, _, _, _, _, _, rfl⟩
  | moved _ _ _ _ _ ih => exact ih
theorem store_last {sid : Sid p} {V W : View p} {rho t rho' t'} (h : (skeleton Γ H E sid V).1 = .store rho t 0)
    (h' : (skeleton Γ H E sid (V ++ W)).1 = .store rho' t' 0) : W = [] := by
  rcases W with _ | ⟨e, W⟩
  · rfl
  rcases V with _ | ⟨a, V⟩
  · cases h
  cases a
  case dealt D hd =>
    simp only [skeleton, List.cons_append] at h h'
    rw [Plan.run_append, h, Plan.run_cons, Plan.after_eq] at h'
    cases e <;> simp [Plan.pre, Plan.settle, Plan.stop_run] at h'
  all_goals cases h
/-- Two stored fit names from one key generation have one root. -/
theorem root_unique {ω : Coins p} {s : State p} (I : Inv Γ H E ω s) {n n' : Name p} {i i'} (hi : (s.stored i n).isSome)
    (hi' : (s.stored i' n').isSome) (hf : n.Fit) (hf' : n'.Fit) (hs : n.root.sid = n'.root.sid) : n.root = n'.root := by
  have mem : ∀ {i} {n : Name p}, (s.stored i n).isSome → ∃ v, (i, n, v) ∈ s.disk := fun {i n} h => by
    rw [State.stored, Option.isSome_map, Option.isSome_iff_exists] at h
    obtain ⟨⟨j, name, v⟩, hf⟩ := h
    have h1 := List.find?_some hf
    simp only [decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨v, List.mem_of_find?_eq_some hf⟩
  obtain ⟨v, hv⟩ := mem hi
  obtain ⟨v', hv'⟩ := mem hi'
  obtain ⟨j, hj⟩ := (I.stored _ _ _ hv hf).2.2.2.2.2.2.1
  obtain ⟨j', hj'⟩ := (I.stored _ _ _ hv' hf').2.2.2.2.2.2.1
  obtain ⟨w, hw⟩ := mem hj
  obtain ⟨w', hw'⟩ := mem hj'
  have fr := hf.root
  have fr' := hf'.root
  obtain ⟨c, r, M, V, rho, t, e⟩ := n.root_born
  obtain ⟨c', r', M', V', rho', t', e'⟩ := n'.root_born
  rw [e] at hw fr hs ⊢
  rw [e'] at hw' fr' hs ⊢
  obtain ⟨x, hx, a, b⟩ := (I.stored _ _ _ hw fr).2.2.2.2.2.2.2
  obtain ⟨x', hx', a', b'⟩ := (I.stored _ _ _ hw' fr').2.2.2.2.2.2.2
  rw [← hs] at hx' b'
  have hV : V = V' := by
    rcases I.agree _ _ _ _ _ V V' (show Task.Fit ⟨.keygen c, r⟩ from fr) hx hx' (a ▸ List.prefix_rfl) (a' ▸ List.prefix_rfl)
      (by rw [b]; simp [Plan.front]) (by rw [b']; simp [Plan.front]) with ⟨W, rfl⟩ | ⟨W, rfl⟩
    · rw [store_last b b', List.append_nil]
    · rw [store_last b' b, List.append_nil]
  subst hV
  rw [b] at b'
  cases b'
  cases hs
  rfl
theorem carries (hI : Invariant) (hT : ThetaExists) (hF : HopefulFormed) (hP : StepParts) (hR : StepRelease) (hN : StepReceive)
    (hO : StepOther) (hK : KeyIs) : Carries := by
  intro p Γ G H E 𝒜 g N π
  have hope : ∀ ω y, Reached Γ H E ω y.2.1 → Won Γ H E g N ω y ∧ record Γ H E g y.2.1 = π →
      Hopeful Γ H E g N π ω y.2.1 := fun ω y hy h => ⟨hy, y.2.1, .refl, h.2, h.1.2.2.2.2⟩
  by_cases hf : π.Formed (Γ := Γ) H E N
  swap
  · refine ⟨.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy h => hf (hF p Γ G H E g N π _ _ (hope _ y (real_reached 𝒜 _ y hy) h))]
    rfl
  obtain ⟨Θ, hΘ⟩ := hT p Γ G H E N π hf
  refine ⟨Θ, fun x => ?_⟩
  have hL := hΘ x
  generalize (Θ x).1 = ω₁ at hL ⊢
  obtain ⟨ω₂, k, δ⟩ := x
  have e : Env.closed.law (real Γ H E 𝒜 ω₁) =
      Env.closed.law (aside Ask.law (𝒜.serve (hostReal (Γ := Γ) H E π ω₁ ω₂) (.empty, ()))) := by
    refine (law_aside_via _ (shifted (Γ := Γ) H E π ω₁ ω₂) (shifted_law π ω₁ ω₂) (fun
      | .inl e => e.elim
      | .inr z => shifted (Γ := Γ) H E π ω₁ ω₂ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z))
      (fun _ => rfl) _).trans ?_
    rw [via_serve]
    rfl
  rw [closed_pr_map, e, ← closed_pr_map]
  refine oneSided _ _ _ _ _ _ _ Ask.law (hostReal (Γ := Γ) H E π ω₁ ω₂) (hostMiddle Γ H E G g ω₂ k δ)
    (fun s s' => Reached Γ H E ω₁ s.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ s.1 s'.1 s'.2)
    (fun s => ∃ s', Later Γ H E ω₁ s.1 s' ∧ record Γ H E g s' = π ∧ Counted Γ H E g N ω₁ s') _ _ ?_ ?_ ?_ 𝒜 _ _ ⟨.refl, ?_⟩
  · rintro mv ⟨s, ⟨⟩⟩ hs
    exact leaves_mono (fun y hy ⟨s', h1, h2⟩ => hs ⟨s', .head hy h1, h2⟩) (hostReal_next π ω₁ ω₂ mv s)
  · rintro mv ⟨s, ⟨⟩⟩ ⟨s', z⟩ hg ⟨hr, hb⟩
    have tw : Twin (fun y y' => Hopeful Γ H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧
        Beside (Γ := Γ) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
        (hostReal (Γ := Γ) H E π ω₁ ω₂ mv (s, ())) (hostMiddle Γ H E G g ω₂ k δ mv (s', z)) := by
      have a := fun h => hP p Γ G H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have b := fun h => hR p Γ G H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have c := fun h => hO p Γ G H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have d := fun h => hN p Γ G H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      by_contra hn
      exact hn (c fun h => h.elim (fun h => hn (a (.inl h))) fun h => h.elim (fun h => hn (a (.inr h))) fun h =>
        h.elim (fun h => hn (b h)) fun h => hn (d h))
    refine tw.with_leaves (hostReal_next π ω₁ ω₂ mv s) fun a b hn hab ha => ?_
    have := hab ⟨hr.tail hn, ha⟩
    exact ⟨this.1, hr.tail hn, this.2⟩
  · rintro b ⟨s, ⟨⟩⟩ h
    refine ⟨⟨s, .refl, h.2, h.1.2.2.2.2⟩, ?_⟩
    rintro ⟨s', z⟩ ⟨hr, hb⟩
    obtain ⟨i, hi⟩ := h.1.2.2.1
    obtain ⟨e1, -⟩ := hK p Γ G H E g N π ω₁ ω₂ k δ s b.1 hL (hope ω₁ (b, s, ()) hr h) h.1.2.1 i hi
    refine ⟨⟨?_, fun hm => ?_⟩, ?_⟩
    · have := h.1.1
      rwa [e1] at this
    · obtain ⟨n, hd, ⟨j, hj⟩, hx⟩ := hb.log _ hm
      have I := (hI p Γ G H E ω₁).2 s hr h.1.2.2.2.2.1
      exact h.1.2.2.2.1 (root_unique I hj hi hd.2 h.1.2.1.2 (Option.some.inj (hd.1.symm.trans h.1.2.1.1)) ▸ hx)
    · have hs : s' = _ := hb.state
      subst hs
      exact h.2
  · exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, _, _, h, _⟩ => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil⟩
end Gyre.Reshare
