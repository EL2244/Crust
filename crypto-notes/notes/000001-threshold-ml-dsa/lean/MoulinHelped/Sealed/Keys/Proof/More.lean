import MoulinHelped.Sealed.Keys.Proof.Bound
import MoulinHelped.Sealed.Keys.Proof.World
import MoulinHelped.Sealed.Proof.More
/-! # Few forks in the game -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {W : Wire G}

theorem desk_keeps (hG : G.Ok) {i} {q : Desk G} (hq : q.Fit (fun _ _ => True) i) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y =>
    y.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.mark, z.1.Ok := by
  have h : Prices (G := G) i (fun _ => 0) (fun _ _ => True) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)
  refine Pay.both₀ ((pay_desk h hG hq x).mono (by simp [price, rate]) fun y u => u.1 (.inr fun _ _ => trivial)) ?_
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret nofun
  · rw [Desk.step]; split
    swap; · exact .ret nofun
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret nofun) fun _ => .ret nofun
  · exact .ret nofun
  · rw [Desk.step]; split
    swap; · exact .ret nofun
    rename_i b e
    refine Pay.bind (n := 0) (m := 0) ((pay_seat h hG (hq.1 _ _ e) ..).up (by simp [price, rate])) fun y hy => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret nofun
    refine .ret fun z m => ?_
    dsimp only at m; split_ifs at m <;> cases m
    exact (hy _ rfl).1.1.1
/-- Only the parties of G.corrupt are corrupt, each desk is fit, and each session has a task that passed its tests. -/
def Steady (c : Config (layered W)) : Prop := (∀ j, c.log.Corrupt j → j ∈ G.corrupt) ∧ (∀ i, (c.state i).2.Fit (fun _ _ => True) i) ∧ ∀ t rid, Ran c.log t rid → t.Ok
theorem steady_step (hG : G.Ok) (x) {c : Config (layered W)} (h : Steady c) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => Steady y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((layered W).step i run x v (c.state i)) 0 fun y => y.2.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.1.mark, z.1.Ok :=
      Pay.map _ ((desk_keeps (W := W) hG (h.2.1 i) x).via fun _ => Pay.free _)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simpa only [update_self] using u.1
      · have := h.2.1 j
        rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
        exact this
    · obtain ⟨y, l'⟩ := y; cases e'; exact u.2 _ e
theorem good_of {c : Config (layered W)} (s : Steady c) {S : Finset (Party G)} {ρ e rid} (sub : S ⊆ G.members ρ) (hG : G.Ok)
    (few : #{j ∈ S \ G.corrupt | ¬ (ages c.log j rid).Nodup} ≤ e) (many : G.f ρ + e < #S) : ∃ g ∈ S, Good c.log g rid := by
  by_contra u
  have : S ⊆ (G.members ρ ∩ G.corrupt) ∪ {j ∈ S \ G.corrupt | ¬ (ages c.log j rid).Nodup} := fun j v => by
    by_cases b : j ∈ G.corrupt
    exacts [mem_union_left _ (mem_inter.2 ⟨sub v, b⟩), mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨v, b⟩, fun g => u ⟨j, v, fun x => b (s.1 j x), g⟩⟩)]
  have := (card_le_card this).trans (card_union_le ..)
  have := (hG.2 ρ).2.1
  omega
theorem budget_of (hG : G.Ok) {e e' : ℕ → ℕ} (few : Bears G e e') {c : Config (layered W)} (s : Steady c) (h : Forked c.log e e') : Budget c.log := fun t rid m => by
  have ok := s.2.2 t rid m; have k := h t rid m
  cases t with
  | batch S key K => exact good_of s ((signers_in _).trans ok.1) hG k ((few _ (ok.2.1.mono ok.1)).1.trans_le (enough_signers rfl ok))
  | keygen ρ =>
    obtain ⟨g, a, b⟩ := good_of (S := G.members ρ) s (Subset.refl _) hG k (few _ ok.2.1).2
    exact ⟨g, mem_union_left _ a, b⟩
  | reshare S key ρ =>
    rcases k with k | k
    · obtain ⟨g, a, b⟩ := good_of (S := S) s ok.1 hG k ((few _ (ok.2.1.mono ok.1)).1.trans_le ok.2.2.1)
      exact ⟨g, mem_union_left _ a, b⟩
    · obtain ⟨g, a, b⟩ := good_of (S := G.members ρ) s (Subset.refl _) hG k (few _ ok.2.2.2.2.2).2
      exact ⟨g, mem_union_right _ a, b⟩
theorem bears_some (hG : G.Ok) : Bears G (fun ρ => G.threshold ρ - 1 - G.f ρ) G.f := fun ρ ne => by
  obtain ⟨⟨-, a⟩, b, -⟩ := (hG.2 ρ).2.2.resolve_left ne.ne_empty
  have := (le_max_right ..).trans b
  dsimp only; omega
theorem steady_start : Pay (fun _ => 0) (start' W) 0 fun y => Steady y.2 :=
  .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
    .ret ⟨fun j v => by obtain ⟨k, v, e⟩ := List.mem_map.1 v; cases e; exact mem_toList.1 v, fun _ => ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩,
      fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp at v⟩)
theorem borne_holds : Borne := fun G hG => And.intro (bears_some hG) fun W e e' A few => by
  have := countable_oracle (G := G)
  rw [adv_eq', forgery, adv_eq' forged A]
  refine on_le _ (fun _ c c' => c = c' ∧ Steady c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, steady_start.support g y m⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · subst u
    simp only [forged, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Stored c.log f.1 ∧ ¬ Excused c.log f.1 f.2.1 ∧ Forked c.log e e' ∧ Capped c.log
    · simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, budget_of hG few s v.2.2.2.1]
    · simp [v]
end MoulinHelped.Sealed.Keys
