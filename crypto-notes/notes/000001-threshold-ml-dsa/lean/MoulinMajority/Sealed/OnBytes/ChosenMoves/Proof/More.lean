import MoulinMajority.Sealed.OnBytes.ChosenMoves.Claims
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Top
import MoulinMajority.LateNames.Proof.KeyOnly
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.World
import MoulinMajority.Sealed.OnBytes.Proof.More
/-! # Few forks in the game -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {W : Wire G}

theorem give_ok (hG : G.Ok) {i} {q : Desk G} (hq : q.Fit (fun _ _ => True) i) (p x) : Pay (fun _ => 0) (q.give i W p x) 0 fun y => ∀ z ∈ y.1.mark, z.1.Ok := by
  have h : Prices (G := G) (fun _ => 0) (fun _ _ => True) 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)
  rw [Desk.give]; split
  swap; · exact .ret nofun
  rename_i b e
  refine Pay.bind (n := 0) (m := 0) ((pay_seat h hG (hq.1 _ _ e) ..).up (by simp [price, rate])) fun y hy => ?_
  rcases y with _ | ⟨y, b', r⟩
  · exact .ret nofun
  refine .ret fun z m => ?_
  dsimp only at m; split_ifs at m <;> cases m
  exact (hy _ rfl).1.1.1
theorem desk_keeps (hG : G.Ok) {i} {q : Desk G} (hq : q.Fit (fun _ _ => True) i) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y =>
    y.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.mark, z.1.Ok := by
  have h : Prices (G := G) (fun _ => 0) (fun _ _ => True) 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)
  refine Pay.both ((pay_desk_fit h hG hq x).mono (by simp [price, rate]) fun y u => u (.inr fun _ _ => trivial)) ?_
  rcases x with x | ⟨p, t, z, l⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .ret nofun
  · unfold Desk.step; dsimp only; split
    swap; · exact .ret nofun
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => pay_ite (fun _ => .ret nofun) fun _ =>
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret nofun) fun _ => .ret nofun
  · exact .ret nofun
  · exact give_ok hG hq ..
  · exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (give_ok hG hq ..) fun _ u => .ret u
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
theorem budget_of (hG : G.Ok) {e : ℕ → ℕ} (few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) {c : Config (layered W)} (s : Steady c)
    (h : Forked c.log e) : Budget c.log := fun t rid m => by
  have ok := s.2.2 t rid m
  by_contra u
  have sub : t.signers ⊆ (if t matches .batch .. then t.signers else everyone t) := by
    split_ifs; exacts [Subset.refl _, (signers_in t).trans subset_union_left]
  have : t.signers ⊆ (G.members t.committee ∩ G.corrupt) ∪ {j ∈ t.signers \ G.corrupt | ¬ (ages c.log j rid).Nodup} := fun j v => by
    by_cases b : j ∈ G.corrupt
    exacts [mem_union_left _ (mem_inter.2 ⟨ok.1 (signers_in t v), b⟩),
      mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨v, b⟩, fun g => u ⟨j, by cases t <;> exact sub v, fun x => b (s.1 j x), g⟩⟩)]
  have := (card_le_card this).trans (card_union_le ..)
  have := (hG.2 t.committee).2.1; have := enough_signers ok; have := h t rid m; have := few _ (ok.2.1.mono ok.1)
  omega
theorem steady_start : Pay (fun _ => 0) (start' W) 0 fun y => Steady y.2 :=
  .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
    .ret ⟨fun j v => by obtain ⟨k, v, e⟩ := List.mem_map.1 v; cases e; exact mem_toList.1 v, fun _ => ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩,
      fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp at v⟩)
end MoulinMajority.Sealed.OnBytes.ChosenMoves
