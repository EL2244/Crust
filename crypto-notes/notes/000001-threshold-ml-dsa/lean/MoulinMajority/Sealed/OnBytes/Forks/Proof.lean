import MoulinMajority.Sealed.OnBytes.Forks.Statement
import MoulinMajority.Sealed.OnBytes.Proof.More
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # Few forks in the game on bytes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem adv_bytes (win : Goal (onBytes N) α) (A) : (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt win A =
    (Game.on (Octet.law G) (begun (onBytes N) G.corrupt <$> (onBytes N).setup) (Model.static fun c => c.T - 1 : Model (onBytes N)).answer
      fun a g => (fun b => decide b) <$> win a g).chance A := by
  rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
  simp only [Hop.play, _root_.map_bind]
theorem sound_bytes (hG : G.Ok) (x) {c : Config (onBytes N)} (h : Sound (asRead c)) :
    Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (onBytes N)).answer x c) 0 fun y => Sound (asRead y.2) := by
  rw [answer_left]
  refine Pay.via (w := fun _ => 0) ?_ fun _ => Pay.free _
  cases x with
  | oracle z => exact ⟨le_rfl, fun _ => .ret h⟩
  | corrupt i => exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact .ret h
    intro _ _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun o _ => Pay.map _ ?_
    refine Pay.mono (n := 0) (Pay.via (w := fun _ => 0) ((desk_keeps (D := N.form) hG (h.2.1 i) i _ o).via fun _ => Pay.free _) fun _ => Pay.free _) le_rfl fun y u =>
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j p a m => ?_, fun j r z w t rid n l m => (List.mem_cons.1 m).elim (fun e => ?_) (h.2.2 _ _ _ _ _ _ _ _)⟩
    · by_cases e : j = i
      · subst e; simp only [asRead, stepped, update_self] at m; exact u.1 p a m
      · exact h.2.1 j p a (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e ((c.state i).1, y.2) c.state ▸ m)
    · obtain ⟨⟨w', o'⟩, d⟩ := y; cases e; exact u.2 _ rfl
theorem forked_le (e : ℕ → ℕ) (hG : G.Ok) (few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) (win : Goal (layered N.form) α) (A) :
    reachForked N e win A ≤ reach N win A := by
  have : ∀ z, Countable (Octet.Ans G z) := fun z => by
    rcases z with z | z
    exacts [countable_turned (G := G) (.inr (.inl z)), countable_turned (G := G) (.inl z)]
  rw [reachForked, reach, adv_bytes, adv_bytes]
  refine on_le _ (fun _ c c' => c = c' ∧ Sound (asRead c)) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (sound_bytes hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start N.form × Config (onBytes N) => Sound (asRead y.2)) (.map _ ?_) g y m
    refine Pay.via (w := fun _ => 0) ?_ fun _ => Pay.free _
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret ⟨fun j v => by
        obtain ⟨k, v, e⟩ := List.mem_map.1 ((asRead_bad ..).1 v); cases e; exact mem_toList.1 v, fun _ _ _ v => (by cases v),
        fun _ _ _ _ _ _ _ _ v => by simp [asRead, begun] at v⟩
  · subst u
    simp only [_root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_mono fun v => ⟨v.1, fewHits G V N.form _ e hG s.1 fun i run x y t rid n l m => ?_⟩)
    have ok := s.2.2 _ _ _ _ _ _ _ _ m
    exact ⟨ok, v.2 _ _ _ _ _ _ _ _ m, few _ (ok.2.1.mono ok.1)⟩
end MoulinMajority.Sealed.OnBytes
