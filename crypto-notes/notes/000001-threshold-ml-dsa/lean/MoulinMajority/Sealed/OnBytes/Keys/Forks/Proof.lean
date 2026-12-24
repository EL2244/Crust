import MoulinMajority.Sealed.OnBytes.Keys.Forks.Statement
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.More
import MoulinMajority.Sealed.OnBytes.Keys.Tables.Games
/-! # Few forks in the game on bytes with key generation -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem steady_bytes (hG : G.Ok) (x) {c : Config (onBytes T K G)} (h : Steady (RealKem.plain (asRead c))) :
    Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer x c) 0 fun y => Steady (RealKem.plain (asRead y.2)) := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((onBytes T K G).step i run x v (c.state i)) 0 fun y => y.2.1.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.1.mark, z.1.Ok :=
      (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun o _ =>
        Pay.map _ ((((desk_keeps (W := T.wire) hG (h.2.1 i) o).via fun _ => Pay.free _).serve (fun _ _ => Pay.free _) _).via fun _ => Pay.free _)).via fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simpa only [RealKem.plain, asRead, update_self] using u.1
      · have := h.2.1 j
        simp only [RealKem.plain, asRead] at this ⊢
        rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
        exact this
    · obtain ⟨y, l'⟩ := y; cases e'; exact u.2 _ e
theorem reach_mono (hG : G.Ok) {β : Type} (p : α → Config (layered (T.wire (G := G))) → Prog (Oracle G) (Oracle.Ans G) β) {P Q : α → Config (layered (T.wire (G := G))) → β → Prop}
    (h : ∀ a c b, Steady c → P a c b → Q a c b) (A) :
    reach T K (fun a g => do pure (P a g (← p a g))) A ≤ reach T K (fun a g => do pure (Q a g (← p a g))) A := by
  have : ∀ z, Countable (Octet.Ans G z) := fun z => by
    rcases z with (z | z) | x
    exacts [countable_turned (G := G) (.inr (.inl (.inl z))), countable_turned (G := G) (.inl (.inl z)), countable_turned (G := G) (.inl (.inr x))]
  have e (win : Goal (onBytes T K G) α) : (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt win A =
      (Game.on (Octet.law G) (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup) (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer
        fun a g => (fun b => decide b) <$> win a g).chance A := by
    rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [reach, reach, e, e]
  refine on_le _ (fun _ c c' => c = c' ∧ Steady (RealKem.plain (asRead c))) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_bytes hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start T K G × Config (onBytes T K G) => Steady (RealKem.plain (asRead y.2))) (.map _ ?_) g y m
    refine Pay.via (w := fun _ => 0) ?_ fun _ => Pay.free _
    exact Pay.bind (n := 0) (m := 0) (P := fun y => ∀ i, (y.2.1 i).2 = {})
      (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => rfl) fun y u =>
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret ⟨fun j v => by
        obtain ⟨k, v, e⟩ := List.mem_map.1 ((asRead_bad ..).1 (RealKem.plain_corrupt.1 v)); cases e; exact mem_toList.1 v,
        fun i => by show Desk.Fit _ i (y.2.1 i).2; rw [u i]; exact ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩,
        fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp [RealKem.plain, asRead, begun] at v⟩
  · subst u
    simp only [Common.via_bind, Common.via_pure, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun v => v.imp_left (h _ _ _ s))
theorem borne_holds : Borne := fun _ T _ _ hG few =>
  ⟨reach_mono hG (fun (f : Claim) g => (layered T.wire).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)
      fun _ _ _ s v => ⟨v.1, v.2.1, v.2.2.1, budget_of hG few s v.2.2.2.1, v.2.2.2.2⟩,
    reach_mono hG (fun (f : Claim) g => (layered T.wire).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)
      fun _ _ _ s v => ⟨v.1, v.2.1, v.2.2.1, budget_of hG few s v.2.2.2.1, v.2.2.2.2⟩,
    reach_mono hG found fun _ _ _ s v => ⟨v.1, budget_of hG few s v.2.1, v.2.2⟩⟩
end MoulinMajority.Sealed.OnBytes.Keys.Making
