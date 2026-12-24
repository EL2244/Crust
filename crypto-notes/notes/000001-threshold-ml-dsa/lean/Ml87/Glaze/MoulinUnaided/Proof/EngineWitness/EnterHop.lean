import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Plan
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterHop`, cut to what is used here, with no constant changed.
open _root_.Common Common.Coin Shared.Circuit Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β : Type}

abbrev Stop (G : Setup) (α : Type) := α ⊕ Sent G × (Got G → PartyProg G α)
inductive Hops : PartyProg G α → Stop G α → Prop
  | ret (a : α) : Hops (.ret a) (.inl a)
  | coin {n k r} (i : Fin (n + 1)) : Hops (k i) r → Hops (.coin n k) r
  | draw {l : Moulin.Engine.Dist} {k r} (z : ℤ) : z ∈ (l.pmf false).support → Hops (k z) r → Hops (.ask (.draw l) k) r
  | fly (m : Sent G) (k) : Hops (.ask (.send m) k) (.inr (m, k))

theorem hops_of_mem {p : PartyProg G α} {r : Stop G α} (h : r ∈ (lawD false (upTo p)).support) : Hops p r := by
  rw [lawD_eq] at h
  induction p with
  | ret a =>
    have : r = .inl a := (PMF.mem_support_pure_iff _ _).1 h
    exact this ▸ .ret a
  | coin n k ih =>
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact .coin i (ih i hi)
  | ask x k ih =>
    cases x with
    | draw l =>
      obtain ⟨z, hz, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      exact .draw z hz (ih z hi)
    | send m =>
      have : r = .inr (m, k) := (PMF.mem_support_pure_iff _ _).1 h
      exact this ▸ .fly m k

theorem Hops.quiet_bind {q : PartyProg G β} (hq : Quiet q) {f : β → PartyProg G α} {r : Stop G α} (h : Hops (q >>= f) r) :
    ∃ x, Hops q (.inl x) ∧ Hops (f x) r := by
  induction q with
  | ret a => exact ⟨a, .ret a, h⟩
  | coin n k ih =>
    cases h with
    | coin i h => obtain ⟨x, h1, h2⟩ := ih i (hq i) h; exact ⟨x, .coin i h1, h2⟩
  | ask x k ih =>
    cases x with
    | draw l =>
      cases h with
      | draw z hz h => obtain ⟨x, h1, h2⟩ := ih z (hq.2 z) h; exact ⟨x, .draw z hz h1, h2⟩
    | send m => exact absurd hq.1 (by simp)

variable {F : Face G} (H : Bytes → Out) (U : Upper F)
def mid (p : Mid F α) (z : U.σ) : PMF (α × U.σ) := distM H (p.serve (around U) z)
variable {H U} {z : U.σ}
theorem mid_pure (a : α) : (a, z) ∈ (mid H U (pure a) z).support := (PMF.mem_support_pure_iff _ _).2 rfl
theorem mid_bind {p : Mid F β} {f : β → Mid F α} {b z' r} (h : (b, z') ∈ (mid H U p z).support)
    (h' : r ∈ (mid H U (f b) z').support) : r ∈ (mid H U (p >>= f) z).support := by
  unfold mid
  rw [serve_bind, lawM_bind, PMF.mem_support_bind_iff]
  exact ⟨_, h, h'⟩
theorem mid_map {p : Mid F β} (f : β → α) {b z'} (h : (b, z') ∈ (mid H U p z).support) :
    (f b, z') ∈ (mid H U (f <$> p) z).support := mid_bind h (mid_pure _)
theorem mid_coin {n} {k : Fin (n + 1) → Mid F α} (i) {r} (h : r ∈ (mid H U (k i) z).support) :
    r ∈ (mid H U (.coin n k) z).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨i, PMF.mem_support_uniformOfFintype i, h⟩
theorem mid_draw {l : Moulin.Engine.Dist} {x : ℤ} (h : x ∈ (l.pmf false).support) :
    (x, z) ∈ (mid H U (Coin.call (Top.draw false l)) z).support := by
  have : mid H U (Coin.call (Top.draw (F := F) false l)) z = (l.pmf false).map (·, z) := by
    unfold mid
    rw [← lawOf_built (askLaw H) l, ← lawM_eq, ← lawM_map]
    refine congrArg (distM H) ?_
    simp only [Coin.call, serve_ask, serve_ret, around, Bool.false_eq_true, if_false]
    exact bind_pure _
  rw [this]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨x, h, rfl⟩

theorem Hops.advance {p : PartyProg G α} {r : Stop G α} (h : Hops p r) :
    (r, z) ∈ (mid H U (Moulin.Engine.advance false p) z).support := by
  induction h with
  | ret a => exact mid_pure _
  | coin i _ ih => exact mid_coin i ih
  | draw x hx _ ih => exact mid_bind (mid_draw hx) ih
  | fly m k => exact mid_pure _

theorem together_round {P : Finset (Party G)} (hP : P.Nonempty) {hub n} {p : Party G → PartyProg G (Option α)} {k : Party G → Option α}
    (hk : k ∈ (lawD false (together P hub n p)).support) (hs : ∀ j ∈ P, (k j).isSome) :
    ∃ r : Party G → Stop G (Option α), (∀ j ∈ P, Hops (p j) (r j)) ∧ ((∀ j ∈ P, r j = .inl (k j)) ∨
      (∀ j ∈ P, (r j).isRight) ∧ ∃ n', k ∈ (lawD false (together P hub n' fun j =>
        (r j).elim pure fun x => x.2 (hub (fun i => (r i).elim (fun _ => {}) (·.1)) j))).support) := by
  cases n with
  | zero =>
    obtain ⟨j, hj⟩ := hP
    have : k = fun _ => none := by
      rw [together, lawD_pure] at hk; exact (PMF.mem_support_pure_iff _ _).1 hk
    simpa [this] using hs j hj
  | succ n =>
    rw [together, lawD_bind, PMF.mem_support_bind_iff] at hk
    obtain ⟨r, hr, hk⟩ := hk
    rw [lawD_eq, mem_support_family] at hr
    refine ⟨r, fun j hj => hops_of_mem ?_, ?_⟩
    · have := hr j; rw [if_pos hj] at this; rw [lawD_eq]; exact this
    · split_ifs at hk with h
      · exact .inr ⟨h, n, hk⟩
      · rw [lawD_pure, PMF.mem_support_pure_iff] at hk
        refine .inl fun j hj => ?_
        have := hs j hj
        rw [hk] at this ⊢
        rcases hrj : r j with a | x
        · simp [hrj]
        · simp [hrj] at this
end MoulinUnaided.Engine.Witness.Enter
