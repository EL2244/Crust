import Refine.Glaze.Proof.Carried.Base
import Common.Threshold.Proof.Fixed
/-! # The coupling over a whole run -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (fixed_bind fixed_bind' fixed_map)
variable {Y : Setup} {α β : Type}

theorem bind_le {p : PMF α} {f f' : α → PMF β} {b : β} (h : ∀ a ∈ p.support, f a b ≤ f' a b) : p.bind f b ≤ p.bind f' b := by
  simp only [PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases c : a ∈ p.support
  · exact mul_le_mul_right (h a c) _
  · rw [(PMF.apply_eq_zero_iff p a).2 c, zero_mul, zero_mul]
theorem below_bind' (g : Y.Tables) (p : Below Y α) (f : α → Below Y β) (c : Config Y.S) :
    below g (p.bind f) c = (below g p c).bind fun r => below g (f r.1) r.2 := by
  rw [below, Common.Prog.serve_bind, fixed_bind']; rfl

/-- The ideal coins keep what was taken, and make pools below 2^16 attempts. -/
theorem coins_keep {bad c} {x : Ask₃ Y.G} {z : Ideal Y.G} {r} (h : r ∈ (ideal₂ (Γ := Y.G) bad c x.1 z).support)
    (hs : ∀ id, ∀ p ∈ z.coins id, p.blocks * Y.ρ.K < 2 ^ 16) :
    (∀ id, ∀ p ∈ r.2.coins id, p.blocks * Y.ρ.K < 2 ^ 16) ∧ ∀ i id, Took z i id → Took r.2 i id := by
  obtain ⟨x, hx⟩ := x
  cases x with
  | make id S B last named =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    dsimp only
    split
    · rename_i e
      refine ⟨fun id' p hp => ?_, fun i id' ⟨p, hp, t⟩ => ⟨p, ?_, t⟩⟩
      · by_cases c : id' = id
        · subst c; simp only [update_self, Option.mem_def, Option.some.injEq] at hp; subst hp; exact e.2.2.2.1
        · exact hs id' p (by simpa only [update_of_ne c] using hp)
      · have : id' ≠ id := fun c => by rw [c, e.2.1] at hp; cases hp
        simpa only [update_of_ne this] using hp
    · exact ⟨hs, fun _ _ t => t⟩
  | take id S B =>
    simp only [ideal₂] at h
    split at h
    · rename_i i p ep
      split at h
      · obtain ⟨u, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
        refine ⟨fun id' q hq => ?_, fun j id' ⟨q, hq, t⟩ => ?_⟩
        · by_cases c : id' = id
          · subst c; simp only [update_self, Option.mem_def, Option.some.injEq] at hq; subst hq; exact hs _ p ep
          · exact hs id' q (by simpa only [update_of_ne c] using hq)
        · by_cases c : id' = id
          · subst c
            obtain rfl := Option.mem_unique hq ep
            exact ⟨_, update_self .., Finset.mem_insert_of_mem t⟩
          · exact ⟨q, by simpa only [update_of_ne c] using hq, t⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
        exact ⟨hs, fun _ _ t => t⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
      exact ⟨hs, fun _ _ t => t⟩
  | _ => cases hx

variable (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
theorem coupled_oracle (z : Y.Point) : Coupled K g pub dealt (.inl z) := fun s t c h =>
  ⟨.pure (g z, s, t, c), by rw [PMF.pure_map]; rfl, by rw [PMF.pure_map]; rfl, fun a ha => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact h⟩
theorem coupled_still {y : Y.Point ⊕ Move Y} (v : Replies Y y) (h1 : ∀ s, host K g dealt y s = .pure (v, s))
    (h2 : ∀ t c, below g (front K.φ pub.1 y t) c = .pure ((v, t), c)) : Coupled K g pub dealt y := fun s t c h =>
  ⟨.pure (v, s, t, c), by rw [PMF.pure_map, h1], by rw [PMF.pure_map, h2], fun a ha => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact h⟩
theorem coupled_coins (c₀ : Option (Party Y.ρ)) (x : Ask₃ Y.G) : Coupled K g pub dealt (.inr (.coins c₀ x)) := fun s t c h => by
  have bad : c.log.Corrupt = (· ∈ Y.C) := funext fun i => propext (h.corrupt i)
  have e : below g (front K.φ pub.1 (.inr (.coins c₀ x)) t) c = (fixed g (Y.model.answer (.ideal c₀ x) c)).map fun r => ((r.1, t), r.2) := by
    show fixed g (Prog.bind (Y.model.answer (.ideal c₀ x) c) fun r => .ret ((r.1, t), r.2)) = _
    rw [fixed_bind']; rfl
  by_cases hc : ∀ i ∈ c₀, i ∈ Y.C
  · refine ⟨(ideal₂ (Γ := Y.G) (· ∈ Y.C) c₀ x.1 s.ideal).map fun r => (some r.1, { s with ideal := r.2 }, t, { c with shared := r.2 }), ?_, ?_,
      fun a ha => ?_⟩
    · rw [host, if_pos hc, PMF.map_comp]; rfl
    · rw [e, Common.Threshold.Model.answer, if_pos (by rwa [bad]), fixed_map, PMF.map_comp, PMF.map_comp, bad, h.ideal]
      exact congrArg (PMF.map _) (PMF.bind_pure _)
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      obtain ⟨k1, k2⟩ := coins_keep hr h.sizes
      exact { h with ideal := rfl, sizes := k1, took := fun i hi id x => k2 i id (h.took i hi id x) }
  · refine ⟨.pure (none, s, t, c), ?_, ?_, fun a ha => ?_⟩
    · rw [host, if_neg hc, PMF.pure_map]
    · rw [e, Common.Threshold.Model.answer, if_neg (by rwa [bad]), PMF.pure_map]; exact PMF.pure_map _ _
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact h
theorem coupled_all (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (y : Y.Point ⊕ Move Y) : Coupled K g pub dealt y := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact coupled_oracle K g pub dealt z
  · by_cases c : HasSigner i S
    · exact h Y K g pub dealt hg hk i S x trivial c
    · exact coupled_still K g pub dealt none (fun s => by rw [host, if_pos c]) fun t c' => by unfold front; dsimp only; rw [if_pos c]; rfl
  · exact coupled_coins K g pub dealt c x

theorem run_le (hf : ∀ y, Coupled K g pub dealt y) (F : α → Hosted Y → PMF Prop) (F' : α → Config Y.S → PMF Prop)
    (hF : ∀ a s t c, Sim g pub dealt s t c → F a s True ≤ F' a c True) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α) :
    ∀ s t c, Sim g pub dealt s t c → ((lawWith (host K g dealt) p s).bind fun z => F z.1 z.2) True ≤
      ((below g (p.serve (front K.φ pub.1) t) c).bind fun z => F' z.1.1 z.2) True := by
  induction p with
  | ret a =>
    intro s t c h
    rw [lawWith, PMF.pure_bind, show below g ((Prog.ret a).serve (front K.φ pub.1) t) c = .pure ((a, t), c) from rfl, PMF.pure_bind]
    exact hF a s t c h
  | draw l k ih =>
    intro s t c h
    rw [lawWith, PMF.bind_bind, show below g ((Prog.draw l k).serve (front K.φ pub.1) t) c =
      l.bind fun b => below g ((k b).serve (front K.φ pub.1) t) c from rfl, PMF.bind_bind]
    exact bind_le fun b _ => ih b s t c h
  | ask x k ih =>
    intro s t c h
    obtain ⟨p, e1, e2, hp⟩ := hf x s t c h
    rw [lawWith, Prog.serve, below_bind', PMF.bind_bind, PMF.bind_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_le fun a ha => ih _ _ _ _ (hp a ha)

end Refine.Glaze.Play
