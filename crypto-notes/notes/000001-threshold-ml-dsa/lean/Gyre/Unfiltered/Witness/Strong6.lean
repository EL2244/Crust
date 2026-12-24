import Gyre.Unfiltered.Witness.Play4
import Gyre.Unfiltered.Witness.Strong2
import Gyre.Unfiltered.Witness.Strong5
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

variable {A : Mat} {t : Vec 6 Fq} {rho : Fin 32 → Fin 256} {m : Bytes} {edit : Forgery → Forgery}
  {f : Forgery}

theorem leaf_verify {H : Bytes → Coin.P Out} (l : Leaf (verify H rho A t f) true) : infNorm f.z < 524288 - 196 := by
  obtain ⟨⟨mu, w1⟩, _, l⟩ := leaf_bind.1 l
  obtain ⟨o, _, l⟩ := leaf_bind.1 l
  exact (of_decide_eq_true (leaf_pure.1 l).symm).1

theorem leaf_winsStrongly {s : St × List Forgery} (l : Leaf (winsStrongly A rho t f s) true) :
    infNorm f.z < 524288 - 196 ∧ f ∉ s.2 := by
  obtain ⟨b, lb, l⟩ := leaf_bind.1 l
  have e := (leaf_pure.1 l).symm
  rw [Bool.and_eq_true] at e
  obtain ⟨rfl, e⟩ := e
  exact ⟨leaf_verify lb, of_decide_eq_true e⟩

theorem verify_zero {s : St} (hs : s.set = fun _ => none) (hz : infNorm f.z ≤ 523596) (hc : f.ct = take 48 fun _ => 0) :
    Under (fun _ _ => 0) (verify s.hash rho A t f) true := by
  obtain ⟨⟨mu, w1⟩, u⟩ := Under.total (fun _ _ => 0) (recompute Coin.call rho A t f)
  have d : decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 fun _ => 0) = true :=
    decide_eq_true ⟨hz.trans_lt (by norm_num), hc⟩
  rw [Unfiltered.Witness.hash_eq hs, ← d]
  exact u.bind ((Under.call _).bind (.ret _))

theorem copier_meets : Meets (copier m edit) 4 1 := fun _ _ _ _ => by
  refine ⟨?_, ?_⟩ <;> refine steps_calls rfl ?_ 9 <;> refine ⟨Nat.zero_le _, fun _ => steps_calls rfl ?_ 6⟩
  · refine ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩⟩
    exact ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ =>
      ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · refine ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩⟩
    exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
      ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩

variable {last : Mat → (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P Bool}

theorem copier_zero (big : ∀ A rho t s, ¬ Leaf (last A rho t large s) true)
    (listed : ∀ A rho t g s, g.msg ∈ s.msgs → ¬ Leaf (last A rho t (edit g) (s, [g])) true) :
    Coin.Pr (strongWith (copier m edit) last) = 0 := by
  refine Pr_zero_under fun h u => ?_
  obtain ⟨A, _, u⟩ := under_bind u
  obtain e | ⟨rho, s1, t, v, f, ⟨s, l⟩, u₁, u⟩ := under_listing u
  · cases e
  obtain e | ⟨g, e, e', hg⟩ := copier_all u₁ <;> dsimp only at e
  · exact big A rho t _ (e ▸ u.leaf)
  · dsimp only at e'
    rw [e, e'] at u
    exact listed A rho t g s hg u.leaf

theorem copier_pos (H : ∀ rho g s, s.set = (fun _ => none) → g.msg ∈ s.msgs → infNorm g.z ≤ 523596 →
    g.ct = take 48 (fun _ => 0) → Under (fun _ _ => 0) (last 0 rho 0 (edit g) (s, [g])) true) :
    0 < Coin.Pr (strongWith (copier m edit) last) := by
  refine Under.Pr_pos (h := fun _ _ => 0) ((Under.unif (0 : Mat)).bind (listing_under fun rho v => ?_))
  obtain ⟨g, s, u, hs, hm, hz, hc⟩ := copier_path (m := m) (edit := edit) (rho := rho) v
  exact ⟨_, _, u, H rho g s hs hm hz hc⟩

theorem large_refused : ¬ infNorm large.z < 524288 - 196 := by have := large_norm; omega

theorem copy_loses : CopyLoses := fun m => by
  refine ⟨copier_meets, ?_, copier_pos fun rho g s hs _ hz hc => verify_zero hs hz hc⟩
  exact copier_zero (last := winsStrongly) (fun _ _ _ _ l => large_refused (leaf_winsStrongly l).1)
    fun _ _ _ _ _ _ l => (leaf_winsStrongly l).2 List.mem_cons_self

theorem otherHints_ne (g : Forgery) : otherHints g ∉ [g] := fun e => by
  have := congrFun (congrArg Forgery.h (List.mem_singleton.1 e)) 0
  exact (Bool.not_ne_self _) this

theorem change_can_win : ChangeCanWin := fun m => by
  have win (rho g) (s : St) (hs : s.set = fun _ => none) (hz : infNorm g.z ≤ 523596) (hc : g.ct = take 48 fun _ => 0) :
      Under (fun _ _ => 0) (winsStrongly 0 rho 0 (otherHints g) (s, [g])) true := by
    refine (verify_zero (f := otherHints g) hs hz hc).bind ?_
    rw [decide_eq_true (otherHints_ne g)]
    exact .ret _
  refine ⟨copier_meets, ?_, copier_pos (last := winsStrongly) fun rho g s hs _ hz hc => win rho g s hs hz hc,
    copier_pos fun rho g s hs hm hz hc => (win rho g s hs hz hc).bind ?_⟩
  · rw [← realWith_wins, ← (strongWith_eqv _ wins).Pr]
    exact copier_zero (fun _ _ _ _ l => large_refused (leaf_wins l).1) fun _ _ _ _ _ hg l => (leaf_wins l).2 hg
  · rw [decide_eq_true ⟨hm, g, List.mem_cons_self, rfl⟩]
    exact .ret _

end Gyre.Unfiltered.StrongWitness
