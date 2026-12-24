import Model.PB.RrBase
import Model.PB.Eng
import Model.PB.HistF
namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat}

theorem sim_live {s : SSt} (h : s.out = none) : ¬ (s.out.isSome = true) := by rw [h]; decide

theorem rr_hash (x : Bytes) : StepB E cap k j (.hash x) := by
  intro ⟨h, g⟩ ⟨s, ps⟩ τ f f' I L _ C
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [exF_map, exF_liftH, ex_map]
  refine ex_mono _ _ fun r hr => C.le _ _ _ _ ?_
  have hx : look r.2 x = some r.1 := by
    obtain ⟨a, ha, hr⟩ := supp_bind hr
    rw [supp_pure hr]; exact (PL.lazy_supp ha).1
  refine neutral L L.core L.out (live_cons L.live id) (run_ext _ hr) (fun x' y e => ?_) (formed_cons (by intro _ _ _ e; cases e))
    (fun _ => List.mem_cons_of_mem _) (blocks_le_cons I.1.legal _) ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl L.kr (.inr ⟨rfl, rfl⟩) (fun _ a => a) (fun _ a => .inl a)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩) rfl
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr hx
  · exact .inl e

theorem rr_new (R : Par) : StepB E cap k j (.new R) := by
  intro ⟨h, ⟨gs, w, d, xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L hl C
  have e : gs = coreOf s := L.core
  subst e
  rw [ex_coreF]
  unfold sim core2
  have ok : R.Ok := hl.2.2.2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [if_pos ok, exF_coin, ex_ofD]
  unfold newRun
  rw [E_map, E_map]
  refine E_mono _ fun ω => ?_
  rw [exF_ret]
  refine C.le _ _ _ _ (neutral L rfl L.out (live_cons L.live id) (Ext.refl _) (hash_cons (by intro _ e; cases e))
    (formed_cons (by intro _ _ _ e; cases e))
    (fun _ => List.mem_cons_of_mem _) (blocks_le_cons I.1.legal _) ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl L.kr (.inr ⟨rfl, rfl⟩) (fun _ a => a) (fun _ a => .inl a)
    (fun n R' x => ?_) (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩) rfl)
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun ω' => exists_congr fun t => ?_
  show (s.runs ++ [(R, ω, RunSt.init, none)])[n]? = _ ↔ s.runs[n]? = _
  by_cases c : n < s.runs.length
  · rw [List.getElem?_append_left c]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := s.runs) (by omega)]
    cases hh : n - s.runs.length <;> simp

theorem rr_store (n i p k' d) : StepB E cap k j (.store n i p k' d) := by
  intro ⟨h, ⟨gs, w, d', xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L _ C
  have e : gs = coreOf s := L.core
  subst e
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [exF_ret, ex_ret]
  exact C.le _ _ _ _ (neutral L rfl L.out (live_cons L.live id) (Ext.refl _) (hash_cons (by intro _ e; cases e))
    (formed_cons (by intro _ _ _ e; cases e))
    (fun _ => List.mem_cons_of_mem _) (blocks_le_cons I.1.legal _) ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl L.kr (.inr ⟨rfl, rfl⟩) (fun _ a => a) (fun _ a => .inl a)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩) rfl)

theorem won_zero {σ : Type} {h : VH} (g : σ) (τ : Tb) (hw : ¬ Won j h) : won j (h, g) τ = 0 := by
  unfold won; rw [decide_eq_false hw]; rfl
theorem won_le {σ : Type} (s : VH × σ) (τ : Tb) : won j s τ ≤ 1 := ind_le_one _
theorem mul_le_self {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 1) : a * b ≤ a := by
  have := Rat.mul_le_mul_of_nonneg_left hb ha; grind

theorem rr_forge (n k' M σ) : StepB E cap k j (.forge n k' M σ) := by
  intro ⟨h, g⟩ ⟨s, ps⟩ τ f f' I L hl C
  obtain ⟨H, H0, H1, H2⟩ := C.halt
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [exF_ret, ex_map]
  have st : ∀ b, Stuck (guarded E cap (core2 E k j)) ((VQ.forge n k' M σ, VA.bit b) :: h, g) :=
    fun b => stuck_left g (.inl ⟨_, List.mem_cons_self, trivial⟩)
  by_cases c : (VH.firsts h .keygen)[j]? = some n
  · obtain ⟨⟨i, p, d, hs⟩, hr, hM⟩ := hl.2.2.2
    have hn : n ∈ g.s.lin := (I.1.lin n).2 ⟨n, c, hr⟩
    obtain ⟨y0, -, rfl, ke⟩ := key_te I L (I.2.key n hn i p k' d hs).1
    have nm : M ∉ ps.msgs := by
      intro hm
      obtain ⟨m, hm, i', I', v, hf⟩ := L.msgs M hm
      obtain ⟨n0, c', hr'⟩ := (I.1.lin m).1 hm
      have : n0 = n := Option.some.inj (c'.symm.trans c)
      subst this
      exact hM m i' I' M v hr' hf rfl
    rw [H2 _ _ _ (stuck_right ps rfl)]
    have e : winF E k ({ s with out := some (M, σ) }, ps) τ = ((verifyProg E (k.key E y0.1) M σ).run lz τ).Pr (·.1) := by
      unfold winF; simp only [ke, nm, if_false]
    rw [e]
    unfold Dist.Pr
    rw [← E_mul_left]
    refine E_mono _ fun r => Rat.le_trans (H1 _ _ _ (st r.1)) ?_
    obtain ⟨b, τ'⟩ := r
    cases b
    · rw [won_zero _ _ (by intro w; exact w)]; simp
    · exact Rat.mul_le_mul_of_nonneg_left (won_le _ _) (H0 _)
  · refine Rat.le_trans (b := 0) ?_ (C.nn _ _)
    refine Rat.le_trans (ex_mono (f' := fun _ _ => 0) _ _ fun r _ => Rat.le_trans (H1 _ _ _ (st r.1)) ?_) (le_of_eq' (E_zero _))
    rw [won_zero _ _ (by cases r.1 <;> first | exact c | exact fun w => w)]; simp

end E2E.PB.Rr
