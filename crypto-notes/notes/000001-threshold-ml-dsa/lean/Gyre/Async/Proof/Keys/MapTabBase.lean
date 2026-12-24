import Gyre.Async.Proof.Keys.MapSpec
import Gyre.Async.Proof.Keys.Stage
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}

theorem rowsAt_range (s : Sd L) (b i r : ℕ) : InRange (.a r) (E.rowsAt ω Θ σ s b i r) := by
  unfold Env.rowsAt
  split_ifs
  · split
    · simp only [Env.rows]
      split_ifs with h
      · obtain ⟨x, hx⟩ := h.choose_spec.2.1 1 r i
        exact ⟨x, hx.symm⟩
      · exact InRange.zero _
    · exact InRange.zero _
  · split
    · simp only [Env.rowsM]
      split_ifs with h
      · obtain ⟨x, hx⟩ := h.choose_spec.2.1 b r i
        exact ⟨x, hx.symm⟩
      · exact InRange.zero _
    · exact InRange.zero _
theorem dmasks_range (s : Sd L) (R : ℕ → V L) (i : ℕ) (H : Header ℕ (V L)) (n : ℕ) :
    InRange (.mask n) (E.dmasks ω Θ s R i H n) := by
  simp only [Env.dmasks]
  split_ifs with h
  · obtain ⟨x, -, hx⟩ := Subalgebra.mem_map.1 (h.choose_spec.1 n)
    exact ⟨x, hx.symm⟩
  · exact InRange.zero _
theorem dmasks_mem (s : Sd L) (R : ℕ → V L) (i : ℕ) (H : Header ℕ (V L)) (n : ℕ) :
    E.dmasks ω Θ s R i H n ∈ inE L (degree s.committee) := by
  simp only [Env.dmasks]
  split_ifs with h
  · exact h.choose_spec.1 n
  · exact zero_mem _
theorem held_range (hΘ : Θ.Ranged) (s : Sd L) (i k : ℕ) :
    InRange (.share k) (held Θ.out s i k).1 ∧ InRange (.opn k) (held Θ.out s i k).2 := by
  unfold held
  cases s.out with
  | none => exact ⟨InRange.zero _, InRange.zero _⟩
  | some o => exact hΘ o.sid i k
theorem change_range (hΘ : Θ.Ranged) (s : Sd L) (b i : ℕ) (v : Val) : InRange v ((E.plan ω Θ σ).val E s b i v) := by
  unfold Plan.val
  split_ifs
  · split
    · exact rowsAt_range ..
    · simp only [Env.plan]
      split
      · exact dmasks_range ..
      · exact InRange.zero _
    · exact (held_range hΘ s i _).1
    · exact (held_range hΘ s i _).2
  · exact InRange.zero _

theorem scalar_mem {e : ℕ} {d : V L} (h : ∃ a : Fq, d = algebraMap Fq (V L) a) (c : Fin 3584) : d c ∈ field L e := by
  obtain ⟨a, rfl⟩ := h; exact algebraMap_mem _ a
theorem vec_mem {e m : ℕ} (w : Fin m → Fq) (c : Fin 3584) : (vec w : V L) c ∈ field L e := by
  simp only [vec]; exact algebraMap_mem _ _
theorem zero_mem' {e : ℕ} (c : Fin 3584) : (0 : V L) c ∈ field L e := (zero_mem (field L e) : (0 : L) ∈ _)
theorem change_mem (hΘ : Θ.Ranged) (s : Sd L) (b i : ℕ) (v : Val) (c : Fin 3584) :
    (E.plan ω Θ σ).val E s b i v c ∈ field L (degree s.committee) := by
  by_cases hp : E.p.pair s i i
  · simp only [Plan.val, hp, not_true, if_false]
    cases v with
    | a r => exact scalar_mem (rowsAt_range ..) c
    | mask n =>
      show (E.plan ω Θ σ).masks s b i n c ∈ _
      simp only [Env.plan]
      rcases dealtOf σ s b i with _ | ⟨ks, H⟩
      · exact zero_mem' c
      · obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 (dmasks_mem (E := E) (ω := ω) (Θ := Θ) s (E.rowsAt ω Θ σ s b i) i H n)
        show E.dmasks ω Θ s (E.rowsAt ω Θ σ s b i) i H n c ∈ _
        rw [← e]; exact hx
    | share k => show (held Θ.out s i k).1 c ∈ _; obtain ⟨w, e⟩ := (held_range hΘ s i k).1; rw [e]; exact vec_mem w c
    | opn k => show (held Θ.out s i k).2 c ∈ _; obtain ⟨w, e⟩ := (held_range hΘ s i k).2; rw [e]; exact vec_mem w c
  · simp only [Plan.val, hp, not_false_eq_true, if_true]
    exact zero_mem' c
theorem rawOf_mem {e : ℕ} {d : V L} (hd : ∀ c', d c' ∈ field L e) (u : Use) (c : Fin 3584) : rawOf u d c ∈ field L e := by
  have hs : (Pi.single 0 (d 0) : V L) c ∈ field L e := by
    by_cases h0 : c = 0
    · subst h0; rw [Pi.single_eq_same]; exact hd 0
    · rw [Pi.single_eq_of_ne h0]; exact zero_mem' c
  rcases u with ⟨_ | _ | _ | _⟩ | _ <;> first | exact hs | exact hd c
theorem move_mem (hΘ : Θ.Ranged) (s : Sd L) (b i l : ℕ) (u : Use) (c : Fin 3584) :
    rawOf u ((E.plan ω Θ σ).move E s b i l u) c ∈ field L (degree s.committee) := by
  have hv : ∀ v c', ((E.p.lag s l : Fq) • (E.plan ω Θ σ).val E s b i v) c' ∈ field L (degree s.committee) := fun v c' => by
    rw [Pi.smul_apply]; exact Subalgebra.smul_mem (field L _).toSubalgebra (change_mem hΘ s b i v c') _
  refine rawOf_mem (fun c' => ?_) u c
  cases u with
  | point v => exact hv v c'
  | part st v =>
    show (E.plan ω Θ σ).pads s st v i l c' ∈ _
    simp only [Env.plan]
    generalize pubOf σ s (Plan.preNo st) = o
    rcases o with _ | pub
    · cases st <;> exact zero_mem' c'
    · cases st with
      | pre k =>
        simp only [Env.pads]
        split_ifs with h
        · obtain ⟨a, e⟩ := h.choose_spec.2.1 v i l; rw [← e]; exact algebraMap_mem _ a
        · exact zero_mem' c'
      | _ => exact zero_mem' c'

theorem dealt_honest (hE : E.Fit) (h : Inside E ω σ) {s i ks H} (hd : DealtBy σ s i ks H) :
    ∃ sh, σ.Had (.joined s i sh) ∧ Dealing.HonestWith (E.c ω) s i H ks sh ∧ E.p.pair s i i := by
  obtain ⟨x, hx, ⟨sh, hj⟩, hm⟩ := hd
  have inv := Dealing.inv_reachF (Env.good hE).1 (from_of_reach h.reach)
  obtain ⟨-, j, sh', hj', hw⟩ := inv.facts x hx _ hm
  obtain ⟨rfl, rfl⟩ := (inv.once x hx).2 s _ _ _ _ hj hj'
  have hp := (inv.facts x hx _ hj).1
  have hc : E.p.cor x.party = false := inv.honest x hx
  refine ⟨sh, ⟨x, hx, hj⟩, hw, fun j hj => ?_⟩
  obtain rfl : j = i := by simpa using hj
  simp [hp, hc]
omit [Field L] [Algebra Fq L] in
theorem dealtOf_spec {s b i z} (h : dealtOf σ s b i = some z) : DealtBy σ s i z.1 z.2 ∧ z.2.b = b := by
  unfold dealtOf at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec
theorem dealtOf_eq (hE : E.Fit) (h : Inside E ω σ) {s i ks H} (hd : DealtBy σ s i ks H) :
    dealtOf σ s H.b i = some (ks, H) := by
  have he : ∃ z : List (List (V L)) × Header ℕ (V L), DealtBy σ s i z.1 z.2 ∧ z.2.b = H.b := ⟨(ks, H), hd, rfl⟩
  rw [dealtOf, dif_pos he]
  obtain ⟨hd', hb⟩ := he.choose_spec
  generalize he.choose = z at hd' hb
  obtain ⟨ks', H'⟩ := z
  obtain ⟨x, hx, ⟨sh, hj⟩, hm⟩ := hd
  obtain ⟨y, hy, ⟨sh', hj'⟩, hm'⟩ := hd'
  have inv := Dealing.inv_reachF (Env.good hE).1 (from_of_reach h.reach)
  have hp : y.party = x.party :=
    Option.some.inj ((inv.facts y hy _ hj').1.symm.trans (inv.facts x hx _ hj).1)
  obtain ⟨rfl, rfl⟩ := Ctx.always_oneDealingF (E.c ω) (Env.good hE).1 σ (from_of_reach h.reach) y hy x hx hp s _ _ _ _ hm' hm hb
  rfl
theorem heldOf_eq (hE : E.Fit) (h : Inside E ω σ) {s D} (hd : σ.Had (.held (.deal s 1 D))) : heldOf σ s = some D := by
  have he : ∃ D, σ.Had (.held (.deal s 1 D)) := ⟨D, hd⟩
  rw [heldOf, dif_pos he]
  have := Ctx.always_oneDecisionF (E.c ω) (Env.good hE).1 σ (from_of_reach h.reach) _ _ he.choose_spec hd rfl
  rw [(Entry.deal.inj this).2.2]
theorem joined_of_held (h : Inside E ω σ) {s b D} (hd : σ.Had (.held (.deal s b D))) : σ.Joined s := by
  obtain ⟨x, hx, hm⟩ := hd
  obtain ⟨-, s', k, e, j, sh, hj⟩ := Basic.held_okF (E.c ω) (from_of_reach h.reach) hx hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨j, sh, x, hx, hj⟩
end Gyre.Async.Coupling
