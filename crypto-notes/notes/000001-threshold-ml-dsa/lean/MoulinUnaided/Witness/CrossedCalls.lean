import MoulinUnaided.Witness.Crossed
import MoulinUnaided.Proof.Active.ChainCalls
/-! # The solver against the KEM needs its table

In the session of `Witness/Crossed`, party 0 gets one foreign ciphertext and then reads many streams under the one key that it makes. -/
noncomputable section
namespace MoulinUnaided.Crossed.Witness
open Classical Common Common.Channels Function
open KeyChain (Context)

variable {K₀ K X Y : Type} {κ : Capsule K₀}
def rereads : ℕ → Game κ K Y | 0 => .ret True | N + 1 => .ask (.inr (false, false, false)) fun _ => rereads N
/-- Party 0 gets the ciphertext `c` once, and then reads `N` streams. -/
def handedOnce (c : κ.CT) (N : ℕ) : Game κ K Y := .ask (.inl (.inr (.inr (((), false), (1 : Fin 4), (0 : Fin 2), c)))) fun _ => rereads N
/-- **Without its table the solver asks at each read, and with it once.** The ciphertext `c` is not the challenge `c₀`, and no encapsulation to the
challenge key gives it. The program makes each host decapsulate one ciphertext at most. -/
def Repeats : Prop := Always fun _ _ _ _ κ _ _ _ _ _ _ F₀ F hashed => ∀ e c₀ k c N, c ≠ c₀ → (∀ x ∈ (κ.encaps e).support, x.1 ≠ c) →
  let D := handedOnce c N; let B := toCca F₀ (network id F hashed D) (0 : Fin 4) (e, c₀, k)
  Asking D 0 N 1 ∧ (∀ m, Law.Calls Sum.isRight B m → N ≤ m) ∧ (tabled B).Calls Sum.isRight 1 ∧ (0 < N → ¬ Law.Calls Sum.isRight (tabled B) 0)

/-! ## Proofs -/
theorem each_mem {β : Type} {n : ℕ} {f : Fin n → PMF β} {v} (h : v ∈ (each n f).support) (i) : v i ∈ (f i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hw) i
theorem untabled {O : Type} {RO : O → Type} {p : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop} (h : Law.Calls Sum.isRight (tabled p) 0) :
    Law.Calls Sum.isRight p 0 := by
  induction p with
  | ret => trivial
  | draw d k ih => exact fun b m => ih b (h b m)
  | ask y k ih => rcases y with y | c; exacts [⟨le_rfl, fun r => ih r (h.2 r)⟩, absurd h.1 (show ¬ 1 ≤ 0 by decide)]
theorem rereads_calls (o) (N) {m} (h : (o (.inr (false, false, false))).toNat * N ≤ m) : (rereads N : Game κ K Y).Calls o m := by
  induction N generalizing m with
  | zero => trivial
  | succ N ih => rw [mul_add_one] at h; exact ⟨by omega, fun _ => ih (by omega)⟩
theorem asking (c : κ.CT) (N) : Asking (handedOnce c N : Game κ K Y) 0 N 1 :=
  ⟨⟨le_rfl, fun _ => rereads_calls _ _ (zero_mul _).le⟩, ⟨Nat.zero_le _, fun _ => rereads_calls _ _ (one_mul _).le⟩,
    fun _ => ⟨Bool.toNat_le _, fun _ => rereads_calls _ _ ((zero_mul _).le.trans (Nat.zero_le _))⟩⟩
theorem repeats : Repeats := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed e c₀ k c N ne far => by
  intro D B
  have each (m) (h : Law.Calls Sum.isRight B m) : N ≤ m := by
    obtain ⟨keys, h₁⟩ := PMF.support_nonempty _; replace h := h keys h₁
    obtain ⟨cap, h₂⟩ := PMF.support_nonempty _; replace h := h cap h₂
    obtain ⟨u, h₃⟩ := PMF.support_nonempty _; replace h := h u h₃
    have two := far _ (by simpa using each_mem h₂ (2 : Fin 4))
    generalize q : update (fun s : Fin fourSlots.n => (cap s).1) (0 : Fin 4) c₀ = ct at h
    have theirs : Channels.slotOf (κ := κ) (σ := fourSlots) ct (0 : Fin 2) c none = none := by
      rw [Channels.slotOf, if_neg (by simp), dif_neg]
      rintro ⟨s, a, b⟩
      subst q
      fin_cases s
      exacts [ne b.symm, absurd a (by decide), two b, absurd a (by decide)]
    obtain ⟨s, mine⟩ : ∃ s, Channels.slotOf (κ := κ) (σ := fourSlots) ct (fourSlots.host (1 : Fin 4)) (ct (1 : Fin 4)) none = some s :=
      Option.ne_none_iff_exists'.1 fun z => slotOf_none z (1 : Fin 4) rfl rfl
    simp only [D, Crossed.network, gated, handedOnce, Prog.serve, gate, if_pos free₀, Prog.bind, Prog.map_eq, Prog.via, Prog.pure_eq, exchange] at h
    clear B D
    induction N generalizing m with
    | zero => exact Nat.zero_le _
    | succ N ih =>
      simp only [rereads, Prog.serve, gate, Option.bind_some, update_self, Option.map_some, Prog.bind, Prog.via, exchange, spared, held, Held.from,
        Bool.false_eq_true, if_false, Bool.not_false, if_true, mine, theirs, Option.elim, Prog.pure_eq, Prog.map_eq] at h
      split at h
      · have a : 1 ≤ m := h.1
        have := ih (m - 1) (h.2 none)
        omega
      · next z => exact (z rfl).elim
  exact ⟨asking c N, each, (((solvers _ _ _ _ _ _ _ plan κ fourSlots id F₀ F hashed D .closed 0 N 1 (asking c N)).kem (0 : Fin 4)).2 _).2,
    fun pos h => absurd (each 0 (untabled h)) (by omega)⟩
end MoulinUnaided.Crossed.Witness
