import Block.Engine.Proof.Layouts
import Block.Engine.Witness.Game
/-! # Small programs on the three lists of pairs -/
noncomputable section
namespace MoulinBlock.Engine.Witness
open Classical Finset
variable {G : Setup} (t : Task G)

def mix (f : Form) (g : Fin 5895 → Fp) (h : Fin 5895 → Form) : Form := (fun v => f.1 v + ∑ p, g p * (h p).1 v, 0)
theorem mix_on (f : Form) (g h) (σ : Var → Fp) : (mix f g h).on σ + (mix f g h).2 = f.on σ + ∑ p, g p * (h p).on σ := by
  show ∑ v, (f.1 v + ∑ p, g p * (h p).1 v) * σ v + 0 = ∑ v, f.1 v * σ v + ∑ p, g p * ∑ v, (h p).1 v * σ v
  generalize f.1 = a
  generalize (fun p => (h p).1) = b, (univ : Finset Var) = S, (univ : Finset (Fin 5895)) = T
  simp only [add_zero, add_mul, sum_add_distrib, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]
theorem mix_zero {f : Form} {g h v} (hf : f.1 v = 0) (hh : ∀ p, (h p).1 v = 0) : (mix f g h).1 v = 0 :=
  (congrArg₂ (· + ·) hf (sum_eq_zero fun p _ => (congrArg _ (hh p)).trans (mul_zero _))).trans (add_zero _)
def opening (g : Coin) (signs : Signs) : List Form := if t.to.isSome then
    List.ofFn fun l : Fin 6 => mix (base (Engine.idle t) t (.inr l)) (g l) fun p => base (Engine.idle t) t (.inl p)
  else [mix (one (.inl (0, 0))) (fun _ => (signs 0 0).val) fun _ => one (.inl (0, 1))]
def plays : Layout G := { Engine.idle t with
  run := fun _ g signs => .step false t.to.isSome (opening t g signs) fun _ => .step false false [] fun _ => .done (some ⟨[], []⟩) }
theorem opening_reads {g signs} {f : Form} (hf : f ∈ opening t g signs) {v : Var} (hv : f.1 v ≠ 0) : ∃ c, v = .inl (0, c) := by
  by_contra h
  have z (c : Cell) : (one (.inl (0, c))).1 v = 0 := Pi.single_eq_of_ne (fun e => h ⟨c, e⟩) _
  unfold opening at hf
  split_ifs at hf
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hf
    exact hv (mix_zero (z _) fun _ => z _)
  · obtain rfl := List.mem_singleton.1 hf
    exact hv (mix_zero (z _) fun _ => z _)
theorem plays_fits : (plays t).Fits t := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := idle_fits t
  refine ⟨h1, h2, h3, h4, h5, fun _ g signs => ⟨?_, fun f hf v hv => ?_, fun _ => ?_⟩,
    fun _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩⟩
  · unfold opening
    split_ifs
    exacts [List.length_ofFn.trans_le (by norm_num), (by norm_num : 1 ≤ 8388608)]
  · obtain ⟨c, rfl⟩ := opening_reads t hf hv
    exact (Nat.zero_le _).trans_lt (h4.2 (.inr 0))
  · generalize 8388608 - (opening t g signs).length = n
    exact ⟨Nat.zero_le _, fun _ h => (nomatch h), fun _ => trivial⟩
theorem opening_said (ho : t.to.isSome) (g signs) (val : Var → Fp) (l : Fin 6) :
    vec ((opening t g signs).map fun f => f.on val + f.2) l = said g (fun p => (base (Engine.idle t) t p).on val, 0) l := by
  rw [opening, if_pos ho, List.map_ofFn, vec, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact l.2), List.getElem_ofFn,
    Function.comp_apply, mix_on, said]
theorem plays_plain : Plain t (plays t) 2 := by
  refine ⟨fun _ g signs => ⟨fun f hf _ _ h => h.elim, fun _ => ⟨fun _ h => (nomatch h), fun _ => trivial⟩⟩,
    ⟨by norm_num, fun _ _ _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ _ => rfl⟩⟩⟩, fun hn => ⟨rfl, fun _ g signs _ _ v k e val l => ?_⟩⟩
  obtain rfl : opening t g signs = v := (Rounds.step.inj e).2.2.1
  refine opening_said t ?_ g signs val l
  by_contra h
  exact hn (by rw [Task.new, Option.not_isSome_iff_eq_none.1 h]; exact empty_subset _)
theorem plays_lives : Lives t (plays t) := ⟨0, 0, fun D g x _ _ hL _ h => by
  rw [Halts, ran, program, hL] at h
  exact nomatch h⟩
theorem playable : Playable := fun _ t _ => ⟨plays t, idle_lists t, rfl, plays_fits t, plays_plain t, plays_lives t⟩
theorem named : Named := fun G hG => by
  refine ⟨insert ∅ (univ.image fun j => G.on (G.home j) ∩ G.C), (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans_eq (card_fin _))), fun B hB => ?_, fun t ht => ⟨fun _ _ _ _ e => e,
    fun _ hc => (mem_inter.1 hc).2, fun h hh => (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hh))).2, ?_⟩⟩
  · obtain rfl | hB := mem_insert.1 hB
    · exact Nat.zero_le _
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      have := (hG.2 (G.home j)).2.2
      omega
  have few {P : Finset (Party G)} {ρ} (h : P ⊆ G.on ρ) :
      ∃ B ∈ insert ∅ (univ.image fun j => G.on (G.home j) ∩ G.C), ∀ c ∈ P ∩ G.C, c ∈ B := by
    obtain e | ⟨j, hj⟩ := (P ∩ G.C).eq_empty_or_nonempty
    · exact ⟨∅, mem_insert_self _ _, fun c hc => e ▸ hc⟩
    · refine ⟨_, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)), fun c hc => ?_⟩
      rw [(mem_filter.1 (h (mem_inter.1 hj).1)).2]
      exact inter_subset_inter_right h hc
  obtain ⟨_ | _ | _⟩ := t
  exacts [few subset_rfl, few ht.2.1, few ht.2.1]
end MoulinBlock.Engine.Witness
