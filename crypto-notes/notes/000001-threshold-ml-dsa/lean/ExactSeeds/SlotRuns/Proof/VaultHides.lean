import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.SlotRuns.Proof.Parts
import SeedEngine.Proof.CheckLevel
/-! Each masked place hides behind its own mask. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open SeedEngine (Triple Meets Nodes)
open SeedEngine.Proof.Check (isUnit_reach levels_X folds_update)

variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen) (one : Bool) (c : Rg)

theorem levels_folded (u : G.Hands) (t : ℕ) (h : t ≤ (G.blocks one c).length) :
    Triple.levels (G.node c) G.base ((G.blocks one c).drop t) (s.folded A u one c t)
        (fun i => (s.levelWire u c (t + i), s.z c (t + i))) =
      Triple.levels (G.node c) G.base (G.blocks one c) (s.batch A u one c) fun i => (s.levelWire u c i, s.z c i) := by
  induction t with
  | zero => simp only [List.drop_zero, Nat.zero_add, Seen.folded]
  | succ t ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (show t < _ from h), Triple.levels, Seen.folded,
      List.getD_eq_getElem _ _ (show t < _ from h)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem folded_last (u : G.Hands) : s.folded A u one c (G.blocks one c).length =
    Triple.levels (G.node c) G.base (G.blocks one c) (s.batch A u one c) fun i => (s.levelWire u c i, s.z c i) := by
  rw [← levels_folded A s one c u _ le_rfl, List.drop_length, Triple.levels]

/-- The hands with the wires `w` and the same masks `k` in all slots. -/
def masking (w : G.Wires) (k : (x : G.Spot) → x.P) : G.Hands := fun a => ⟨(w · · a), k⟩
variable (w : G.Wires) (k k' : (x : G.Spot) → x.P)
theorem shifts_wire (t) : s.shifts (masking w k t) = s.shifts (masking w k' t) := funext fun P => by cases P <;> rfl
/-- The left factors read no mask. -/
theorem factors_left (t p) : (s.factors (masking w k) t c p).1 = (s.factors (masking w k') t c p).1 := by
  cases c
  · rfl
  · rcases p with ⟨P, i⟩ | ⟨x, h⟩ <;> rfl
  · exact p.elim
/-- The right factors read no mask of a level. -/
theorem factors_right (e : ∀ z, ¬ IsLevel z → k z = k' z) (t p) :
    (s.factors (masking w k) t c p).2 = (s.factors (masking w k') t c p).2 := by
  cases c
  · rfl
  · rcases p with ⟨P, i⟩ | ⟨x, h⟩
    · simp only [Seen.factors, shifts_wire s w k k']
    · simp only [Seen.factors, Seen.fetched, masking]
      rw [e _ (by rintro ⟨_, _, _, c⟩; cases c)]
  · exact p.elim
theorem folded_pair (e : ∀ z, ¬ IsLevel z → k z = k' z) (t : ℕ) :
    (s.folded A (masking w k) one c t).X = (s.folded A (masking w k') one c t).X ∧
      (s.folded A (masking w k) one c t).Y = (s.folded A (masking w k') one c t).Y := by
  induction t with
  | zero =>
    have o (t) : (masking w k t).mask (.opened c t) = (masking w k' t).mask (.opened c t) := e _ (by rintro ⟨_, _, _, c⟩; cases c)
    simp only [Seen.folded, Seen.batch, factors_left s c w k k', factors_right s c w k k' e, o, and_self]
  | succ t ih => simp only [Seen.folded, Triple.next, ih.1, ih.2, and_self]
/-- In a slot with products, a change of its `x₀` moves one entry on the left. -/
theorem batch_left {t : G.Sl} (b : s.lay.1.Busy Γ.σ c t) (d : G.K c) (e : k (.opened c t) = k' (.opened c t) + d) :
    (s.batch A (masking w k) one c).X t = update ((s.batch A (masking w k') one c).X t) (G.lay one s.lay c t none)
      ((s.batch A (masking w k') one c).X t (G.lay one s.lay c t none) + d) := by
  funext n
  have a : (s.batch A (masking w k) one c).X t n =
      (s.batch A (masking w k') one c).X t n + if G.lay one s.lay c t none = n then d else 0 := by
    have o : (masking w k t).mask (.opened c t) = (masking w k' t).mask (.opened c t) + d := e
    have b' : s.lay.1.Stands c t (none : Option (Product Γ.σ c)) := b
    simp only [Seen.batch, sum_filter, Fintype.sum_option, Option.elim, factors_left s c w k k', o, b', true_and]
    split_ifs <;> ring
  rw [a]
  by_cases h : G.lay one s.lay c t none = n
  · subst h; rw [update_self, if_pos rfl]
  · rw [update_of_ne (Ne.symm h), if_neg h, add_zero]
/-- The value at Open in a slot with products is a constant plus a unit times the change of its mask. -/
theorem opened_moves {t : G.Sl} (o : s.lay.1.Busy Γ.σ c t) (n : Nodes (G.node c)) (b : ∀ b ∈ G.blocks one c, 1 ≤ b ∧ b ≤ 8)
    (l : G.lay one s.lay c t none < (G.blocks one c).prod) (z : ∀ i < (G.blocks one c).length, ¬ Meets (G.node c) (s.z c i)) :
    ∃ e : (G.K c)ˣ, ∀ (k : (x : G.Spot) → x.P) (d : G.K c), k (.opened c t) = k' (.opened c t) + d →
      ∑ a, s.term A (masking w k) one (.opened c t) a = ∑ a, s.term A (masking w k') one (.opened c t) a + e * d := by
  refine ⟨(isUnit_reach n (fun x m => (b x m).2.trans (by norm_num)) z l).unit, fun k d q => ?_⟩
  simp only [Seen.term, sum_ite_eq', mem_univ, if_true, folded_last, levels_X, IsUnit.unit_spec]
  rw [batch_left A s one c w k k' o d q]
  exact folds_update _ _ _ _ l d

/-- The masks of values: the hidden piece plus the known ones. -/
theorem hand_mix (C : Finset G.H) (v : G.Wires) (known : G.Streams) (tag : G.Tag) (w : G.One) :
    hand v (Streams.mix C ⟨fun _ _ => w, 0, 0, 0, 0, 0⟩ known) tag none =
      masking v fun y => y.up (w y) + ∑ U ∈ univ.erase G.plus, y.up (known.mask tag U y) := by
  funext a
  simp only [hand, masking, drawn, Streams.mix]
  congr 1
  funext y
  rw [← add_sum_erase _ _ (mem_univ G.plus), if_pos rfl]
  exact congrArg _ (sum_congr rfl fun U h => by rw [if_neg (ne_of_mem_erase h)])

theorem vault_hides {X : Setup} {u : X.G.Sight} {a : Fin X.G.most} {z} (m : X.Mem) (S) (st : X.St) (h : X.Grown u)
    (q : u.Holds X.t a z) (w : X.Masked z) : Hides ((X.showing ⟨m, u, S⟩ st).f a) z := by
  simp only [showing, Hides, Vals.truth, Vals.hand, hand_mix]
  generalize hv : wires (G := X.G) (Wire.value X.A X.s st.values) 0 none = v
  generalize hκ : (fun y : X.G.Spot => ∑ U ∈ univ.erase X.G.plus, y.up (m.streams.mask (u.seen a).tag U y)) = κ
  have hκ' (y) : ∑ U ∈ univ.erase X.G.plus, y.up (m.streams.mask (u.seen a).tag U y) = κ y := congrFun hκ y
  simp only [hκ']
  rcases z with ⟨c, x⟩ | ⟨c, n, i⟩ | ⟨c, t⟩
  · rw [if_neg (by rintro ⟨_, _, _, c⟩; cases c)]
    rcases c with _ | _ | _
    · exact w.elim
    · rcases x with ⟨x, i⟩ | x
      · refine ⟨(u.seen a).inner (masking v κ X.G.base) x i - κ (.plain .short (.fetch x i)), -1, fun w => ?_⟩
        have flat (k) : masking v k = fun _ => masking v k X.G.base := by subst hv; rfl
        rw [flat]
        refine (sum_part X.A (u.seen a) _ .short (.fetch x i)).trans ?_
        show (u.seen a).inner _ x i + 0 + 0 - (w (.plain .short (.fetch x i)) + κ (.plain .short (.fetch x i)) : Fp) = _
        simp only [Seen.inner, shifts_wire (u.seen a) v _ κ, Units.val_neg, Units.val_one]
        simp only [masking]
        ring
      · exact w.elim
    · exact w.elim
  · rw [if_pos ⟨c, n, i, rfl⟩]
    refine ⟨fun w => ∑ b, (u.seen a).term X.A (masking v fun y => y.up (w y) + κ y) u.one (.level c n i) b + w (.level c n i),
      fun w w' e => ?_, fun w => (add_sub_cancel_right _ _).symm⟩
    obtain ⟨e₁, e₂⟩ := folded_pair X.A (u.seen a) u.one c v (fun y => y.up (w y) + κ y) (fun y => y.up (w' y) + κ y)
      (fun z l => by rw [e z l]) n
    simp only [Seen.term, Triple.part, e₁, e₂, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp only [masking, Spot.up, RingHom.id_apply]
    ring
  · rw [if_neg (by rintro ⟨_, _, _, c⟩; cases c)]
    have slow : X.Γ.fast = false := by
      have k := h.skips
      have l := q.2.1
      simp only [Sight.skips, Sight.clock] at k l
      split at l
      · split_ifs at l with b
        simpa using b.2
      · rename_i e
        simp only [e] at k
        split_ifs at k with b
        simpa using b
      · cases l
    obtain ⟨-, b, -, -, l⟩ := X.fits.engine.folds slow u.one c q.1
    obtain ⟨e, p⟩ := opened_moves X.A (u.seen a) u.one c v κ q.2.2 (X.fits.engine.nodes c) b ((l _ t).2 none q.2.2) (clear h q)
    exact ⟨_, e, fun w => p _ (w (.opened c t)) (add_comm _ _)⟩

theorem vault_showing {X : Setup} (μ : X.G.Streams) (m : X.Mem) (u S) (st : X.St) (a : Fin X.G.most) :
    (X.showing ⟨m, u, S⟩ st).f a (μ.mask (u.seen a).tag X.G.plus) = (X.vals μ m st).truth (u.seen a) u.one := by
  have e : Vals.hand ⟨Wire.value X.A X.s st.values, Streams.mix X.C ⟨fun _ _ => μ.mask (u.seen a).tag X.G.plus, 0, 0, 0, 0, 0⟩ m.streams⟩
      (u.seen a) = (X.vals μ m st).hand (u.seen a) := by
    funext t
    simp only [Vals.hand, hand, vals, Streams.mix]
    congr 1
    funext y
    congr 1
    funext U
    split_ifs with c
    · rw [c]
    · rfl
  funext y
  simp only [showing, Vals.truth, e]
end ExactSeeds.SlotRuns.Proof
