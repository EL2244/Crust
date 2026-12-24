import Gyre.Async.Proof.Fallback.MapStepWires
import Gyre.Async.Proof.Keys.MapStepFacts
open Gyre.Async.Basic Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {D : Stmts ℕ (V L)}

theorem zeros_positions (hr : (E.c ω).committeeOk s.committee = true) : Positions nodes.N (E.zeros s) ∧ (E.zeros s).length = s.f := by
  obtain ⟨-, ⟨-, h2⟩, ⟨-, h3, h4⟩, -, h6⟩ := committeeOk_spec hr
  have hc : (s.positions.filter fun h => (s.party h).any E.p.cor).length ≤ s.f := by
    rw [← List.countP_eq_length_filter]
    exact (corrupt_positions (E.c ω) s).trans_le h6
  have hs := positions_positions s
  have hN : nodes.N = 256 := rfl
  change s.n ≤ 128 at h2
  change 2 * s.f + 1 ≤ s.t at h3
  change s.t ≤ s.n at h4
  refine ⟨⟨List.nodup_append.2 ⟨hs.nodup.filter _, List.nodup_range' .., fun a ha b hb => ?_⟩, fun j hj => ?_,
    fun j hj => ?_⟩, ?_⟩
  · have := hs.le a (List.mem_of_mem_filter ha)
    have := (List.mem_range'_1.1 hb).1
    omega
  · rcases List.mem_append.1 hj with h | h
    · exact hs.pos j (List.mem_of_mem_filter h)
    · have := (List.mem_range'_1.1 h).1; omega
  · rcases List.mem_append.1 hj with h | h
    · have := hs.le j (List.mem_of_mem_filter h); omega
    · have := (List.mem_range'_1.1 h).2; omega
  · show ((s.positions.filter fun h => (s.party h).any E.p.cor) ++ List.range' (s.n + 1)
      (s.f - (s.positions.filter fun h => (s.party h).any E.p.cor).length)).length = s.f
    simp only [List.length_append, List.length_range']; omega
def Packed (E : Env L) (s : Sd L) (η : Shape) (u : Plan.Use1) : Prop :=
  E.p.counts.Live1 s (E.p.counts.tau s η) η.proved u ∧ ((∃ k i, u = .nu k i) ∨ ∃ k j n, u = .mask k j n)
theorem Packed.count {η u} (h : Packed E s η u) : E.p.counts.count1 s u = (E.p.X (degree s.committee)).dim := by
  rcases h.2 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact (E.dims _).symm
theorem packed_of_ne {e ps} (h : E.target ω Θ σ s D (.pk e ps) ≠ 0) :
    ∃ u, Packed E s ((E.c ω).shape .none s 1 D) u ∧ ps = E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u := by
  by_contra hn
  refine h ?_
  unfold Env.target
  refine (dif_neg fun ⟨k, j, n, hl, e⟩ => hn ⟨_, ⟨hl, .inr ⟨k, j, n, rfl⟩⟩, (Wire.pk.inj e).2⟩).trans ?_
  unfold Env.second
  exact (dif_neg fun ⟨k, i, hl, e⟩ => hn ⟨_, ⟨hl, .inl ⟨k, i, rfl⟩⟩, (Wire.pk.inj e).2⟩).trans (first_pk ..)
theorem Packed.past {η u p} (h : Packed E s η u) (hp : Plan.placeIn 1 η.eta p ∈ E.p.counts.places1 s η u) :
    E.p.counts.own s (E.p.counts.tau s η) ≤ p := by
  obtain ⟨p', h1, e⟩ := Plan.mem_inTurn.1 hp
  obtain rfl := Plan.placeIn_inj e
  have := h1.1
  rcases h.2 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp only [Plan.Sizes.start1] at this <;> omega
theorem first_ne {q : ℕ × ℕ × ℕ} (h : E.first ω Θ s D (Plan.wireAt q) ≠ 0) :
    ∃ p < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D)), q = Plan.placeIn 1 ((E.c ω).shape .none s 1 D).eta p := by
  obtain ⟨b, r, e⟩ := q
  by_contra hn
  refine h (if_neg fun ⟨h1, h2, h3⟩ => hn ⟨_, h3, ?_⟩)
  have h1 : b = 1 := h1
  have h2 : e < ((E.c ω).shape .none s 1 D).eta := h2
  show (b, r, e) = Plan.placeIn 1 _ (r * ((E.c ω).shape .none s 1 D).eta + e)
  generalize ((E.c ω).shape .none s 1 D).eta = Y at h2
  rw [Plan.placeIn, h1, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
  rfl
theorem onRows_at (q : ℕ × ℕ × ℕ) : E.onRows ω Θ σ s D (Plan.wireAt q) =
    if h : ∃ w' p n, (w' = .pk (2 + E.p.counts.e s) p) ∧ p[n]? = some q ∧ E.target ω Θ σ s D w' ≠ 0 then
      algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ ((E.target ω Θ σ s D h.choose) 0)) ⟨h.choose_spec.choose_spec.choose % (E.p.X (degree s.committee)).dim,
        Nat.mod_lt _ (E.p.X (degree s.committee)).dim_pos⟩)
    else E.first ω Θ s D (Plan.wireAt q) := by
  rw [← target_flat (Θ := Θ) E ω σ s D (w := Plan.wireAt q) fun _ _ h => nomatch h]
  rfl
theorem onRows_own {u} (hu : u < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D))) :
    E.onRows ω Θ σ s D (ownWire ((E.c ω).shape .none s 1 D) u) = E.first ω Θ s D (ownWire ((E.c ω).shape .none s 1 D) u) := by
  refine (onRows_at _).trans (dif_neg fun ⟨w', p, n, e, hp, hne⟩ => ?_)
  obtain ⟨u', hu', rfl⟩ := packed_of_ne (e ▸ hne)
  exact absurd (hu'.past (List.mem_of_getElem? hp)) (by omega)
theorem onRows_pack {u} (hu : Packed E s ((E.c ω).shape .none s 1 D) u) {i} (hi : i < (E.p.X (degree s.committee)).dim) :
    let η := (E.c ω).shape .none s 1 D
    E.onRows ω Θ σ s D (Plan.wireAt (Plan.placeIn 1 η.eta (E.p.counts.start1 s (E.p.counts.tau s η) η.proved u + i))) =
      algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ (E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s η u)) 0)) ⟨i, hi⟩) := by
  intro η
  have hq : Plan.placeIn 1 η.eta (E.p.counts.start1 s (E.p.counts.tau s η) η.proved u + i) ∈ E.p.counts.places1 s η u :=
    List.mem_map.2 ⟨i, List.mem_range.2 (hu.count ▸ hi), rfl⟩
  have one : ∀ w' p n, w' = Wire.pk (2 + E.p.counts.e s) p → p[n]? = some (Plan.placeIn 1 η.eta
      (E.p.counts.start1 s (E.p.counts.tau s η) η.proved u + i)) → E.target ω Θ σ s D w' ≠ 0 →
      w' = .pk (2 + E.p.counts.e s) (E.p.counts.places1 s η u) ∧ n = i := by
    rintro _ p n rfl hp hne
    obtain ⟨u', hu', rfl⟩ := packed_of_ne hne
    obtain rfl := Plan.places1_apart hu'.1 hu.1 (List.mem_of_getElem? hp) hq
    refine ⟨rfl, ?_⟩
    simp only [Plan.Sizes.places1, Plan.inTurn, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨n', h1, h2⟩ := hp
    obtain rfl : n = n' := by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 h1
      simpa using e
    exact Nat.add_left_cancel (Plan.placeIn_inj h2)
  rw [onRows_at]
  split_ifs with h
  · obtain ⟨e1, e2, e3⟩ := h.choose_spec.choose_spec.choose_spec
    obtain ⟨f1, f2⟩ := one _ _ _ e1 e2 e3
    have key : ∀ (w' : Wire) (n' : ℕ), w' = .pk (2 + E.p.counts.e s) (E.p.counts.places1 s η u) → n' = i →
        algebraMap Fq (V L) ((E.p.X (degree s.committee)).basis.repr (onto L _ ((E.target ω Θ σ s D w') 0)) ⟨n' % (E.p.X (degree s.committee)).dim, Nat.mod_lt _ (E.p.X (degree s.committee)).dim_pos⟩) =
        algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ (E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s η u)) 0)) ⟨i, hi⟩) := by
      rintro _ _ rfl rfl
      simp only [Nat.mod_eq_of_lt hi]
    exact key _ _ f1 f2
  · have h0 : E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s η u)) = 0 := by
      by_contra hne
      refine h ⟨_, _, i, rfl, ?_, hne⟩
      simp only [Plan.Sizes.places1, Plan.inTurn, List.getElem?_map, List.getElem?_range (hu.count ▸ hi), Option.map_some]
    rw [h0]
    have h1 : E.first ω Θ s D (Plan.wireAt (Plan.placeIn 1 η.eta (E.p.counts.start1 s (E.p.counts.tau s η) η.proved u + i))) = 0 := by
      by_contra hne
      obtain ⟨r, h1, h2⟩ := first_ne hne
      have := hu.past hq
      rw [Plan.placeIn_inj h2] at this
      exact absurd h1 (Nat.not_lt.2 this)
    rw [h1]
    simp
theorem onRows_scalar (q : ℕ × ℕ × ℕ) : E.onRows ω Θ σ s D (Plan.wireAt q) ∈ Set.range (algebraMap Fq (V L)) := by
  rw [onRows_at]
  split_ifs
  exacts [⟨_, rfl⟩, first_a ..]
theorem onRows_live {q : ℕ × ℕ × ℕ} (ha : Plan.Allowed s ((E.c ω).shape .none s 1 D))
    (h : E.onRows ω Θ σ s D (Plan.wireAt q) ≠ 0) : (E.c ω).InRows s [(E.c ω).shape .none s 1 D] 1 (Plan.wireAt q) := by
  rw [onRows_at] at h
  split_ifs at h with h'
  · obtain ⟨_, p, n, rfl, hp, hne⟩ := h'
    obtain ⟨u, hu, rfl⟩ := packed_of_ne hne
    exact Plan.inRows1 (c_fits E ω) ha hu.1 (List.mem_of_getElem? hp)
  · obtain ⟨p, hp, rfl⟩ := first_ne h
    exact Plan.inRows_placeIn le_rfl rfl ((hp.trans_le (Nat.le_add_right ..)).trans_le (Plan.Sizes.need1_le ha))
theorem positions_le_nodes (hr : (E.c ω).committeeOk s.committee = true) : s.n ≤ (E.c ω).I.N := by
  obtain ⟨-, ⟨-, h3⟩, -⟩ := committeeOk_spec hr
  exact h3.trans (show 128 ≤ 256 by omega)
theorem rows_exist (h : HeldAt E ω σ s D) : ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ E.zeros s, R b r i = 0) ∧
    (∀ b r i, R b r i ∈ Set.range (algebraMap Fq (V L))) ∧ ∀ g : ℕ → Header ℕ (V L) → Val → V L,
    (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, (E.c ω).wire .none s ((E.c ω).shapes .none s [D])
      (Ctx.countedAll .none s [D]) g (.a b r e) = E.onRows ω Θ σ s D (.a b r e) :=
  Fallback.rows_flat E.p.toSetup (E.c ω) s [D] (positions_le_nodes h.committee) (zeros_positions h.committee).2.le
    (fun q => E.onRows ω Θ σ s D (Plan.wireAt q)) onRows_scalar fun b r e hne =>
      yields_of_inRows _ _ _ _ (onRows_live (q := (b, r, e)) h.allowed hne)
theorem eff_a (h : HeldAt E ω σ s D) (r g : ℕ) :
    (E.c ω).wires .none s (pub0 D) (fun i H v => (E.plan ω Θ σ).val E s H.b i v) (.a 1 r g) = E.onRows ω Θ σ s D (.a 1 r g) := by
  have hx := rows_exist (Θ := Θ) h
  obtain ⟨R, h0, hR, e⟩ : ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ E.zeros s, R b r i = 0) ∧
      (∀ g : ℕ → Header ℕ (V L) → Val → V L, (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, (E.c ω).wire .none s
        ((E.c ω).shapes .none s [D]) (Ctx.countedAll .none s [D]) g (.a b r e) = E.onRows ω Θ σ s D (.a b r e)) ∧
      E.rows ω Θ σ s D = fun i r => R 1 r i := ⟨_, hx.choose_spec.1, hx.choose_spec.2.2, dif_pos hx⟩
  rw [← hR (fun i H v => match v with | .a r => R H.b r i | _ => 0) (fun _ _ _ => rfl) 1 r g]
  show (E.c ω).wire .none s ((E.c ω).shapes .none s [D]) (Ctx.countedAll .none s [D]) _ _ = _
  simp only [Values.wire_a, Ctx.rowVal]
  split_ifs
  · refine congrArg List.sum (List.map_congr_left fun d hd => congrArg _ ?_)
    have hd : d ∈ Ctx.counted .none s 1 D := hd
    rw [Opening.counted_b hd]
    simp only [Plan.val, Env.plan, Env.rowsAt, if_true, h.held, e]
    split_ifs with hp
    · rfl
    · have hs := List.mem_of_mem_filter (Dealing.counted_mem hd).1
      refine (h0 1 r _ (List.mem_append_left _ (List.mem_filter.2 ⟨hs, cor_of_not_pair hs fun k => hp ?_⟩))).symm
      intro z hz
      obtain rfl : z = d.1 := by simpa using hz
      exact k
  · rfl
theorem eff_key (k : ℕ) : E.eff ω s D (E.shift ω Θ σ) (.key k) = E.first ω Θ s D (.key k) := by
  show (E.c ω).wire .none s _ (Ctx.countedAll .none s [D]) _ _ = ite _ _ _
  split_ifs with hk
  · rw [Values.wire_key hk]
    refine congrFun (interp_congr _ fun i hi => ?_) 0
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
    have hd : d ∈ Ctx.counted .none s 1 D := List.mem_of_mem_take hd
    have hl : (((Ctx.countedAll .none s [D]).getD 0 []).lookup d.1).isSome := by
      rw [List.lookup_isSome_iff]; exact ⟨d, hd, by simp⟩
    obtain ⟨H, hH⟩ := Option.isSome_iff_exists.1 hl
    simp only [hH, Option.map_some, Option.getD_some, Env.shift, Plan.val]
    split_ifs with hp <;> rfl
  · exact Values.wire_key_none (Nat.le_of_not_lt hk)
theorem eff_attempts (h : HeldAt E ω σ s D) :
    OnAttempts E s ((E.c ω).shape .none s 1 D) (E.eff ω s D (E.shift ω Θ σ)) (E.first ω Θ s D) :=
  ⟨fun _ hu => (eff_a h _ _).trans (onRows_own hu), eff_key⟩
theorem eff_pack (h : HeldAt E ω σ s D) {u} (hu : Packed E s ((E.c ω).shape .none s 1 D) u) :
    E.eff ω s D (E.shift ω Θ σ) (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)) =
      E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)) := by
  have h1 : ∀ q ∈ E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u, q.1 = 1 := fun q hq => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; rfl
  have e := fun i : Fin (E.p.X (degree s.committee)).dim => (eff_a h _ _).trans (onRows_pack (Θ := Θ) (σ := σ) hu i.2)
  refine Eq.trans ?_ (sum_repr E.p (target_in (Θ := Θ) E ω σ h (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)))
  generalize E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)) 0 = z at e ⊢
  refine (if_pos h1).trans ?_
  show (E.c ω).wire .none s _ (Ctx.countedAll .none s [D]) _ _ = _
  rw [Values.wire_pk, if_pos fun q hq => by rw [h1 q hq]; exact ⟨le_rfl, le_rfl⟩, Plan.Sizes.places1,
    Plan.fill_inTurn (W := E.p.roots) rfl, hu.count, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := e i
  refine (congrArg (fun y => E.p.ways.sc y • E.p.ways.coeff (2 + E.p.counts.e s) i) e).trans ?_
  exact congrArg (· • E.p.ways.coeff (2 + E.p.counts.e s) i) (sc_alg E.p.toSetup _)
end Gyre.Async.Coupling
