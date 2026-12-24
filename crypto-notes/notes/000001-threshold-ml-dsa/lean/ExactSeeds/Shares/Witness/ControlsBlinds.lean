import ExactSeeds.Shares.Witness.ControlsBase
/-! # Control: a blind for each target of Verdict

The values of Verdict toward a target sum to the tested values times the blinds of this target. A corrupt target learns its sum. If
all targets share one blind, this is the sum of each honest target too. The coordinator subtracts it, and the honest target passes
on any view, also a false one. With a blind for each target the same move passes with chance one over the size of the check field. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight}
  {C : Finset G.H} {l v : G.H}

/-- The test in these controls is that of the parties. -/
theorem passes_eq {Q : Type} {R : Q → Type} (cap hash) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (m : G.Mem ρ) (y : G.Ver) (st) :
    (parties (Q := Q) (R := R) ρ C cap hash a s hid).passes m v u y st =
      pure (Passes a.2 (image a.2 s) ⟨Wire.value a.2 s st.values, m.named⟩ (hid.mix C m.streams) u v y, st) := rfl
/-- A corrupt party makes its values of Verdict from its named points and the known streams. -/
theorem toward_known (V : G.Valid) (h : C ⊆ G.plus.1) (hl : l ∈ C) (hid known : G.Streams) :
    toward A t₀ (d.at (some l)) (hid.mix C known) u v l = toward A t₀ (d.named l) known u v l := by
  have e : d.at (some l) = d.named l := funext₂ fun c w => Points.fill_mem (V.zero c) _ (d.named · c w) (h hl)
  have ne {U : Sets G.H Γ.f} (k : l ∉ U.1) : U ≠ G.plus := fun e => k (e ▸ h hl)
  have m (x) : hand (d.named l) (hid.mix C known) x (some l) = hand (d.named l) known x (some l) :=
    congrArg _ (funext fun y => y.pts.point_congr 0 fun U k => by simp only [Streams.mix, if_neg (ne k)])
  have b (x p c i) : drawn (G.ptsK c) (some l) (fun U => (hid.mix C known).blind x U p v c i) =
      drawn (G.ptsK c) (some l) fun U => known.blind x U p v c i :=
    (G.ptsK c).point_congr 0 fun U k => by simp only [Streams.mix, if_neg (ne k)]
  have s : sealing (hid.mix C known) u univ v l = sealing known u univ v l := funext fun c => sum_congr rfl fun j _ => by
    simp only [Streams.mix, if_neg (show ¬ ∀ i ∈ s(l, j), i ∉ C from fun k => k l (Sym2.mem_mk_left ..) hl)]
  funext c
  simp only [toward, blinded, e, m, b, s]

/-- The streams if the blinds have no position for the target. -/
def oneBlind (v₀ : G.H) (t : G.Streams) : G.Streams := { t with blind := fun x U p _ => t.blind x U p v₀ }
/-- The move of the coordinator: the values sent toward `v`, less all values toward the corrupt target `l`. It reads the messages
under the streams `t`, the named points of `l` and the known streams. -/
def forged (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t known : G.Streams) (u : G.Sight) (l v : G.H) : G.Ver :=
  heardBy A t₀ d t u v - (heardBy A t₀ d t u l + toward A t₀ (d.named l) known u l l)
section Move
variable (V : G.Valid) (h : C ⊆ G.plus.1) (hl : l ∈ u.req.O ∩ C) (hv : v ∈ u.req.O)
include V h hl hv
/-- What the target tests is the difference of the two sums. -/
theorem forged_add (hid known : G.Streams) :
    forged A t₀ d (hid.mix C known) known u l v + toward A t₀ (d.at (some v)) (hid.mix C known) u v v =
      verdictAt A t₀ d (hid.mix C known) u v - verdictAt A t₀ d (hid.mix C known) u l := by
  rw [forged, ← toward_known V h (mem_inter.1 hl).2 hid, heardBy_add (mem_inter.1 hl).1, sub_add_eq_add_sub, heardBy_add hv]
/-- **Control.** With one blind for all targets, the move passes the test of each target on each view, for all wires and streams. -/
theorem blinds_shared (v₀ : G.H) (hid known : G.Streams) :
    let t := (oneBlind v₀ hid).mix C (oneBlind v₀ known)
    Passes A t₀ d t u v (forged A t₀ d t (oneBlind v₀ known) u l v) := by
  intro t c w
  have ⟨k, a, q, _⟩ := w
  refine (congrFun (forged_add V h hl hv ..) c).trans (sub_eq_zero.2 ?_)
  have b (x U p) : t.blind x U p v = t.blind x U p l := by simp only [t, Streams.mix]; split_ifs <;> rfl
  rw [verdictAt_blinded q w, verdictAt_blinded q w]
  simp only [blinded, t, b]
/-- **Contrast.** Fix the hidden masks, and let a tested value in the ring `c` differ from zero. With a blind for each target the
move passes with chance at most one over the size of the check field. The premise on degrees holds modulo `q` by `lies_tested`. -/
theorem blinds_apart (ne : l ≠ v) (μ known : G.Streams) {k a c n i} (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c)
    (s : ∀ i, Lies (G.ptsK c) n (testedAt A d (μ.mix C known) u k a c i)) (o : Γ.f + n < #u.req.O)
    (bad : testedAt A d (μ.mix C known) u k a c i none ≠ 0) :
    mean (unif G.Streams) (fun hid => let t := Streams.mix C { hid with mask := μ.mask } known
      ind (Passes A t₀ d t u v (forged A t₀ d t known u l v))) ≤ 1 / Fintype.card (G.K c) := by
  let Δ i := testedAt A d (μ.mix C known) u k a c i none
  let β (hid : G.Streams) v i := ∑ U, (hid.mix C known).blind (u.seen a).tag U (position k) v c i
  let δ (y : G.K c) : G.Streams := ⟨0, fun _ _ _ => Pi.single v (Pi.single c (Pi.single i (y / Δ i))), 0, 0, 0⟩
  have e (y hid j n) : β (shift (δ y) hid) j n = β hid j n + (δ y).blind (u.seen a).tag G.plus (position k) j c n := by
    simp only [β]
    rw [← sum_erase_add _ _ (mem_univ G.plus), ← sum_erase_add _ _ (mem_univ G.plus), add_assoc]
    congr 1
    · exact sum_congr rfl fun U hU => by simp only [Streams.mix, if_neg (ne_of_mem_erase hU)]
    · simp [Streams.mix, shift]
  have un : (unif G.Streams).map (fun hid => ∑ n, β hid v n * Δ n - ∑ n, β hid l n * Δ n) = unif (G.K c) :=
    unif_of_shift _ (fun y => shift (δ y)) fun y hid => by
      simp only [e, δ, Pi.single_eq_same, Pi.single_eq_of_ne ne, Pi.zero_apply, add_zero, add_mul, sum_add_distrib]
      rw [sum_eq_single (f := fun n => Pi.single (M := fun _ => G.K c) i (y / Δ i) n * Δ n) (s := univ) i (fun n _ k => by rw [Pi.single_eq_of_ne k, zero_mul])
        (by simp), Pi.single_eq_same, div_mul_cancel₀ _ bad, add_sub_right_comm]
  calc _ ≤ mean (unif G.Streams) fun hid => ind (∑ n, β hid v n * Δ n - ∑ n, β hid l n * Δ n = 0) :=
        mean_ind_mono _ fun hid _ p => by
          have := (congrFun (forged_add V h hl hv { hid with mask := μ.mask } known) c).symm.trans (p c w)
          have e := verdictAt_eq (t := Streams.mix C { hid with mask := μ.mask } known) V q w s o
          rwa [Pi.sub_apply, e, e] at this
    _ = _ := by rw [← mean_map (g := fun z => ind (z = 0)), un, mean_ind_eq, unif_apply, one_div]
end Move
end ExactSeeds.Shares.Witness
