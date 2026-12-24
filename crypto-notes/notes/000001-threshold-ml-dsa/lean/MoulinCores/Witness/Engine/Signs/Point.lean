import MoulinCores.Witness.Engine.Signs.PointTruth
import MoulinCores.Witness.Engine.Signs.Noise

/-! # One point at which all tests pass, with noise from the chains

The nonce, the dithers and all masks are zero. The first parts of the noises sum to zero, and the second parts hold zeros and ones under which no term is void.
So the top is zero and the response is `c s₁`. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest Wired Circuits Run.Honest.Point
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {key : Key}

theorem window {a b T c s m : ℕ} {y x e : ℤ} (c₁ : 2 * s ≤ c) (b₁ : -T ≤ y ∧ y ≤ T) (b₂ : -196 ≤ x ∧ x ≤ 196) (b₃ : e.natAbs ≤ s)
    (w : a + 16 * (2 * 196 + T) + 8 * c ≤ 16 * 261888 ∧ 16 * 261888 + 16 * (2 * 196 + T) + 8 * c + b < m) :
    ∃ n : ℕ, (n : ℤ) = y - x - e + 261888 ∧ 16 * n < m ∧ a + 16 * 196 ≤ 16 * n ∧ 16 * n + b + 16 * 196 < m :=
  ⟨(y - x - e + 261888).toNat, by omega⟩
/-- With zero dithers and a short noise whose first part is zero, the low part lies in a wide window and the top is zero. -/
theorem inside (wide : Wide p) (r13 : p.r ≤ 13) {V : Vault p} {d} (rd : Rounded key d V) {y : Vec 6 ℤ} (hy : ∀ i, |y i| ≤ p.T)
    (ns : (V.tries (2, 0)).noise = (0, y)) (di : (V.tries (2, 0)).dither = 0) {ch : Chal} (ft : MoulinCores.Fit ch) (s2 : size key.2.2 ≤ 4) :
    (∀ i, p.Inside i (V.low key (2, 0) ch i)) ∧ (V.tries (2, 0)).arc = 0 := by
  have c₁ := (cells_le p _).2 wide.1 r13 rd.1
  set e₀ := centred (d.sum - p.moved (p.total d) + 261888) with he
  have val (i) : ∃ n : ℕ, (V.low key (2, 0) ch i).val = 16 * n ∧ p.Inside i (V.low key (2, 0) ch i) := by
    have b₁ := abs_le.1 (hy i)
    have b₂ := abs_le.1 (ft.abs_scale_le s2 i)
    have b₃ : (e₀ i).natAbs ≤ size e₀ := size_le_iff.1 le_rfl i
    obtain ⟨n, hn, lt, ins⟩ := window c₁ b₁ b₂ b₃ (wide.2 i)
    have e : V.low key (2, 0) ch i = ((16 * n : ℕ) : Fq) := by
      have x : ((e₀ i : ℤ) : Fq) = (d.sum - p.moved (p.total d)) i + 261888 := congrFun (modq_centred (d.sum - p.moved (p.total d) + 261888)) i
      have u : (n : Fq) = (y i : Fq) - (scale ch key.2.2 i : ℤ) - (e₀ i : ℤ) + 261888 := by exact_mod_cast congrArg (Int.cast : ℤ → Fq) hn
      rw [low_eq rd, ns, di, Common.image, modq_zero, app_zero, zero_add, ← modq_scale, Nat.cast_mul, u, x]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, Dither.modq, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, modq, Nat.cast_ofNat]
      ring
    have v : (V.low key (2, 0) ch i).val = 16 * n := by rw [e]; exact ZMod.val_cast_of_lt lt
    exact ⟨n, v, by rw [Profile.Inside, v]; exact ins⟩
  choose n hn ins using val
  refine ⟨ins, funext fun i => ?_⟩
  rw [rd.arc ft s2 (ins i), di, hn, Nat.cast_mul, show ((16 : ℕ) : ZMod 16) = 0 from rfl, zero_mul, Pi.zero_apply, sub_zero]

/-- The shares of a zero nonce sum to zero. -/
theorem shares_zero {s : F.Home ∅ C'} (ok : p.Ok) {a₀ : F.Index} (ha : a₀.val = 0) {z : Entry → p.Party → F.short.R}
    (h : ∀ j ∈ p.signers c, ∀ i, s.point j (1, 0) (.short ⟨16, by omega⟩) (·, i) = F.short.pts.fill (F.short.slot (F.nonceSlot 0)) C'.1 0 (z i) j) :
    ∑ j ∈ p.signers c, s.share j (p.signers c) (1, 0) = 0 := funext fun i => by
  obtain ⟨g, g₁, g₂, g₃⟩ := (Proof.fills _ _ F.short.pts _ (F.short.isSlot (F.nonceSlot 0)) C'.1 0 (z i)).1
  have := Proof.interpolates _ _ F.short.pts (F.short.slot (F.nonceSlot 0)) (p.signers c) #C'.1 _ 0
    (by have := ok.sizes.1; have := ok.sizes.2.2 c; rw [C'.2]; omega) ⟨g, g₁, g₂, fun j _ => g₃ j trivial⟩
  rw [Finset.sum_apply]
  simp only [Home.share]
  rw [← map_sum, sum_congr rfl fun j hj => by rw [h j hj, mul_right_comm], ← sum_mul, this, zero_mul, map_zero, Pi.zero_apply]

/-- **One point,** at which the chains give noise, no term is void and all tests pass. -/
theorem point : Point := by
  intro p F C' X c N d m H key msg a₀ serve J ha wide s1 s2 kt hc
  have ok := J.frame
  have most : 0 < F.most := ha ▸ a₀.2
  have ft := fit_sampleInBall _ hc
  have valid := zero_signs s1 s2 H msg
  dsimp only at valid
  let n : Nonce := ⟨⟨0, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, (0 : Pieces (Fin 256 → Short)) U - 0⟩, 0, 0⟩
  obtain ⟨E, hE, hb⟩ := coin_passes (verdict coinTail) J.profile.scale ft (shifts _ _ s1 kt ft) n rfl rfl 0
  obtain ⟨cb, -, hcb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.2.2.2.1.symm ▸ hE)
  obtain ⟨nb, -, hnb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.1.2.symm ▸ (entry_support (x := 0)).2 (by simp))
  let a : Program → F.Sources × F.Values
    | .attempts => (default, 0)
    | .nonces => ({ (default : F.Sources) with bits := fun _ _ b => nb (some b), sign := fun _ _ => (nb none).val }, 0)
    | .kits => ({ (default : F.Sources) with coin := fun _ => cb }, 0)
  have nx (e : F.Values) : (fun i => F.nonce.value fun v => gateBits (handOf (C' := C') key (a .nonces)).t e a₀ i (.inl v)) = (0 : Vec 5 ℤ) :=
    funext fun i => (congrArg _ (funext fun
      | none => (congrArg (parity (n := 16)) (tot_hand key (a .nonces) (·.1.sign a₀ i) rfl)).trans (parity_val (nb none))
      | some b => tot_hand key (a .nonces) (·.1.bits a₀ i b) rfl)).trans hnb
  refine ⟨a, fun k => by cases k <;> exact ⟨rfl, rfl⟩, fun st g rid y s₀ s₁ s₂ o₀ o₁ x₁ x₂ q₀ b₀ a₀' a₁ bare => ?_⟩
  obtain ⟨w₀, z₀, r₀, n₀, e₀, f₀⟩ := a₀'.run
  obtain ⟨w₁, z₁, r₁, n₁, e₁, f₁⟩ := a₁.run
  have roles := ok.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have has (k g) : (order (F := F) c k g fun _ => g).Has k a₀ := ⟨rfl, ha.trans_lt Nat.one_pos⟩
  have zero : ∑ j ∈ p.signers c, s₂.share j (p.signers c) (1, 0) = 0 := by
    obtain ⟨n', ⟨u₀, -⟩, -, -, u₃, -⟩ := nonce_true ok n₁.run (has _ _)
    refine shares_zero J.profile ha (z := fun i => z₁ (.short ⟨16, by omega⟩) (a₀, i)) fun j hj i => ?_
    refine (point_at (s := s₂) (n := 1) ha (f₁ j hj).1 (.short ⟨16, by omega⟩) (·, i)).trans ?_
    rw [(n₁.results j (roles.1 hj)).2.2.1 _ _ (F.nonceSlot 0) fun u hu => by cases (if_pos ⟨has _ _, rfl⟩).symm.trans hu; exact congrArg F.nonceSlot ha]
    refine congrArg (F.short.pts.fill _ C'.1 · _ j) ((u₃ i).trans ?_)
    rw [u₀, nx, Pi.zero_apply, Int.cast_zero, map_zero]
  obtain ⟨y₀, y₁, y₂, y₃, y₄⟩ := Noise.noises serve _ ne (fun j => s₂.share j (p.signers c) (1, 0)) zero key.1.2 bare
  refine ⟨y₀, fun j _ => ⟨y₁ j, fun ⟨i, hi⟩ => y₄ j i hi⟩, fun o₂ s₃ x₃ a₂ => ?_⟩
  obtain ⟨w₂, z₂, r₂, n₂, -, f₂⟩ := a₂.run
  have b₁ : s₂.batch (rid 1) = some 1 := by rw [a₁.kept.2.2.1, update_self]
  have ro : (prog X c .attempts (rid 1)).role _ = _ := role_terms (has .attempts (rid 1))
  obtain ⟨V, hd, ready, ⟨v₁, v₂, v₃, v₄⟩, kit, di, ns, ⟨dd, rd⟩, helper⟩ := truth (out := o₂.2) J ha
    (booked_of most q₀ a₀'.took a₁.took (by have := a₂.took; rwa [b₁] at this) a₂.before.keyed a₂.before.still)
    (fun | .kits => g | .nonces => rid 0 | .attempts => rid 1) a (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂)
    (fun | .kits => (prog X c .kits g).inView o₀.2 | .nonces => (prog X c .nonces (rid 0)).inView o₁.2 | .attempts => (prog X c .attempts (rid 1)).inView o₂.2)
    (fun | .kits => z₀ | .nonces => z₁ | .attempts => z₂) (fun | .kits => n₀.run | .nonces => n₁.run | .attempts => n₂.run)
    (Eq.symm (if_pos (by unfold Program.target; rw [ro]))) (n₂.terms rfl).1 (n₂.terms rfl).2 fun j hj => fun
      | .kits => ⟨_, (a₂.kept.1 j 0 (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans (f₀ j hj).1), nofun, (n₀.results j (roles.1 hj)).2.2.1⟩
      | .nonces => ⟨_, (a₂.kept.1 j 1 (by decide)).trans (f₁ j hj).1, nofun, (n₁.results j (roles.1 hj)).2.2.1⟩
      | .attempts => ⟨_, (f₂ j hj).1, fun _ => by
          simp only [(n₂.results j (roles.1 hj)).2.1, Program.showing, ro]
          exact pub_uses (x := .terms a₀) (has _ _) (by simp [cls]) _, (n₂.results j (roles.1 hj)).2.2.1⟩
  refine ⟨V, hd, ready, ?_, fun hl j hj h₀ h₁ => helper hl j _ _ (h₀.trans (congrArg Run.result (e₀.2 j hj).2.1)) (h₁.trans (congrArg Run.result (e₁.2 j hj).2.1))
    (n₀.results j hj).2.2.1 (n₁.results j hj).2.2.1⟩
  have dz (j l i b) : part (handOf (C' := C') key (a .attempts)).t j (·.1.dither a₀ l i b) = 0 := part_hand key _ _ rfl _ fun _ => rfl
  simp only [dz, Circuits.number, ZMod.val_zero, mul_zero, sum_const_zero, Nat.cast_zero, Nat.zero_div] at di ns
  have y0 : ∑ j ∈ p.signers c, s₃.noise (2, 0) j = 0 := (sum_congr rfl fun j hj => ((f₂ j hj).2 rfl).2).trans y₂
  have small (i) : |(∑ j ∈ p.signers c, (y₀ j).2) i| ≤ p.T := by
    rw [Finset.sum_apply, ← J.profile.sizes.2.2 c]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans_eq (by simp))
    rcases y₃ j i with z | z <;> simp [z]
  have sw : ∑ j ∈ p.signers c, w₂ j a₀ = modq (∑ j ∈ p.signers c, (y₀ j).2) := by
    rw [sum_congr rfl fun j hj => ((f₂ j hj).2 rfl).1]
    simp only [Common.image]
    rw [sum_add_distrib, ← app_sum, y₂, app_zero, zero_add, modq_sum]
  have ns' : (V.tries (2, 0)).noise = (0, ∑ j ∈ p.signers c, (y₀ j).2) := by
    have t := J.profile.sizes.2.1
    rw [ns, y0, app_zero, sub_zero, sw, centred_modq _ (size_le_iff_abs.2 fun i => (small i).trans (by exact_mod_cast t.trans (by norm_num))),
      ← modq_zero, centred_modq _ (size_le_iff.2 fun _ => Nat.zero_le _)]
    exact congrArg _ (add_zero _)
  obtain ⟨ins, arc⟩ := inside wide ok.engine.1.sizes.2.2.1 rd small ns' di ft s2
  have ch : chal H key msg V = sampleInBall (H (commitment H key.pub.pk msg 0)) := by rw [chal, arc]
  have nn : V.nonces (1, 0) = n := by
    rw [nx] at v₁
    generalize V.nonces (1, 0) = n' at *
    obtain ⟨⟨_, _⟩, _, _⟩ := n'
    dsimp only at v₁ v₂ v₃ v₄
    subst v₁ v₂ v₃ v₄; rfl
  refine ⟨ch ▸ hc, ch ▸ ins, ?_, ?_⟩
  · have k : V.kits (0, 0) = ⟨0, 0, E⟩ := kit.trans (congrArg (Kit.mk 0 0) hcb)
    rw [Vault.masked, ready.noise.1, nn, ch]
    dsimp only
    rw [k]
    exact hb
  · rw [sigOf, ch, arc, ns']; exact valid

end MoulinCores.Run.Signs
