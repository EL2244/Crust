import LowerBounds.Aggregate.History.Proof.Hedged
import LowerBounds.Aggregate.Proof.Lensed
/-! # A framing message that reads the state after set-up

Once the history lies in the world, the state after set-up is a function of the world. The messages that the framing party may
pick then get names of their own, which are fixed ahead, and the digest of a name reads the world. For ML-DSA-65 the picked
digest stays hard to guess, since no eight messages of one family share a digest. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N)
  (pick : A.St → Fin N → F → M) (list : A.St → Fin N → M) [Fintype W] [Fintype C] [Fintype D] [Nonempty C] (Q : ℕ)

/-- The scheme `folded` with a name `inr f` for each message that the framing party may pick. -/
def aimed : Scheme K W C S (M ⊕ F) D N :=
  { A.folded list Q with
    digest := fun ω j => Sum.elim (A.digest ω.1 j) fun f => A.digest ω.1 j (pick ((A.setup ω.1).run ω.2) j f)
    msg := fun ω j => .inl (list ((A.setup ω.1).run ω.2) j) }

variable [Fintype F]
/-- No guess made from the world and the oracle hits the picked digest with probability above `ν`. -/
def FreshAfter (ν : ℝ) : Prop :=
  ∀ j (guess : A.Ω × (D × W → C) → D), (Pr fun p : (A.Ω × (D × W → C)) × F =>
    A.digest p.1.1 j (pick ((A.setup p.1.1).run p.1.2) j p.2) = guess p.1) ≤ ν

variable [Fintype Y] [Nonempty Y] [Nonempty F]
/-- The two games of `SoundAfter` with a framing message that reads the state. -/
structure SoundAimed (L T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (A.listed (list (A.st z))).Succeeds G T Q QV len z
  unframed : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L =>
    (A.listed (list (A.st z))).Framed G (pick (A.st z) j) j z) ≤ ε

theorem sound_aimed {T QV len : ℕ} {δ ε ν m β : ℝ} (hm : 0 ≤ m) (hE : A.Spread G m β) (hF : A.FreshAfter pick ν)
    (h : A.SoundAimed G pick list L T Q QV len δ ε) :
    (A.aimed pick list Q).Sound G Sum.inr L T Q QV len (δ + N * (L * β + L * Q * m)) (ε + N * (L * β + L * Q * m) + ν) := by
  have b := A.Pr_ahead G (F := F) (L := L) Q hm hE
  refine ⟨?_, fun j => ?_⟩
  · have c := h.complete
    rw [← A.Pr_down] at c
    have := c.trans ((Pr_mono fun z hz => (Classical.em (A.Ahead G Q z)).symm.imp_left
      (A.succeeds_folded G list Q z hz)).trans ((Pr_or _ _).trans (add_le_add le_rfl b)))
    exact le_trans (by linarith) (sub_le_iff_le_add.2 this)
  · have c := h.unframed j
    rw [← A.Pr_down] at c
    have e := (Coins.worldPick (X := D × W) (C := C) (R := A.R) (Y := Y) (N := N) (L := L)).Pr_get
      (fun p : (A.Ω × (D × W → C)) × F => A.digest p.1.1 j (pick ((A.setup p.1.1).run p.1.2) j p.2) =
        (A.folded list Q).mu p.1 j) |>.trans_le (hF j fun ω => (A.folded list Q).mu ω j)
    refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add ((Pr_or _ _).trans (add_le_add c b)) e))
    by_cases hp : pick ((A.setup z.ω.1).run z.ω.2) j z.f = list ((A.setup z.ω.1).run z.ω.2) j
    · exact .inr (congrArg (A.digest z.ω.1 j) hp)
    · refine .inl ((Classical.em (A.Ahead G Q z)).symm.imp_left fun hA => ?_)
      obtain ⟨s, h1, -, h3⟩ := hz
      have := A.framed_down G (pick ((A.setup z.ω.1).run z.ω.2) j) list Q z ⟨s, h1, hp, h3⟩ hA
      rw [← A.st_down z] at this
      exact this

theorem size_aimed {T QV len : ℕ} {δ ε κ ν m β b β' : ℝ} (hT : 0 < T) (hm : 0 ≤ m) (hb : 0 < b)
    (hS : A.SoundAimed G pick list L T Q QV len δ ε) (hD : A.DistinctAfter list κ) (hF : A.FreshAfter pick ν)
    (hE : A.Spread G m β) (hR : A.Returns G L b β') :
    let ζ := N * (L * β + L * Q * m)
    let p := 1 - (δ + ζ) - κ - N * (ε + ζ + ν + (L * β + β' + L * Q * m + (Q + N) * ν))
    0 < p → Long T QV len (Real.logb 2 (1 / b)) p := by
  intro ζ p hp
  refine size_of_returns G (A.aimed pick list Q) Sum.inr L T Q QV len _ _ κ ν m β b β' hT hm hb
    (A.sound_aimed G pick list Q hm hE hF hS) ⟨hD, hF⟩ (fun j => ?_) (fun j => ?_) hp
  · let l : Lens ((A.Ω × (D × W → C)) × Y) (A.Ω × Y) := Lens.fst.beside
    exact Pr_mono_inst ((l.Pr_get fun p => m < G.mass (A.key p.1 j) (G.commit (A.key p.1 j) p.2)).le.trans (hE j))
      fun _ h => h
  · let l : Lens (((A.Ω × (D × W → C)) × (W → C)) × (Fin L → Y)) ((A.Ω × (W → C)) × (Fin L → Y)) := Lens.fst.beside.beside
    exact Pr_mono_inst ((l.Pr_get fun p => ∃ s, G.sign (A.key p.1.1 j) p.1.2 p.2 = some s ∧
      b < G.returns L (A.key p.1.1 j) p.1.2 (G.point (G.pub (A.key p.1.1 j)) s)).le.trans (hR j)) fun _ h => h
end Scheme

/-- An event that no `n + 1` values meet. -/
theorem Pr_few {F : Type} [Fintype F] {E : F → Prop} {n : ℕ} (h : ∀ g : Fin (n + 1) ↪ F, ¬ ∀ i, E (g i)) :
    Pr E ≤ n / Fintype.card F := by
  unfold Pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (not_lt.1 fun c => ?_)) (by positivity)
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (n + 1)) ((Fintype.card_fin _).trans_le c)
  exact h g fun i => by simpa using hg ⟨i, rfl⟩

namespace MLDSA
open Common
set_option exponentiation.threshold 7000
variable {N : ℕ} {M X : Type} [Fintype M] [Fintype X] (pick : X → Rho → M)

/-- The table of message digests. -/
def World.muAll : Lens (World N M) (Dig × M → Dig) :=
  ⟨fun w => w.mu, fun w b => { w with mu := b }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Eight messages of one family have one digest under the key digest `t`. -/
def Crowded (t : Dig) (mu : Dig × M → Dig) : Prop :=
  ∃ x ∈ (univ : Finset (X × (Fin 8 → Rho))), Injective x.2 ∧ ∀ i, mu (t, pick x.1 (x.2 i)) = mu (t, pick x.1 (x.2 0))

theorem Pr_crowded (hX : Fintype.card X ≤ 2 ^ 1024) (hp : ∀ x, Injective (pick x)) (t : Dig) :
    Pr (Crowded pick t) ≤ 1 / 2 ^ 256 := by
  have x1 : (Fintype.card X : ℝ) ≤ 2 ^ 1024 := by exact_mod_cast hX
  have c7 : (Fintype.card (Fin 7 → Dig) : ℝ) = 2 ^ 3584 := by
    rw [Fintype.card_fun, Nat.cast_pow, card_Dig, Fintype.card_fin, ← pow_mul]
  have c8 : (Fintype.card (Fin 8 → Rho) : ℝ) = 2 ^ 2048 := by
    rw [Fintype.card_fun, Nat.cast_pow, card_Rho, Fintype.card_fin, ← pow_mul]
  refine (Pr_exists _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ) / 2 ^ 3584) fun x _ => ?_).trans ?_)
  · by_cases h : Injective x.2
    · have hf : Injective fun i : Fin 7 => (t, pick x.1 (x.2 i.succ)) := fun a b e =>
        Fin.succ_injective _ (h (hp _ (congrArg Prod.snd e)))
      rw [← c7]
      refine (Lens.sub hf).Pr_le fun mu => Pr_le_inv fun a b ha hb => funext fun i => ?_
      have e : ∀ c : Fin 7 → Dig, (∀ i, (Lens.sub hf).set mu c (t, pick x.1 (x.2 i)) =
          (Lens.sub hf).set mu c (t, pick x.1 (x.2 0))) → c i = mu (t, pick x.1 (x.2 0)) := fun c hc =>
        (hf.extend_apply c mu i).symm.trans ((hc i.succ).trans (extend_apply' c mu _ fun ⟨k, e⟩ =>
          Fin.succ_ne_zero k (h (hp _ (congrArg Prod.snd e)))))
      exact (e a ha.2).trans (e b hb.2).symm
    · exact (Pr_mono (F := fun _ => False) fun _ hh => h hh.1).trans (Pr_false.trans_le (by positivity))
  · rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, c8]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x1 (by positivity)) (by positivity)).trans (by norm_num)

omit [Fintype M] in
theorem Pr_spaced {t : Dig} {mu : Dig × M → Dig} (h : ¬ Crowded pick t mu) (x : X) (d : Dig) :
    (Pr fun f => mu (t, pick x f) = d) ≤ 7 / 2 ^ 256 := by
  rw [← card_Rho]
  exact (Pr_few (n := 7) fun g e => h ⟨(x, g), mem_univ _, g.injective, fun i => (e i).trans (e 0).symm⟩).trans_eq
    (by rw [Nat.cast_ofNat])

theorem Holds.freshAfter {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w)
    (hX : Fintype.card X ≤ 2 ^ 1024) (hp : ∀ x, Injective (pick x)) (ctx : A.St → Fin N → X) :
    A.FreshAfter (fun st j => pick (ctx st j)) (1 / 2 ^ 253) := fun j guess => by
  let l : Lens ((A.Ω × (Dig × W1 → Seed)) × Rho) (World N M) := (Lens.fst.comp Lens.fst).comp w
  have h1 : (Pr fun p : (A.Ω × (Dig × W1 → Seed)) × Rho =>
      Crowded pick ((w.get p.1.1).tr ((w.get p.1.1).pk j)) (w.get p.1.1).mu) ≤ 1 / 2 ^ 256 := (l.Pr_get fun v => Crowded pick (v.tr (v.pk j)) v.mu).trans_le
    (World.muAll.Pr_le fun v => Pr_crowded pick hX hp (v.tr (v.pk j)))
  have h2 : (Pr fun p : (A.Ω × (Dig × W1 → Seed)) × Rho =>
      ¬ Crowded pick ((w.get p.1.1).tr ((w.get p.1.1).pk j)) (w.get p.1.1).mu ∧
      (w.get p.1.1).digest j (pick (ctx ((A.setup p.1.1).run p.1.2) j) p.2) = guess p.1) ≤ 7 / 2 ^ 256 :=
    Lens.snd.Pr_le fun p => by
      by_cases c : Crowded pick ((w.get p.1.1).tr ((w.get p.1.1).pk j)) (w.get p.1.1).mu
      · exact (Pr_mono (F := fun _ => False) fun _ hh => hh.1 c).trans (Pr_false.trans_le (by positivity))
      · exact (Pr_mono fun _ hh => hh.2).trans (Pr_spaced pick c (ctx ((A.setup p.1.1).run p.1.2) j) (guess p.1))
  simp only [h.digest]
  have h3 := (Pr_or _ _).trans (add_le_add h1 h2)
  exact Pr_mono_inst (h3.trans (by norm_num)) fun p hp => (Classical.em _).imp_right fun c => ⟨c, hp⟩
end MLDSA
end LowerBounds.Aggregate
