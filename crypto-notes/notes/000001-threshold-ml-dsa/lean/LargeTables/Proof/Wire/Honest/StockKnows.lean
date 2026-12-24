import LargeTables.Proof.Wire.Honest.Defs
import LargeTables.Proof.Wire.Turns
import SeedEngine.Proof.Pads

/-! # Honest runs on messages: the points that the stock leaves, and the sums of Commit -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk Sums
open MoulinTables (Name Item Sums Plus product gram)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {key : Key} {w : Prop} {V V' : Vault p} {m m' : p.Party → Mine R} {M : Set Item}

variable (C C' key w V m) in
/-- The points of the honest parties on one item. If w holds, the blinds are 1. -/
def Has : Item → Prop
  | .coin n => ∀ j ∉ C, (m j).coin n = R.ptsK.fill R.slotK C' (R.enc (V.coins n)) 0 j
  | .kit κ => ∃ b rho, ∃ z : LinearMap.ker R.long.tr, R.long.out rho b = (V.kits κ).mask.val ∧ ∀ j ∉ C, (m j).lane κ = b ∧
      ((m j).kit κ).rho = R.long.fill {R.base} C' (fun _ => rho) 0 j ∧ ((m j).kit κ).cover = R.long.fill {R.base} C' (fun _ => z) 0 j ∧
      ∀ i, ((m j).kit κ).bit i = R.ptsK.fill R.slotK C' (if (V.kits κ).Passes i.val then 1 else 0) 0 j
  | .attempt a => ∃ (at' : Places R) (u : Fin 256 → R.short.P) (b : Fin p.T → R.K), (∀ k, R.short.out (u k) (at'.u k) = product (V.nonces a) key.2 k) ∧ (w → b = 1) ∧
      ∀ j ∉ C, (m j).places a = some at' ∧ (∀ k, ((m j).attempt a).u k = R.short.fill {R.base} C' (fun _ => u k) 0 j) ∧
        ((m j).attempt a).μ = bundled (R := R) C' (V.masks a) 0 j ∧ ∀ i, ((m j).attempt a).blind i = R.ptsK.fill R.slotK C' (b i) 0 j
variable (C C' key w V m M) in
structure Knows : Prop where
  keyed : ∀ j ∉ C, (m j).key = keyPoints C' key.2 (fun _ => {}) j
  items : ∀ y ∈ M, Has C C' key w V m y
/-- The vault has the same values at the item. -/
def Alike (V V' : Vault p) : Item → Prop
  | .coin n => V'.coins n = V.coins n | .kit κ => V'.kits κ = V.kits κ | .attempt a => V'.nonces a = V.nonces a ∧ V'.masks a = V.masks a
theorem Knows.vault (h : Knows C C' key w V m M) (e : ∀ y ∈ M, Alike V V' y) : Knows C C' key w V' m M := ⟨h.keyed, fun y hy => by
  have a := h.items y hy; have b := e y hy
  cases y with
  | attempt n => simpa only [Has, b.1, b.2] using a
  | kit n => simpa only [Has, show V'.kits n = V.kits n from b] using a
  | coin n => simpa only [Has, show V'.coins n = V.coins n from b] using a⟩
theorem Knows.learn (h : Knows C C' key w V m M) {y : Named R} (right : y.Right) (zero : Zero y) (new : y.item ∉ M) {d : Named.Drawn R} (hd : w → d.1 = 1)
    (e : ∀ j ∉ C, m' j = y.learn C' key.2 V d j (m j)) : Knows C C' key w V m' (insert y.item M) := by
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · rw [e j hj, ← h.keyed j hj]; cases y <;> rfl
  rcases hx with rfl | hx
  · cases y with
    | attempt a at' x₁ x₂ u y =>
      obtain rfl : y = fun _ => {} := zero
      exact ⟨at', u key.2 V.nonces, d.1, (right key.2 V.nonces).2.2, hd, fun j hj => by
        simp only [e j hj, Named.learn, update_self]; exact ⟨trivial, fun _ => rfl, rfl, fun _ => rfl⟩⟩
    | kit κ b rho y =>
      obtain rfl : y = fun _ => {} := zero
      exact ⟨b, rho V.kits, d.2, right V.kits, fun j hj => by simp only [e j hj, Named.learn, update_self]; exact ⟨trivial, rfl, rfl, fun _ => rfl⟩⟩
    | coin n y =>
      obtain rfl : y = 0 := zero
      exact fun j hj => by simp only [e j hj, Named.learn, update_self]
  · have a := h.items x hx
    have ne : x ≠ y.item := fun c => new (c ▸ hx)
    cases x with
    | attempt n =>
      obtain ⟨at', u, b, a1, a2, a3⟩ := a
      refine ⟨at', u, b, a1, a2, fun j hj => ?_⟩
      rw [e j hj]
      cases y <;> first | exact a3 j hj | simpa only [Named.learn, update_of_ne (show n ≠ _ from fun c => ne (c ▸ rfl))] using a3 j hj
    | kit n =>
      obtain ⟨b, rho, z, a1, a3⟩ := a
      refine ⟨b, rho, z, a1, fun j hj => ?_⟩
      rw [e j hj]
      cases y <;> first | exact a3 j hj | simpa only [Named.learn, update_of_ne (show n ≠ _ from fun c => ne (c ▸ rfl))] using a3 j hj
    | coin n =>
      intro j hj
      rw [e j hj]
      cases y <;> first | exact a j hj | simpa only [Named.learn, update_of_ne (show n ≠ _ from fun c => ne (c ▸ rfl))] using a j hj

theorem bundled_congr (v : Vec 5 Fq) {y y' : p.Party → Vec 5 Fq} (e : ∀ l ∈ C', y l = y' l) (j : p.Party) :
    bundled (R := R) C' v y j = bundled (R := R) C' v y' j := by
  obtain ⟨a, b, h⟩ := bundled_linear (R := R) (C' := C') j
  rw [h, h, sum_congr rfl fun l hl => congrArg (fun x => b l • Sums.pick R.κz 0 x) (e l hl)]
theorem bundled_zero (v : Vec 5 Fq) {j : p.Party} (hj : j ∈ C') : bundled (R := R) C' v 0 j = 0 := funext fun i => by simp [bundled_mem v 0 hj]
theorem Knows.shared (hR : R.Ok) {n : ℕ} (h : Knows C C' key w V m M) (coins : ∀ k < 2, .coin k ∈ M) (kits : ∀ κ < 2 * n, .kit κ ∈ M)
    (atts : ∀ a < n, .attempt a ∈ M) : ∃ b, (w → b = 1) ∧ Shared C C' key n V b m := by
  have A (a : ℕ) : ∃ b : Fin p.T → R.K, (w → b = 1) ∧ (a < n → ∀ j ∉ C, ∀ i, ((m j).attempt a).blind i = R.ptsK.fill R.slotK C' (b i) 0 j) := by
    by_cases ha : a < n
    · obtain ⟨_, _, b, -, a2, a3⟩ := h.items _ (atts a ha); exact ⟨b, a2, fun _ j hj => (a3 j hj).2.2.2⟩
    · exact ⟨1, fun _ => rfl, fun c => absurd c ha⟩
  choose b b1 b2 using A
  refine ⟨b, fun c => funext fun a => b1 a c, fun k hk => h.items _ (coins k hk), fun a ha => b2 a ha, fun κ hκ j hj => ?_, fun a ha κ hκ c => ?_, fun a ha c j hj => ?_⟩
  · obtain ⟨_, _, _, -, a3⟩ := h.items _ (kits κ hκ); exact (a3 j hj).2.2.2
  · obtain ⟨at', u, _, a1, -, a3⟩ := h.items _ (atts a ha)
    obtain ⟨ln, rho, z, k1, k3⟩ := h.items _ (kits κ hκ)
    refine ⟨z + varpi ln rho at'.u u key.2 c, by rw [map_add, z.2, zero_add]; exact tr_varpi hR a1 k1 c, fun j hj => ?_⟩
    let o (l : p.Party) : Mine R :=
      { key := keyPoints C' key.2 (fun _ => {}) l, places := fun _ => some at', lane := fun _ => ln
        attempt := fun _ => { u := fun k => R.short.fill {R.base} C' (fun _ => u k) 0 l }
        kit := fun _ => { rho := R.long.fill {R.base} C' (fun _ => rho) 0 l, cover := R.long.fill {R.base} C' (fun _ => z) 0 l } }
    have e : (m j).masked a κ c = (o j).masked a κ c := by
      simp only [Mine.masked, o, (a3 j hj).1, (a3 j hj).2.1, (k3 j hj).1, (k3 j hj).2.1, (k3 j hj).2.2.1, h.keyed j hj]
    rw [e, masked_eq (C' := C') o a κ c ln at' z rho u key.2 0 0 0 0 fun l _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩]
    refine fill_congr _ (fun l hl => ?_) j
    simp [Mine.masked, o, keyPoints, Sums.fill_mem _ _ hl]
  · obtain ⟨at', u, _, -, -, a3⟩ := h.items _ (atts a ha)
    let o (l : p.Party) : Mine R := { key := keyPoints C' key.2 (fun _ => {}) l, attempt := fun _ => { μ := bundled (R := R) C' (V.masks a) 0 l } }
    have e : (m j).response a c = (o j).response a c := by simp only [Mine.response, o, (a3 j hj).2.2.1, h.keyed j hj]
    rw [e, response_eq (C' := C') hR.bundles o a c (V.masks a) key.2.1 0 0 fun l _ => ⟨rfl, fun _ => rfl⟩]
    refine bundled_congr _ (fun l hl => ?_) j
    have z (ς : Fin R.κz) : (o l).key.turn ς = 0 := bundled_zero _ hl
    have sc (d : Fin 256 → ℤ) : scale d (0 : Vec 5 Fq) = 0 := by simpa using scale_smul d (0 : Fq) (0 : Vec 5 Fq)
    simp only [Mine.response, z, sc, sum_const_zero, add_zero]
    exact bundled_zero _ hl

/-- **The sums of Commit.** Pads cancel, and the weighted points of the bundles sum to μ. -/
theorem commit_sum {g : Tables R} (hp : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (A : Mat) (a : Name) (μ : Vec 5 Fq) (y : p.Party → Pair)
    (hm : ∀ j ∉ C, ((m j).attempt a).μ = bundled (R := R) C' μ 0 j) :
    ∑ j ∈ Cᶜ, (msgOf g C (m j) j [] A (y j) (.commit a)).1 =
      (fun i => ∑ j ∈ p.wide a i \ C, ((y j).1 i : Fq) - μ i, fun i => ∑ j ∈ p.narrow a i \ C, ((y j).2 i : Fq) + A.app μ i) := by
  have cut {β : Type} [AddCommMonoid β] (O : Finset p.Party) (f : p.Party → β) : ∑ j ∈ Cᶜ, (if j ∈ O then f j else 0) = ∑ j ∈ O \ C, f j := by
    rw [← sum_filter]; exact sum_congr (by ext j; simp [and_comm]) fun _ _ => rfl
  have val {O : Finset p.Party} (hO : p.f + Fintype.card R.σ ≤ #O) : ∑ j ∈ O \ C, weighted (R := R) O j ((m j).attempt a).μ = μ := by
    refine (sum_congr rfl fun j hj => congrArg (weighted (R := R) O j) (hm j (mem_sdiff.1 hj).2)).trans (Eq.trans ?_ (sum_weighted hR hf hO μ 0))
    refine sum_subset sdiff_subset fun j hj n => ?_
    rw [bundled_zero μ (hC (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩)))]
    funext l; simp [weighted]
  have pads (O : Finset p.Party) := SeedEngine.Proof.Pad.sum_signed (O \ C) (g (.pads (.commit a)) : Sym2 p.Party → Vec 5 Fq × Vec 6 Fq)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have v := congrFun (val (O := p.wide a i) (by rw [(hp.panels a).1]; exact hR.above _ (by simp))) i
    have z := congrFun (congrArg Prod.fst (pads (p.wide a i))) i
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at v z
    simp only [msgOf, bodiesOf, keysOf, add_zero, Label.gather, Mine.term, Prod.fst_sum, Finset.sum_apply, cut, Prod.fst_add, Pi.add_apply, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib, v, z, modq]
  · have v := congrFun (congrArg A.app (val (O := p.narrow a i) (by rw [(hp.panels a).2]; exact hR.above _ (by simp)))) i
    have z := congrFun (congrArg Prod.snd (pads (p.narrow a i))) i
    rw [app_sum] at v
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_zero, Pi.zero_apply] at v z
    simp only [msgOf, bodiesOf, keysOf, add_zero, Label.gather, Mine.term, Prod.snd_sum, Finset.sum_apply, cut, Prod.snd_add, Pi.add_apply,
      sum_add_distrib, v, z, modq]

end LargeTables.Wire.Calm
