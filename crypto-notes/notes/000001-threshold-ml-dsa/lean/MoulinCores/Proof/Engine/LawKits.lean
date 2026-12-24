import MoulinCores.Proof.Engine.LawNonces

/-! # A uniform hidden stream gives the kits of the vault -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Circuits Frame Over
open scoped ENNReal
namespace Laws
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (k : F.Streams) (o : F.Order)
theorem tot_coin (a i b) : (tot o (put' k C' a)).coin i b = a.1.coin i b + rest k C' (·.coin i b) := sum_put k a (·.coin i b)
theorem tot_beta (a i b) : (tot o (put' k C' a)).beta i b = a.1.beta i b + rest k C' (·.beta i b) := sum_put k a (·.beta i b)
/-- The bits of a value modulo `2^41`. -/
def bitsOf (z : ZMod (2 ^ 41)) (b : Fin 41) : Bit := bitAt z.val b
theorem number_bitsOf (z : ZMod (2 ^ 41)) : (number (bitsOf z) : ZMod (2 ^ 41)) = z := by
  rw [show number (bitsOf z) = z.val from number_bitAt (ZMod.val_lt z), ZMod.natCast_zmod_val]
theorem bitsOf_number (x : Fin 41 → Bit) : bitsOf (number x) = x := by
  funext b; rw [bitsOf, ZMod.val_cast_of_lt (number_lt x), bitAt_number]

variable (F) in
/-- The fresh secrets of a pool. -/
abbrev FreshKits := F.Index → Fp × (Fin F.kit.drawn → Bit)
variable (C') in
/-- The parities of the values under the squares. -/
def parities (a : F.Sources × F.Values) (i : F.Index) (b : Fin 41) : Bit := parity ((tot o (put' k C' a)).beta i b)
variable (C') in
/-- The parities that keep the difference when the mask changes. -/
def moved (z : (F.Sources × F.Values) × FreshKits F) (i : F.Index) : Fin 41 → Bit :=
  bitsOf (number (parities C' k o z.1 i) + (down (z.2 i).1 : ℕ) - (down (z.1.1.mask i) : ℕ))
variable (C') in
/-- The stream takes the fresh mask and coin, and keeps its squares and its difference. -/
def swapKits (z : (F.Sources × F.Values) × FreshKits F) : (F.Sources × F.Values) × FreshKits F :=
  (({ z.1.1 with
      mask := fun i => (z.2 i).1
      coin := fun i b => (z.2 i).2 b - rest k C' (·.coin i b)
      beta := fun i b => turn (parities C' k o z.1 i b + moved C' k o z i b) ((tot o (put' k C' z.1)).beta i b) - rest k C' (·.beta i b) },
    z.1.2), fun i => (z.1.1.mask i, (tot o (put' k C' z.1)).coin i))
theorem kits_beta (z i b) : (tot o (put' k C' (swapKits C' k o z).1)).beta i b =
    turn (parities C' k o z.1 i b + moved C' k o z i b) ((tot o (put' k C' z.1)).beta i b) := by
  rw [tot_beta]; exact sub_add_cancel ..
theorem kits_parities (z i) : parities C' k o (swapKits C' k o z).1 i = moved C' k o z i := by
  funext b
  have two : ∀ x y : Bit, x + (x + y) = y := by decide
  rw [parities, kits_beta, parity_turn]; exact two ..
theorem kits_coin (z i) : (tot o (put' k C' (swapKits C' k o z).1)).coin i = (z.2 i).2 :=
  funext fun b => (tot_coin k o _ i b).trans (sub_add_cancel ..)
theorem kits_back (z i) : moved C' k o (swapKits C' k o z) i = parities C' k o z.1 i := by
  rw [moved, kits_parities, moved, number_bitsOf, ← bitsOf_number (parities C' k o z.1 i), bitsOf_number]
  refine (congrArg bitsOf ?_).trans (bitsOf_number _)
  show _ + ((down (z.1.1.mask i) : ℕ) : ZMod (2 ^ 41)) - (down (z.2 i).1 : ℕ) = _
  ring
theorem kits_kits : Involutive (swapKits C' k o) := by
  rintro ⟨⟨a, m⟩, w⟩
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => Prod.ext rfl (kits_coin k o _ i))
  have e₁ : (swapKits C' k o (swapKits C' k o ((a, m), w))).1.1.coin = a.coin := by
    funext i b; exact sub_eq_of_eq_add (tot_coin k o (a, m) i b)
  have e₂ : (swapKits C' k o (swapKits C' k o ((a, m), w))).1.1.beta = a.beta := by
    funext i b
    refine sub_eq_of_eq_add (Eq.trans ?_ (tot_beta k o (a, m) i b))
    rw [kits_parities, kits_back, kits_beta, add_comm (moved C' k o _ i b)]
    exact turn_turn ..
  show Sources.mk _ _ _ _ _ _ (swapKits C' k o (swapKits C' k o ((a, m), w))).1.1.coin
    (swapKits C' k o (swapKits C' k o ((a, m), w))).1.1.beta _ _ = a
  rw [e₁, e₂]; rfl
theorem mean_kit {n : ℕ} (h : F.kit.Ok n) (known) (g : Kit → ℝ≥0∞) :
    mean (unif (Fp × (Fin F.kit.drawn → Bit))) (fun w => g ⟨known, w.1, number (F.kit.coinBits w.2)⟩) = mean (kitDraw n known) g := by
  simp only [kitDraw, mean_bind', mean_pure']
  rw [mean_unif_prod, ← h.2.2.1]
  simp only [mean_map]
end Laws
open Laws

theorem lawKits : LawKits := by
  intro p F C C' o s₁ k _ ok ho t
  have ht (a) : t a = put' k C' a := pick_eq k a
  simp only [ht]
  let one (i : F.Index) (w : Fp × (Fin F.kit.drawn → Bit)) : Kit :=
    if i.val < o.size then ⟨spread (C' := C') fun U => (k U).1.mask i, w.1, number (F.kit.coinBits w.2)⟩ else ⟨0, 0, 0⟩
  refine coupled_swap (swapKits C' k o) (kits_kits k o) (fun z => (z.1, fun i => one i (z.2 i))) (fun g => ?_) fun z => ?_
  · simp only [mean_bind', mean_pure']
    refine mean_congr _ fun a _ => ?_
    rw [unif_pi]
    refine (mean_each_map _ _ _ one (fun i g => ?_) fun v => g (a, v)).symm
    simp only [one]
    split_ifs
    · exact mean_kit ok.circuits.2.2 ..
    · rw [mean_const, mean_pure']
  have no (g) (hg : g ≠ Program.kits) (i) : ¬ o.Has g i := fun h => hg (h.1.symm.trans ho)
  refine ⟨⟨put_known k _ _, funext fun y => ?_, fun a _ _ h => (no _ (by simp) a h).elim⟩, fun i h => ?_⟩
  · cases y with
    | square i | sign i | lifted i | cover i => simp only [Over.shown, if_neg (no .nonces (by simp) i)]
    | root i b => simp only [Over.shown, kits_beta, square_turn]
    | difference i =>
      refine if_congr Iff.rfl ?_ rfl
      have e := congrArg (fun x => (number x : ZMod (2 ^ 41))) (kits_parities k o z i (C' := C'))
      rw [moved, number_bitsOf] at e
      rw [sum_put k _ fun t => down (t.mask i), sum_put k _ fun t => down (t.mask i)]
      refine (congrArg₂ (· - ·) rfl e).trans ?_
      show (((down (z.2 i).1 + _ : ℕ)) : ZMod (2 ^ 41)) - _ = _ - (number (parities C' k o z.1 i) : ZMod (2 ^ 41))
      push_cast; ring
    | _ => rfl
  · rw [kitOf, kits_coin, put_self, spread_put k _ (·.mask i)]
    simp only [one, if_pos h.2]; rfl

end MoulinCores.Run
