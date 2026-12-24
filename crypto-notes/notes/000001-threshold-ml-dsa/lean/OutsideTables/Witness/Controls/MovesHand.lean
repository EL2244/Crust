import OutsideTables.Witness.Controls.MovesTests
import SeedEngine.Proof.Pads
import SeedEngine.Proof.CheckTools
import Common.Ladder.Proof.Ring

/-! # Controls on messages: pads, the hand-off, and the keepers of a coin

Each claim drops one rule and shows the harm on the messages of a hand-off or of List, under fixed oracles. The side with the rule kept stands beside it. -/
noncomputable section
namespace OutsideTables.Wire.Controls
open Common Common.KeyOnly SeedEngine Function Classical
open Finset hiding image
open MoulinTables (Name Item Plus Fp)
open SeedEngine.Proof.Check (unif_map_onto)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {told : p.Place → Word} {W : Desk R} {V : Vault p} {m : Mine R} {ν : Named R} {M : Mat} {a : p.Helper} {S : Finset p.Holder} {n : Name}

/-! ## Pads -/
section Pads
variable {ι A B : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
theorem signed_add (j l : ι) (x y : A) : signed j l (x + y) = signed j l x + signed j l y := by unfold signed; split_ifs <;> abel
/-- With one other end, a sum of uniform pads makes a value uniform. -/
theorem pads_hide {T : Finset ι} {j l : ι} (hl : l ∈ T.erase j) (f : A →+ B) (hf : Surjective f) (c : B) :
    (unif (Sym2 ι → A)).map (fun w => c + f (∑ i ∈ T.erase j, signed j i (w s(j, i)))) = unif B := by
  let φ : (Sym2 ι → A) →+ B := f.comp (.mk' (fun w => ∑ i ∈ T.erase j, signed j i (w s(j, i))) fun w w' => by
    simp only [Pi.add_apply, signed_add, sum_add_distrib])
  have onto : Surjective φ := fun y => by
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨Pi.single s(j, l) (signed j l x), congrArg f ?_⟩
    change ∑ i ∈ T.erase j, signed j i (Pi.single (M := fun _ => A) s(j, l) (signed j l x) s(j, i)) = x
    rw [sum_eq_single_of_mem l hl fun i _ e => by rw [Pi.single_eq_of_ne fun h => e (Sym2.congr_right.1 h)]; simp [signed],
      Pi.single_eq_same]
    unfold signed; split_ifs <;> simp
  rw [← unif_map_add c, ← unif_map_onto φ onto, PMF.map_comp]; rfl
end Pads
theorem each_sure {α : Type} {k : ℕ} (v : Fin k → α) : each k (fun i => (pure (v i) : PMF α)) = pure v := by
  induction k with
  | zero => rw [each_zero, Subsingleton.elim v Fin.elim0]
  | succ k ih => rw [each_succ, ih fun i => v i.succ, pure_bind, pure_bind, show Fin.cons (v 0) (fun i => v i.succ) = v from Fin.cons_self_tail v]
/-- The values for an attempt, with a noise drawn as the protocol says. -/
def drawnGift (r : Option Drop) (C : Finset p.Helper) (Cs : Finset p.Holder) (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper) (S : Finset p.Holder)
    (n : Name) : With R Bytes (fun _ => Out) (Gift R × (Bool → Word)) := do giftBy r C Cs m ν M a S n (← sample (m.noise ν n a))
theorem fixed_drawn (r : Option Drop) : fixed (oracles H g) (drawnGift r C Cs m ν M a S n) = (m.noise ν n a).map (giftAt r g C Cs m ν M a S n) := by
  rw [drawnGift, fixed_bind, fixed_sample]
  exact congrArg _ (funext fun y => fixed_gift ..)
/-- Control on one message: take a maker in `R₁` that is no keeper. With no pads among `R₁` its message for `y` is its noise modulo `q`, which is centred at `q/2^17` times its share of
`k₁ x₁`, plus the move that the adversary names. With uniform pads and one more honest member of `R₁` the message is uniform, for each noise. -/
theorem pads_wide_needed (ha : a ∈ p.wide n) (hk : ¬ ∃ t, p.keeper (.attempt n) t = a) :
    (fixed (oracles H g) (drawnGift (some .padsWide) C Cs m ν M a S n)).map (·.1.2.2.1) =
      (each _ fun i => gauss p.dev.1 (q * (m.share₁ (ν.slot n) n a i).val / 2 ^ 17 + (ν.move n a).1 i)).map modq ∧
    ∀ l ∈ (p.wide n \ C).erase a, ∀ y, (unif (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq)).map
      (fun w => (giftAt none (update g (.makers n) w) C Cs m ν M a S n y).1.2.2.1) = unif (Vec 5 Fq) := by
  refine ⟨?_, fun l hl y => ?_⟩
  · rw [fixed_drawn, PMF.map_comp, show ((fun x : Gift R × (Bool → Word) => x.1.2.2.1) ∘ giftAt (some .padsWide) g C Cs m ν M a S n) = fun y => modq y.1 from
      funext fun y => by simp [giftAt, ha, hk]]
    simp only [Mine.noise, indep₂, if_pos ha, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rfl
  · rw [← pads_hide hl (.fst (Vec 5 Fq) (Vec 6 Fq)) Prod.fst_surjective (modq y.1)]
    exact congrArg (PMF.map · _) (funext fun w => by simp only [giftAt, padded, update_self, if_pos ha, if_neg hk, on_none, if_true]; rfl)
/-- Control on one message: take a maker in `R₂` outside `R₁`. With no pads among `R₂` its term `d_a` is its noise modulo `q`, which is centred at `q/2^16` times its share of
`k₂ x₂`, plus the move that the adversary names. With uniform pads and one more honest member of `R₂` the term is uniform, for each noise. -/
theorem pads_narrow_needed (ha : a ∈ p.narrow n) (hw : a ∉ p.wide n) :
    (fixed (oracles H g) (drawnGift (some .padsNarrow) C Cs m ν M a S n)).map (·.1.2.1) =
      (each _ fun i => gauss p.dev.2 (q * (m.share₂ (ν.slot n) n a i).val / 2 ^ 16 + (ν.move n a).2 i)).map modq ∧
    ∀ l ∈ (p.narrow n \ C).erase a, ∀ y, (unif (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq)).map
      (fun w => (giftAt none (update g (.makers n) w) C Cs m ν M a S n y).1.2.1) = unif (Vec 6 Fq) := by
  refine ⟨?_, fun l hl y => ?_⟩
  · rw [fixed_drawn, PMF.map_comp, show ((fun x : Gift R × (Bool → Word) => x.1.2.1) ∘ giftAt (some .padsNarrow) g C Cs m ν M a S n) = image M from
      funext fun y => by simp only [comp, giftAt]; split_ifs <;> simp_all]
    have e := each_sure (0 : Vec 5 ℤ)
    simp only [Pi.zero_apply, pure] at e
    simp only [Mine.noise, indep₂, if_pos ha, if_neg hw, bind, pure, e, PMF.pure_bind, PMF.map_bind, PMF.pure_map, image, Ladder.modq_zero, Ladder.app_zero,
      zero_add]
    rfl
  · rw [← pads_hide hl (.snd (Vec 5 Fq) (Vec 6 Fq)) Prod.snd_surjective (image M y)]
    exact congrArg (PMF.map · _) (funext fun w => by
      simp only [giftAt, padded, update_self, if_pos ha, on_none, if_true]; split_ifs <;> rfl)

/-- Control on the messages of List: let the honest members of `S` hold lists `l j` on one coin, which may all differ. If the pads do not read the list, their messages sum
to the hidden parts of the seeds, so the coin shows although no list is complete. With the rule kept, two lists have two tables of pads, and a message is uniform
over the pads of its own list if another signer is honest. -/
theorem list_pads_needed {l : p.Holder → Listing p} (hS : ∀ j, (l j).signers = S) (hn : ∀ j, (l j).coin = n) :
    (∀ r j, fixed (oracles H g) (sendBy r C Cs j (.list (l j))) = .pure (listed r g C Cs j (l j))) ∧
    (∑ j ∈ S \ Cs, listed (some .listPads) g C Cs j (l j) = fun t => let a := p.keeper (.coin n) t; if a ∈ C then 0 else ∑ j ∈ S \ Cs, g (.seeds n) a j) ∧
    (∀ i j, l i ≠ l j → Table.pads (R := R) (.list (labelled none (l i))) ≠ .pads (.list (labelled none (l j)))) ∧
    ∀ j, ∀ i ∈ (S \ Cs).erase j, (unif (Sym2 p.Holder → Seeds p)).map (fun w => listed none (update g (.pads (.list (l j))) w) C Cs j (l j)) = unif (Seeds p) := by
  refine ⟨fun r j => fixed_list .., ?_, fun i j h => by simpa [labelled] using h, fun j i hi => ?_⟩
  · have e (j) : labelled (some .listPads) (l j) = ⟨S, [], 0, 0, []⟩ := by rw [labelled, if_neg (by simp), hS]
    have c (j) : g (.seeds (l j).coin) = g (.seeds n) := by rw [hn]
    have d (j) : g (.pads (.list (labelled (some .listPads) (l j)))) = g (.pads (.list ⟨S, [], 0, 0, []⟩)) := by rw [e]
    simp only [listed, hS, hn, c, d, sum_add_distrib, SeedEngine.Proof.Pad.sum_signed, add_zero]
    funext t
    rw [Finset.sum_apply]
    split_ifs <;> simp
  · rw [← pads_hide hi (.id (Seeds p)) surjective_id (fun t => if p.keeper (.coin (l j).coin) t ∈ C then 0 else g (.seeds (l j).coin) (p.keeper (.coin (l j).coin) t) j)]
    refine congrArg (PMF.map · _) (funext fun w => ?_)
    have d : update g (.pads (.list (l j))) w (.pads (.list (labelled none (l j)))) = w := by rw [labelled, if_pos (on_none _), update_self]
    rw [listed, d, update_of_ne (by simp), hS]
    rfl

/-! ## The hand-off once -/
theorem gift_twice (r : Option Drop) (y y' : Pair) : let u := giftAt r g C Cs m ν M a S n y; let u' := giftAt r g C Cs m ν M a S n y'
    u.1.1 = u'.1.1 ∧ u.1.2.2.2 = u'.1.2.2.2 ∧ u.2 = u'.2 ∧ (a ∈ p.narrow n → u.1.2.1 - u'.1.2.1 = image M y - image M y') ∧
      (a ∈ p.wide n → u.1.2.2.1 - u'.1.2.2.1 = modq y.1 - modq y'.1) := by
  simp only [giftAt]
  by_cases k : ∃ t, p.keeper (.attempt n) t = a
  · simp only [if_pos k]; exact ⟨trivial, trivial, trivial, fun h => by simp [h], fun h => by simp [h]⟩
  · simp only [if_neg k]; exact ⟨trivial, trivial, trivial, fun h => by simp [h], fun h => by simp [h]⟩
theorem hand_gifts {r : Option Drop} {noise : Name → PMF Pair} {b : Name} {x : Order p} : ∀ u ∈ (fixed (oracles H g) (handBy r C Cs m ν M a noise b x)).support,
    ∀ i : Fin p.most, i < x.attempts → ∃ y ∈ (noise (nameOf b i)).support, u.attempts i = (giftAt r g C Cs m ν M a x.signers (nameOf b i) y).1 := by
  intro u hu i hi
  obtain ⟨c, hc, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
  have := mem_fixed_each hc i
  rw [if_pos hi] at this
  obtain ⟨y, hy, this⟩ := mem_fixed_bind.1 this
  rw [fixed_gift] at this
  exact ⟨y, by rwa [fixed_sample] at hy, congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 this)⟩
/-- An honest helper has passed a batch whose attempts are all counted. -/
structure Passed (C : Finset p.Helper) (W : Desk R) (k : Public) (a : p.Helper) (b : Name) (x : Order p) : Prop where
  (key : W.book.key = some k) (order : W.book.orders b = some x) (honest : a ∉ C) (fits : x.Fits)
  (made : ∀ y, x.Has b y → (∀ n, y ≠ .coin n) → y ∈ W.book.made) (counted : ∀ i < x.attempts, nameOf b i ∈ W.book.committed)
theorem hand_ends {r k b x} (h : Passed C W k a b x) (once : On r .once → (a, b) ∉ W.handed) (ν₀ : Named R) : let ν := W.naming b ν₀
    ∀ s ∈ (fixed (oracles H g) (moveBy r C C' Cs cap key told (.hand a b ν₀) (W, V))).support, ∃ u ∈ (fixed (oracles H g)
      (handBy r C Cs (pointsAt g C' key V ν b a) ν W.matrix a ((pointsAt g C' key V ν b a).noise ν · a) b x)).support,
      s = (some u, { W with named := update W.named b (some ν), handed := insert (a, b) W.handed }, V) := by
  intro ν s hs
  have still (l : List ℕ) (hl : ∀ i ∈ l, nameOf b i ∈ W.book.committed) : fixed (oracles H g) (l.foldlM (fun s i =>
      (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)) = .pure (W, V) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldlM_cons, fixed_bind, fixed_map, booked_act h.key True (.commit ..) (if_neg fun e => e.2.1 (hl i (by simp))), PMF.pure_map, PMF.pure_bind]
      exact ih fun i hi => hl i (by simp [hi])
  simp only [moveBy, h.order, Option.elim_some] at hs
  rw [if_pos ⟨h.honest, by simp [h.key], h.fits, once, h.made⟩, fixed_bind, still _ fun i hi => h.counted i (List.mem_range.1 hi), PMF.pure_bind] at hs
  simp only [] at hs
  rw [if_pos h.counted, fixed_bind, fixed_points, PMF.pure_bind, fixed_map] at hs
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact ⟨u, hu, rfl⟩
/-- Control on two moves: an honest helper has passed a batch whose attempts are counted. If it may hand off again, both requests are answered, and for each attempt the rows
and the wraps repeat. On values, the masks cancel: under two noises the terms `d_a` and the messages for `y` differ by the differences of the noises. That the two
hand-offs draw their noises apart is read off the code, and no law is claimed. With the rule kept a second request is refused. -/
theorem once_needed {k b x} (h : Passed C W k a b x) (ν₀ ν₁ : Named R) : let ν := W.naming b ν₀; let m := pointsAt g C' key V ν b a
    (∀ s ∈ (fixed (oracles H g) (do
        let s ← moveBy (some .once) C C' Cs cap key told (.hand a b ν₀) (W, V); let t ← moveBy (some .once) C C' Cs cap key told (.hand a b ν₁) s.2
        pure (s.1, t.1))).support, ∃ u u', s = (some u, some u') ∧ ∀ i : Fin p.most, i < x.attempts →
      (u.attempts i).1 = (u'.attempts i).1 ∧ (u.attempts i).2.2.2 = (u'.attempts i).2.2.2) ∧
    (∀ n y y', let u (y) := (giftAt (some .once) g C Cs m ν W.matrix a x.signers n y).1
      (a ∈ p.narrow n → (u y).2.1 - (u y').2.1 = image W.matrix y - image W.matrix y') ∧ (a ∈ p.wide n → (u y).2.2.1 - (u y').2.2.1 = modq y.1 - modq y'.1)) ∧
    ((a, b) ∈ W.handed → move C C' Cs cap key (.hand a b ν₁) (W, V) = pure (none, W, V)) := by
  intro ν m
  refine ⟨fun s hs => ?_, fun n y y' => (gift_twice (some .once) y y').2.2.2, fun e => ?_⟩
  · obtain ⟨s₁, h₁, hs⟩ := mem_fixed_bind.1 hs
    obtain ⟨u, hu, rfl⟩ := hand_ends h (by simp) ν₀ s₁ h₁
    obtain ⟨s₂, h₂, hs⟩ := mem_fixed_bind.1 hs
    obtain ⟨u', hu', rfl⟩ := hand_ends (W := { W with named := update W.named b (some ν), handed := insert (a, b) W.handed })
      ⟨h.key, h.order, h.honest, h.fits, h.made, h.counted⟩ (by simp) ν₁ s₂ h₂
    have e : Desk.naming { W with named := update W.named b (some ν), handed := insert (a, b) W.handed } b ν₁ = ν := by simp [Desk.naming, ν]
    rw [e] at hu'
    refine ⟨u, u', (PMF.mem_support_pure_iff _ _).1 hs, fun i hi => ?_⟩
    obtain ⟨y, -, e₁⟩ := hand_gifts u hu i hi
    obtain ⟨y', -, e₂⟩ := hand_gifts u' hu' i hi
    obtain ⟨c₁, c₂, -⟩ := gift_twice (g := g) (C := C) (Cs := Cs) (m := m) (ν := ν) (M := W.matrix) (a := a) (S := x.signers) (n := nameOf b i)
      (some .once) y y'
    rw [e₁, e₂]; exact ⟨c₁, c₂⟩
  · simp only [move, h.order, Option.elim_some]
    exact if_neg fun r => r.2.2.2.1 e

/-! ## The keepers of a coin -/
/-- Control on values: if all places of a coin have corrupt keepers, a complete list shows the seeds that the adversary named, so it can call `H₊` on them before
List. One corrupt helper at all places does this, on a profile that meets all other bounds. With distinct keepers and at most `h` corrupt helpers, seeds that are
fixed ahead show with a chance of at most `2^-256`. -/
theorem keepers_needed (l : Listing p) (e : Seeds p) (V : Vault p) :
    ((∀ t, p.keeper (.coin l.coin) t ∈ C) → Vault.answer key (.complete l C (some e)) V = pure (e, V)) ∧
    (p.Ok → ∀ a, let p' : Profile := { p with keeper | .coin _, _ => a | y, t => p.keeper y t }
      p'.helpers.Ok ∧ (∀ n, p'.wide n ⊆ p'.narrow n) ∧ (∀ n, Injective (p'.keeper (.attempt n)) ∧ ∀ t, p'.keeper (.attempt n) t ∈ p'.wide n) ∧
        ∀ n t, p'.keeper (.coin n) t ∈ ({a} : Finset p.Helper)) ∧
    (p.Ok → #C ≤ p.h → ∀ named, mean (Vault.answer key (.complete l C named) V) (fun r => ind (r.1 = e)) ≤ (2 ^ 256)⁻¹) := by
  refine ⟨fun h => ?_, fun ok a => ⟨ok.base, ok.nested, fun n => ⟨ok.keepers.1 _, ok.keepers.2 n⟩, fun _ _ => mem_singleton_self a⟩, fun ok hC named => ?_⟩
  · have : (fun u => (l.mix C (some e) u, V)) = fun _ => (e, V) := funext fun u => congrArg (·, V) (funext fun t => if_pos (h t))
    rw [Vault.answer, this]
    exact PMF.map_const _ _
  · obtain ⟨t, ht⟩ : ∃ t, p.keeper (.coin l.coin) t ∉ C := by
      by_contra no
      have := card_le_card_of_injOn (s := univ) (t := C) (p.keeper (.coin l.coin)) (fun t _ => by_contra fun h => no ⟨t, h⟩) (ok.keepers.1 _).injOn
      simp at this; omega
    rw [Vault.answer]
    refine (mean_map _ _ _).trans_le ((mean_mono _ fun u _ => ind_mono (p' := u t = e t) fun h => (if_neg ht).symm.trans (congrFun h t)).trans ?_)
    rw [← mean_map (unif (Seeds p)) (· t) fun w => ind (w = e t),
      show (unif (Seeds p)).map (· t) = unif Word from unif_map_onto (Pi.evalAddMonoidHom (fun _ => Word) t) (surjective_eval t)]
    exact guess_bits (e t) fun _ => id

end OutsideTables.Wire.Controls
