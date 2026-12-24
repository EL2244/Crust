import MoulinTables.Witness.Two.Wire.Run.Opens
import MoulinCores.Witness.Wire.Rings

/-! # Controls on messages in two rounds

Each claim changes one rule and shows the harm on one message or one move, under fixed oracles. Each claim also says what the true rule asks instead. -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness.Controls
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {ε : ℝ}

/-- A value that each shift of the draw moves by this shift meets a given value rarely. -/
theorem rare {X A : Type} [Fintype X] [Nonempty X] [AddCommGroup A] [Fintype A] (h : 1 / (Fintype.card A : ℝ) ≤ ε) (e : A → X ≃ X) (f : X → A)
    (hf : ∀ a x, f (e a x) = f x + a) (k : A) : mean (unif X) (fun x => ind (f x = k)) ≤ .ofReal ε := by
  rw [← mean_const (unif A) (mean _ _), mean_congr _ fun a _ => (mean_unif_equiv (e a) fun x => ind (f x = k)).symm, mean_comm]
  refine mean_le _ fun x _ => ?_
  have : mean (unif A) (fun a => ind (f (e a x) = k)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [mean, tsum_eq_single (k - f x) fun a ha => by rw [ind_neg fun z => ha (by rw [← z, hf]; abel), mul_zero], ind_pos (by rw [hf]; abel), mul_one,
      PMF.uniformOfFintype_apply]
  rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ← one_div]
  exact ENNReal.ofReal_le_ofReal h

/-! ## Chains that lack a key -/
section Cut
variable (cut : Chain R → Chain R) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R) (v : View p)
abbrev Sent (R : Rings p) (v : View p) := (Label.step v).Msg R × Bare R
/-- The entries of the streams `b` in a message. -/
def spread (j : p.Party) (b : Fin 16 → Body R × Vec 5 Fq) : Sent R v := (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)
/-- `send` on a request for Answer, where the stream over a body reads `cut` of the chain. -/
def sendBy (j : p.Party) : With R Bytes (fun _ => Out) (Sent R v) := do
  let s ← secretsOf (.step v); let pads ← look (.pads (.step v))
  let m := Label.gather j (.step v) fun O =>
    term C' J.setting J.values (J.noise j) s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((m, ← bare C C' J.setting J.values s j (.step v)) + (← spread v j <$> each 16 fun i =>
    if Released v i then look (.hash (.body v i j (cut (J.setting.chain C C' v s i j)))) else pure 0))
/-- **With no cut this is the code of the game.** -/
theorem sendBy_id (j : p.Party) : sendBy id C C' J v j = send C C' J.setting J.values (J.noise j) j (.step v) := rfl
def sentBy (j : p.Party) : Sent R v := (padded g C C' J j (.step v), bareAt g C C' J j (.step v)) + spread v j fun i =>
  if Released v i then bodyAt g v i j (cut (J.setting.chain C C' v (secretsAt g (.step v)) i j)) else 0
/-- **These are the messages,** when the oracles are the functions `H` and `g`. -/
theorem fixed_sendBy (H : Bytes → Out) (j : p.Party) : fixed (oracles H g) (sendBy cut C C' J v j) = .pure (sentBy cut g C C' J v j) := by
  have a : fixed (oracles H g) (bare (A := fun _ : Bytes => Out) C C' J.setting J.values (secretsAt g (.step v)) j (.step v)) =
      .pure (bareAt g C C' J j (.step v)) := by
    rw [bare, fixed_map, fixed_each (a := (bareAt g C C' J j (.step v)).1) fun i => by simp only [bareAt]; split_ifs <;> rfl, PMF.pure_map]; rfl
  rw [sendBy, fixed_bind, fixed_secrets, PMF.pure_bind, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, a, PMF.pure_bind, fixed_bind, fixed_map,
    fixed_each (a := fun i : Fin 16 => if Released v i then bodyAt g v i j (cut (J.setting.chain C C' v (secretsAt g (.step v)) i j)) else 0)
      fun i => by split_ifs <;> rfl, PMF.pure_map, PMF.pure_bind]
  rfl
end Cut
def noGate (k : Chain R) : Chain R := (0, k.2)
def noReject (k : Chain R) : Chain R := (k.1, [])
variable (R) in
/-- The linear form that the point of `j` of a response reads in the bundle `t`. -/
def form (C' : Finset p.Party) (j : p.Party) (t : Fin (5 * 256)) (y : Vec 5 Fq) : Fq :=
  ∑ s, R.lanes.weight (R.ptsQ.x j) univ s * ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = s.val,
    R.ptsQ.phi (R.lanes.x s) C' (R.ptsQ.x j) * y i
variable {g : (z : Table R) → z.Val} {C C' : Finset p.Party} {J : Job R} {v : View p}
theorem response_sub (k m : Named R) (s₁ μ z : Vec 5 Fq) (c : Chal) (j : p.Party) (t) :
    response C' k m s₁ μ c j t - response C' k m 0 z c j t = form R C' j t (μ + scale c s₁ - z) := by
  simp only [response, form, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun i _ => ?_)
  have e : (fun l => R.ptsQ.fill (R.lanes.x s) C' (s₁ l) (k.s₁ s · l) j) = R.ptsQ.phi (R.lanes.x s) C' (R.ptsQ.x j) • s₁ +
      fun l => R.ptsQ.fill (R.lanes.x s) C' ((0 : Vec 5 Fq) l) (k.s₁ s · l) j := funext fun l => by simp [Points.fill, mul_comm]
  rw [e, scale_add, scale_smul]
  simp only [Points.fill, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem form_single (hR : R.Ok ε) {j : p.Party} (hj : j ∉ C') (i : Fin (5 * 256)) :
    form R C' j ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ (Pi.single i 1) ≠ 0 := by
  have pos : 0 < p.T - p.f := by have := hR.majority; omega
  let s₀ : Fin (p.T - p.f) := ⟨i % (p.T - p.f), Nat.mod_lt _ pos⟩
  rw [form, sum_eq_single_of_mem s₀ (mem_univ _) fun s _ ne => by
    rw [sum_eq_zero fun l hl => by rw [Pi.single_eq_of_ne fun e => ne (Fin.ext (by rw [← (mem_filter.1 hl).2.2, e])), mul_zero], mul_zero],
    sum_eq_single_of_mem i (by simp [s₀]) fun l _ ne => by rw [Pi.single_eq_of_ne ne, mul_zero], Pi.single_eq_same, mul_one]
  exact ((Points.isUnit_weight (fun l => by simpa using (hR.lanes l j).neg) _ _).mul (Points.isUnit_phi (hR.lanes _) hj)).ne_zero

/-- **With no key `ξ` in the chain, a party that was absent opens an answered attempt again.** The attempt at position 0 has passed on another list under
the challenge `c`, which showed `z = μ + c s₁` and the accept key `k` of party `j`. The one message of `j` on this view, two calls of `Hash` and the named points give
the point of `j` of `c' s₁ - c s₁` in each bundle, a linear form that reads each place of its bundle. Under the true rule the stream reads the key `ξ` of `j`, and a given
value is this key with a chance of at most `ε`. -/
theorem gate_needed (hR : R.Ok ε) {j : p.Party} (hj : j ∉ C') (hv : Released v 0) (c : Chal) :
    let s := secretsAt g (.step v); let k := J.setting.bunch C C' v s 0 j true; let c' := J.setting.chals.getD 0 0
    let z := J.values.μ (attemptAt v 0) + scale c J.values.s₁
    (∀ t, ((sentBy noGate g C C' J v j).2.1 0 - (bodyAt g v 0 j (0, [])).2 - lockAt g v 0 j k) t - J.setting.response C' v { μ := fun _ => z } 0 j t =
      form R C' j t (scale c' J.values.s₁ - scale c J.values.s₁)) ∧
    (∀ i : Fin (5 * 256), form R C' j ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ (Pi.single i 1) ≠ 0) ∧
    (J.setting.chain C C' v s 0 j).1 = (s.1 j).1 ∧ ∀ x, mean (unif (CoinKeys R)) (fun u => ind ((u j).1 = x)) ≤ .ofReal ε := by
  intro s k c' z
  refine ⟨fun t => ?_, form_single hR hj, if_neg hj, rare hR.large.1 (fun a => Equiv.addRight (Pi.single j (a, 0))) _ fun a x => by simp⟩
  have e : (sentBy noGate g C C' J v j).2.1 0 - (bodyAt g v 0 j (0, [])).2 - lockAt g v 0 j k = J.setting.response C' v J.values 0 j := by
    have hv' : Released v (0 : Fin 16) := hv
    simp only [sentBy, spread, bareAt, Prod.snd_add, Prod.fst_add, Pi.add_apply, if_pos hv']
    exact (congrArg (· - _) (add_sub_cancel_right _ _)).trans (add_sub_cancel_right _ _)
  rw [e]
  exact (response_sub ..).trans (congrArg _ (add_sub_add_left_eq_sub ..))

/-- The terms in bodies open if the streams are read at the right chains. -/
theorem body_opens (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (z : Zero J.setting) (h : Sums.Ready J (.step v)) (cut) {i : Fin 16}
    (hi : Released v i) : (∑ j ∈ v.list.signers \ C, ((sentBy cut g C C' J v j).1.2 i -
      (bodyAt g v i j (cut (J.setting.chain C C' v (secretsAt g (.step v)) i j))).1)).1 = residues (J.number v i) := by
  have e := sum_padded (g := g) hp hR hC hf z h (P := v.list.signers \ C) (O := v.list.signers)
    (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1⟩) subset_rfl
  have e := congrArg (fun m : (Label.step v).Msg R => (m.2 i).1) e
  simp only [Sums.entry, if_true, Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hi, Job.total] at e
  rw [← e, Prod.snd_sum, Finset.sum_apply, Prod.fst_sum, Prod.fst_sum]
  exact sum_congr rfl fun j _ => by simp [sentBy, spread, Label.gather, hi]
/-- **With no reject key in the chain, each position of a request opens.** The keys `ξ` alone give the value `v` at each position, also after one that passes. Under
the true rule the chain at position 1 holds the reject key of position 0. -/
theorem reject_needed (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (z : Zero J.setting) (h : Sums.Ready J (.step v)) :
    let s := secretsAt g (.step v)
    (∀ i : Fin 16, Released v i → (∑ j ∈ v.list.signers \ C, ((sentBy noReject g C C' J v j).1.2 i -
      (bodyAt g v i j ((J.setting.coin v).gateKey C' s.1 j, [])).1)).1 = residues (J.number v i)) ∧
    ∀ j, (J.setting.chain C C' v s 1 j).2 = [J.setting.bunch C C' v s 0 j false] :=
  ⟨fun _ hi => body_opens hp hR hC hf z h noReject hi, fun _ => rfl⟩

/-! ## Garblers -/
/-- **If all garblers are corrupt, a party reclaims with no pass.** Party `j` is honest, holds a list and has sent the bodies of the positions `i < i'`. Both of
its keys at `i` are values that the adversary has named, and the showing of the accept key frees the attempt at `i'`, in the move of the game. -/
theorem garblers_known (H : Bytes → Out) (Q : ℕ) (key : Key) (W : Desk R) (V : Vault p) {j : p.Party} {n i i' : ℕ} {o : Open p} {x : Position}
    (hj : j ∉ C) (all : R.garblers (attemptAt o.view i) ⊆ C) (hk : W.book.key ≠ none) (ho : W.book.lists j n = some o) (hi : i < i') (hs : i' < o.sent)
    (hx : o.view.list.positions[i']? = some x) (hm : W.book.mark j (.attempt x.attempt) = some (.listed n)) :
    let a := attemptAt o.view i; let m := W.at' (some (.attempt a))
    let named (b : Bool) : Bunch R := fun l => if l ∈ R.garblers a then m.pair l j b else 0
    (∀ s b, m.bunch C C' s a j b = named b) ∧
    ∀ r ∈ (fixed (oracles H g) (move C C' Q key (.show j n i (named true)) (W, V))).support, r.2.1.book.mark j (.attempt x.attempt) = some .free := by
  intro a m named
  have e (s b) : m.bunch C C' s a j b = named b := funext fun l => by
    simp only [Named.bunch, named]
    split_ifs with h
    · rw [Named.rho, if_neg fun z : l = j => hj (z ▸ all h), if_pos (.inl (all h))]
    · rfl
  refine ⟨e, fun r hr => ?_⟩
  have at' : W.sentAt j n i = some a := by simp [Desk.sentAt, ho, hi.trans hs, a]
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [move, at', Option.elim_some] at hr
  rw [fixed_bind, fixed_hidden, PMF.pure_bind, if_pos (e _ _).symm] at hr
  simp only [Wire.beside, Book.step, hk, Book.act, ho, hi.trans hs, mem_univ, true_or, and_self, if_true] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  have : x ∈ o.view.list.positions.drop (i + 1) := List.mem_iff_getElem?.2 ⟨i' - (i + 1), by rw [List.getElem?_drop, ← hx]; congr 1; omega⟩
  simp only [Book.leave, Book.setMarks, update_self, hm, if_true]
  rw [if_pos ⟨x, this, rfl⟩]
/-- **Under the true roles a key is shut.** With `f + 1` garblers, a given value is the key of an honest party with a chance of at most `ε`. -/
theorem garblers_shut (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (m : Named R) (a : Name) {j : p.Party} (hj : j ∉ C) (b : Bool) (Δ) (k : Bunch R) :
    mean (unif (Keys R)) (fun s => ind (m.bunch C C' (s, Δ) a j b = k)) ≤ .ofReal ε := by
  obtain ⟨l, hl, hl'⟩ := exists_mem_notMem_of_card_lt_card (s := C') (t := R.garblers a) (by have := (hR.roles a).1; omega)
  refine (mean_mono _ fun s _ => ind_mono fun z => (congrFun z l : m.bunch C C' (s, Δ) a j b l = k l)).trans ?_
  let e (d : R.K) : Keys R ≃ Keys R := Equiv.piCongrRight fun i => if i = l then
    (Equiv.addRight (d, 0)).prodCongr ((Equiv.refl _).prodCongr ((Equiv.addRight fun _ _ => d).prodCongr (.refl _))) else .refl _
  refine rare hR.large.1 e (fun s => m.bunch C C' (s, Δ) a j b l) (fun d s => ?_) _
  simp only [Named.bunch, if_pos hl, Named.rho, Named.seedAt, Named.seeds, if_neg hl', if_neg (not_or.2 ⟨fun z => hl' (hC z), hj⟩)]
  split_ifs <;> simp [e] <;> ring

/-! ## Rows and the last table -/
/-- **If two rows share their pads, their difference shows whether two verdict bits agree.** Party `j` is outside `C⁺`, sends rows and garbles nothing. For an owner
in `C⁺` the point `δ` of its second seed reads named values alone. The difference of the two entries, less named points, is a unit times `δ` times the difference
of the bits. -/
theorem same_pads (hR : R.Ok ε) {a : Name} {j o : p.Party} (hj : j ∉ C') (hs : j ∈ R.panel a \ R.garblers a) (ho : o ∈ R.garblers a ∩ C') {t t' : Cell p}
    (same : ∀ y, (g (.pads (.commit a)) y).2.2 t o = (g (.pads (.commit a)) y).2.2 t' o) :
    let m := J.setting.named (.attempt a); let z := R.slotK m.slot; let w := R.ptsK.weight z (R.panel a) j * R.ptsK.phi z C' (R.ptsK.x j)
    let δ := R.ptsK.fill z C' (m.seed o).1.2 ((m.seed o).2 · |>.2) j
    let known := (term C' J.setting {} 0 0 j (.commit a) (R.panel a)).2.2; let sent := (sentAt g C C' J j (.commit a)).1.2.2
    w ≠ 0 ∧ sent t o - sent t' o - (known t o - known t' o) = w * δ * (J.values.bit a t - J.values.bit a t') := by
  intro m z w δ known sent
  refine ⟨((Points.isUnit_weight (hR.slots _).1 _ _).mul (Points.isUnit_phi (hR.slots _).1 hj)).ne_zero, ?_⟩
  have pad (t) : (∑ i ∈ (R.panel a \ C).erase j, signed j i (g (.pads (.commit a)) s(j, i))).2.2 t o =
      ∑ i ∈ (R.panel a \ C).erase j, signed j i ((g (.pads (.commit a)) s(j, i)).2.2 t o) := by
    rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun i _ => by unfold signed; split_ifs <;> rfl
  simp only [sent, sentAt, streamsAt, if_neg (mem_sdiff.1 hs).2, add_zero, padded, Label.gather, (mem_sdiff.1 hs).1, (mem_inter.1 ho).1, and_self, if_true,
    Prod.snd_add, Pi.add_apply, pad, same, known, term, Named.seeds, if_pos (mem_inter.1 ho).2]
  simp only [w, δ, z, m, Points.fill, Pi.zero_apply]; ring
/-- **With `Δ' = 0` the key of one row of the last table uncovers all rows,** and so all keys `k_g[j]` that stand in the table. -/
theorem zero_step (m : Named R) (a : Name) (j : p.Party) (zero : ((hiddenAt g a).1 j).2.2.2.2.1 = 0) (d d' : R.Digit) :
    let o := ((hiddenAt g a).1 j).2.2.2; (garbledAt g C C' m a j).2.1 d' - lastAt g a j d' (o.exit d) = o.2.2 (cellAt R d') := by
  intro o
  have : o.exit d = o.exit d' := funext fun k => by simp [Own.exit, o, zero]
  rw [this]; exact add_sub_cancel_right ..
/-- **If `p' = 2u`, a key off the path is one of `2^len` values** that follow from the key on the path, where `len` is the length of a label. -/
theorem even_digit {u : ℕ} (h : p.digit = 2 * u) (o : Own R) (d : R.Digit) :
    ∃ e : Fin R.len' → Bool, o.exit (d + u) = o.exit d + fun k => if e k then (u : R.Digit) else 0 := by
  have := R.digit
  refine ⟨fun k => decide (Odd (o.2.1 k).val), funext fun k => ?_⟩
  have two : (2 * u : R.Digit) = 0 := by exact_mod_cast (show ((2 * u : ℕ) : ZMod p.digit) = 0 from h ▸ ZMod.natCast_self _)
  simp only [Own.exit, Pi.add_apply, add_mul, add_assoc, add_right_inj, decide_eq_true_eq]
  rw [← ZMod.natCast_zmod_val (o.2.1 k), ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  split_ifs with c
  · obtain ⟨n, c⟩ := c; rw [c]; push_cast; linear_combination n * two
  · obtain ⟨n, c⟩ := Nat.not_odd_iff_even.1 c; rw [c]; push_cast; linear_combination n * two
/-- **Under the true rule a key off the path is shut.** For a prime `p'` and two rows, a given value is the difference of their keys with a chance of at most `ε`. -/
theorem off_path (hR : R.Ok ε) {d d' : R.Digit} (ne : d' ≠ d) (x : Exit R) : mean (unif (Own R)) (fun o => ind (o.exit d' - o.exit d = x)) ≤ .ofReal ε := by
  have := R.digit; have : Fact p.digit.Prime := ⟨hR.prime⟩
  have u : (d' - d : ZMod p.digit) ≠ 0 := sub_ne_zero.2 ne
  refine rare (A := Exit R) (by simpa [Rings.Digit, ZMod.card] using hR.large.2.2)
    (fun a => (Equiv.refl _).prodCongr ((Equiv.addRight fun k => (d' - d : ZMod p.digit)⁻¹ * a k).prodCongr (.refl _))) _ (fun a o => funext fun k => ?_) x
  have e : (d' - d : ZMod p.digit) * ((d' - d : ZMod p.digit)⁻¹ * a k) = a k := mul_inv_cancel_left₀ u _
  simp only [Own.exit, Pi.sub_apply, Pi.add_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id, Equiv.coe_addRight]
  linear_combination e

end MoulinTables.Two.Wire.Witness.Controls
