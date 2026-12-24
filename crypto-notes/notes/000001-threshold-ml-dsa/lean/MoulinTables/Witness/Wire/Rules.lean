import MoulinTables.Witness.Wire.Controls
import MoulinTables.Witness.Wire.Rings
import MoulinTables.Witness.Rows

/-! # Controls: signers, pads and showings

Each claim changes one rule and shows the harm on one message, one sum or one move. None is played in a whole game. The last claim shows that the
premises of the controls on chains can be met. -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {ε : ℝ}

/-- **With `2f` senders a false coin passes.** Two parties send, `a` is corrupt and `f = 1`. The named points of the coin and the blind are zero. Some false
coin, which reads no blind, makes the terms toward each key `ξ` sum to this key under all blinds. With `2f + 1` senders this is rare (`gate_needed`). -/
theorem two_senders (hR : R.Ok ε) (onto : Surjective R.enc) {a b : p.Party} (ab : a ≠ b) (σ : Setting R) (o : Values R) (l : Listing p)
    (zero : σ.named (.coin l.coin) = {}) {κ : Toss} (hκ : o.toss l.coin = R.enc κ) (ne : R.enc κ ≠ 0) : ∃ toss ≠ κ, ∀ steps (s : Secrets R) g,
      let v : View p := ⟨l, toss, steps⟩; ∑ j ∈ {a, b}, (term {a} σ o 0 s j (.step v) {a, b}).1 g = (σ.coin v).gateKey {a} s.1 g := by
  set φ := R.ptsK.phi 0 {a} (R.ptsK.x b) with hφ
  obtain ⟨toss, ht⟩ := onto (φ * (R.enc κ).1, φ * (R.enc κ).2)
  have xa : R.ptsK.x a ≠ 0 := fun z => (hR.zero.1 a).ne_zero (by simp [z])
  have xb : R.ptsK.x b ≠ 0 := fun z => (hR.zero.1 b).ne_zero (by simp [z])
  have d : R.ptsK.x b - R.ptsK.x a ≠ 0 := (R.ptsK.apart b a ab.symm).ne_zero
  have e : φ = (R.ptsK.x b - R.ptsK.x a) / -R.ptsK.x a := by simp [hφ, Points.phi, div_eq_mul_inv]
  refine ⟨toss, fun z => ne ?_, fun steps s g => ?_⟩
  · have one : φ - 1 ≠ 0 := by rw [e, sub_ne_zero, Ne, div_eq_one_iff_eq (neg_ne_zero.2 xa)]; exact fun y => xb (by linear_combination y)
    rw [z] at ht
    exact Prod.ext (mul_left_cancel₀ one (by have := congrArg Prod.fst ht; simp only at this; rw [Prod.fst_zero]; linear_combination -this))
      (mul_left_cancel₀ one (by have := congrArg Prod.snd ht; simp only at this; rw [Prod.snd_zero]; linear_combination -this))
  · have w : R.ptsK.weight 0 {a, b} b * φ = 1 := by
      rw [e, show R.ptsK.weight 0 {a, b} b = (0 - R.ptsK.x a) * Ring.inverse (R.ptsK.x b - R.ptsK.x a) from
        (prod_congr (by ext; simp; grind) fun _ _ => rfl).trans (prod_singleton _ a), Ring.inverse_eq_inv']
      field_simp; ring
    have fa (x : R.K) : R.ptsK.fill 0 {a} x (fun _ => 0) a = 0 := Points.fill_mem hR.zero.1 _ _ (mem_singleton_self a)
    have fb (x : R.K) : R.ptsK.fill 0 {a} x (fun _ => 0) b = x * φ := by simp [Points.fill, hφ]
    simp only [sum_pair ab, term, Setting.coin, zero, hκ, ht, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, fa, fb]
    linear_combination (Named.gateKey {a} ({} : Named R) s.1 g) * w

/-- The message of List under fixed oracles. -/
def listed (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (σ : Setting R) (o : Values R) (j : p.Party) (l : Listing p) : R.K × R.K :=
  term C' σ o 0 0 j (.list l) l.signers + ∑ i ∈ (l.signers \ C).erase j, signed j i (g (.pads (.list l)) s(j, i))
theorem fixed_list (g : (z : Table R) → z.Val) (H : Bytes → Out) (C C' : Finset p.Party) (σ : Setting R) (o : Values R) (j : p.Party) (l : Listing p) :
    fixed (oracles g H) (send C C' σ o 0 j (.list l)) = .pure (listed g C C' σ o j l, 0) :=
  congrArg PMF.pure (add_zero (listed g C C' σ o j l, (0 : Fin 16 → Vec 5 Fq)))
/-- **With pads that do not read the list, a coin shows before its list is complete.** The messages of one signer outside `C⁺` on two lists with the same signers
differ by a public unit times the difference of the two coins, plus named points. -/
theorem same_pads (hR : R.Ok ε) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (σ : Setting R) (o : Values R) {j : p.Party} (hj : j ∉ C')
    {l l' : Listing p} (hS : l'.signers = l.signers) (same : g (.pads (.list l')) = g (.pads (.list l))) :
    let w := R.ptsK.weight 0 l.signers j * R.ptsK.phi 0 C' (R.ptsK.x j)
    w ≠ 0 ∧ listed g C C' σ o j l' - listed g C C' σ o j l = w • (o.toss l'.coin - o.toss l.coin) +
      (term C' σ {} 0 0 j (.list l') l.signers - term C' σ {} 0 0 j (.list l) l.signers : R.K × R.K) := by
  refine ⟨((Points.isUnit_weight hR.zero.1 _ _).mul (Points.isUnit_phi hR.zero.1 hj)).ne_zero, ?_⟩
  simp only [listed, hS, same, add_sub_add_right_eq_sub]
  refine Prod.ext ?_ ?_ <;> simp only [term, Points.fill, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] <;> ring

/-- `move`, where a showing is not tested. -/
def untested (C C' : Finset p.Party) (Q : ℕ) (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .show j n i _, (W, V) => (W.kitAt j n i).elim (pure (False, W, V)) fun _ =>
      (fun r => (True, { W with book := r.1.2 }, V)) <$> booked C Q key univ (.reclaim j n i) (W, V)
  | x, s => move C C' Q key x s
/-- **A showing with no test frees an attempt whose body was sent.** Party `j` holds a list and has sent the bodies of the positions `i < i'`. With no test, each
value frees the attempt at `i'`. Under the true rule each value but the accept seed leaves the desk as it is, and for `j` outside `C⁺` a given value is this
seed with a chance of at most `ε`. -/
theorem test_needed (hR : R.Ok ε) (g : (z : Table R) → z.Val) (H : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (W : Desk R) (V : Vault p)
    {j : p.Party} {n i i' : ℕ} {o : Open p} {x : Position} (hk : W.book.key ≠ none) (ho : W.book.lists j n = some o) (hi : i < i') (hs : i' < o.sent)
    (hx : o.view.list.positions[i']? = some x) (hm : W.book.mark j (.attempt x.attempt) = some (.listed n)) (k : R.K) :
    let κ := (position o.view i).kit; let m := W.at' (some (.kit κ))
    (∀ r ∈ (fixed (oracles g H) (untested C C' Q key (.show j n i k) (W, V))).support, r.2.1.book.mark j (.attempt x.attempt) = some .free) ∧
    (k ≠ m.accept C' (g (.kitKeys κ)) j → fixed (oracles g H) (move C C' Q key (.show j n i k) (W, V)) = .pure (False, W, V)) ∧
    (j ∉ C' → mean (unif (KitKeys R)) (fun s => ind (k = m.accept C' s j)) ≤ .ofReal ε) := by
  intro κ m
  have at' : W.kitAt j n i = some κ := by simp [Desk.kitAt, ho, hi.trans hs, κ]
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 hk
  refine ⟨fun r hr => ?_, fun ne => ?_, fun hj => ?_⟩
  · simp only [untested, at', Option.elim, booked, Book.step, hk, Book.act, ho, hi.trans hs, mem_univ, true_or, and_self, if_true] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    have : x ∈ o.view.list.positions.drop (i + 1) := List.mem_iff_getElem?.2 ⟨i' - (i + 1), by rw [List.getElem?_drop, ← hx]; congr 1; omega⟩
    simp only [Book.leave, Book.setMarks, update_self, Book.In, hm, true_or, if_true, true_and]
    rw [if_pos ⟨x, this, .inl rfl⟩]
  · simp only [move, at', Option.elim]
    exact (congrArg _ (if_neg ne) : fixed _ (ite _ _ _) = _)
  · have swap := mean_unif_equiv (Involutive.toPerm (fun y : KitKeys R × R.K => (update y.1 j ((y.2, (y.1 j).1.2), (y.1 j).2), (y.1 j).1.1)) fun y => by simp)
      fun y => ind (k = m.accept C' y.1 j)
    rw [mean_unif_prod, mean_unif_prod] at swap
    simp only [mean_const, Involutive.coe_toPerm] at swap
    rw [← swap]
    refine mean_le _ fun s _ => (mean_mono _ fun b _ => ind_mono fun z => ?_).trans (rare hR.large.1 one_ne_zero (k - (s j).1.2))
    change k = m.accept C' (update s j ((b, (s j).1.2), (s j).2)) j at z
    simp only [Named.accept, Named.seeds, if_neg hj, update_self] at z
    rw [z]; ring
/-- Two responses on one attempt under the challenges `c` and `c'` differ by `c s₁ - c' s₁`. -/
theorem two_responses {g : (z : Table R) → z.Val} {C C' : Finset p.Party} {J J' : Job R} {v v' : View p} {m m' ch ch' i i'}
    (h : Opens g C C' J v m ch i) (h' : Opens g C C' J' v' m' ch' i') (same : J'.values = J.values) (ha : (position v' i').attempt = (position v i).attempt)
    (x t : Fin (5 * 256)) (s : Fin (p.T - p.f)) (ht : x.val / (p.T - p.f) = t.val) (hs : x.val % (p.T - p.f) = s.val) :
    responseAt g C C' v J.setting m ch i s t - responseAt g C C' v' J'.setting m' ch' i' s t =
      (scale (J.setting.chals.getD i 0) J.values.s₁ - scale (J'.setting.chals.getD i' 0) J.values.s₁) x := by
  rw [h x t s ht hs, h' x t s ht hs, same, ha]; simp

/-- **On the row 17 of 25 beside 8, the premises of the controls on chains hold,** with a list of two positions whose bits are 1, a false coin, a false number
and a corrupt signer whose seeds differ. -/
theorem chains_met : ∃ (R : Rings MoulinTables.Witness.large) (C : Finset (Fin 25)) (J : Job R) (l : Listing MoulinTables.Witness.large) (toss : Toss) (d : Fp),
    Bijective R.enc ∧ toss ≠ J.coin ∧ (∀ t ∈ [toss, J.coin], let v := release l t 2 [0, 0] 0
      Fits C C J v (MoulinCores.bits 256) ∧ (∀ i < 2, reported v i = J.number v i) ∧ J.Passes v 0 ∧ J.Passes v 1) ∧
    let v := release l J.coin 1 [d] 0
    Fits C C J v (MoulinCores.bits 256) ∧ d ≠ J.number v 0 ∧ J.Passes v 0 ∧ ∃ j ∈ l.signers ∩ C, ((J.setting.kit v 0).seed j).1.2 ≠ 0 := by
  obtain ⟨R, hR, hT⟩ := rings_exist MoulinTables.Witness.large 8 256 0 (by decide) le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨C, hC, h8⟩ := exists_subset_card_eq (s := S) (n := 8) (by omega)
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #C by omega)
  let J : Job R := ⟨⟨0, {}, fun _ => { seed := fun _ => ((0, 1), 0) }, []⟩, { toss := fun _ => R.enc 0, bit := 1 }, 0, 0⟩
  let l : Listing MoulinTables.Witness.large := ⟨S, [], 0, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩
  have fits (t n D) (h : n ≤ 2) : Fits C C J (release l t n D 0) (MoulinCores.bits 256) := ⟨MoulinTables.Witness.rows_ok.1, hR, Subset.rfl, h8,
    hS, ⟨rfl, fun _ _ => .inr rfl⟩, by simp [release, l, Listing.items], by simpa [release, l] using h⟩
  have num (v i) : J.number v i = 0 := by simp [Job.number, J]
  refine ⟨R, C, J, l, 1, 1, ⟨hR.enc, hT.coin.2 rfl⟩, fun e => absurd (congrFun e 0) (by simp [J]), fun t _ => ⟨fits _ _ _ le_rfl, fun i hi => ?_, rfl, rfl⟩,
    fits _ _ _ one_le_two, num _ _ ▸ one_ne_zero, rfl, j, mem_inter.2 ⟨hC hj, hj⟩, one_ne_zero⟩
  rw [num]; interval_cases i <;> rfl

end MoulinTables.Wire.Witness.Controls
