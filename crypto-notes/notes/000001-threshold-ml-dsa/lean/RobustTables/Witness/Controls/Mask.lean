import RobustTables.Witness.Controls.First
import MoulinTables.Proof.Table.Masses
import MoulinTables.Proof.Honest.Reach

/-! # Control: the mask of `u` must not open

The value `e_u = u - r` is public, and (A1) shows the nonce `x` of an audited attempt. If it also shows the mask `r`, then `u = x s` shows modulo `2^17`. -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly Common.Negacyclic SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Witness (few made)
open MoulinTables.Wire.Witness.Controls (oracles fixed_booked early_stays)
variable {p : Profile} {X : Firm p}

/-- (A1), where the answer also holds the hidden piece of the mask `r`. -/
def auditWithMask (C C' : Finset p.Party) (Q : ℕ) (key : Key) (j : p.Party) (a : Name) (s : X.State) :
    X.Whole (Option ((Salt × X.Claimed) × (Fin 256 → Short)) × X.State) :=
  (fun y => (y.1.map (·, (s.2.2.nonces a).hidden), y.2)) <$> Firm.move C C' Q key (.audit j a) s
/-- **Without this piece it is the move of the game.** -/
theorem auditWithMask_fst (C C' : Finset p.Party) (Q : ℕ) (key : Key) (j : p.Party) (a : Name) (s : X.State) :
    (fun y => (y.1.map Prod.fst, y.2)) <$> auditWithMask C C' Q key j a s = Firm.move C C' Q key (.audit j a) s := by
  simp [auditWithMask, Function.comp_def]
/-- The nonce that the shares of a party alone on its panels name. -/
def unshare (c : Centres) : Pair := (fun i => (c.1 i).valMinAbs / 516, fun i => (c.2 i).valMinAbs / 43)
/-- The first batch, locked and passed with attempt 0 in `K`. It gives `e_u`. -/
def toAudit (j : p.Party) : X.Player (Fin 256 → Short) := do let e ← firstItems; passing j 0 {0}; pure e
/-- A run of the game up to the pass, and then the changed (A1). It gives the nonce that the shares name and `e_u + r`, beside the vault. -/
def maskShown (C C' : Finset p.Party) (Q : ℕ) (key : Key) (j : p.Party) : X.Whole (Option (Pair × (Fin 256 → Short)) × Vault p) := do
  let (e, s) ← played C C' Q key (toAudit j); let (y, s) ← auditWithMask C C' Q key j 0 s
  pure (y.map fun y => (unshare y.1.2.shares, e + y.2), s.2.2)

theorem mem_signed {n : ℕ} {w : Fin (n + 1) → ℕ} {v : ℤ} : v ∈ (Row.signed w).support ↔
    ∃ m ∈ (MoulinCores.byMass w).support, v = m.val ∨ v = -m.val := by
  simp only [Row.signed, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  exact exists_congr fun m => and_congr_right fun _ => ⟨fun ⟨s, _, e⟩ => by cases s; exacts [.inl e, .inr e],
    fun h => h.elim (fun e => ⟨false, PMF.mem_support_uniformOfFintype _, e⟩) fun e => ⟨true, PMF.mem_support_uniformOfFintype _, e⟩⟩
theorem mem_table {x : Pair} : x ∈ Row.three.table.support ↔
    (∀ i, x.1 i ∈ (Row.signed Row.three.wideMasses).support) ∧ ∀ i, x.2 i ∈ (Row.signed Row.three.narrowMasses).support := by
  simp only [PMF.mem_support_iff, Row.table, Gauss.indep₂_apply, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_imp_iff]
theorem back {n : ℕ} [NeZero n] {k v : ℤ} (hk : k ≠ 0) (h : 2 * |k * v| < n) : ((k * v : ℤ) : ZMod n).valMinAbs / k = v := by
  rw [(ZMod.valMinAbs_spec _ (k * v)).2 ⟨rfl, by have := abs_lt.1 (show |k * v * 2| < n by rw [abs_mul, abs_two]; omega); exact ⟨this.1, this.2.le⟩⟩,
    Int.mul_ediv_cancel_left _ hk]
theorem unshare_alone {X : Firm (few 0)} {ε : ℝ} (hR : X.R.Ok ε) (m : Named X.R) (a : Name) {x : Pair} (hx : x ∈ Row.three.table.support) :
    unshare (m.share₁ ∅ a x.1 0, m.share₂ ∅ a x.2 0) = x := by
  have u : (univ : Finset (few 0).Party) = {0} := by decide
  obtain ⟨h₁, h₂⟩ := mem_table.1 hx
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨v, -, e⟩ := mem_signed.1 (h₁ i)
    have := hR.linear.1 (516 * x.1 i : ℤ) 1
    simp only [map_intCast, mul_one, hR.linear.2.1] at this
    refine Eq.trans (congrArg (fun z : Short => z.valMinAbs / 516) (Eq.trans ?_ this)) (back (by norm_num) ?_)
    · simp [Named.share₁, u, Points.weight, Points.fill, Points.phi, Row.k₁, Row.k₂]
    · have := v.2; rw [abs_mul]; rcases e with e | e <;> simp [e] <;> omega
  · obtain ⟨v, -, e⟩ := mem_signed.1 (h₂ i)
    have := hR.linear.2.2.1 (43 * x.2 i : ℤ) 1
    simp only [map_intCast, mul_one, hR.linear.2.2.2] at this
    refine Eq.trans (congrArg (fun z : Narrow => z.valMinAbs / 43) (Eq.trans ?_ this)) (back (by norm_num) ?_)
    · simp [Named.share₂, u, Points.weight, Points.fill, Points.phi, Row.k₂]
    · have := v.2; rw [abs_mul]; rcases e with e | e <;> simp [e] <;> omega

variable {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {j : p.Party} {ε : ℝ}
theorem passing_ends {r : Rules X} (three : Threes X) (hj : j ∉ C) {e F W V} (h : Unlocked key e F V) :
    Ends r C C' Q G key (fun a s => s.1.Audits j 0 ∧ s.2.2 = V ∧ a = e) (do passing j 0 {0}; pure e) (F, W, V) := by
  have b : X.batch (.attempt 0) = 0 := congrFun three.batch _
  simp only [passing, bind_assoc]
  refine on_lock (h.mayLock three hj) fun _ _ => on_ready (by simp [Front.move, h.fresh]) (on_pass (by simp [Front.move, three.attempts, h.fresh]) ?_)
  exact ends_pure ⟨by simp [Front.Audits, Front.move, b], rfl, rfl⟩
theorem toAudit_ends {r : Rules X} (three : Threes X) (hj : j ∉ C) (hk : KeyTest key.2) : Ends r C C' Q G key (fun e s => s.1.Audits j 0 ∧
    (s.2.2.nonces 0).x ∈ Row.three.table.support ∧ e = (fun i => (product (s.2.2.nonces 0).x key.2 i : Short)) - (s.2.2.nonces 0).hidden)
    (toAudit j) ({}, {}, {}) := ends_then (firstItems_ends hk) fun e F W V (h : Unlocked key e F V) =>
  (passing_ends three hj h).mono fun _ _ ⟨a, b, c⟩ => ⟨a, b ▸ h.table, by rw [b, c]; exact h.reply⟩

/-- **Played: with the mask `r` in (A1), `u = x s` shows modulo `2^17`.** One holder prepares one batch in the game and passes with the attempt in `K`. At each
end the shares in (A1) name the nonce `x`, and `e_u + r` is `u`. -/
theorem mask_played {X : Firm (few 0)} {G : Fix X} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) :
    ∀ y ∈ (fixed G.all (maskShown ∅ ∅ Q key 0)).support,
      y.1 = some ((y.2.nonces 0).x, fun i => (product (y.2.nonces 0).x key.2 i : Short)) := by
  intro y hy
  simp only [maskShown, auditWithMask, fixed_bind, fixed_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ← runBy_all] at hy
  obtain ⟨⟨e, F, W, V⟩, hs, _, ⟨z, hz, rfl⟩, hy⟩ := hy
  obtain ⟨audits, table, reply⟩ := toAudit_ends three (notMem_empty _) hk _ hs
  dsimp only at table reply
  simp only [Firm.move, if_pos (show F.Audits 0 0 ∧ 0 ∈ members (p := few 0) 0 from ⟨audits, by simp [members]⟩)] at hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  simp only [Option.map_some, claimed, unshare_alone ok.ok.rings _ _ table, reply, sub_add_cancel]
theorem product_unit (l : Fin 5) (s : Pair) (i : Fin 256) : product (Pi.single (finProdFinEquiv (l, 0)) 1, 0) s i = conj (elt s.1 l) i := by
  simp only [product, cross, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, mul, elt, Pi.zero_apply, neg_zero, ite_self, zero_mul, sum_const_zero, mul_zero,
    add_zero, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, sub_eq_zero]
  rw [sum_eq_single l (fun k _ ne => by simp [ne]) (by simp), sum_eq_single i (fun k _ ne => by simp [ne.symm]) (by simp)]
  simp
/-- **On values: `u` reads the key.** Five nonces of the table have values `u` modulo `2^17` that fix `s₁` among short keys. These five are unlikely nonces. -/
theorem five_nonces : ∃ x : Fin 5 → Pair, (∀ l, x l ∈ Row.three.table.support) ∧ ∀ s s' : Pair, size s.1 ≤ 4 → size s'.1 ≤ 4 →
    (∀ l i, (product (x l) s i : Short) = product (x l) s' i) → s.1 = s'.1 := by
  have w (m : Fin 16) (hm : m.val ≤ 1) : (m.val : ℤ) ∈ (Row.signed Row.three.wideMasses).support := by
    have ne : Row.three.wideMasses m ≠ 0 := by
      rw [Moment.wide_eq]; generalize m.val = v at hm; interval_cases v <;> decide +kernel
    refine mem_signed.2 ⟨m, ?_, .inl rfl⟩
    rw [PMF.mem_support_iff, MoulinCores.byMass_apply _ fun h => ne (sum_eq_zero_iff.1 h _ (mem_univ _))]
    exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 ne, ENNReal.natCast_ne_top _⟩
  refine ⟨fun l => (Pi.single (finProdFinEquiv (l, 0)) 1, 0), fun l => mem_table.2 ⟨fun i => ?_, (mem_table.1 Honest.zero_table).2⟩, fun s s' b b' h => ?_⟩
  · simp only [Pi.single_apply]
    split_ifs
    exacts [w 1 le_rfl, w 0 zero_le_one]
  · funext i
    obtain ⟨⟨l, e⟩, rfl⟩ := finProdFinEquiv.surjective i
    have z := h l (-e)
    have near := abs_le.1 (size_le_iff_abs.1 b (finProdFinEquiv (l, e))); have near' := abs_le.1 (size_le_iff_abs.1 b' (finProdFinEquiv (l, e)))
    simp only [product_unit, conj, neg_eq_zero, neg_neg, elt] at z
    have z' : ((s.1 (finProdFinEquiv (l, e)) : ℤ) : Short) = s'.1 (finProdFinEquiv (l, e)) := by
      split_ifs at z with c
      · exact c ▸ z
      · simpa using z
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at z'
    push_cast at z' near near'; omega
/-- **So what shows tells keys apart.** For two short keys that pass their test and differ in `s₁`, some value shows in the run of `mask_played` under the first
key and never under the second. -/
theorem mask_tells {X : Firm (few 0)} {G : Fix X} (ok : X.Fine ∅ ∅ ε) (three : Threes X) {key' : Key} (hk : KeyTest key.2 ∧ size key.2.1 ≤ 4)
    (hk' : KeyTest key'.2 ∧ size key'.2.1 ≤ 4) (ne : key.2.1 ≠ key'.2.1) :
    ∃ y ∈ (fixed G.all (maskShown ∅ ∅ Q key 0)).support, ∀ y' ∈ (fixed G.all (maskShown ∅ ∅ Q key' 0)).support, y'.1 ≠ y.1 := by
  obtain ⟨x, hx, fix⟩ := five_nonces
  obtain ⟨l, hl⟩ : ∃ l, (fun i => (product (x l) key.2 i : Short)) ≠ fun i => (product (x l) key'.2 i : Short) := by
    by_contra c
    exact ne (fix _ _ hk.2 hk'.2 fun l => congrFun (not_not.1 fun n => c ⟨l, n⟩))
  have can : CanNonce (p := few 0) key ⟨⟨0, fun i => (product (x l) key.2 i : Short)⟩, x l, 0, 0⟩ := fun a V => by
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
    refine ⟨_, x l, hx l, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, Prod.ext rfl ?_⟩
    simp
  obtain ⟨⟨e, F, W, V⟩, hs, hV⟩ := firstItems_reaches (r := {}) (C := ∅) (C' := ∅) (Q := Q) (G := G) hk.1 can
  obtain ⟨⟨e', F', W', V'⟩, ht⟩ := (fixed G.all (runBy {} ∅ ∅ Q key (do passing 0 0 {0}; pure e : X.Player _) (F, W, V))).support_nonempty
  obtain ⟨-, rfl, -⟩ := passing_ends three (notMem_empty _) (firstItems_ends hk.1 _ hs) _ ht
  obtain ⟨z, hz⟩ := (fixed G.all (Firm.move ∅ ∅ Q key (.audit 0 0) (F', W', V'))).support_nonempty
  have same : z.2.2.2 = V' := by
    simp only [Firm.move] at hz
    split_ifs at hz <;> rw [(PMF.mem_support_pure_iff _ _).1 hz]
  obtain ⟨y, hy, e₂⟩ : ∃ y ∈ (fixed G.all (maskShown ∅ ∅ Q key 0)).support, y.2 = V' := by
    simp only [maskShown, auditWithMask, fixed_bind, fixed_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ← runBy_all]
    exact ⟨_, ⟨_, mem_seq.2 ⟨_, hs, ht⟩, _, ⟨z, hz, rfl⟩, (PMF.mem_support_pure_iff _ _).2 rfl⟩, same⟩
  refine ⟨y, hy, fun y' hy' eq => hl ?_⟩
  rw [mask_played ok three hk.1 y hy, mask_played ok three hk'.1 y' hy', e₂, show V'.nonces 0 = _ from hV] at eq
  obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj eq)
  rw [← b, a]
/-- **Witness.** A stock key and its negative meet the premises of `mask_tells` on keys. -/
theorem tells_met : ∃ s ∈ Stock.key.support, (KeyTest s ∧ size s.1 ≤ 4) ∧ (KeyTest (-s) ∧ size (-s).1 ≤ 4) ∧ s.1 ≠ (-s).1 := by
  obtain ⟨s, hs, hk, ne⟩ := MoulinTables.Witness.stock_key
  have c {n : ℕ} (v : Vec n ℤ) : cross (-v) (-v) = cross v v := funext fun k => by
    simp only [cross, Finset.sum_apply, mul, conj, elt, Pi.neg_apply]
    exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by split_ifs <;> ring
  refine ⟨s, hs, ⟨hk, (Stock.key_short hs).1⟩, ⟨by simpa only [KeyTest, gram, Prod.fst_neg, Prod.snd_neg, c] using hk,
    size_le_iff_abs.2 fun i => by simpa using size_le_iff_abs.1 (Stock.key_short hs).1 i⟩, fun e => ne ?_⟩
  have := congrFun e 0
  simp only [Prod.fst_neg, Pi.neg_apply] at this
  omega
/-- In the call that makes a nonce, `e_u`, the nonce and `μ` have a joint law that does not read the key. -/
theorem nonce_law (key : Key) (a : Name) (known : Fin p.seeds → Fin 256 → Short) (V : Vault p) :
    ((Vault.answer key (.nonce a known) V).map fun y => (y.1, (y.2.nonces a).x, (y.2.nonces a).mask)) =
      (do let x ← Row.three.table; let e ← unif (Fin 256 → Short); let μ ← unif (Vec 5 Fq); pure (e, x, μ)) := by
  simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map, update_self]
  refine congrArg _ (funext fun x => ?_)
  conv_rhs => rw [← unif_map_sub ((fun i => (product x key.2 i : Short)) - ∑ U, known U), PMF.bind_map]
  rfl

/-- The run up to the pass, and the true (A1). It gives `e_u`, and the nonce and the point of `μ` that the answer names. -/
def auditing (j : p.Party) : X.Player ((Fin 256 → Short) × Option (Pair × Vec 5 Fq)) := do
  let e ← toAudit j; let y ← act (.audit j 0); pure (e, y.map fun y => (unshare y.2.shares, y.2.μ))
theorem fixed_nonce {r : Rules X} {a known F} {W : X.Held} {V} (h : W.desk.book.key = some key.pub ∧ .attempt a ∉ W.desk.book.made) :
    fixed G.all (runBy r C C' Q key (plain (.nonce a known)) (F, W, V)) = (Vault.answer key (.nonce a known) V).map fun z =>
      ((some z.1, none), F, { W with desk := { W.desk with book := made (.attempt a) W.desk.book } }, z.2) := by
  have e : fixed (oracles G.table G.H) (booked C Q key C' (.nonce a known) (W.desk, V)) =
      (Vault.answer key (.nonce a known) V).map fun z => ((some z.1, made (.attempt a) W.desk.book), z.2) := by
    rw [fixed_booked, step_act h.1]; simp only [Book.act, if_neg h.2]
    rw [map_eq_pure_bind, lawWith_seq, early_stays (.nonce a known) rfl]; rfl
  rw [plain, late, run_act, fixed_late (x := .call (.nonce a known) _) trivial]
  simp only [stepBy, step, Desk.Admits, Allows, and_self, if_true, fixed_bind, rear_lift, e, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  simp [Core.note, Desk.note, fixed_pure, PMF.pure_map]
theorem firstItems_law {β : Type} {r : Rules X} (hk : KeyTest key.2) {f : (Fin 256 → Short) → X.Player β} {g : (Fin 256 → Short) × Pair × Vec 5 Fq → β}
    (h : ∀ e F W V, Unlocked key e F V → Ends r C C' Q G key (fun b _ => b = g (e, (V.nonces 0).x, (V.nonces 0).mask)) (f e) (F, W, V)) :
    (fixed G.all (runBy r C C' Q key (firstItems >>= f) ({}, {}, {}))).map Prod.fst =
      PMF.map g (do let x ← Row.three.table; let e ← unif (Fin 256 → Short); let μ ← unif (Vec 5 Fq); pure (e, x, μ)) := by
  have seq {γ δ : Type} (A : X.Player γ) (k : γ → X.Player δ) (s) : fixed G.all (runBy r C C' Q key (A >>= k) s) =
      (fixed G.all (runBy r C C' Q key A s)).bind fun y => fixed G.all (runBy r C C' Q key (k y.1) y.2) := by simp only [runBy]; rw [serve_seq, fixed_bind]
  rw [firstItems, LawfulMonad.bind_assoc, seq, PMF.map_bind]
  refine (bind_congr_support _ ?_).trans (PMF.bind_const _ _)
  rintro ⟨_, F, W, V⟩ hy
  obtain ⟨n, rfl, rfl⟩ := beforeNonce_ends hk _ hy
  rw [LawfulMonad.bind_assoc, seq, fixed_nonce (by simp [made]), ← nonce_law key 0 0 V, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine bind_congr_support _ fun z hz => ?_
  have all := ends_then (f := f) (naming_ends (r := r) (C := C) (C' := C') (Q := Q) (G := G) (key := key) (V := z.2) (e := z.1) (n := n) (by simpa using nonce_true hz))
    (P := fun b _ => b = g (z.1, (z.2.nonces 0).x, (z.2.nonces 0).mask)) fun e F W V ⟨u, e', e''⟩ => by cases e'; cases e''; exact h _ F W _ u
  exact (bind_congr_support _ fun y hy => congrArg PMF.pure (all y hy)).trans (PMF.bind_const _ _)
/-- **Played under the true rules: `e_u`, the nonce and `μ` do not read the key.** In the game, one holder prepares one batch, passes with the attempt in `K` and
answers (A1). The joint law of these three values is the same under each key that passes its test. -/
theorem mask_kept {X : Firm (few 0)} {G : Fix X} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) :
    (fixed G.all (played ∅ ∅ Q key (auditing 0))).map Prod.fst =
      (do let x ← Row.three.table; let e ← unif (Fin 256 → Short); let μ ← unif (Vec 5 Fq); pure (e, some (x, μ))) := by
  rw [← runBy_all, auditing, toAudit, LawfulMonad.bind_assoc, firstItems_law hk (g := fun y => (y.1, some y.2)) fun e F W V h => ?_]
  · simp only [bind, pure, PMF.map_bind, PMF.pure_map]
  · have b : X.batch (.attempt 0) = 0 := congrFun three.batch _
    simp only [passing, bind_assoc, pure_bind]
    refine on_lock (h.mayLock three (notMem_empty _)) fun _ _ => on_ready (by simp [Front.move, h.fresh]) (on_pass (by simp [Front.move, three.attempts, h.fresh])
      (on_audit (by simp [Front.Audits, Front.move, b, members]) (ends_pure ?_)))
    have z (m : Named X.R) (μ) : m.atZero ∅ μ 0 = μ := funext fun i => by simp [Named.atZero, Points.fill, Points.phi]
    simp only [Option.map_some, claimed, unshare_alone ok.ok.rings _ _ h.table, z]

end RobustTables.Witness.Controls
