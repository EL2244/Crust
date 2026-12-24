import TowerBytes.QuantumFunctionSteps
/-! Three families of formats in Keccak's slice, cids pairwise different, the third at the first's places mod 4: the errors do not add; classical and quantum. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher HashProofs.CompressedOracleModel
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} (hJ : π.J + 1 ≤ 2 ^ 16) {C C' : Finset Rows.D} {h h' : ℕ}
theorem sig_mod (e : h' % ns π = π.hd % ns π) : sig (π.alt C' h') = sig π := by
  have : off (π.alt C' h') = off π := funext₂ fun z c => if_congr Iff.rfl rfl (if_congr Iff.rfl (congrArg (fun x => some (1 + x)) (show (_ + h') % ns π = _ by rw [Nat.add_mod, e, ← Nat.add_mod])) rfl)
  exact congrArg (fun o : St → ℕ × ℕ × ℕ → Option ℕ => (⟨_, _, (sig π).cls, (sig π).dg, fun z c => c.elim (fun c => ((o z c).map fun o => d4 z (4 * o)).toFinset) fun _ => ∅⟩ : Sig St (Cell π))) this
variable (N : KFm π) (N' : KFm (π.alt C h)) (M : KFm (π.alt C' h')) {α α' γ : Type} (p : N.X → IOP St (Cell0 π) (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
  (p' : N'.X → IOP St (Cell0 π) (List K) α') (Φ' : N'.X → List (Tab (List K)) → α' → Prop) (q : M.X → IOP St (Cell0 π) (List K) γ) (Ψ : M.X → List (Tab (List K)) → γ → Prop) (ε : ℝ)
def B1 (B : Log St (Cell π)) (e : St × Cell π) : Prop := N.fmt.Bad ε (fun f => up (p f)) Φ B e ∨ M.fmt.Bad ε (fun f => up (π := π.alt C' h') (q f)) Ψ B e
abbrev B2 : Log St (Cell π) → St × Cell π → Prop := N'.fmt.Bad ε (fun f => up (π := π.alt C h) (p' f)) Φ'
def Know3 (D : Finset (St × Cell π)) : Prop := N.Know p Φ D ∧ N'.Know p' Φ' D ∧ M.Know q Ψ D
variable {N N' M p Φ p' Φ' q Ψ ε}
theorem B1.wf {B e} (b : B1 N M p Φ q Ψ ε B e) : Wf π e.1 := b.elim (fun ⟨_, _, _, c, _⟩ => (N.chain_w c).1) fun ⟨_, _, _, c, _⟩ => (M.chain_w c).1
theorem B2.wf {B e} (b : B2 N' p' Φ' ε B e) : Wf π e.1 := have ⟨_, _, _, c, _⟩ := b; (N'.chain_w c).1
variable (ne : (∀ f g, N.cid f ≠ N'.cid g) ∧ (∀ f g, N.cid f ≠ M.cid g) ∧ ∀ f g, M.cid f ≠ N'.cid g)
include ne in
/-- at most one of the three bad sets is not empty -/
theorem one_of3 (e0 : 0 ≤ ε) (B x) : (#{y | N2 π C h (B1 N M p Φ q Ψ ε) (B2 N' p' Φ' ε) B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := by
  have t : ∀ {y}, M.fmt.Bad ε (fun f => up (π := π.alt C' h') (q f)) Ψ ((sig π).Reach B ((sig π).W x)) (x, y) → ∃ f L, Tx π B (M.cid f) L x := fun ⟨_, f, _, ⟨L, t, _⟩, _⟩ => ⟨f, L, (Tx.alt (π := π) t).mono fun _ r => r.mem⟩
  by_cases a : ∃ y, M.fmt.Bad ε (fun f => up (π := π.alt C' h') (q f)) Ψ ((sig π).Reach B ((sig π).W x)) (x, y)
  · obtain ⟨_, a⟩ := a; obtain ⟨f, _, u⟩ := t a
    refine le_trans (Fmt.card_mono fun y m => Or.resolve_left (m.2.resolve_right fun b => ?_) fun b => ?_) (by convert M.fmt.bad_density (fun f => up (π := π.alt C' h') (q f)) Ψ e0 ((sig π).Reach B ((sig π).W x)) x)
    · obtain ⟨g, _, v⟩ := bad_tx (π := π.alt C h) (N := N') b; exact ne.2.2 f g (Tx.uniq m.1 u (Tx.alt (π := π) (C := C) (h := h) v)).1
    · obtain ⟨g, _, v⟩ := bad_tx b; exact ne.2.1 g f (Tx.uniq m.1 v u).1
  · exact le_trans (Fmt.card_mono fun y m => And.intro m.1 (m.2.imp_left (Or.resolve_right · fun b => a ⟨y, b⟩))) (one_lane ne.1 e0 B x)
variable (hm : h' % ns π = π.hd % ns π) (s : ∀ f, (p f).Safe ε (Φ f) []) (s' : ∀ f, (p' f).Safe ε (Φ' f) []) (t : ∀ f, (q f).Safe ε (Ψ f) [])
include hJ hm s s' t
theorem know_of3 {D} (l : Law π (· ∈ D)) (n : ¬ R2 π C h (B1 N M p Φ q Ψ ε) (B2 N' p' Φ' ε) D) : Know3 N N' M p Φ p' Φ' q Ψ D :=
  have k := know_of hJ s s' l fun x => n (x.imp_left (.imp_right (.imp fun _ => .imp_right .inl)))
  ⟨k.1, k.2, fun f a e => (e.acc (π := π.alt C' h') hJ l).imp fun _ k => ⟨k, M.fmt.readout (ver := fun f => up (π := π.alt C' h') (q f)) (Bad' := B1 (π := π) N M p Φ q Ψ ε) (fun _ _ => .inr)
    (fun x => n (.inl ((congrArg (Sig.Rb · _ _) (sig_mod hm)).mp x))) (up_safe (π := π.alt C' h') (t f)) k⟩⟩
include ne
/-- Keccak-f a random permutation, asked both ways -/
theorem know4 (k : π.kf = false) (he : 1 / 2 ^ 256 ≤ ε) {D0 ω0} (g : ω0 ∈ (ideal π hJ).con D0) (o : ∀ e ∈ D0, ¬ Wf π e.1) (Q : ℕ) :
    (ideal π hJ).Rare (¬ Know3 N N' M p Φ p' Φ' q Ψ ·) D0 Q (ρ ^ 2 * (Q * ε + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  exact Ideal.cap (by unfold ρ; norm_num) (by positivity) fun q0 => Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c (know_of3 hJ hm s s' t (law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m))) n)).trans
    (fineCount π hJ k he (one_of3 ne e0) (fun _ _ => B1.wf) (fun _ _ => B2.wf) (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m b.wf) (·.elim nc fun ⟨e, m, b⟩ => o e m (B2.wf b))) q0 A a)
omit hJ hm s s' t ne in
variable (π) in
/-- TL.QKB for any parameters: the cells are a random function, F = the table of seeds -/
def QK (T : ℕ) (E : Finset (St × Cell π) → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QB T (fun D => E (record (sq π) (SqK π) F ∅ D)) ((1 + 1 / 2 ^ 10) * e) (2 * T / 2 ^ 256)) ≤ 1 / 2 ^ 257
omit hJ hm s s' t ne in
theorem QK.imp {T e E P} (k : QK π T P e) (g : ∀ D, E D → P D) : QK π T E e := (pr_mono fun _ => mt fun u => u.imp fun _ => g _).trans k
theorem know4Q (J : π.J = 63) {x} (u : x ≤ 12) (e : ε = 1 / 2 ^ (128 + x)) (T) : QK π T (¬ Know3 N N' M p Φ p' Φ' q Ψ ·) ε := by
  have E := evtAlt π C h (B1 N M p Φ q Ψ ε) (B2 N' p' Φ' ε); have e0 : 0 ≤ ε := by rw [e]; positivity
  have w : ∀ {z}, SqK π z → ¬ Wf π z := fun k w => by have := w.1.2; rw [k] at this; omega
  refine qb_cap (room (n := 0) u e.ge (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 10) E (wt _) (by positivity) (by positivity) (by norm_num) e0 ksq_shape (one_of3 ne e0) (fun _ _ _ _ => rfl) (cardK _) (room (d := 10) u e.ge (by rw [J]; omega)).1 (SqK π))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _), Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => know_of3 hJ hm s s' t (law_k fitEmpty) (mt (rec_strip fitEmpty E (fun _ _ _ k f m => (mem_union.1 m).elim (L1_none π (w k) f) (L1_none (π.alt C h) (w k) f))
    fun _ _ b k => b.2.elim (w k ·.wf) (w k <| B2.wf ·)) b)
  unfold dbF; simpa [db, R2] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩
omit hJ hm s s' t ne
/-- THE SLICE: zero capacity, kinds 1 to 4 -/
def Sl (z : St) : Prop := (1 ≤ (z 20).toNat / 2 ^ 32 % 2 ^ 8 ∧ (z 20).toNat / 2 ^ 32 % 2 ^ 8 ≤ 4) ∧ d4 z 21 = ⟨0, 0, 0, 0⟩
/-- B is asked on the slice only -/
def sl (B : Log St St) (g : St × St) : Prop := Sl g.1 → B g
variable {B : Log St St} (k : π.kf = false)
include k
theorem Wf.sl {z} (w : Wf π z) : Sl z := ⟨by have := w.1; rw [kind, TL, k] at this; exact ⟨this.1, this.2.trans (by omega)⟩, w.2 k⟩
include hJ in
theorem Ex.sl {f} {p : IOP St (Cell0 π) (List K) α} {st zs rts a} (x : Ex (sl B) N f p st zs rts a) : Ex B N f p st zs rts a := by
  have c : ∀ {i j u d}, Cn π (FamilyFormats.sl B) i j u d → Cn π B i j u d := fun h => by
    induction h with
    | first a b m => exact .first a b (m (a.sl k))
    | next _ a b m ih => exact .next ih a b (m (a.sl k))
  have s : ∀ d (j : Fin (π.J + 1)), Sl (seed π d j) := fun d j => ⟨by have := (seed_spec π d (j.2.trans_le hJ)).1; rw [kind, TL, k] at this; exact ⟨this.ge.trans' (by omega), this.le⟩, by unfold seed TL; rw [k]; rfl⟩
  induction x with
  | ret => exact .ret
  | step a b m e _ ih => exact .step a b (m (a.1.sl k)) e fun c g => ih c ⟨g.1, fun j y u => g.2 j y (u (s _ j))⟩
  | free m _ ih => exact .free m ih
  | read a b d p _ ih =>
    refine .read a b d ?_ ih; clear a b d ih; generalize N.hh _ _ = n, d4 _ _ = y at p
    induction p with
    | col u e => exact .col (c u) e
    | node _ a b m ih => exact .node ih a b (m (a.sl k))
#print axioms know4
#print axioms know4Q
end TowerProofs.FamilyFormats
namespace TowerProofs.FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher HashProofs.CompressedOracleModel
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} (hJ : π.J + 1 ≤ 2 ^ 16) {ι α : Type} {C : ι → Finset Rows.D} {h : ι → ℕ} (M : ∀ i, KFm (π.alt (C i) (h i))) (q : ∀ i, (M i).X → IOP St (Cell0 π) (List K) α) (Ψ : ∀ i, (M i).X → List (Tab (List K)) → α → Prop) (ε : ℝ)
def BA (B : Log St (Cell π)) (e : St × Cell π) : Prop := ∃ i, (M i).fmt.Bad ε (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) B e
variable {M q Ψ ε} (ne : ∀ i j f g, (M i).cid f = (M j).cid g → i = j) (hm : ∀ i, h i % ns π = π.hd % ns π) (t : ∀ i f, (q i f).Safe ε (Ψ i f) [])
theorem BA.wf {B e} (b : BA M q Ψ ε B e) : Wf π e.1 := have ⟨i, _, _, _, c, _⟩ := b; ((M i).chain_w c).1
include hJ ne hm t
/-- any number of families at one place mod 4, cids different: the errors do not add -/
theorem knowA (k : π.kf = false) (J : π.J = 63) {x} (u : x ≤ 12) (e : ε = 1 / 2 ^ (128 + x)) : (∀ D0 (Q : ℕ), ∀ ω ∈ (ideal π hJ).con D0, (∀ e ∈ D0, ¬ Wf π e.1) →
    (ideal π hJ).Rare (fun D => ¬ ∀ i, (M i).Know (q i) (Ψ i) D) D0 Q (ρ ^ 2 * (Q * ε + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256))) ∧ ∀ T, QK π T (fun D => ¬ ∀ i, (M i).Know (q i) (Ψ i) D) ε := by
  have e0 : 0 ≤ ε := by rw [e]; positivity
  have d : ∀ B x, (#{y | N2 π π.C0 π.hd (BA M q Ψ ε) (fun _ _ => False) B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B x => Fmt.card_of_ex e0 fun _ ⟨c, b⟩ => by
    obtain ⟨i, _, f, _, ⟨_, v, _⟩, _⟩ := b.resolve_right id
    refine le_trans (Fmt.card_mono fun y m => ?_) (by convert (M i).fmt.bad_density (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) e0 ((sig π).Reach B ((sig π).W x)) x)
    obtain ⟨j, b⟩ := m.2.resolve_right id; have ⟨_, g, _, ⟨_, w, _⟩, _⟩ := b
    exact ne j i g f (Tx.uniq c ((Tx.alt (π := π) w).mono fun _ r => r.mem) ((Tx.alt (π := π) v).mono fun _ r => r.mem)).1 ▸ b
  have z : ∀ D : Finset (St × Cell π), Law π (· ∈ D) → ¬ R2 π π.C0 π.hd (BA M q Ψ ε) (fun _ _ => False) D → ∀ i, (M i).Know (q i) (Ψ i) D := fun D l n i f a e => (e.acc (π := π.alt (C i) (h i)) hJ l).imp fun _ k =>
    ⟨k, (M i).fmt.readout (ver := fun f => up (π := π.alt (C i) (h i)) (q i f)) (Bad' := BA (π := π) M q Ψ ε) (fun _ _ b => ⟨i, b⟩) (fun x => n (.inl ((congrArg (Sig.Rb · _ _) (sig_mod (hm i))).mp x))) (up_safe (π := π.alt (C i) (h i)) (t i f)) k⟩
  refine ⟨fun D0 Q ω0 g o => ?_, fun T => ?_⟩
  · have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
    exact Ideal.cap rho1 (by positivity) fun q0 => Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c (z _ (law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m))) n)).trans
      (fineCount π hJ k (e ▸ SliceQuantum.epsX (by omega)) d (fun _ _ => BA.wf) nofun (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m b.wf) (·.elim nc nofun)) q0 A a)
  have E := evtAlt π π.C0 π.hd (BA M q Ψ ε) fun _ _ => False
  have w : ∀ {z}, SqK π z → ¬ Wf π z := fun k w => by have := w.1.2; rw [k] at this; omega
  refine qb_cap (room (n := 0) u e.ge (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 10) E (wt _) (by positivity) (by positivity) (by norm_num) e0 ksq_shape d (fun _ _ _ _ => rfl) (cardK _) (room (d := 10) u e.ge (by rw [J]; omega)).1 (SqK π))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _), Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => z _ (law_k fitEmpty) (mt (rec_strip fitEmpty E (fun _ _ _ k f m => (mem_union.1 m).elim (L1_none π (w k) f) (L1_none π (w k) f)) fun _ _ b k => b.2.elim (w k ·.wf) id) b)
  unfold dbF; simpa [db, R2] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩
#print axioms knowA
end TowerProofs.FamilyFormats
