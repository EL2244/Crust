import Ml87.Glaze.Centred.Game.Proof.Honest.WholeFlag
import Ml87.Glaze.Centred.Game.Witness.Fits
import Ml87.Glaze.Centred.Game.Proof.Honest.Stuck
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyRisk
-- A copy of `Glaze.Centred.Game.Proof.Honest.Caught` at the constants of ML-DSA-87.
/-! # The check of the MACs catches a false total -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {g : Table₂ Γ} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {J : Job Γ}
  {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {last : Party Γ.ρ}

/-- The sum of the check shares, for the error `D` on each coin. -/
def leftOver {n : ℕ} (D : Score) (x : Fin n → Coin) (lam : Four) (r : Fin n → Fin 4 → Ext) : Ext :=
  ∑ m, ∑ j, (r m j).mul (-(lam j * D) • (x m).2.2.1)
theorem sum_check_false {ι : Type} (S : Finset ι) (c : ι → Coin) (lam r) {x : Coin} {D : Score} (sound : Sound x) (e : ∑ i ∈ S, c i = x + (D, 0)) :
    ∑ i ∈ S, (c i).check lam (∑ i ∈ S, (c i).link lam) r = ∑ j, (r j).mul (-(lam j * D) • x.2.2.1) := by
  have link : ∑ i ∈ S, (c i).link lam = (∑ i ∈ S, c i).link lam :=
    (map_sum (AddMonoidHom.mk' (Coin.link · lam) fun a b => funext fun j => by
      simp only [Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring) c S).symm
  refine (map_sum (AddMonoidHom.mk' (Coin.check · lam _ r) fun a b => ?_) c S).symm.trans ?_
  · simp only [Coin.check, ← sum_add_distrib, ← Hybrid.Ext.mul_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    exact sum_congr rfl fun j _ => congrArg _ (by module)
  · rw [AddMonoidHom.mk'_apply, Coin.check, link, e]
    refine sum_congr rfl fun j _ => congrArg _ ?_
    simp only [Coin.link, Prod.fst_add, Prod.snd_add, add_zero, sound.1, sound.2]
    module
variable (g J k) in
def checkAt (a : J.S → Draw J) : Dig := g.G (.checkSeed J.id (seedAt J k g a) fun l => if h : l ∈ J.S then
  some (g.G (.checkCommit J.id l (a ⟨l, h⟩).2.2.2), (a ⟨l, h⟩).2.2.2) else none)
variable (g J k) in
/-- The check misses the error. -/
def Missed (D : Score) (x : Fin J.B.size → Coin) (a : J.S → Draw J) : Prop :=
  0 < J.B.blocks ∧ leftOver D x (g.G (.link (seedAt J k g a))) (fun n => g.G (.weights (checkAt g J k a) n)) = 0
theorem lined_caught {pub x} {a : J.S → Draw J} {r : Party Γ.ρ → Option (Said₂ Γ)} {lines} {coins : Party Γ.ρ → ℕ → Coin} {st z}
    (hc : coins = fun i => coinOf g δ J.id J.S J.B.size (pairOf K i) i (sharesOf J last x)) (hl : last ∈ J.S) (sound : ∀ n, Sound (x n))
    (h : ∀ i : J.S, ∃ y, r i = some y ∧ Entered g J k d K (coins i) i (a i) y (st i)
      (z.bound (J.id, i, (a i).2.1) = some (some (some i.1, leaves (coins i) (a i).1)))) (said : ∀ i : J.S, (r i).bind lineOf = some (lines i)) :
    Cpl (fun r _ => r.1 ≠ none → Missed g J k (∑ i ∈ J.S, δ i) x a)
      (lawWith (direct g bad (adds δ step₂) J.S) (Job.lined J pub lines).run (st, z)) (.pure ()) := by
  have hs : Trusts (Γ := Γ) step₂ True := .inl ⟨rfl, trivial⟩
  let D := hall (g := g) (bad := bad) (δ := δ) (step := step₂) (J := J) z
  obtain ⟨a, rfl⟩ : ∃ a' : Party Γ.ρ → Draw J, a = fun i : J.S => a' i :=
    ⟨fun i => if h : i ∈ J.S then a ⟨i, h⟩ else Classical.arbitrary _, funext fun i => by simp⟩
  choose y e h using h
  have fits (i : J.S) (n) : ((a i).1 n).1.Fits := not_not.1 fun no => by
    have := said i
    rw [show r i = _ from e i, (if_neg fun all => no (all n)).mp (h i)] at this; cases this
  replace h (i) (hi : i ∈ J.S) := (if_pos (fits ⟨i, hi⟩)).mp (h ⟨i, hi⟩)
  replace hc (n : Fin J.B.size) : ∑ i ∈ J.S, coins i n = x n + (∑ i ∈ J.S, δ i, 0) := by
    rw [hc, sum_coinOf n.2, sum_sharesOf hl]
  replace said (i) (hi : i ∈ J.S) : lines i = (first g J (coins i) i (a i)).own := by
    have := said ⟨i, hi⟩
    rw [show r _ = _ from e _, (h i hi).1] at this; exact (Option.some.inj this).symm
  have entry := planAt_entry (g := g) (k := k) (d := d) (K := K) (coins := coins) (a := fun i : J.S => a i)
  let P := planAt g J k d K coins fun i => a i
  have has (i) (hi : i ∈ J.S) : Has J P i (first g J (coins i) i (a i)) (D.st (st, z) i) := let ⟨_, s, l, p, q, _⟩ := h i hi
    ⟨⟨s.pub, s.approved, s.key, s.pair, fun n hn => (l n).trans (entry ⟨i, hi⟩ hn)⟩, p, q⟩
  unfold Missed checkAt
  generalize ht : seedAt J k g (fun i => a i) = t
  rw [Job.lined]
  refine lead_sure hs D (s := (st, z)) rfl (by rfl) has (fun i hi => next_two rfl (said i hi) fun l hl => by
    rw [said l hl]; exact low_accept (g := g) (bad := bad) (δ := δ) (i := i) (h l hl).2.2.2.2.2) (fun _ => rfl) fun secrets s hI hsec has => ?_
  have seed (i) : tossed₂ g (trOf g P.k) J.id { first g J (coins i) i (a i) with step := 2, lines } secrets = t :=
    ht ▸ congrArg (fun l => g.G (.toss _ _ _ l)) (funext fun l => by
      by_cases hl : l ∈ J.S
      · simp only [onSet, first, hl, if_true, dif_pos, said l hl, hsec l hl]
      · simp only [onSet, first, hl, if_false, dif_neg, not_false_eq_true])
  refine lead_sure hs D hI (by rfl) has (fun i hi => (next_three rfl fun l hl => by
    rw [hsec l hl]; exact congrArg (·.2.1) (said l hl).symm).trans (by rw [seed])) (fun _ => rfl) fun shares s hI hsh has => ?_
  dsimp only [first] at has hsh
  generalize g.G (.link t) = lam at hsh has ⊢
  generalize hlk : ∑ i ∈ J.S, shares i = links
  replace hlk (n) (hn : n < J.B.size) : links n = ∑ i ∈ J.S, (coins i n).link lam := by
    rw [← hlk, Finset.sum_apply]
    exact sum_congr rfl fun i hi => by simp [hsh i hi, hn]
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos rfl]; rfl) (fun _ => rfl) fun checks s hI hch has => ?_
  dsimp only at has hch
  refine lead_middle hs D hI (by rfl) has (fun i hi => next_five rfl fun l hl => by rw [hch l hl]; exact congrArg (·.2.2) (said l hl).symm)
    (fun _ _ => rfl) fun commits s salt hI hcm has => ?_
  dsimp only at has hcm
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos ⟨rfl, hcm i hi⟩]; rfl) (fun _ => rfl) fun o s hI ho has => ?_
  dsimp only at has ho
  have same : onSet J.S (fun l => ((lines l).2.2, checks l)) = fun l => if h : l ∈ J.S then
      some (g.G (.checkCommit J.id l (a l).2.2.2), (a l).2.2.2) else none := funext fun l => by
    by_cases hl : l ∈ J.S
    · simp only [onSet, first, hl, if_true, dif_pos, said l hl, hch l hl]
    · simp only [onSet, hl, if_false, dif_neg, not_false_eq_true]
  have total : ∑ l ∈ J.S, (o l).1 = leftOver (∑ i ∈ J.S, δ i) x lam fun n => g.G (.weights (g.G (.checkSeed J.id t fun l =>
      if h : l ∈ J.S then some (g.G (.checkCommit J.id l (a l).2.2.2), (a l).2.2.2) else none)) n) := by
    rw [sum_congr rfl fun l hl => congrArg Prod.fst (ho l hl)]
    simp only [shareOf, sum_add_distrib, pairOf, Round.size]
    rw [sum_pads J.S fun a b => g.G (.checkPad (P.K a b) J.id _ a b), add_zero]
    change ∑ x ∈ J.S, ∑ n : Fin J.B.size, (coins x n).check lam (links n) _ = _
    rw [sum_comm, same]
    exact sum_congr rfl fun n _ => by rw [hlk n n.2]; exact sum_check_false _ _ _ _ (sound n) (hc n)
  rw [← total]
  by_cases zero : ∑ l ∈ J.S, (o l).1 = 0
  · rcases Nat.eq_zero_or_pos J.B.blocks with none | some
    · refine round_skip (any _) (fun _ _ _ _ _ => Coupled.pure fun f => (f rfl).elim) fun _ s _ _ _ => ?_
      change Cpl _ (lawWith _ (Job.blocks₂ J pub) s) _
      rw [Job.blocks₂, none]
      exact Coupled.pure fun f => (f rfl).elim
    · exact Cpl.of_left fun _ _ _ _ => ⟨some, zero⟩
  obtain ⟨p, hp⟩ : ∃ p : Party Γ.ρ → Round Γ, ∀ i ∈ J.S, Has J P i (p i) (D.st s i) ∧ (p i).step = 6 ∧ (p i).set = J.S ∧ (p i).commits = commits :=
    ⟨_, fun i hi => ⟨has i hi, rfl, rfl, rfl⟩⟩
  refine round_skip (D.still (.inr (.pool7 J.id o)) s (fun _ y _ => y = .inner .refused) nofun hI fun i hi => ?_)
    (fun _ _ _ _ _ => Coupled.pure fun f => (f rfl).elim) fun r s v h yes => ?_
  · obtain ⟨⟨held, pool, has⟩, six, set, cms⟩ := hp i hi
    have next := next_seven (L := D.L s (.inr (.pool7 J.id o)) i) (tr := trOf g (D.st s i).1.1) (pair := (D.st s i).1.2.2.pair) (i := i)
      (z := D.z i) (o := o) (id := J.id) six fun l hl => by rw [cms, ho l (set ▸ hl), hcm l (set ▸ hl)]
    rw [set, if_neg zero] at next
    simp only [move, step₂, outer, via_bind, via_via, via_call, via_self, via_map]
    rw [lawWith_seq]
    erw [law_pool has, next, PMF.pure_map, PMF.pure_bind, lawWith_map, law_inner,
      step_unready pool ((mid_tag (update_self ..)).trans (by rw [if_neg (by simp)]))]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl⟩
  · obtain ⟨_, e, rfl⟩ := h.2 last hl
    have := yes ⟨last, hl⟩
    rw [show r last = _ from e] at this; cases this
theorem lead_caught (size : #J.S = (Γ.row J.B.row).T') (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) (hl : last ∈ J.S)
    (good : ¬ bad last) :
    Cpl (fun r a => r.1 ≠ none → Missed g J k (∑ i ∈ J.S, δ i) a.1 a.2) (lawWith (direct g bad (adds δ step₂) J.S)
      (J.lead₂ (k, d.estimate ∅) last).run (fun i => (dealt k d K i, fun _ => none), {}))
      ((each _ fun _ => (Γ.row J.B.row).values).bind fun x => (pi fun i : J.S => draws J d i).map (x, ·)) := by
  have hs : Trusts (Γ := Γ) step₂ True := .inl ⟨rfl, trivial⟩
  rw [lead₂_eq]
  refine lead_sign (d := d) (K := K) (hall {}) hs (by rfl) (fun _ => by rfl) ?_
  rintro _ ⟨st, _⟩ rfl hst
  have make : lawWith (direct g bad (adds δ step₂) J.S) (act (𝒮 := pooled step₂) (.net (.make J.id J.S J.B last 0))).run (st, {}) =
      .pure (some (), st, { coins := update (fun _ => none) J.id (some ⟨J.S, J.B, last, 0, ∅, none⟩) }) := by
    change PMF.bind (PMF.map _ (PMF.bind (ideal₂ ..) PMF.pure)) _ = _
    simp only [ideal₂, eq_true (show #J.S = (Γ.Δ.size J.B.row).T' from size), few, hl, good, not_false_eq_true, and_self, if_true, PMF.bind_pure]
    erw [PMF.pure_map, PMF.pure_bind]; rfl
  rw [run_bind, lawWith_seq, make, PMF.pure_bind, Option.elim_some, ← PMF.bind_pure (PMF.bind _ _)]
  refine round_cpl (round_one hs hl ls hst (by simp) fun _ => rfl) (fun _ _ _ _ _ _ => Coupled.pure fun f => (f rfl).elim) ?_
  rintro r ⟨st, z⟩ ⟨x, a⟩ lines ⟨sound, h⟩ said
  intro F F' _ hF
  rw [one_mul, add_zero, mean_pure]
  exact mean_le _ fun y hy => hF _ _ ((lined_caught (bad := bad) (pub := (k, d.estimate ∅)) rfl hl sound h said).support hy).choose_spec

/-! ## The chance of a miss -/
variable (J k) in
def checkCode (a : J.S → Draw J) : Code₂ Γ (Dig × Dig) := do
  let t ← seedCode J k a
  let l ← each _ fun l => if h : l ∈ J.S then (fun c : Dig => some (c, (a ⟨l, h⟩).2.2.2)) <$>
    call (R := Hashes₂ Γ) (.inr (.inr (.checkCommit J.id l (a ⟨l, h⟩).2.2.2))) else pure none
  (t, ·) <$> call (R := Hashes₂ Γ) (.inr (.inr (.checkSeed J.id t l)))
theorem fixed_checkCode (a) : fixed g (checkCode J k a) = .pure (seedAt J k g a, checkAt g J k a) := by
  have r := reads_fixed g
  refine r.bind (fixed_seedCode J k g a) (r.bind (r.each fun l => ?_) (r.map _ rfl))
  split_ifs
  exacts [rfl, rfl]
def Weighing : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Prop | .inr (.inr (.link _)) | .inr (.inr (.weights ..)) => True | _ => False
theorem only_checkCode (a) : Only (¬ Weighing ·) (checkCode J k a) := by
  refine only_bind ⟨id, fun _ => only_bind (p := each _ (lineCode J a)) (only_loop fun l => ?_) fun _ => ⟨id, fun _ => trivial⟩⟩
    fun _ => only_bind (only_loop fun l => ?_) fun _ => ⟨id, fun _ => trivial⟩
  · rw [lineCode]; split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  · split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
variable (J) in
def weighCode (D : Score) (x : Fin J.B.size → Coin) (t : Dig × Dig) : Code₂ Γ Prop := do
  let lam : Four ← call (R := Hashes₂ Γ) (.inr (.inr (.link t.1)))
  let r ← each _ fun n : Fin J.B.size => (fun v : Fin 4 → Ext => v) <$> call (R := Hashes₂ Γ) (.inr (.inr (.weights t.2 n)))
  pure (0 < J.B.blocks ∧ leftOver D x lam r = 0)
variable (J) in
def missCode (D : Score) : Code₂ Γ Prop := .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d =>
  .draw (each _ fun _ => (Γ.row J.B.row).values) fun x => .draw (pi fun i : J.S => draws J d i) fun y =>
    checkCode J (a, image a.2 d.secret) y >>= weighCode J D x
theorem fixed_miss (D x y) : fixed g (checkCode J k y >>= weighCode J D x) = .pure (Missed g J k D x y) :=
  have r := reads_fixed g
  r.bind (fixed_checkCode y) (r.bind rfl (r.bind (r.each fun _ => r.map _ rfl) rfl))
open Hybrid.Links (chance)
theorem fun_point {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (n : ℕ) {P : (Fin n → F) → Prop} (h : ∀ a b, P a → P b → a = b) :
    mean (Common.unif (Fin n → F)) (fun a => ind (P a)) ≤ ((Fintype.card F : ℝ≥0∞) ^ n)⁻¹ :=
  (mean_unif_set {a | P a} 1 (Set.encard_le_one_iff.2 h)).trans (by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_one, one_div])
theorem ext_point {P : Ext → Prop} (h : ∀ a b, P a → P b → a = b) : mean (Common.unif Ext) (fun a => ind (P a)) ≤ chance := by
  have := fun_point 3 h
  rw [ZMod.card] at this
  unfold chance; exact this
theorem four_zero : mean (Common.unif Four) (fun a => ind (a = 0)) ≤ chance := by
  have := fun_point 4 (P := fun a : Four => a = 0) fun a b ha hb => ha.trans hb.symm
  rw [ZMod.card] at this
  unfold chance
  exact this.trans (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.Prime.one_le Fact.out)) (Nat.le_succ 3)))
theorem weights_miss {n : ℕ} {D : Score} (hD : D ≠ 0) {x : Fin n → Coin} (m : Fin n) (hx : (x m).2.2.1 ≠ 0) {lam : Four} (hl : lam ≠ 0) :
    mean (each n fun _ => Common.unif (Fin 4 → Ext)) (fun r => ind (leftOver D x lam r = 0)) ≤ chance := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
  rw [mean_each_update _ m, mean_comm]
  refine mean_le _ fun r _ => ?_
  rw [Hybrid.Late.mean_redraw j, mean_comm]
  refine mean_le _ fun v _ => ext_point fun a b ha hb => ?_
  have (a : Ext) : leftOver D x lam (update r m (update v j a)) = a.mul (-(lam j * D) • (x m).2.2.1) +
      (∑ i ∈ univ.erase j, (v i).mul (-(lam i * D) • (x m).2.2.1) + ∑ l ∈ univ.erase m, ∑ i, (r l i).mul (-(lam i * D) • (x l).2.2.1)) := by
    rw [leftOver, ← add_sum_erase _ _ (mem_univ m), update_self, ← add_sum_erase _ _ (mem_univ j), update_self, add_assoc]
    congr 2
    · exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
    · exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  exact (Hybrid.Ext.mul_right_bijective (smul_ne_zero (neg_ne_zero.2 (mul_ne_zero hj hD)) hx)).1
    (add_right_cancel ((this a).symm.trans (ha.trans (hb.symm.trans (this b)))))
theorem weigh_rare {D : Score} (hD : D ≠ 0) {x : Fin J.B.size → Coin} (m) (t) {T} (hT : ∀ z, Weighing z → T z = none) :
    mean (lazy laws₂ (weighCode J D x t) T) ind ≤ ind ((x m).2.2.1 = 0) + 2 * chance := by
  by_cases hx : (x m).2.2.1 = 0
  · rw [ind_pos hx]; exact le_add_right (mean_le_one _ ind_le_one)
  change mean (lazy _ (.ask _ _) T) _ ≤ _
  rw [lazy, hT (.inr (.inr (.link t.1))) trivial, ind_neg hx, zero_add, mean_bind, two_mul]
  refine (mean_le_add_bad (B := fun lam : Four => lam = 0) (g' := fun _ => chance) _
    (fun _ => mean_le_one _ ind_le_one) fun lam _ hl => ?_).trans (add_le_add (mean_const ..).le ?_)
  · refine (congrArg (mean · ind) (lazy_fresh laws₂ (P := Weighing) (z := fun n : Fin J.B.size => .inr (.inr (.weights t.2 n)))
      (fun a b e => by simpa [Fin.ext_iff] using e) (fun _ v => (v : Fin 4 → Ext)) (fun _ => trivial)
      (k := fun r => pure (0 < J.B.blocks ∧ leftOver D x lam r = 0)) (fun _ => trivial) fun n => ?_)).trans_le ?_
    · exact (@update_of_ne _ _ (_) _ _ (by simp) _ _).trans (hT _ trivial)
    rw [mean_bind]
    refine le_trans (le_of_eq (congrArg₂ mean (congrArg (each _) (funext fun _ => PMF.map_id _)) rfl))
      ((mean_mono _ fun r _ => (mean_pure ..).le.trans (ind_mono And.right)).trans (weights_miss hD m hx hl))
  · exact four_zero
theorem miss_rare (row : Γ.row J.B.row ∈ rows) {D : Score} (hD : D ≠ 0) : lazy laws₂ (missCode J D) (fun _ => none) True ≤ 3 * chance := by
  rw [← mean_ind_true]
  simp only [missCode, lazy, mean_bind]
  refine mean_le _ fun a _ => mean_le _ fun d _ => ?_
  rcases Nat.eq_zero_or_pos J.B.blocks with none | some
  · refine mean_le _ fun x _ => mean_le _ fun y _ => ((mean_ind_eq_zero ..).2 fun b hb yes => ?_).trans_le zero_le
    obtain ⟨g, -, m⟩ := fixed_of_lazy _ _ _ hb
    rw [fixed_miss] at m
    cases (PMF.mem_support_pure_iff ..).1 m
    exact absurd yes.1 (by omega)
  let m : Fin J.B.size := ⟨0, Nat.mul_pos some (Witness.rows_block _ row).1⟩
  refine (mean_mono _ (g' := fun x => ind ((x m).2.2.1 = 0) + 2 * chance) fun x _ => mean_le _ fun y _ => ?_).trans ?_
  · rw [lazy_eq_lawWith, mean_map]
    erw [lawWith_seq, mean_bind]
    refine mean_le _ fun r hr => ?_
    have := weigh_rare hD (x := x) m r.1 (T := r.2) (lawWith_only (h := ro laws₂) (ok := (¬ Weighing ·)) (I := fun T => ∀ z, Weighing z → T z = none)
      (fun w T ok h r hr z hz => (ro_other hr fun e => ok (e ▸ hz)).trans (h z hz)) (only_checkCode y) (fun _ _ => rfl) r hr)
    erw [lazy_eq_lawWith, mean_map] at this
    exact this
  · rw [mean_add, mean_const, mean_each_update _ m, show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]
    gcongr
    simp only [update_self, mean_const, Row.values, mean_bind', mean_pure']
    exact ext_point (P := (· = 0)) fun a b ha hb => ha.trans hb.symm
theorem falseCaught : FalseCaught := by
  intro Γ J last j δ row sized fit hl hj ne hδ
  have e₂ : (world₂ Γ).env = .random laws₂ := congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  have c := cpl_lazy laws₂ (Rel := fun a b : Prop => a → b) (q := missCode J δ) (p := (fun x : Public × Option Sig => x.2 ≠ none) <$>
      (fun r => (r.2.log.pub.1, r.1)) <$> (Model.static (S := scheme₂ Γ) fun c => c.T - 1).play {j}
      (carrying J.S (fun pub => (J.lead₂ (step := step₂) pub last).run) fun i x u s => adding δ ((scheme₂ Γ).step i 0 x u s))) fun g _ => by
    rw [Threshold.Witness.fixed_map, play_direct g {j} (code' := adds (Pi.single j (δ : Score)) step₂) (fun i => by
      by_cases e : i = j
      · subst e; rw [if_pos (mem_singleton_self _)]; unfold adds; rw [Pi.single_eq_same]
      · rw [if_neg (by simpa using e)]; unfold adds; rw [Pi.single_eq_of_ne e]; exact funext₃ fun _ _ _ => adding_zero _) _
      fun pub => fine_lead (step := step₂) (fun _ _ _ _ _ _ => trivial) pub last]
    change Cpl _ (PMF.map _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _)) (PMF.bind _ fun a => PMF.bind _ fun d => _)
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
    refine Cpl.draw _ fun a₀ _ => Cpl.draw _ fun d _ => Cpl.draw_left _ fun K _ => ?_
    have := lead_caught (g := g) (bad := (· ∈ ({j} : Finset _))) (δ := Pi.single j (δ : Score)) (k := (a₀, image a₀.2 d.secret)) (d := d) (K := K)
      fit.1 fit.2.1 fit.2.2.2.2 hl (by simpa using ne)
    rw [show ∑ i ∈ J.S, Pi.single j (δ : Score) i = δ by simp [hj]] at this
    simp only [fixed, fixed_miss]
    refine Cpl.map_left ((this.trans (Rel₂ := fun a b => b = Missed g J (a₀, image a₀.2 d.secret) δ a.1 a.2) (Cpl.draw _ fun x _ => ?_)).imp ?_)
    · exact Cpl.map_left (Cpl.map_right ((Cpl.self _).imp fun _ _ e => by rw [e.1]))
    · rintro r _ ⟨_, h, rfl⟩; exact h
  have := (c ind ind ind_le_one fun _ _ => ind_mono).trans_eq (by rw [one_mul, add_zero])
  rw [mean_ind_true, mean_ind_true] at this
  have e : (3 * chance).toReal = 3 / (prime : ℝ) ^ 3 := by
    unfold chance; rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_eq_mul_inv]
  rw [← e]
  unfold Model.adv Env.Pr
  rw [e₂]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by unfold chance; exact ENNReal.inv_ne_top.2 (pow_ne_zero _
    (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out))))) (le_trans (le_of_eq ?_) (this.trans (miss_rare (sized _) hδ)))
  refine congrArg (fun l : PMF Prop => l True) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  rw [Functor.map_map, Model.game, ← bind_pure_comp]

end Glaze.Game.Run
