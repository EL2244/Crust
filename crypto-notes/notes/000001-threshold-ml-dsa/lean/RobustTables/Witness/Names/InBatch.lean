import RobustTables.Witness.Names.Turns
import RobustTables.Witness.Names.Rare
import RobustTables.Witness.Signs

/-! # A cheater is named in a batch, and the others sign

One cheater follows the steps of the first batch, but shows false term keys in (A1) or sends Commits that differ from its leaves. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows Signs
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {C' : Finset p.Party} {j : p.Party} {Q k : ℕ} {msg : Books p → Bytes} {key : Key} {H : Bytes → Out} {c : Chal}

/-- A bound on the chance of failure gives a bound on the chance of success. -/
theorem chance_of_fails {α : Type} {law : PMF α} {P : α → Prop} {a b : ℝ} (h : mean law (fun r => ind (¬ P r)) ≤ .ofReal a) (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : b + a ≤ 1) :
    .ofReal b ≤ law.toOuterMeasure {r | P r} := by
  rw [← mean_ind]
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := a))).1 (le_trans ?_ ((mean_ind_add_not law P).ge.trans (add_le_add_right h _)))
  rw [← ENNReal.ofReal_add hb ha, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ab
/-- A union bound over a finite set. -/
theorem mean_exists {α : Type} {law : PMF α} {U : Finset ℕ} {A : ℕ → α → Prop} {v : ℝ≥0∞} (h : ∀ a ∈ U, mean law (fun r => ind (A a r)) ≤ v) :
    mean law (fun r => ind (∃ a ∈ U, A a r)) ≤ #U • v := by
  refine le_trans (b := mean law fun r => ∑ a ∈ U, ind (A a r)) (mean_mono _ fun r _ => ?_) ?_
  · by_cases e : ∃ a ∈ U, A a r
    · rw [ind_pos e]
      obtain ⟨a, ha, e'⟩ := e
      exact (ind_pos e').ge.trans (single_le_sum (f := fun a => ind (A a r)) (fun _ _ => zero_le) ha)
    · rw [ind_neg e]; exact zero_le
  · rw [mean_sum]; exact sum_le_card_nsmul _ _ v h
/-- The zero secret passes the test on keys. -/
theorem zero_key (hs : key.2 = 0) : KeyTest key.2 := by rw [hs]; simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
/-- The bound of progress beside these cheaters. -/
theorem cheat_rare (h : Met p d X) (hf : p.f ≤ 8) {C : Finset p.Party} (fine : X.Fine C C' (bits 256)) (t : Twist X) {n : ℕ} (hn : n ≤ 2 ^ 30) (ν)
    (P : (Books p × X.Net (Memory X)) × X.State × (Name → p.Party → Sent) → Prop)
    (hP : ∀ (g : X.Fixed) B (u : Here C key t) y, H = g.hash → Runs' C C' Q key g _ (coordinator' X Q (rule X k msg) n) ({ own := (cheat C key.pub t).start }, {}, {}, {}) B u →
      Firm.Sound C (rule X k msg) H key B u.1 u.2 y → (∀ x ∈ B.given, y x.attempt = g.honest C' key u.2.1 u.2.2.2 x.attempt) → P ((B, u.1), u.2, y)) :
    mean (ends C (cheat C key.pub t) C' Q H ν key (rule X k msg) n) (fun r => ind (¬ P r)) ≤ .ofReal (bits 61) := by
  obtain ⟨-, calls, slip, -⟩ := progress_met h hf C ((card_le_card fine.sub).trans fine.card.le) (cheat C key.pub t)
    (cheat_eachWord h.laid (by rw [h.ok.holders.1]; omega)) Q k msg hn
  exact (rare_of_runs fine calls P hP).trans (ENNReal.ofReal_le_ofReal slip.le)
/-- The verdict on the first attempt and kit of a batch that has begun is a refusal with a chance of at most 0.44. -/
theorem refuses_le (h : Met p d X) {C : Finset p.Party} (hs : key.2 = 0) (fit : Fit c) (t : Twist X) (b : Name) (ν n) :
    mean (ends C (cheat C key.pub t) C' Q H ν key (rule X k msg) n)
      (fun r => ind (b ∈ r.1.1.batches.map (·.1) ∧ ∃ w, ¬ r.2.1.2.2.Passes key ⟨36 * b, w, 128 * b⟩ c)) ≤ .ofReal 0.44 := by
  have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by rw [hs]; exact ⟨size_zero.trans_le (by norm_num), size_zero.trans_le (by norm_num)⟩
  refine le_trans (mean_mono _ fun r hr => ?_) (cheat_refused_le (a := 36 * b) (κ := 128 * b) C' Q
    (passRate_of (verdict coinTail knownErrors) knownErrors shifts tableBounds) h.ok.profile short.1 short.2 (zero_key hs) fit H ν (rule X k msg) n)
  by_cases e : b ∈ r.1.1.batches.map (·.1) ∧ ∃ w, ¬ r.2.1.2.2.Passes key ⟨36 * b, w, 128 * b⟩ c
  · obtain ⟨m, w, fail⟩ := e
    have made (y) (hy : y ∈ X.items b) := ends_made H _ _ n r hr y ⟨b, m, hy⟩
    rw [refusal_made ⟨made _ (by simp [h.laid.items]) nofun, made _ (by simp [h.laid.items]) nofun⟩ w, ind_pos fail]
    exact ind_le_one _
  · rw [ind_neg e]; exact zero_le
/-- One of the attempts `U` of a batch is audited with a chance of at most `#U/36`. -/
theorem audits_le (h : Met p d X) {C : Finset p.Party} (Z : X.Cheats) {b : Name} {U : Finset ℕ} (hU : ∀ a ∈ U, a ∈ X.attempts b) (ν n) :
    mean (ends C Z C' Q H ν key (rule X k msg) n) (fun r => ind (∃ a ∈ U, Audited b a r.1.1)) ≤ .ofReal (#U / 36) := by
  refine (mean_exists (A := fun a (r : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent)) => Audited b a r.1.1) fun a ha =>
    audited_le h.laid (fun B b a e => (rule_batches (k := k) h.laid msg B b a e).2.1) (hU a ha) C C' Z H ν key n).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, div_eq_mul_inv]; norm_num
/-- A union bound for two events. -/
theorem mean_or {α : Type} {law : PMF α} {P A B : α → Prop} {a b : ℝ} (h : ∀ r ∈ law.support, P r → A r ∨ B r) (hA : mean law (fun r => ind (A r)) ≤ .ofReal a)
    (hB : mean law (fun r => ind (B r)) ≤ .ofReal b) (ha : 0 ≤ a) (hb : 0 ≤ b) : mean law (fun r => ind (P r)) ≤ .ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add ..).trans_le (add_le_add hA hB))
  by_cases e : P r
  · rw [ind_pos e]
    rcases h r hr e with e | e <;> rw [ind_pos e]
    exacts [le_self_add, le_add_self]
  · rw [ind_neg e]; exact zero_le

/-- The books hold one event. It ended a batch and named `j` alone, and nobody is late. -/
def NamedInBatch (j : p.Party) (B : Books p) : Prop := B.events = 1 ∧ B.named = {j} ∧ B.late = ∅ ∧ ∃ b e, (b, .inl e) ∈ B.batches ∧ e.all = {j}
/-- The chances, where a first batch with no event has audited one of the attempts `U`. -/
theorem named_in_batch (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine {j} C' (bits 256)) (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted c) (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c) (t : Twist X) {U : Finset ℕ}
    (hU : ∀ a ∈ U, a ∈ X.attempts (fresh X {})) (first : X.crew (fresh X {}) = univ → ∀ g u x w, Begins {j} key g t Q (fresh X {}) 1 u →
      Runs {j} C' Q key g _ (prepare key.1.2 (fresh X {}) 1).run u (.ok x) w → ∃ a ∈ U, a ∉ x.map (·.attempt)) :
    let law := ends {j} (cheat {j} key.pub t) C' Q H (fun _ => pure 0) key (rule X k msg) 3
    mean law (fun r => ind (¬ NamedInBatch j r.1.1)) ≤ .ofReal (bits 61 + #U / 36) ∧
      mean law (fun r => ind (¬ (NamedInBatch j r.1.1 ∧ SignedBy {j} H key r.1.1))) ≤ .ofReal (bits 61 + #U / 36 + (1 / 36 + 0.44)) := by
  intro law
  have hT : p.T₂ ≤ 25 := by
    have a := card_le_univ (p.narrow 0 0); have b := h.ok.holders.1
    rw [(h.ok.profile.panels 0).2, Fintype.card_fin] at a; omega
  set b₀ := fresh X ({} : Books p)
  set b := second X {j} b₀
  have rare := cheat_rare (Q := Q) (k := k) (msg := msg) (key := key) (H := H) h hf fine t (n := 3) (by norm_num) (fun _ => pure 0)
    (fun r => Firm.Sound {j} (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2 ∧ ((∃ a ∈ U, Audited b₀ a r.1.1) ∨ ∃ e B₂, e.all = {j} ∧
      Turned X Q (rule X k msg) (({} : Books p).afterBatch X b₀ (.error e)) B₂ ∧ Turned X Q (rule X k msg) B₂ r.1.1)) fun g B u y _ run sound _ => by
    obtain ⟨crew, v, r, w, i, h1, -, inv, h2⟩ := first_batch h fine (zero_key hs) (by omega) run
    obtain ⟨B₂, _, t₁, h3⟩ := turn_any h.laid h2
    obtain ⟨_, _, t₂, rfl, -⟩ := turn_any h.laid h3
    refine ⟨sound, ?_⟩
    rcases r with e | x
    · obtain ⟨ne, sub⟩ := inv.failed _ e List.mem_cons_self
      exact .inr ⟨e, B₂, (subset_singleton_iff.1 (sub.trans inter_subset_right)).resolve_left ne.ne_empty, t₁, t₂⟩
    · exact .inl ((first crew g v x w i h1).imp fun a ha => ⟨ha.1, x, t₂.keeps (t₁.keeps List.mem_cons_self), ha.2⟩)
  have pos := (Honest.bits_pos 61).le
  have ends' (r) (hr' : r ∈ law.support) (sound : Firm.Sound {j} (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2) {e B₂} (all : e.all = {j})
      (t₁ : Turned X Q (rule X k msg) (({} : Books p).afterBatch X b₀ (.error e)) B₂) (t₂ : Turned X Q (rule X k msg) B₂ r.1.1) : NamedInBatch j r.1.1 ∧ _ :=
    have z := sound_after h fine hr hT hA hs hQ k1 k5 adm hc sound all t₁ t₂ (ends_calm h.ok _ C' _ Q H _ 3 r hr')
    have late : r.1.1.late = ∅ := (never_late C' Q H _ key _ 3 r hr').eq_bot_of_le (subset_union_right.trans z.1.2.subset)
    ⟨⟨z.1.1, by simpa [late] using z.1.2, late, b₀, e, t₂.keeps (t₁.keeps List.mem_cons_self), all⟩, z.2⟩
  have one := audits_le (C := {j}) (C' := C') (Q := Q) (k := k) (msg := msg) (key := key) (H := H) h (cheat {j} key.pub t) hU (fun _ => pure 0) 3
  have bad := mean_or (P := fun r => ¬ (Firm.Sound {j} (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2 ∧ ∃ e B₂, e.all = {j} ∧
      Turned X Q (rule X k msg) (({} : Books p).afterBatch X b₀ (.error e)) B₂ ∧ Turned X Q (rule X k msg) B₂ r.1.1))
    (fun r _ n => by_contra fun m => by rw [not_or, not_not] at m; exact n ⟨m.1.1, m.1.2.resolve_left m.2⟩) rare one pos (by positivity)
  refine ⟨(mean_ind_mono _ fun r hr' n ⟨s, _, _, a, t₁, t₂⟩ => n (ends' r hr' s a t₁ t₂).1).trans bad, mean_or (fun r hr' n => ?_) bad
    (mean_or (fun _ _ => id) ((audits_le (U := {36 * b}) (b := b) h _ (by simp [h.laid.attempts]) _ 3).trans (by simp))
      (refuses_le h hs (hc {} ▸ fit_sampleInBall _ (hc {} ▸ adm)) t b _ 3) (by norm_num) (by norm_num)) (by positivity) (by norm_num)⟩
  refine or_iff_not_imp_left.2 fun m => ?_
  obtain ⟨s, _, _, a, t₁, t₂⟩ := not_not.1 m
  obtain ⟨z, e | e | e⟩ := ends' r hr' s a t₁ t₂
  exacts [(n ⟨z, e⟩).elim, .inl ⟨_, mem_singleton_self _, e⟩, .inr e]

/-- The number of indices under 36 whose panel of `T` among `N` holders leaves out the holder `j`. -/
def leftOut (N T j : ℕ) : ℕ := ((List.range 36).filter fun y => (List.range T).all fun k => j != (y + k) % N).length
/-- Among all holders the rank is the number. -/
theorem rank_univ (j : p.Party) : rank univ j = j.val := by rw [rank, ← Fin.card_Iio]; congr; ext; simp
/-- In a batch of all holders, this number bounds the attempts of which `j` is no member. -/
theorem card_outside (h : Met p d X) {b : Name} (crew : X.crew b = univ) (j : p.Party) : #{a ∈ (X.attempts b).toFinset | j ∉ members a} ≤ leftOut p.N p.T₂ j := by
  rw [leftOut, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_le_card_of_injOn (· % 36) (fun a ha => ?_) fun a ha a' ha' e => ?_
  · simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at ha
    simp only [List.coe_toFinset, List.mem_filter, List.mem_range, List.all_eq_true, bne_iff_ne, Set.mem_ofPred_eq]
    refine ⟨Nat.mod_lt _ (by norm_num), fun i hi e => ha.2 (mem_union_right _ ?_)⟩
    rw [(h.laid.panels a 0 0).2, makers, (Sound.Batch.batch_attempt h.ok).1 ha.1, crew]
    exact mem_filter.2 ⟨mem_univ _, i, hi, by rw [rank_univ, card_univ, Fintype.card_fin]; exact e⟩
  · simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq, h.laid.attempts, List.mem_range'_1] at ha ha' e
    rw [← Nat.div_add_mod a 36, ← Nat.div_add_mod a' 36, e, Nat.div_eq_of_lt_le (k := b) (by omega) (by omega), Nat.div_eq_of_lt_le (m := a') (k := b) (by omega) (by omega)]

/-- **A Commit that differs from its leaf is named, and the others sign.** Take a setting that meets `Met` with `f ≤ 8` and 11 or more digits, a cap of 72 or more attempts, lists of
3 to 15 positions, the zero key and matrix, zero noise, and a function for `H` with one admitted challenge at `w₁ = 0`. Let one cheater add a value other than zero to its
Commits, and let it be left out of at most 34 panels. After three steps of the rule it is named in a batch, but for a chance of `2^-61`. With a chance of at least 0.53 the
other holders have also signed a list. -/
theorem false_commit_named (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine {j} C' (bits 256)) (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted c) (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c)
    {t : Twist X} (ht : t.commit ≠ 0) (few : leftOut p.N p.T₂ j ≤ 34) : let law := ends {j} (cheat {j} key.pub t) C' Q H (fun _ => pure 0) key (rule X k msg) 3
    law.toOuterMeasure {r | ¬ NamedInBatch j r.1.1} ≤ .ofReal (bits 61) ∧ .ofReal 0.53 ≤ law.toOuterMeasure {r | NamedInBatch j r.1.1 ∧ SignedBy {j} H key r.1.1} := by
  obtain ⟨a, b⟩ := named_in_batch (U := ∅) h hf hr fine hQ k1 k5 hA hs adm hc t nofun fun crew g u x w i run => by
    obtain ⟨K, sub, one, xs⟩ := prepare_gave h.laid i.size run
    have out := batchCommit_of staysZero p X _ C' Q _ key g t fine ht _ _ u _ w i run x rfl
    have : (X.attempts (fresh X {})).toFinset \ K ⊆ {a ∈ (X.attempts (fresh X {})).toFinset | j ∉ members a} := fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (xs ▸ List.mem_filter.2 ⟨List.mem_toFinset.1 (mem_sdiff.1 ha).1, decide_eq_true (mem_sdiff.1 ha).2⟩)
      exact mem_filter.2 ⟨(mem_sdiff.1 ha).1, disjoint_singleton_right.1 (out y hy)⟩
    have := (card_le_card this).trans (card_outside h crew j)
    rw [card_sdiff_of_subset sub, (h.laid.apart _).2, one] at this
    omega
  have tiny : bits 61 ≤ 1 / 2 ^ 20 := Honest.bits_le (by norm_num)
  have pos := (Honest.bits_pos 61).le
  exact ⟨by rw [← mean_ind]; simpa using a, chance_of_fails b (by positivity) (by norm_num) (by norm_num at tiny ⊢; linarith)⟩
/-- **A false opening of an audited attempt is named, and the others sign.** In the same setting, let one cheater add a value other than zero to the term keys that it shows in
(A1), and let it be left out of at most `u ≤ 19` of the 36 panels. It is named in a batch but for a chance of `u/36 + 2^-61`, which holds the chance that it is no member of the
audited attempt. With a chance of at least `0.53 - u/36` the other holders have also signed a list. -/
theorem false_keys_named (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine {j} C' (bits 256)) (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted c) (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c)
    {t : Twist X} (ht : t.keys ≠ 0) {u : ℕ} (few : leftOut p.N p.T₂ j ≤ u) (hu : u ≤ 19) :
    let law := ends {j} (cheat {j} key.pub t) C' Q H (fun _ => pure 0) key (rule X k msg) 3
    law.toOuterMeasure {r | ¬ NamedInBatch j r.1.1} ≤ .ofReal (u / 36 + bits 61) ∧
      .ofReal (0.53 - u / 36) ≤ law.toOuterMeasure {r | NamedInBatch j r.1.1 ∧ SignedBy {j} H key r.1.1} := by
  have hT : p.T ≤ #({} : Books p).active := enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp)
  have crew : X.crew (fresh X {}) = univ := (fresh_mem h.laid hT).2.trans (by simp [Books.active])
  obtain ⟨a, b⟩ := named_in_batch (U := {a ∈ (X.attempts (fresh X {})).toFinset | j ∉ members a}) h hf hr fine hQ k1 k5 hA hs adm hc t
    (fun a ha => List.mem_toFinset.1 (mem_filter.1 ha).1) fun _ g u x w i run => by
    obtain ⟨K, sub, one, xs⟩ := prepare_gave h.laid i.size run
    obtain ⟨a, rfl⟩ := card_eq_one.1 one
    have m := sub (mem_singleton_self a)
    have n : a ∉ x.map (·.attempt) := fun e => by rw [xs] at e; simp at e
    exact ⟨a, mem_filter.2 ⟨m, disjoint_singleton_right.1 (batchKeys_of staysZero p X _ C' Q _ key g t fine ht _ _ u _ w i run x rfl a (List.mem_toFinset.1 m) n)⟩, n⟩
  have le : (#{a ∈ (X.attempts (fresh X {})).toFinset | j ∉ members a} : ℝ) ≤ u := by exact_mod_cast (card_outside h crew j).trans few
  have hu : (u : ℝ) ≤ 19 := by exact_mod_cast hu
  have tiny : bits 61 ≤ 1 / 2 ^ 20 := Honest.bits_le (by norm_num)
  have pos := (Honest.bits_pos 61).le
  exact ⟨by rw [← mean_ind]; exact a.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    chance_of_fails b (by positivity) (by linarith) (by norm_num at tiny ⊢; linarith)⟩

end RobustTables.Witness.Names
