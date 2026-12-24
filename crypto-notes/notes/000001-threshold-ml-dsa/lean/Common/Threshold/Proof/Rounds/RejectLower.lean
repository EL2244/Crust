import Common.Threshold.Proof.Rounds.RejectBeside
/-! # Signers with rejection: the sessions sign, and the controls lose -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {pub : G × (Fin N → G)} {P C : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}
  {l : List (Record (scheme Φ bad ex))} {z : Place (scheme Φ bad ex)} {held : Fin N → Option (Store F G N)} {rule}
local notation "𝕂" => coordinator Φ bad ex K name
local notation "𝕄" => model Φ bad ex s rule

theorem model_free : ∀ w i run x, run.unpair.1 = s → (𝕄).allows w i run x := fun _ _ _ _ => .inl
theorem Calm.safe (h : Calm C pub l held z) (e : z.2.2.log.pub = pub) (hC : #C < Φ.T) {m} :
    (Task.sign (Φ.holding pub.1) P m).Safe 𝕄 z.2.2.log := by
  have few : ∀ X : Finset (Fin N), (∀ c ∈ X, z.2.2.log.Corrupt c) → (𝕄).tolerates (Φ.holding pub.1).com X := fun X q => by
    have : #X ≤ #C := card_le_card fun c hc => (h.corrupt c).1 (q c hc)
    exact ⟨this.trans_lt hC, this.trans (Nat.le_sub_one_of_lt hC)⟩
  have no : ∀ i run a b c, ¬ z.2.2.log.Started i run (.reshare a b c) := fun i run a b c q => by
    obtain ⟨_, e⟩ := h.signs _ _ _ q; cases e
  refine ⟨injective_id, nofun, ?_⟩
  rintro _ ⟨⟩
  refine ⟨few _ fun c hc => not_not.1 fun q => (@mem_filter _ _ (_) _ _).1 hc |>.2 (clean_iff.2 q), ⟨_, rfl, .inl (by rw [e]), fun h' q => ?_⟩,
    fun i run a b c q => absurd q (no _ _ _ _ _)⟩
  obtain rfl : h' = Φ.holding pub.1 := by
    cases q with
    | first => rfl
    | next _ a => obtain ⟨_, _, _, _, _, _, a⟩ := a; exact absurd a (no _ _ _ _ _)
  exact few _ fun c hc => not_not.1 fun q => (@mem_filter _ _ (_) _ _).1 hc |>.2 ⟨⟨c, rfl, trivial⟩, fun ⟨_, a, b⟩ => q (a ▸ b.1)⟩
theorem Calm.authentic (h : Calm C pub l held z) {t v} : Authentic z.2.2.log (closing t l v z) := fun f hf hc =>
  .inl (h.kept f hf fun q => clean_iff.1 hc ((h.corrupt _).2 q))
variable (K name s C) in
/-- What holds between sessions beside cheaters that run the code of the corrupt parties. -/
def Still (k : ℕ) (b : (G × (Fin N → G)) × (Fin N → Option (Store F G N)) × List (Fin N)) (u : Mail (scheme Φ bad ex))
    (l : List (Record (scheme Φ bad ex))) (c : Config (scheme Φ bad ex)) : Prop :=
  Rest K name s k u l c ∧ b.1 = c.log.pub ∧ Calm C c.log.pub l b.2.1 (u, [], c)
theorem Still.start {inst : ∀ i, Decidable (i ∈ C)} : ∀ r ∈ (fixed (V := fun _ => F) g (scheme Φ bad ex).setup).support,
    Still K name s C 0 (r.1, fun i => @ite _ (i ∈ C) (inst i) (some (r.2.1 i)) none, []) (fun _ => none) [] (Rounds.start C r) := by
  intro r hr
  have h := Rest.start (K := K) (name := name) (s := s) C r hr
  have cor : ∀ i, (Rounds.start C r).log.Corrupt i ↔ i ∈ C := fun i => by simp [Log.Corrupt]
  refine ⟨h, rfl, fun i => ?_, cor, fun i => ?_, nofun, fun i run y ⟨o, n, q⟩ => by simp at q, rfl⟩
  · rw [cor]; by_cases q : i ∈ C <;> simp [q]
  · have : virt (fun i => @ite _ (i ∈ C) (inst i) (some (r.2.1 i)) none) (Rounds.start C r) i = r.2.1 i := by
      by_cases q : i ∈ C <;> simp [virt, q]
    exact this ▸ h.2.1.keys.2 i
theorem Still.close {b b' u c t v k'} (h : Still K name s C k b u l c) (i : Inv K name s l c.log.pub k' z)
    (seat : Seat c.log.pub C l t b' z) (e : v.key = none) : Still K name s C k' b' z.1 (closing t l v z) z.2.2 := by
  refine ⟨h.1.close i e, seat.1.trans i.keys.1.symm, ?_⟩
  rw [i.keys.1]
  exact ⟨seat.2.2.held_iff, seat.2.2.corrupt, seat.2.2.keys, seat.2.2.kept, seat.2.2.signs, seat.2.2.mail⟩
theorem lead_eq {m} (hT : Φ.T ≤ #P) : (𝕂).lead pub s (.sign (Φ.holding pub.1) P m) k =
    attempts Φ bad ex name pub s (request Φ pub P m) K k [] := by
  dsimp only
  rw [if_neg (not_not.2 rfl), if_neg (not_lt.2 hT)]
/-- The loop beside obedient cheaters. -/
theorem attempts_beside {next} (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hT : Φ.T = #r.signers)
    {φ} {e : ℝ≥0∞} {W : ℕ → ℝ≥0∞}
    (fine : ∀ v k b z, Inv K name s l pub k z → Seat pub C l (.sign r.share P r.msg) b z → v.found = [] → Fine g pub r v z → φ (v, k) b z ≤ e)
    (last : ∀ past k b z, Inv K name s l pub k z → Seat pub C l (.sign r.share P r.msg) b z → Past r past → past.length = K →
      φ ({ found := guilty (name past) }, k) b z ≤ W 0)
    (step : ∀ a, .ofReal ((1 - rate bad) ^ Φ.T) * e + .ofReal (1 - (1 - rate bad) ^ Φ.T) * W a ≤ W (a + 1))
    (a k past b z) (h : Inv K name s l pub k z) (seat : Seat pub C l (.sign r.share P r.msg) b z) (pa : Past r past) (len : past.length + a = K) :
    beside g 𝕂 𝕄 (.sign r.share P r.msg) l (obedient s next) (attempts Φ bad ex name pub s r a k past) b z φ ≤ W a := by
  induction a generalizing k past b z with
  | zero => exact last past k b z h seat pa len
  | succ a ih =>
    refine (beside_bind (attempt Φ bad ex pub r _) _ _ _ _).le.trans (le_trans ?_ (step a))
    rw [hT]
    exact attempt_beside model_free hp hr hP hT.le h seat (fun v b z i q w f => fine v _ b z i q w f)
      fun out b z i q w => ih _ _ _ _ i q (List.forall_mem_cons.2 ⟨w, pa⟩) (by simp; omega)
theorem weights (T : ℕ) : ENNReal.ofReal ((1 - rate bad) ^ T) + .ofReal (1 - (1 - rate bad) ^ T) = 1 := by
  rw [← ENNReal.ofReal_add (pow_nonneg (sub_nonneg.2 rate_mem.2) _) (rejected_nonneg T)]; simp
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem sure_zero {p : Prog (Hash F G N) (fun _ => F) Prop} (h : Sure g p) : mean (fixed g p) (fun a => ind (¬ a)) = 0 :=
  (mean_ind_eq_zero _ _).2 fun a ha => not_not.2 (h a ha)
theorem pick_eq {next} {b u c past y} (hy : y ∈ (guarded g 𝕂 s 𝕄 past ((obedient (S := scheme Φ bad ex) s next).pick l b) u c).support) :
    y = (((next b.1 l, b.1, b.2.1, (next b.1 l).parties.toList), u), c) := (guarded_pure _ _ _).1 hy
/-- A session beside obedient cheaters. -/
theorem session_beside {msg b u c} (h : Still K name s C k b u l c) (hT : Φ.T ≤ #P) {e : ℝ≥0∞} {W : ℕ → ℝ≥0∞}
    {φ : Task (types F G N) → Verdict (types F G N) × ℕ →
      (G × (Fin N → G)) × (Fin N → Option (Store F G N)) × List (Fin N) → Place (scheme Φ bad ex) → ℝ≥0∞}
    (fine : ∀ v k b z, Inv K name s l c.log.pub k z → Seat c.log.pub C l (signing Φ bad ex P msg c.log.pub l) b z → v.found = [] →
      Fine g c.log.pub (request Φ c.log.pub P (msg c.log.pub l)) v z → φ (signing Φ bad ex P msg c.log.pub l) (v, k) b z ≤ e)
    (last : ∀ past k b z, Inv K name s l c.log.pub k z → Seat c.log.pub C l (signing Φ bad ex P msg c.log.pub l) b z →
      Past (request Φ c.log.pub P (msg c.log.pub l)) past → past.length = K →
      φ (signing Φ bad ex P msg c.log.pub l) ({ found := guilty (name past) }, k) b z ≤ W 0)
    (step : ∀ a, .ofReal ((1 - rate bad) ^ Φ.T) * e + .ofReal (1 - (1 - rate bad) ^ Φ.T) * W a ≤ W (a + 1)) {past y}
    (hy : y ∈ (guarded g 𝕂 s 𝕄 past ((obedient (S := scheme Φ bad ex) s (signing Φ bad ex P msg)).pick l b) u c).support) :
    beside g 𝕂 𝕄 y.1.1.1 l (obedient s (signing Φ bad ex P msg)) ((𝕂).lead c.log.pub s y.1.1.1 k) y.1.1.2 (y.1.2, [], y.2)
      (φ y.1.1.1) ≤ W K := by
  obtain rfl := pick_eq hy
  obtain ⟨p, held, t⟩ := b
  obtain rfl : p = c.log.pub := h.2.1
  have := attempts_beside (rule := rule) (next := signing Φ bad ex P msg) (r := request Φ c.log.pub P (msg c.log.pub l)) h.1.1 rfl request_sub
    (request_card hT).symm fine last step K k [] (c.log.pub, held, _) (u, [], c) h.1.2.1 ⟨rfl, rfl, h.2.2⟩ nofun (by simp)
  rw [← lead_eq hT] at this
  exact this

theorem serves : Serves := by
  intro F G _ _ _ _ N Φ bad ex K name rule s msg C n hC hN L M
  refine (fixedAndRandom_ge _ fun g => ?_)
  have p0 := rejected_nonneg (bad := bad) Φ.T
  let ε : ℝ≥0∞ := .ofReal (1 - (1 - rate bad) ^ Φ.T) ^ K
  let Ok (j k b u l c) : Prop := Still K name s C k b u l c ∧ (∀ q ∈ l, q.verdict.found = []) ∧ (j = 0 → Sure g (L.served M {} s l c))
  refine le_trans (le_of_eq ?_) (adv_ge (g := g) (obedient s (signing Φ bad ex univ msg)) C (n + 1) (L.served M {}) (ε := (n + 1 : ℕ) * ε)
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (fun j k b u l c => j * ε + if Ok j k b u l c then 0 else 1) (fun r hr => ?_) (fun k b u l c => ?_) fun j k b u l c y hy => ?_)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal p0, allRejected, Nat.cast_add, Nat.cast_one]
  · rw [if_pos ⟨Still.start r hr, nofun, nofun⟩, add_zero]
  · split_ifs with h
    · exact (sure_zero (h.2.2 rfl)).le.trans zero_le
    · exact (mean_ind_le_one _ _).trans le_add_self
  · split_ifs with h
    swap
    · refine beside_le_const _ _ _ fun _ _ _ => add_le_add (by gcongr; omega) ?_
      split_ifs <;> simp
    have hU : Φ.T ≤ #(univ : Finset (Fin N)) := by simpa using hN
    refine (session_beside (e := j * ε) (W := fun a => j * ε + .ofReal (1 - (1 - rate bad) ^ Φ.T) ^ a)
      (φ := fun t x b z => j * ε + if Ok j x.2 b z.1 (closing t l x.1 z) z.2.2 then 0 else 1) h.1 hU
      (fun v k' b z i seat e f => ?_) (fun _ _ _ _ _ _ _ _ => ?_) (fun a => ?_) hy).trans ?_
    · have nf : ∀ q ∈ closing (.sign (Φ.holding c.log.pub.1) univ (msg c.log.pub l)) l v z, q.verdict.found = [] :=
        List.forall_mem_cons.2 ⟨e, h.2.1⟩
      refine ((congrArg (_ + ·) (if_pos ⟨h.1.close i seat f.1, nf, fun _ => goal_sure (seat.2.2.safe i.keys.1 hC)
        (fun _ => seat.2.2.authentic) fun d hd x hx => ?_⟩)).trans (add_zero _)).le
      obtain rfl : x = _ := (PMF.mem_support_pure_iff _ _).1 hx
      refine ⟨fun _ _ _ x => x.elim, ⟨by rintro _ ⟨⟩; exact subset_rfl, nofun, trivial⟩,
        ⟨by rintro _ ⟨⟩; exact hU.trans (card_le_card fun c hc => (@mem_filter _ _ (_) _ _).2 ⟨hc, trivial⟩), nofun⟩, f.done e d hd, ⟨_, _, rfl⟩, nf,
        fun d _ => ⟨⟨d, rfl, trivial⟩, fun q => ⟨q, ?_, fun w => w.2⟩⟩⟩
      rintro _ ⟨⟩ _
      exact (holds_iff h.1.1.2.2).2 (by rw [i.keys.1])
    · refine add_le_add le_rfl ?_
      split_ifs <;> simp
    · rw [mul_add, ← add_assoc, ← add_mul, weights, one_mul, pow_succ']
    · rw [add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
theorem frames_fixed {rule msg n} (hT : 0 < Φ.T) (hP : Φ.T ≤ #P) (g) : 1 - (1 - rate bad) ^ Φ.T ≤
    (coordinator Φ bad false 1 (often 1)).adv (obedient s (signing Φ bad false P msg)) (model Φ bad false s rule) (.fixed g) ∅ (n + 1)
      ((coordinator Φ bad false 1 (often 1)).framed (model Φ bad false s rule) 1) := by
  set L := coordinator Φ bad false 1 (often 1)
  set M := model Φ bad false s rule
  have r0 : 0 ≤ 1 - rate bad := sub_nonneg.2 rate_mem.2
  let q : ℝ≥0∞ := .ofReal ((1 - rate bad) ^ Φ.T)
  have q1 : q ≤ 1 := le_self_add.trans (weights (bad := bad) Φ.T).le
  let V (j k : ℕ) (b : (G × (Fin N → G)) × (Fin N → Option (Store F G N)) × List (Fin N)) (u : Mail (scheme Φ bad false))
      (l : List (Record (scheme Φ bad false))) (c : Config (scheme Φ bad false)) : ℝ≥0∞ :=
    if j = 0 then (if Sure g (L.framed M 1 s l c) then 0 else 1) else if Still 1 (often 1) s ∅ k b u l c then q else 1
  have V1 : ∀ j k b u l c, V j k b u l c ≤ 1 := fun j k b u l c => by
    simp only [V]; split_ifs <;> simp [q1]
  refine le_trans (le_of_eq ?_) (adv_ge (g := g) (K := L) (M := M) (obedient s (signing Φ bad false P msg)) ∅ (n + 1) (L.framed M 1) (ε := q)
    ENNReal.ofReal_ne_top V (fun r hr => ?_) (fun k b u l c => ?_) fun j k b u l c y hy => ?_)
  · rw [ENNReal.toReal_ofReal (pow_nonneg r0 _)]
  · exact ((if_neg n.succ_ne_zero).trans (if_pos (Still.start r hr))).le
  · refine le_trans ?_ (if_pos rfl).ge
    split_ifs with h
    exacts [(sure_zero h).le, mean_ind_le_one _ _]
  · refine le_trans ?_ (if_neg j.succ_ne_zero).ge
    split_ifs with h
    swap; · exact beside_le_const _ _ _ fun _ _ _ => V1 ..
    cases j with
    | zero =>
      refine (session_beside (e := 1) (W := fun a => if a = 0 then 0 else if a = 1 then q else 1)
        (φ := fun t x b z => V 0 x.2 b z.1 (closing t l x.1 z) z.2.2) h hP (fun _ _ _ _ _ _ _ _ => V1 ..)
        (fun past k' b z i seat pa len => ?_) (fun a => ?_) hy).trans (by simp)
      · refine ((if_pos rfl).trans (if_pos (goal_sure (seat.2.2.safe i.keys.1 (by simpa using hT)) (fun _ => seat.2.2.authentic)
          fun d _ x hx => ?_))).le
        obtain rfl : x = _ := (PMF.mem_support_pure_iff _ _).1 hx
        obtain ⟨d, hd⟩ := often_nonempty (m := 1) pa (by simp [len])
        refine ⟨_, mem_guilty.2 ⟨d, hd, rfl⟩, fun ⟨_, _, d', _, w⟩ => ?_⟩
        exact w.elim (fun w => w (clean_iff.2 fun y => by simpa using (seat.2.2.corrupt _).1 y)) fun w => nomatch w.1
      · cases a with
        | zero => simp [q]
        | succ a =>
          refine (add_le_add le_rfl (mul_le_of_le_one_right' (by split_ifs <;> simp [q1]))).trans ?_
          rw [mul_one, weights]; simp
    | succ j =>
      exact session_beside (e := q) (W := fun _ => q) (φ := fun t x b z => V (j + 1) x.2 b z.1 (closing t l x.1 z) z.2.2) h hP
        (fun v k' b z i seat _ f => ((if_neg j.succ_ne_zero).trans (if_pos (h.close i seat f.1))).le)
        (fun past k' b z i seat _ _ => ((if_neg j.succ_ne_zero).trans (if_pos (h.close i seat rfl))).le)
        (fun a => by rw [← add_mul, weights, one_mul]) hy
theorem first_rejection_frames : FirstRejectionFrames := by
  intro F G _ _ _ _ N Φ bad rule s P msg n hT hP L M
  unfold allRejected
  rw [pow_one]
  refine ⟨?_, fixedAndRandom_ge _ (frames_fixed hT hP)⟩
  have := pow_le_of_le_one (sub_nonneg.2 (rate_mem (bad := bad)).2) (sub_le_self _ rate_mem.1) hT.ne'
  linarith

/-! ## One signer that always rejects -/
section
variable {j : Fin N} {a₀ : F} {e₀ : Option F}
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem turned_facts (o : Fin N → Option (Reply F G)) : (∀ c ∉ ({j} : Finset (Fin N)), turned j e₀ o c = o c) ∧
    (∀ c, (o c).isSome → (turned j e₀ o c).isSome) ∧ ∀ c D U, o c = some (.token D U) → turned j e₀ o c = some (.token D U) := by
  refine ⟨fun c hc => update_of_ne (by simpa using hc) _ _, fun c h => ?_, fun c D U h => ?_⟩ <;> by_cases e : c = j
  all_goals first | (subst e; simp [turned, h]) | simp [turned, update_of_ne e, h]
theorem attempt_refused {msg} (acc : ex → Φ.b = 0 ∧ a₀ ∈ bad) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hj : j ∈ r.signers) (h : Inv K name s l pub k z) {b}
    (seat : Seat pub {j} l (.sign r.share P r.msg) b z) :
    Runs g (coordinator Φ bad ex K name) (model Φ bad ex s rule) (.sign r.share P r.msg) l (refuser Φ bad ex j a₀ s P msg)
      (attempt Φ bad ex pub r (Nat.pair s k)) b z fun x b z => Seat pub {j} l (.sign r.share P r.msg) b z ∧ ∃ out, x = .inr out := by
  obtain ⟨p, held, t⟩ := b
  obtain ⟨e, rfl, calm⟩ : p = pub ∧ t = _ ∧ Calm {j} pub l held z := seat
  subst p
  have second : ∀ {n : Fin N → (F × F) × F} (D : Fin N → (G × G) × G) z held, Inv K name s l pub (k + 1) z → Calm {j} pub l held z →
      (∀ c ∈ r.signers, (virt held z.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2)) →
      (∀ c ∈ r.signers, D c = (Φ.token (n c).1, (n c).2 • Φ.b)) →
      Runs g (coordinator Φ bad ex K name) (model Φ bad ex s rule) (.sign r.share P r.msg) l (refuser Φ bad ex j a₀ s P msg)
        (tail Φ bad ex pub r D (Nat.pair s k)) (pub, held, (Task.sign r.share P r.msg).parties.toList) z
        fun x b z => Seat pub {j} l (.sign r.share P r.msg) b z ∧ ∃ out, x = .inr out := by
    intro n D z held i calm slot eD v _ y hy
    obtain ⟨a, ha, rfl⟩ := (guarded_map _ _ _ _).1 hy
    have ee : (sent 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) z.2.1 j).bind
        (fun x => x.2.getRight?.map fun v => a₀ - v.2 j) = some (a₀ - v j) := by rw [sent_second hj hP]; rfl
    generalize hE : Option.bind _ _ = e₀ at ee
    obtain ⟨b₂, calm₂, each'⟩ := second_round model_free hP i calm slot eD ha (turned_facts (j := j) (e₀ := e₀) a.1.1.1).1
      (turned_facts a.1.1.1).2.1
    subst hE
    refine (runs_bind ((challenge _).via fun x => call (Act.oracle x)) _ _ _ _).2 (runs_oracles _ _ _ _ fun x hx => ?_)
    obtain rfl := chal_eq g _ x hx
    refine ⟨⟨congrArg (·.1) b₂, congrArg (·.2.2) b₂, calm₂⟩, ?_⟩
    rw [ee] at each'
    have at_j : Excused Φ bad ex (D j).2 (v j) (turned j (some (a₀ - v j)) a.1.1.1 j) := by
      by_cases q : Rej (a.1.1.1 j)
      · have w := (each' j hj).2.2.1 q
        obtain ⟨x, e, q⟩ := q
        rw [Option.mem_def.1 e] at w
        cases x <;> first | exact q.elim | simpa [turned, Option.mem_def.1 e] using w
      · obtain ⟨x, e, -⟩ := (each' j hj).2.2.2 q
        simp only [turned, e, update_self, Option.map_some, Excused]
        exact fun w => ⟨_, rfl, by rw [eD j hj, (acc w).1, smul_zero, smul_zero], by rw [sub_add_cancel]; exact (acc w).2⟩
    have key : ∀ o : Fin N → Option (Reply F G), (∀ c ∈ r.signers, o c = turned j (some (a₀ - v j)) a.1.1.1 c) → ∃ out, outcome Φ bad ex pub
        { r with aux := fun c => (D c).1 } (fun c => (D c).2) v o (chal g { r with aux := fun c => (D c).1 }) = .inr out := by
      refine fun o ho => ⟨_, (outcome_calm fun c hc => ?_).trans (if_neg (Finset.nonempty_iff_ne_empty.1 ⟨j, mem_filter.2 ⟨hj, ?_⟩⟩))⟩
      · rw [ho c hc]
        by_cases e : c = j
        · exact .inl (e ▸ at_j)
        · rw [(turned_facts a.1.1.1).1 c (by simpa using e)]
          exact (Classical.em (Rej (a.1.1.1 c))).imp (each' c hc).2.2.1 (each' c hc).2.2.2
      · rw [ho j hj]; exact at_j
    exact key _ fun c hc => by rw [← (each' c hc).1, ← ee]; rfl
  refine (runs_bind (round Φ bad ex r.signers _ _) _ _ _ _).2 fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := (guarded_map _ _ _ _).1 hy
  obtain ⟨b₁, I₁, calm₁, n, first⟩ := first_round model_free hr hP h calm ha (turned_facts (j := j) a.1.1.1).1 (turned_facts a.1.1.1).2.1
    (turned_facts a.1.1.1).2.2
  have key : ∀ (o : Fin N → Option (Reply F G)) b z₁ held₁, b = (pub, held₁, (Task.sign r.share P r.msg).parties.toList) →
      Inv K name s l pub (k + 1) z₁ → Calm {j} pub l held₁ z₁ → (∀ c ∈ r.signers, o c = some (Reply.token (Φ.token (n c).1) ((n c).2 • Φ.b)) ∧
        (virt held₁ z₁.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2)) →
      Runs g (coordinator Φ bad ex K name) (model Φ bad ex s rule) (.sign r.share P r.msg) l (refuser Φ bad ex j a₀ s P msg)
        (if ∃ c ∈ r.signers, tokenOf (o c) = none then pure (.inl { found := silent {c ∈ r.signers | tokenOf (o c) = none} })
        else tail Φ bad ex pub r (fun c => (tokenOf (o c)).getD 0) (Nat.pair s k)) b z₁
        fun x b z => Seat pub {j} l (.sign r.share P r.msg) b z ∧ ∃ out, x = .inr out := by
    rintro o _ z₁ held₁ rfl I₁ calm₁ first
    rw [if_neg fun ⟨c, a, q⟩ => by rw [(first c a).1] at q; cases q]
    exact second _ _ _ I₁ calm₁ (fun c hc => (first c hc).2) fun c hc => by rw [(first c hc).1]; rfl
  exact key _ _ _ _ b₁ I₁ calm₁ first
theorem attempts_refused {msg} (acc : ex → Φ.b = 0 ∧ a₀ ∈ bad) (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hT : Φ.T ≤ #r.signers)
    (hj : j ∈ r.signers) (a k past b z) (h : Inv K nobody s l pub k z) (seat : Seat pub {j} l (.sign r.share P r.msg) b z) :
    Runs g (coordinator Φ bad ex K nobody) (model Φ bad ex s rule) (.sign r.share P r.msg) l (refuser Φ bad ex j a₀ s P msg)
      (attempts Φ bad ex nobody pub s r a k past) b z fun x b z => Inv K nobody s l pub x.2 z ∧
        Seat pub {j} l (.sign r.share P r.msg) b z ∧ x.1 = { found := guilty ∅ } := by
  induction a generalizing k past b z with
  | zero => exact ⟨h, seat, rfl⟩
  | succ a ih =>
    refine (runs_bind (attempt Φ bad ex pub r _) _ _ _ _).2 (((attempt_refused acc hr hP hj h seat).and_leads
      (attempt_leads (s := (refuser Φ bad ex j a₀ s P msg).name) model_free hp hr hP hT h)).mono ?_)
    rintro _ b z ⟨⟨q, out, rfl⟩, i, -⟩
    exact ih _ _ _ _ i q
theorem refused_fixed {msg n k} (acc : ex → Φ.b = 0 ∧ a₀ ∈ bad) (hP : #P = Φ.T) (hT : 1 < Φ.T) (hj : j ∈ P) :
    FixedAndRandom fun E => (coordinator Φ bad ex K nobody).adv (refuser Φ bad ex j a₀ s P msg) 𝕄 E {j} (n + 1)
      ((coordinator Φ bad ex K nobody).unexplained 𝕄 {} k) = 1 := by
  let L := coordinator Φ bad ex K nobody
  let M := 𝕄
  refine (fixedAndRandom_ge _ (ε := 0) fun g => (sub_zero _).le.trans (Eq.ge ?_)).imp fun E h =>
    le_antisymm (Env.pr_le_one _ _) ((sub_zero _).ge.trans h)
  refine adv_eq_one (refuser Φ bad ex j a₀ s P msg) {j} (n + 1) (L.unexplained M {} k)
    (fun i m b u l c => Still K nobody s {j} m b u l c ∧ (i = 0 → Sure g (L.unexplained M {} k s l c)))
    (fun r hr => ⟨Still.start r hr, nofun⟩) (fun i m b u l c h y hy => ?_) fun _ _ _ _ _ h => h.2 rfl
  obtain rfl := pick_eq (next := signing Φ bad ex P msg) hy
  obtain ⟨p, held, t⟩ := b
  obtain rfl : p = c.log.pub := h.1.2.1
  have all : (request Φ c.log.pub P (msg c.log.pub l)).signers = P :=
    Finset.eq_of_subset_of_card_le request_sub (by rw [request_card hP.ge, hP])
  have run := attempts_refused (g := g) (rule := rule) (msg := msg) (r := request Φ c.log.pub P (msg c.log.pub l)) acc h.1.1.1 rfl request_sub
    (request_card hP.ge).ge (all.symm ▸ hj) K m [] (c.log.pub, held, _) _ h.1.1.2.1 ⟨rfl, rfl, h.1.2.2⟩
  rw [← lead_eq (K := K) hP.ge] at run
  refine run.mono ?_
  rintro ⟨_, m'⟩ b z ⟨i, seat, rfl⟩
  refine ⟨h.1.close i seat rfl, fun _ => goal_sure (seat.2.2.safe i.keys.1 (by simpa using hT)) (fun _ => seat.2.2.authentic) fun d hd x hx => ?_⟩
  obtain rfl : x = _ := (PMF.mem_support_pure_iff _ _).1 hx
  refine ⟨⟨by rintro _ ⟨⟩; exact subset_univ _, nofun, trivial⟩, ⟨?_, nofun⟩, by simpa [Coordinator.done, signing] using hd, by simp [guilty]⟩
  rintro _ ⟨⟩
  exact hP.ge.trans (card_le_card fun c hc => (@mem_filter _ _ (_) _ _).2 ⟨hc, trivial⟩)
end
theorem nameless_loses : NamelessLoses := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hT hj => refused_fixed nofun hP hT hj
theorem loose_excuses_lose : LooseExcusesLose := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hT hj b a =>
  refused_fixed (fun _ => ⟨b, a⟩) hP hT hj
end Common.Threshold.Rounds.Reject
