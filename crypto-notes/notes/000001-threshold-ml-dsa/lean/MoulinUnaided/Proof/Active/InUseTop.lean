import MoulinUnaided.Proof.Active.InUseOne
import MoulinUnaided.Proof.Active.ChainCalls
/-! # Counts, prices and the layout, by use -/
noncomputable section
namespace MoulinUnaided.InUse
open Classical Function Common Common.Channels Finset
open KeyChain (Plan Context Marks Inner)
open Crossed (Reader Spread Use Outer gate gated net network_eq gate_cases faults terms)
open scoped ENNReal
variable {O K₀ K X Y Z α : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots}

theorem prf_calls [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → π.Id)
    (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) {D : Reader π κ σ O RO Z K Y} (E : Env O RO) {t k r}
    (h : Uses D t) (hk : D.Calls (· matches .inl (.inl _)) k) (hr : D.Calls Sum.isRight r) (m) :
    Crossed.Makes (toOneKey F₀ m (toPrfOfSlots F₀ (Crossed.network party F hashed D))) k (t + 2 * r) ∧
      Crossed.Makes (toOneKey F m (Crossed.toSession party F₀ F hashed D)) k r ∧ Crossed.Makes (toOneKey F m (Crossed.toStored party F₀ hashed D)) k r := by
  have a : Crossed.Asking D k r t := ⟨hk, hr, fun j => h.2.of_le fun y => by rcases y with (_ | (_ | _ | _) | _) | _ <;> first | exact id | exact fun _ => rfl⟩
  have c := Crossed.solvers O K₀ K X Y Z RO π κ σ party F₀ F hashed D E k r t a
  refine ⟨Crossed.one_key _ ⟨c.slots.1.1, fun w => ?_⟩ m, c.session.2 m, c.stored.2 m⟩
  have halves : (gated party D).Calls (Sum.elim (Sum.elim (fun _ => false) Crossed.isHalf) fun _ => false) t :=
    Crossed.gated_calls party (fun _ => rfl) (h.2.of_le fun y => by rcases y with (_ | (_ | _ | _) | _) | _ <;> first | exact id | exact nofun)
  show Prog.Calls _ (Prog.via _ _) _
  rw [network_eq, via_via]
  have l := Crossed.spared_calls F₀ (R := Two RO fun _ : Fin σ.n × Half κ σ (Context π κ σ Z) => K) (o := Sum.isRight) (a := 1)
    (mine := fun s x => .ask (.inr (s, x)) .ret) (dec := fun j c => pure (κ.decaps (w.1 j).2 c)) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => trivial) fun s => (w.2 s).1
  refine (Crossed.via_both (a := 1) (b := 2) (fun y => ?_) halves (Crossed.gated_streams party a)).mono (by omega)
  rcases y with (y | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩
  exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial, trivial, Prog.Calls.bind_le (b := 0) (l ..) (fun _ => trivial) (by simp [Crossed.isHalf]),
    Prog.Calls.bind_le (b := 1 + 0) (l ..) (fun _ => Prog.Calls.bind (b := 0) (l ..) fun _ => trivial) (by simp)]
theorem counted : Counted := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E t k r h hk hr
  refine ⟨fun ek => ?_, prf_calls party F₀ F hashed E h hk hr⟩
  intro B
  have pass {o : Outer π κ σ O Z → Bool} {o₁ : Inner κ σ O Z (Use π κ σ) → Bool} {o₂ : O ⊕ Exchange κ σ (Context π κ σ Z) → Bool} {o₃ m}
      (h₁ : ∀ y T, (gate (RO := RO) (K := K) (Y := Y) party y T).Calls o₁ (1 * (o y).toNat))
      (h₂ : ∀ y, (net (RO := RO) F hashed ek y).Calls o₂ (1 * (o₁ y).toNat)) (h₃ : ∀ y T, (showing (RO := RO) F₀ y T).Calls o₃ (1 * (o₂ y).toNat))
      (hD : D.Calls o m) : B.Calls o₃ m := by
    refine Prog.Calls.map ((Prog.Calls.serve h₃ (m := 1 * (1 * m)) ?_ _).mono (by omega))
    rw [network_eq]
    exact .via h₂ (Prog.Calls.serve h₁ hD _).map
  have read (b x T) {o : Inner κ σ O Z (Use π κ σ) → Bool} (ho : ∀ y, o (.inr y) = false) (m) :
      (gate (RO := RO) (Z := Z) (K := K) (Y := Y) party (.inr (b, x)) T).Calls o m := by
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T b x with e | ⟨_, _, -, -, e⟩ <;> rw [e]
    exacts [trivial, ⟨by simp [ho], fun _ => trivial⟩]
  have half (j c x) (T : Known κ σ) {o} (ho : o (.inr (.inr (j, c))) = false) (m) : (showing (RO := RO) F₀ (.inr (.half j c x)) T).Calls o m := by
    refine Prog.Calls.map ?_
    cases (T.2 (j, c)).or (shownAt T.1 j c)
    exacts [⟨by simp [ho], fun _ => trivial⟩, trivial]
  refine ⟨pass (o₁ := (· matches .inl (.inl _))) (o₂ := Sum.isLeft) (fun y T => ?_) (fun y => ?_) (fun y T => ?_) hk,
    two_mul t ▸ pass (o₁ := (· matches .inl (.inr (.send _)))) (o₂ := (· matches .inr (.send _))) (fun y T => ?_) (fun y => ?_) (fun y T => ?_) (h.1.or h.2),
    Prog.Calls.map (marks_calls (dom := fun T x => T.2 x ≠ none) (fun y T => ?_) (network_marks party D F hashed (fun j c => {(j, c)}) (by simp) h ek) nofun)⟩
  · rcases y with (y | y | ⟨s, a, u, c⟩) | ⟨b, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, .ite ⟨le_rfl, fun _ => trivial⟩ trivial, read _ _ _ (fun _ => rfl) _]
  · rcases y with (y | _ | _ | _) | ⟨⟨s, b⟩, p, d, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  · rcases y with y | a | _ | ⟨j, c, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, half _ _ _ _ rfl _]
  · rcases y with (y | (_ | _ | _) | ⟨s, a, u, c⟩) | ⟨b, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
      .ite ⟨le_rfl, fun _ => trivial⟩ trivial, read _ _ _ (fun _ => rfl) _]
  · rcases y with (y | _ | _ | _) | ⟨⟨s, b⟩, p, d, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  · rcases y with y | a | _ | ⟨j, c, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, half _ _ _ _ rfl _]
  rcases y with y | a | _ | ⟨j, c, x⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ x h => h.resolve_right (notMem_empty x)⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ x h => h.resolve_right (notMem_empty x)⟩
  · exact ⟨trivial, fun x h => h.resolve_right (notMem_empty x)⟩
  · have keep (k : K₀) (z) (h : T.2 z ≠ none ∨ z ∈ ({(j, c)} : Finset _)) : update T.2 (j, c) (some k) z ≠ none := by
      by_cases e : z = (j, c)
      · rw [e, update_self]; nofun
      · rw [update_of_ne e]; exact h.resolve_right (mt mem_singleton.1 e)
    rcases q : T.2 (j, c) with _ | k <;> simp only [showing, q, halfMark]
    · rw [Option.none_or]
      cases shownAt T.1 j c
      exacts [⟨⟨by simp [q], fun _ => trivial⟩, fun k => keep _⟩, ⟨trivial, keep _⟩]
    · exact ⟨trivial, keep k⟩
theorem keys_of (many : ManyKeys) : Keys := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E t h
  simp only [terms, many _ _ _ _ _ _ E F₀ _ _ (slots_handles party D F hashed F₀ h), many _ _ _ _ _ _ E F _ _ (session_handles party D F hashed F₀ h),
    many _ _ _ _ _ _ E F _ _ (stored_handles party D hashed F₀ h)]
  rfl
theorem faults_le {c γ} (hc : Laid σ c) (h : Spread κ γ) : faults κ σ ≤ 3 * σ.n * κ.failure + σ.n * c * γ := by
  obtain ⟨k, -⟩ := κ.keygen.support_nonempty
  obtain ⟨x, -⟩ := (κ.encaps k.1).support_nonempty
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (h k.1 x.2)
  have a := Crossed.failures κ σ
  rw [← mean_ind_true, mean_map] at a
  have b : mean (drawAll (κ := κ) (σ := σ)) (fun w => ind (∃ a ∈ (univ : Finset (Fin σ.n)),
      ∃ a' ∈ ({a' | σ.host a' = σ.host a} : Finset _).erase a, (w.2 a').2 = (w.2 a).2)) ≤ .ofReal (σ.n * c * γ) := by
    refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ ((c : ℝ≥0∞) * .ofReal γ) fun a _ => (mean_ind_exists_le ..).trans
      ((sum_le_card_nsmul _ _ _ fun a' m => Crossed.same_secret h (ne_of_mem_erase m)).trans ?_)).trans ?_)
    · rw [nsmul_eq_mul]; gcongr; exact card_erase_le.trans (hc _)
    · rw [nsmul_eq_mul, card_fin, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
  have := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) ENNReal.ofReal_ne_top ((mean_ind_mono (drawAll (κ := κ) (σ := σ))
    (E := fun w => ∃ a a', a ≠ a' ∧ σ.host a = σ.host a' ∧ (w.2 a).1 = (w.2 a').1) fun w _ ⟨x, y, ne, e, e'⟩ => by
      by_cases q : ∃ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2
      · exact .inl q
      · push Not at q
        exact .inr ⟨y, mem_univ _, x, by simp [ne, e], by rw [← q x, ← q y, e, e']⟩).trans ((mean_ind_or_le ..).trans (add_le_add_right b _)))
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  rw [faults, KeyChain.faults, ← mean_ind_true, mean_map]
  linarith
theorem priced_of (hO : OneTerm) (hK : Keys) : Priced := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E t c γ ε ε' h hc hγ ⟨a, b⟩
  have sum {f : ℕ → ℝ} (n) (q : ∀ m, f m ≤ ε') : ∑ m ∈ range n, f m ≤ n * ε' :=
    (sum_le_card_nsmul _ _ _ fun m _ => q m).trans_eq (by rw [card_range, nsmul_eq_mul])
  have d := (abs_le.1 (hO O K₀ K X Y Z RO π κ σ party F₀ F hashed D E t c γ h hc hγ)).2
  have e := hK O K₀ K X Y Z RO π κ σ party F₀ F hashed D E t h
  have f := sum (2 * t) fun m => (b m).1
  simp only [oneKey] at e
  push_cast at f
  linarith [sum t fun m => (b m).2.1, sum t fun m => (b m).2.2, faults_le hc hγ]
theorem slots_le {c} (h : Laid σ c) : σ.n ≤ σ.U * c := by
  have := card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := σ.host) (fun _ _ => mem_univ _) c fun j _ => h j
  simpa [mul_comm] using this
theorem fromOne (hO : OneTerm) : FromOne := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E t c γ ε h laid hγ e0 N one
  have a := (abs_le.1 (hO O K₀ K X Y Z RO π κ σ party F₀ F hashed D E t c γ h laid hγ)).1
  have b : ∑ a, κ.kem.cca E (toCca F₀ N a) ≤ σ.n * ε := by simpa using sum_le_card_nsmul univ _ ε fun a _ => one a
  have n : (σ.n : ℝ) ≤ σ.U * c := by exact_mod_cast slots_le laid
  nlinarith [mul_le_mul_of_nonneg_right n e0]
theorem few_sides [Inhabited Y] (party : Fin σ.U → π.Id) (D : Reader π κ σ O RO Z K Y) {j m N}
    (h : D.Calls (Sum.elim (Sum.elim (fun _ => false) (toward j)) fun _ => false) m) (T : Crossed.Holds π κ σ × Prop) (S : Finset (Crossed.Side π))
    (i : ∀ s p, T.1 s = some p → σ.host p.slot = j → s ∈ S) (c : #S + m ≤ N) :
    Leaves (fun r => ∃ S : Finset (Crossed.Side π), #S ≤ N ∧ ∀ s p, r.2.1 s = some p → σ.host p.slot = j → s ∈ S) (D.serve (gate party) T) := by
  induction D generalizing m T S with
  | ret => exact ⟨S, by omega, i⟩
  | draw d k ih => exact fun b => ih b (h b) T S i c
  | ask y k ih =>
    rcases y with (y | (_ | b | ⟨j, x, z⟩) | ⟨s, b, u, e⟩) | ⟨d, x⟩
    iterate 4 exact fun r => ih r (h.2 r) T S i c
    · simp only [Prog.serve, gate]; split_ifs with fr
      swap; · exact ih () (h.2 ()) T S i (le_trans (Nat.add_le_add_left (Nat.sub_le ..) _) c)
      by_cases z : σ.host b = j
      · have one : (decide (σ.host b = j)).toNat ≤ m := h.1
        have rest := h.2 ()
        simp only [Sum.elim_inl, Sum.elim_inr, toward, z, decide_true, Bool.toNat_true] at one rest
        refine fun r => ih () rest _ (insert s S) (fun s' p q v => ?_) (by have := card_insert_le s S; omega)
        rcases Crossed.held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
        exacts [mem_insert_self .., mem_insert_of_mem (i _ _ q v)]
      · refine fun r => ih () (h.2 ()) _ S (fun s' p q v => ?_) (le_trans (Nat.add_le_add_left (Nat.sub_le ..) _) c)
        rcases Crossed.held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
        exacts [absurd v z, i _ _ q v]
    · simp only [Prog.serve]
      rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T d x with e | ⟨z, p, -, e', e⟩ <;> rw [e]
      · exact ih _ (h.2 _) _ S i c
      · exact fun r => ih r (h.2 r) _ S i c
theorem free_slot {party : Fin σ.U → π.Id} {T : Crossed.Holds π κ σ} {s u j} {S : Finset (Crossed.Side π)}
    (used : ∀ s', ∀ p ∈ T s', σ.host p.slot = j → s' ∈ S) (few : #S < #{a | σ.host a = j}) (none : T s = none) (own : party u = s.owner)
    (peer : party j = s.peer.owner) (ne : j ≠ u) : ∃ a, Crossed.Free party T s a u := by_contra fun n => by
  refine absurd few (not_lt.2 ((card_map Function.Embedding.some).symm.trans_le ((card_le_card (t := S.image fun s' => (T s').map (·.slot))
    fun o m => ?_).trans card_image_le)))
  obtain ⟨a, m', rfl⟩ := mem_map.1 m
  have e : σ.host a = j := (mem_filter.1 m').2
  by_contra c
  exact n ⟨a, none, own, e ▸ peer, e ▸ ne, fun s' p q z => c (mem_image.2 ⟨s', used s' p q (z ▸ e), by rw [show T s' = some p from q, ← z]; rfl⟩)⟩
theorem unspent : Unspent := fun _ _ _ _ _ _ _ _ _ _ party _ _ _ _ _ _ _ _ _ D _ _ e h big =>
  (few_sides party D h (N := e) (fun _ => none, False) ∅ (fun _ _ q => nomatch q) (by simp)).mono fun _ ⟨_, c, i⟩ _ _ => free_slot i (c.trans_lt big)
theorem sizes : Sizes := by unfold Sizes; norm_num
def opening (d : κ.DK) (c : κ.CT) : (y : O ⊕ κ.CT) → Prog O RO (Two RO (fun _ => Option K₀) y)
  | .inl y => call y | .inr y => pure (if y = c then none else some (κ.decaps d y))
theorem atOne : AtOne := fun O K₀ RO κ σ _ _ E a B => by
  have one (f : κ.EK × κ.DK → κ.CT × K₀ → K₀ → ℝ≥0∞) : mean (drawAll (κ := κ) (σ := σ)) (fun w => mean (unif (Fin σ.n → K₀)) fun u =>
      f (w.1 (σ.host a)) (w.2 a) (u a)) = mean κ.keygen fun k => mean (κ.encaps k.1) fun c => mean (unif K₀) (f k c) := by
    rw [mean_drawAll, mean_each_update _ (σ.host a)]
    refine mean_congr _ fun k _ => (mean_congr _ fun keys _ => ?_).trans (mean_const ..)
    rw [mean_each_update _ a]
    simp only [update_self, mean_const]
    refine mean_congr _ fun c _ => ?_
    rw [mean_unif_update a]
    simp only [update_self, mean_const]
  have run (dk : Fin σ.U → κ.DK) (ct : Fin σ.n → κ.CT) (sec : Fin σ.n → K₀) (e : κ.EK) :
      Prod.fst <$> (Prog.ask (.inr (.inl a)) fun r => (B (e, r)).via fun
        | .inl y => (.ask (.inl y) .ret : Solver κ σ O RO _) | .inr c => .ask (.inr (.inr (σ.host a, c))) .ret).serve (challenger dk ct sec) ∅ =
      (B (e, ct a, sec a)).via (opening (dk (σ.host a)) (ct a)) := by
    show Prod.fst <$> Prog.serve _ (Prog.via _ _) (insert a ∅) = _
    generalize B (e, ct a, sec a) = p
    induction p with
    | ret => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask y k ih =>
      rcases y with y | c
      · exact congrArg (Prog.ask y) (funext ih)
      · have : (∃ b ∈ (insert a ∅ : Set (Fin σ.n)), σ.host b = σ.host a ∧ ct b = c) ↔ c = ct a := by simp [eq_comm]
        simp only [Prog.via, Prog.bind, Prog.serve, challenger, this, Prog.pure_eq, opening]
        exact ih _
  simp only [ccaMany, Kem.cca, Capsule.kem, Env.Pr, law_sample, if_true, if_false, Bool.false_eq_true]
  congr 2 <;> refine (mean_congr _ fun w _ => mean_congr _ fun u _ => congrArg (E.law · True) (run ..)).trans ?_
  on_goal 1 => refine (one fun k c _ => E.law ((B (k.1, c.1, c.2)).via (opening k.2 c.1)) True).trans ?_
  on_goal 2 => refine (one fun k c u => E.law ((B (k.1, c.1, u)).via (opening k.2 c.1)) True).trans ?_
  all_goals
    refine mean_congr _ fun k _ => mean_congr _ fun c _ => mean_congr _ fun u _ => congrArg (fun h => E.law (Prog.via h _) True) (funext fun y => ?_)
    rcases y with y | y
    · rfl
    · simp only [opening]; split_ifs with h
      exacts [(if_pos h).symm, (if_neg h).symm]
end MoulinUnaided.InUse
