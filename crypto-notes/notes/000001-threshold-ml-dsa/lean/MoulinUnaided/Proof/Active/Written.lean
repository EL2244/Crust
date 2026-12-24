import MoulinUnaided.Statement.Written
import MoulinUnaided.Proof.Active.InUseTop
import MoulinUnaided.Proof.Active.ChainEncoded
/-! # Contexts that the network forms differ on their inputs, or their tasks collide -/
noncomputable section
namespace MoulinUnaided.Written
open Classical Function Common Common.Channels Suite
open KeyChain (Plan Context Inner)
open Crossed (Reader encoded toTwins Makes Asking faults terms Spread toSession toStored gate gated net network_eq gate_cases held_get Holds Use Side)
open InUse (Uses Laid)
variable {O K₀ K X Y : Type} {RO : O → Type}

section
variable {H C W : Type}
theorem handles_encoded (enc : C → W) {B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop} {n s} (h : Handles n B s) : Handles n (encoded enc B) s := by
  induction B generalizing s with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask y k ih => cases y; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem makes_encoded (enc : C → W) {B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop} {k n} (h : Makes B k n) : Makes (encoded enc B) k n :=
  ⟨(Prog.Calls.via (k := 1) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) h.1).mono (one_mul k).le,
    (Prog.Calls.via (k := 1) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) h.2).mono (one_mul n).le⟩
theorem encoded_le [AddCommGroup K] [Fintype K] [Fintype K₀] [Nonempty K₀] (E : Env O RO) (G : K₀ → W → K) (enc : C → W) (B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop) (x₀ : C) :
    prfMany E (fun k x => G k (enc x)) B ≤ prfMany E G (encoded enc B) + collision E (fun x => pure (enc x)) (toTwins enc B x₀) := by
  have keys : (encoded enc B).serve (underKeys G) (fun _ => none) = B.serve (underKeys fun k x => G k (enc x)) fun _ => none := by
    rw [encoded, serve_via]
    exact congrArg (B.serve · _) (funext₂ fun y T => by cases y <;> exact serve_call ..)
  have clash : E.Pr (aside (fun _ => unif K) (encoded enc B)) ≤ E.Pr (aside (fun _ => unif K) B) +
      collision E (fun x => pure (enc x)) (toTwins enc B x₀) := by
    let f (y : H × C) := (y.1, enc y.2)
    rw [show encoded enc B = B.via (Channels.through f) from congrArg B.via (funext fun y => by cases y <;> rfl), collision,
      Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
    refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
    rw [← mean_add]
    refine mean_mono _ fun s _ => (through_le E f B s).trans ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
    · rw [aside, mean_lawWith_map]
    simp only [toTwins, LawfulMonad.bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨⟨a, x⟩, ⟨a', x'⟩, hx, hx', ne, c⟩
    obtain ⟨rfl, c⟩ := Prod.mk.inj c
    have ex : ∃ y : _ × _, (∃ a, r.1.2 (a, y.1) ≠ none ∧ r.1.2 (a, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ enc y.1 = enc y.2 :=
      ⟨(x, x'), ⟨a, hx, hx'⟩, fun e => ne (congrArg (a, ·) e), c⟩
    rw [dif_pos ex]
    exact ex.choose_spec.2
  rw [prfMany, prfMany, keys]
  linarith
/-- A table holds only what was asked. -/
theorem kept_only [Fintype K] [Nonempty K] {P : H × C → Prop} {B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop} (h : B.Calls (Sum.elim (fun _ => false) fun y => decide ¬ P y) 0)
    {T : H × C → Option K} (i : ∀ y, T y ≠ none → P y) : Leaves (fun r => ∀ y, r.2 y ≠ none → P y) (B.serve (keeps (V := RO) fun _ => unif K) T) := by
  induction B generalizing T with
  | ret => exact i
  | draw d k ih => exact fun b => ih b (h b) i
  | ask y k ih =>
    rcases y with y | y
    · exact fun r => ih r (h.2 r) i
    · have p : P y := by simpa using h.1
      have c (r) : (k r).Calls (Sum.elim (fun _ => false) fun y => decide ¬ P y) 0 := by simpa using h.2 r
      rcases e : T y with _ | v <;> simp only [Prog.serve, keeps, e]
      · refine fun v => ih v (c v) fun z q => ?_
        by_cases w : z = y
        · exact w ▸ p
        · exact i z (by simpa only [Function.update, dif_neg w] using q)
      · exact ih v (c v) i
end

theorem byUse (many : ManyKeys) : ByUse := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E W G enc x₀ t h e B
  obtain rfl : F₀ = fun k x => G k (enc x) := funext₂ e
  exact (encoded_le E G enc B x₀).trans_eq (by
    rw [many _ _ _ _ _ _ E G _ _ (handles_encoded enc (InUse.slots_handles party D F hashed _ h))]; rfl)
theorem counted : Counted := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E W G enc k r d a
  have c := Crossed.solvers O K₀ K X Y Z RO π κ σ party F₀ F hashed D E k r d a
  refine ⟨fun _ => Prog.Calls.bind (b := 0) (Crossed.aside_serve (c.slots.1.1.of_le fun y => by cases y <;> exact id) _) fun _ => trivial,
    Crossed.one_key _ (makes_encoded enc c.slots.1), fun t h => Crossed.one_key _ (makes_encoded enc ⟨c.slots.1.1, fun w => ?_⟩)⟩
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

variable {π : Plan} {φ : Format π} {κ : Capsule K₀} {σ : Slots} {Z : Type} [LinearOrder π.Id] (party : Fin σ.U → π.Id)
/-- The pair rises, and both parties have hosts. -/
def Paired (o : π.Org) : Prop := (π.ends o).1 < (π.ends o).2 ∧ (π.ends o).1 ∈ Set.range party ∧ (π.ends o).2 ∈ Set.range party
def Formed : Half κ σ (Context π κ σ Z) → Prop | .inl _ => False | .inr (.inl _) => True | .inr (.inr (o, _)) => Paired party o
variable {party}
omit [LinearOrder π.Id] in
theorem input_eq (f : φ.Fits party) {t} {i j i' j' : π.Id} {c c' d d' : κ.CT} (e : input φ t i j c c' = input φ t i' j' d d') :
    i = i' ∧ j = j' ∧ c = d ∧ c' = d' := by
  simp only [input, Prod.mk.injEq, true_and] at e
  obtain rfl := f.1 t e.1
  obtain rfl := f.1 t e.2.1
  have := e.2.2
  split_ifs at this <;> simp_all
theorem twins (f : φ.Fits party) {x x' : Half κ σ (Context π κ σ (Sender φ κ))} (h : Formed party x) (h' : Formed party x') (ne : x ≠ x')
    (e : write φ party x = write φ party x') : taskOf φ x ≠ taskOf φ x' ∧ φ.hash (taskOf φ x) = φ.hash (taskOf φ x') := by
  have bad {i j : π.Id} (c : φ.corrupt i) (r : j ∈ Set.range party) (e : i = j) : False := by
    obtain ⟨u, rfl⟩ := r; exact f.2.2.2 u (e ▸ c)
  rcases x with _ | ⟨⟨t, i, c'⟩, u, c⟩ | ⟨o, _ | _, c, c'⟩ <;> rcases x' with _ | ⟨⟨s, j, d'⟩, v, d⟩ | ⟨p, _ | _, d, d'⟩ <;>
    first | exact h.elim | exact h'.elim | refine ⟨fun q => ?_, congrArg Prod.fst e⟩
  all_goals
    simp only [taskOf] at q
    simp only [write, q] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := input_eq f e
  · exact ne (by rw [q, Subtype.ext e₁, f.2.2.1 e₂, e₃, e₄])
  · exact bad i.2 h'.2.1 e₁
  · exact bad i.2 h'.2.2 e₁
  · exact bad j.2 h.2.1 e₁.symm
  · exact ne (by rw [f.2.1 _ _ q (Prod.ext e₁ e₂), e₃, e₄])
  · exact lt_asymm h.1 (e₁ ▸ e₂ ▸ h'.1)
  · exact bad j.2 h.2.2 e₁.symm
  · exact lt_asymm h.1 (e₁ ▸ e₂ ▸ h'.1)
  · exact ne (by rw [f.2.1 _ _ q (Prod.ext e₂ e₁), e₃, e₄])
variable [Inhabited Y]
theorem gate_paired (inj : Injective party) {D : Reader π κ σ O RO Z K Y} (h : Rising D) (T : Holds π κ σ × Prop)
    (i : ∀ s p, T.1 s = some p → party p.host = s.owner ∧ party (σ.host p.slot) = s.peer.owner ∧ σ.host p.slot ≠ p.host) :
    (D.serve (gate party) T).Calls (Sum.elim (fun _ => false) fun y : Use π κ σ => decide ¬ Paired party (π.origin y.1.1)) 0 := by
  unfold Rising at h
  induction D generalizing T with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b) T i
  | ask y k ih =>
    rcases y with (y | (_ | b | ⟨j, x, z⟩) | ⟨s, b, u, e⟩) | ⟨d, x⟩
    iterate 4 exact ⟨le_rfl, fun r => ih r (h.2 r) T i⟩
    · simp only [Prog.serve, gate]; split_ifs with fr
      swap; · exact ih () (h.2 ()) T i
      refine ⟨le_rfl, fun r => ih () (h.2 ()) _ fun s' p q => ?_⟩
      rcases held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
      exacts [⟨fr.2.1, fr.2.2.1, fr.2.2.2.1⟩, i _ _ q]
    · have c (r) : (k r).Calls (Sum.elim (fun _ => false) fun y => decide (∃ k ∈ π.root y.2, (π.ends (π.origin k.1)).2 < (π.ends (π.origin k.1)).1)) 0 := by
        simpa using h.2 r
      simp only [Prog.serve]
      rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T d x with e | ⟨z, p, r, e', e⟩ <;> rw [e]
      · exact ih _ (c _) _ i
      · have up : (π.ends (π.origin z.1)).1 ≤ (π.ends (π.origin z.1)).2 := not_lt.1 fun q => by
          have := h.1; rw [Sum.elim_inr, @decide_eq_true _ (_) ⟨z, r, q⟩] at this; exact absurd this (by decide)
        obtain ⟨a, b, n⟩ := i _ _ e'
        have pair : Paired party (π.origin z.1) := by
          cases d
          · exact ⟨lt_of_le_of_ne up fun q => n (inj (b.trans (q.symm.trans a.symm))), ⟨_, a⟩, ⟨_, b⟩⟩
          · exact ⟨lt_of_le_of_ne up fun q => n (inj (b.trans (q.trans a.symm))), ⟨_, b⟩, ⟨_, a⟩⟩
        exact ⟨by simp [pair], fun r => (ih r (c r) _ i).mono (by simp [pair])⟩
variable [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀]
omit [Fintype K] [Fintype K₀] [Inhabited K₀] in
theorem slots_formed (inj : Injective party) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
    {D : Reader π κ σ O RO Z K Y} (h : Rising D) : (toPrfOfSlots F₀ (Crossed.network party F hashed D)).Calls
      (Sum.elim (fun _ => false) fun y => decide ¬ Formed party y.2) 0 := fun w => by
  show Prog.Calls _ (Prog.via _ _) _
  rw [network_eq, via_via]
  have g : (gated party D).Calls _ 0 := (gate_paired inj h (fun _ => none, False) fun _ _ e => nomatch e).map
  have l (j c x) : (spared (R := Two RO fun _ : Fin σ.n × Half κ σ (Context π κ σ Z) => K) F₀ (fun s => (w.2 s).1) (fun s x => .ask (.inr (s, x)) .ret)
      (fun j c => pure (κ.decaps (w.1 j).2 c)) j c none x).Calls (Sum.elim (fun _ => false) fun y => decide ¬ Formed party y.2) (decide ¬ Formed party x).toNat := by
    unfold spared; cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  refine Prog.Calls.via (k := 2) (fun y => ?_) g
  rcases y with (y | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial, Prog.Calls.bind_le (b := 0) (l ..) (fun _ => trivial) (by simp [Formed]),
    Prog.Calls.bind_le (l ..) (fun _ => Prog.Calls.bind (b := 0) (l ..) fun _ => trivial) (by simp only [Formed, two_mul, Sum.elim_inr]; rfl)]
omit [LinearOrder π.Id] [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀] in
theorem toHash : ToHash := by
  intro O K₀ K X Y RO π φ κ σ _ _ _ _ _ _ _ party G F hashed D E x₀ f h
  have kept := kept_only (slots_formed f.2.2.1 (onInput φ party G) F hashed h) (T := fun _ => none) fun _ e => absurd rfl e
  have tw : Leaves (fun y => y.1 = y.2 ∨ Formed party y.1 ∧ Formed party y.2)
      (toTwins (write φ party) (toPrfOfSlots (onInput φ party G) (Crossed.network party F hashed D)) x₀) := kept.bind fun r i => by
    show _ ∨ _
    split_ifs with q
    · obtain ⟨⟨a, p, q⟩, -⟩ := q.choose_spec; exact .inr ⟨i _ p, i _ q⟩
    · exact .inl rfl
  refine Prog.Le.pr E ?_
  show (Prog.bind _ _).Le (Prog.bind (Prog.bind _ _) _)
  rw [Prog.bind_assoc]
  exact .bind_leaves tw fun y h => .ret fun q => twins f (h.resolve_left q.1).1 (h.resolve_left q.1).2 q.1 q.2
omit [LinearOrder π.Id] [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀] in
theorem tasks (hC : Counted) : Tasks := fun O K₀ K X Y RO π φ κ σ _ _ _ _ _ _ _ party G F hashed D E x₀ _ _ k r d a =>
  ((hC O K₀ K X Y _ RO π κ σ party _ F hashed D E _ G (write φ party) k r d a).1 x₀).map
omit [LinearOrder π.Id] [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀] in
set_option exponentiation.threshold 600 in
theorem sizes : Sizes := by unfold Sizes; norm_num
omit [LinearOrder π.Id] [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀] in
theorem priced (many : ManyKeys) (hH : ToHash) (hO : InUse.OneTerm) : Priced := by
  intro O K₀ K X Y RO π φ κ σ _ _ _ _ _ _ _ party G F hashed D E x₀ f h ε ε' b F₀ N
  have sum {f : ℕ → ℝ} (n) (q : ∀ m, f m ≤ ε') : ∑ m ∈ Finset.range n, f m ≤ n * ε' :=
    (Finset.sum_le_card_nsmul _ _ _ fun m _ => q m).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  have e : prfMany E F₀ (toPrfOfSlots F₀ N) ≤ prfMany E G (toInputs φ party G F hashed D) + clash φ party G F hashed D E x₀ :=
    (encoded_le E G (write φ party) (toPrfOfSlots F₀ N) x₀).trans (add_le_add_right (hH O K₀ K X Y RO π φ κ σ party G F hashed D E x₀ f h) _)
  refine ⟨fun a => ?_, fun t l γ u laid hγ a => ?_⟩
  · have s : ∑ a, κ.kem.cca E (toCca F₀ N a) ≤ σ.n * ε := by simpa using Finset.sum_le_card_nsmul Finset.univ _ ε fun x _ => a x
    have g := many _ _ _ _ _ _ E G (toInputs φ party G F hashed D) _ (WireKeys.handles_all _ ∅)
    have k := Crossed.counts_of many O K₀ K X Y _ RO π κ σ party F₀ F hashed D E
    have k' := many _ _ _ _ _ _ E F₀ (toPrfOfSlots F₀ N) _ (WireKeys.handles_all _ ∅)
    rw [Fintype.card_fin] at g k'
    have s₀ := sum σ.n fun m => (b m).1
    have s₁ := sum σ.n fun m => (b m).2.1
    have s₂ := sum σ.n fun m => (b m).2.2
    simp only [oneKey] at k
    rw [k, ← k']
    linarith
  · have d := (abs_le.1 (hO O K₀ K X Y _ RO π κ σ party F₀ F hashed D E t l γ u laid hγ)).2
    have g := many _ _ _ _ _ _ E G (toInputs φ party G F hashed D) _ (handles_encoded _ (InUse.slots_handles party D F hashed F₀ u))
    have s₀ := sum (2 * t) fun m => (b m).1
    have s₁ := sum t fun m => (b m).2.1
    have s₂ := sum t fun m => (b m).2.2
    have k₁ := many _ _ _ _ _ _ E F _ _ (InUse.session_handles party D F hashed F₀ u)
    have k₂ := many _ _ _ _ _ _ E F _ _ (InUse.stored_handles party D hashed F₀ u)
    have := InUse.faults_le laid hγ
    push_cast at s₀
    rw [terms, k₁, k₂]
    linarith
end MoulinUnaided.Written
