import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.NamesStep
import Common.OracleGames.Proof.ReprogramWhole
/-! # No classical program names the ciphertext of an unused place -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Rare
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map avg_add avg_redraw)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {S Z β : Type} {RS : S → Type} {V : Z → Type}

theorem leaves_side {P : β → Prop} (p : Prog Z V β) : Leaves P p → Leaves P (p.via fun z => (.ask (.inr z) .ret : Prog (S ⊕ Z) (Two RS V) (V z))) := by
  induction p with
  | ret a => exact id
  | draw q f ih => exact fun l b => ih b (l b)
  | ask z f ih => exact fun l v => ih v (l v)
theorem host_inl (x : RingCall G) (s : Eager k) : (plus (tableBox k true) RS).host (.inl x) s =
    (direct (tablePoint InUse) InUse x s).via fun z => .ask (.inr z) .ret :=
  congrArg (fun p : Prog _ _ (x.Reply × Eager k) => p.via fun z => (.ask (.inr z) .ret : Prog (S ⊕ _) (Two RS fun _ => Stream) Stream)) (Hop.raise_lower _)
theorem host_stay (e : Spot k) (x : RingCall G ⊕ S) (s : Eager k) (m : e ∈ s.1.made) :
    Leaves (fun r => e ∈ (r.2 : Eager k).1.made) ((plus (tableBox k true) RS).host x s) := by
  cases x with
  | inl x => rw [host_inl]; exact leaves_side _ (direct_stay x s m)
  | inr y => exact fun _ => m
theorem host_step (e : Spot k) (c : Bytes) (x : RingCall G ⊕ S) (s s' : Eager k) (r : Rel e c s s') :
    (∃ (f : Prog _ _ (Two RingCall.Reply RS x)) (s₁ s₁' : Eager k), (plus (tableBox k true) RS).host x s = (·, s₁) <$> f ∧
      (plus (tableBox k true) RS).host x s' = (·, s₁') <$> f ∧ Rel e c s₁ s₁') ∨
    Leaves (fun r => e ∈ (r.2 : Eager k).1.made) ((plus (tableBox k true) RS).host x s) := by
  cases x with
  | inl x =>
    rw [host_inl, host_inl]
    rcases direct_step r x with ⟨f, s₁, s₁', a, a', r'⟩ | ⟨y, a, m⟩
    · exact .inl ⟨f.via fun z => .ask (.inr z) .ret, s₁, s₁', by rw [a]; exact Hop.via_map .., by rw [a']; exact Hop.via_map .., r'⟩
    · exact .inr (by rw [a]; exact m)
  | inr y => exact .inl ⟨.ask (.inl y) .ret, s, s', rfl, rfl, r⟩

/-- The strings that a call names. -/
def named : Option (RingCall G ⊕ S) → List Bytes
  | some (.inl (.ask _ y)) | some (.inl (.mine _ y)) => tails y | some (.inl (.theirs _ ct y)) => ct :: tails y | _ => []
theorem named_length (a : Option (RingCall G ⊕ S)) : (named a).length ≤ 3 := by unfold named; split <;> simp [tails]
theorem names_of {a : Option (RingCall G ⊕ S)} {s : Eager k} (h : ∃ x ∈ a, ∃ y, x = .inl y ∧ NamesUnused s y) :
    ∃ e, e ∉ s.1.made ∧ s.2.pub.2 e ∈ named a := by
  obtain ⟨_, rfl, y, rfl, h⟩ := h
  cases y <;> first | exact h | exact h.elim
theorem ind_le {P : Prop} {x : ℝ≥0∞} (h : P → 1 ≤ x) : ind P ≤ x := by unfold ind; split_ifs with c; exacts [h c, zero_le]
theorem ind_of {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := ind_le fun p => (ind_of (h p)).ge
theorem hits {c s : ℝ} (sp : Spread k.K c s) (x : Dig) (l : List Bytes) :
    avg (unif MoulinMajority.Coins) (fun m => ind ((k.K.enc (k.K.gen x).1 m).1 ∈ l)) ≤ l.length * .ofReal c := by
  induction l with
  | nil => exact (avg_mono _ fun m => ind_le (by simp)).trans ((avg_const _ 0).le.trans zero_le)
  | cons y l ih =>
    have one : avg (unif MoulinMajority.Coins) (fun m => ind ((k.K.enc (k.K.gen x).1 m).1 = y)) ≤ .ofReal c := by
      have a := (sp x).1 y
      have c0 : 0 ≤ c := ENNReal.toReal_nonneg.trans a
      rw [← avg_map (unif MoulinMajority.Coins) (k.K.enc (k.K.gen x).1) fun z => ind (z.1 = y), avg_ind]
      refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) c0).2 a
      rw [← avg_ind]
      exact (avg_mono _ fun _ => ind_le fun _ => le_rfl).trans (avg_const _ 1).le
    refine (avg_mono _ fun m => (?_ : _ ≤ ind (_ = y) + ind (_ ∈ l))).trans ((avg_add ..).trans_le ((add_le_add one ih).trans_eq ?_))
    · refine ind_le fun q => ?_
      rcases List.mem_cons.1 q with q | q
      exacts [(ind_of q).ge.trans le_self_add, (ind_of q).ge.trans le_add_self]
    · rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
/-- The place e is unused, and the output names its ciphertext. -/
def Ev (e : Spot k) (r : Option (RingCall G ⊕ S) × Eager k) : Prop := e ∉ r.2.1.made ∧ r.2.2.pub.2 e ∈ named r.1
/-- The state that the draw z gives. -/
def start (k : Kit G) (z : (box k).Coins) : Eager k := let s := (box k).deal (fun b => (k.K.gen (z.1 b)).1) z; ({ pub := s.pub }, s)
theorem rel_start (x : Party G → Dig) (f : Spot k → MoulinMajority.Coins) (e : Spot k) (m : MoulinMajority.Coins) :
    Rel e (k.K.enc (k.K.gen (x e.1.1.2)).1 m).1 (start k (x, update f e m)) (start k (x, f)) :=
  ⟨List.not_mem_nil, rfl, rfl, rfl, rfl, by simp [start, Box.deal], fun e' n => by simp [start, Box.deal, update_of_ne n]⟩
theorem one_place {τ : Type} (h : (x : S) → τ → PMF (RS x × τ)) {c s : ℝ} (sp : Spread k.K c s)
    (p : (Party G → Bytes) → Prog (RingCall G ⊕ S) (Two RingCall.Reply RS) (Option (RingCall G ⊕ S))) (e : Spot k) (u : τ) :
    let L := plus (tableBox k true) RS
    avg (unif (box k).Coins) (fun z => W h L.ν ((p (start k z).2.pub.1).serve L.host (start k z))
      (fun r _ _ => ind (Ev e r)) (fun _ => none) u) ≤ 3 * .ofReal c := by
  intro L
  have pair (F : (box k).Coins → ℝ≥0∞) : avg (unif (box k).Coins) F =
      avg (unif (Party G → Dig)) fun x => avg (unif (Spot k → MoulinMajority.Coins)) fun f => F (x, f) := by
    have := congrArg (avg · F) (Reprogram.unif_prod (A := Party G → Dig) (B := Spot k → MoulinMajority.Coins) PMF.pure)
    simpa only [avg_bind', avg_pure] using this
  have redraw (F : (Spot k → MoulinMajority.Coins) → ℝ≥0∞) : avg (unif (Spot k → MoulinMajority.Coins)) F =
      avg (unif (Spot k → MoulinMajority.Coins)) fun f => avg (unif MoulinMajority.Coins) fun m => F (update f e m) := by
    have := congrArg (avg · F) (Reprogram.unif_update (Y := MoulinMajority.Coins) e PMF.pure)
    simp only [avg_bind', avg_pure] at this
    exact this.symm.trans (avg_comm ..)
  refine (pair _).trans_le ((avg_mono _ fun x => ?_).trans (avg_const ..).le)
  refine (redraw _).trans_le ((avg_mono _ fun f => ?_).trans (avg_const ..).le)
  refine (avg_mono _ fun m => sim h L.ν L.host (Rel := Rel e (k.K.enc (k.K.gen (x e.1.1.2)).1 m).1) (dead := fun s : Eager k => e ∈ s.1.made)
    (host_stay e) (host_step e _) (F := fun r => ind (Ev e r))
    (F' := fun r => ind ((k.K.enc (k.K.gen (x e.1.1.2)).1 m).1 ∈ named r.1)) (fun a s d => if_neg fun q => q.1 d)
    (fun a s s' r => ind_mono fun q => r.here ▸ q.2) (p fun b => (k.K.gen (x b)).1) _ _ _ u (rel_start x f e m)).trans ?_
  refine (avg_comm ..).trans_le ((avg_mono _ fun r => (hits sp _ _).trans (mul_le_mul' ?_ le_rfl)).trans (avg_const ..).le)
  exact_mod_cast named_length _
end MoulinHelped.Adaptive.OnBytes.Superposed.Rare
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Rare
open Common.Hop.Key (avg_comm avg_const avg_mono)
theorem namesRare : NamesRare := fun G k c s S RS E p sp => by
  intro L
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg.trans ((sp 0).1 [])
  rw [pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold places; positivity) ((avg_mono _ fun u => ?_).trans (avg_const ..).le)
  refine (W_draw E.answer L.ν (unif (box k).Coins) (fun z => (p (start k z).2.pub.1).serve L.host (start k z)) _ _ u).trans_le ?_
  have split (z : (box k).Coins) : Rare.W E.answer L.ν ((p (start k z).2.pub.1).serve L.host (start k z))
      (fun r _ _ => ind (∃ x ∈ r.1, ∃ y, x = .inl y ∧ NamesUnused r.2 y)) (fun _ => none) u ≤ ∑ e : Spot k, Rare.W E.answer L.ν
        ((p (start k z).2.pub.1).serve L.host (start k z)) (fun r _ _ => ind (Ev e r)) (fun _ => none) u := by
    refine (W_mono E.answer L.ν (F' := fun r _ _ => ∑ e : Spot k, ind (Ev e r)) (fun r _ _ => ind_le fun q => ?_) _ _ u).trans_eq (avg_sum ..)
    obtain ⟨e, q⟩ := names_of q
    exact (ind_of (P := Ev e r) q).ge.trans (single_le_sum (f := fun e : Spot k => ind (Ev e r)) (fun _ _ => zero_le) (mem_univ e))
  refine (avg_mono _ split).trans ?_
  · refine (avg_sum ..).trans_le ((sum_le_sum fun e _ => one_place E.answer sp p e u).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, places, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    ring
end MoulinHelped.Adaptive.OnBytes.Superposed
