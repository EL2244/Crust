import SeedEngine.Specified.Witness.DealControls
/-! # Controls for the dealer: both terms of the price and the rule on taking keys are needed -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Specified.Proof.Deals Setup.Witness
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Deal

/-- Two honest holders share one key of four bits. Each has two names of runs. -/
@[reducible] def pair (Dg : Type) [Fintype Dg] [Nonempty Dg] : Setup.Setting where
  H := Fin 2
  Terms := Unit
  S := Unit
  Id := Fin 2 × Bool
  holders _ := univ
  members _ _ := univ
  maker _ _ := 0
  next _ _ := 1
  corrupt := ∅
  K := ZMod 16
  Dg := Dg
  X := Empty
  Out _ := Unit
  hashName _ := Classical.arbitrary _
  hashKey _ := Classical.arbitrary _
  hashList _ := Classical.arbitrary _

/-- The dealer hands out its own key. -/
@[reducible] def plain (Dg Fresh : Type) [Fintype Dg] [Nonempty Dg] [Fintype Fresh] [Nonempty Fresh] : Dealing (pair Dg) where
  Fresh := Fresh
  derive k _ := k
  F _ _ := ()

theorem pair_ok (Dg : Type) [Fintype Dg] [Nonempty Dg] : (pair Dg).Ok :=
  fun _ _ => ⟨Subset.refl _, fun _ => ⟨mem_univ _, mem_univ _, show (0 : Fin 2) ≠ 1 by decide⟩⟩
theorem pair_honest {Dg : Type} [Fintype Dg] [Nonempty Dg] (j : Fin 2) : j ∈ honestOf (P := pair Dg) () := by simp
theorem pair_inj (b : Bool) : Injective fun j : Fin 2 => (j, b) := fun _ _ => congrArg Prod.fst

variable {P : Setup.Setting} (D : Dealing P) {Q α : Type} {R : Q → Type}

/-- **No test before keys are taken.** A run takes the keys that it was sent, whatever its party has stored. -/
def greedy (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z)) :
    (c : D.Post ⊕ P.Look) → St P → Prog Q R (Two Post.Ans Look.Ans c × St P)
  | .inl (.take m), s => pure (
    match s.2 m with
    | .sent h keys => (True, s.1, update s.2 m (.stored h keys))
    | _ => (False, s))
  | c, s => desk D make hash c s

/-- The real world with the code `V` for dealer and holders. -/
def realWith (V : (ℕ → P.Terms → Prog D.Hash (Hash.Ans D) (Lot P)) → ((z : D.Hash) → Prog D.Hash (Hash.Ans D) (Hash.Ans D z)) →
    (c : D.Post ⊕ P.Look) → St P → Prog D.Hash (Hash.Ans D) (Two Post.Ans Look.Ans c × St P)) (A : D.Network Prop) : ℝ :=
  (Env.random (Hash.law D)).Pr (Prod.fst <$> A.serve (V (fun _ τ => sample (unif D.Fresh) >>= given D τ) call) (0, fun _ => .unused))
/-- With the true code it is the real world of the claim. -/
theorem realWith_desk (A : D.Network Prop) : realWith D (desk D) A = dealtFresh D A := by rw [dealtFresh, dealing_eq]; rfl

/-- The call takes keys. -/
def taking : D.Post ⊕ P.Look → Bool
  | .inl (.take _) => true
  | _ => false
theorem serve_greedy (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z)) {p : D.Network α}
    (h : p.Calls (taking D) 0) (s) : p.serve (greedy D make hash) s = p.serve (desk D make hash) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    rcases x with (_ | _ | _ | _) | _
    case inl.take => exact absurd h.1 (by simp [taking])
    all_goals exact congrArg (Prog.bind _) (funext fun r => ih r.1 (h.2 r.1) r.2)
end Deal
open Deal

/-- **Fresh bytes with one value give hidden keys away.** After an honest deal the environment names the hidden key of a set before any result is
read. It is always right in the real world, and right with chance one over the number of keys at most under any simulator. -/
theorem weak_bytes (P : Setup.Setting) (D : Dealing P) [Subsingleton D.Fresh] (τ : P.Terms) (runs : P.H → P.Id) (inj : Injective runs) (U : P.S)
    (j : P.H) (hj : j ∈ honestOf τ) (mem : j ∈ P.members τ U) (hid : Hidden τ U) (b : D.Fresh) :
    dealtFresh D (finds D (guess D τ runs U b) (runs j) U) = 1 ∧
    ∀ S, (idealWith Post.opens S).Pr (finds D (guess D τ runs U b) (runs j) U) ≤ 1 / Fintype.card P.K := by
  refine ⟨(fresh_eq ..).trans ((on_guess D _ inj hj b).trans ?_), fun S => finds_ideal D S
    (guess_calls D b (n := 0) (n' := 0) (whole_calls D τ runs (fun _ _ _ => rfl) (fun _ => rfl) le_rfl) le_rfl) _ _⟩
  rw [mean_congr _ (g' := fun _ => 1) fun r hr => ?_, mean_const, ENNReal.toReal_one]
  obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain rfl := Subsingleton.elim s b
  have e : y.2 (.inr s) = some y.1 := by rw [(mem_ro _ hy).1, update_self]
  rw [late, ro_some _ e, mean_pure]
  exact ind_pos ⟨hid, if_pos mem⟩

/-- **The term for fresh bytes is needed.** -/
theorem fresh_needed : ¬ ∀ (P : Setup.Setting), P.Ok → ∀ (D : Dealing P) (A : D.Network Prop) (d q : ℕ),
    A.Calls (Sum.elim Post.deals fun _ => false) d → A.Calls (Sum.elim Post.hashes fun _ => false) q →
    dealtFresh D A ≤ (idealWith Post.opens (dealtSimulator D)).Pr A + dealtTerms D A d + d ^ 2 / Fintype.card P.Dg := fun h => by
  let D := plain (Fin 16) Unit
  have c {o : D.Post ⊕ (pair (Fin 16)).Look → Bool} {n n'} (a : ∀ m i τ, o (.inl (.wait m i τ)) = false) (b : ∀ m, o (.inl (.take m)) = false)
      (c : (o (.inl (.deal () (·, false)))).toNat ≤ n) (e : (o (.inl (.hash (.inr ())))).toNat ≤ n') (f : o (.inr (.result (0, false))) = false) :=
    finds_calls D (U := ()) (guess_calls D (U := ()) () (whole_calls D () (·, false) a b c) e) f
  have hd := c (o := Sum.elim Post.deals fun _ => false) (n := 1) (n' := 0) (fun _ _ _ => rfl) (fun _ => rfl) le_rfl le_rfl rfl
  have k := h _ (pair_ok _) D _ 1 1 hd (c (n := 0) (n' := 1) (fun _ _ _ => rfl) (fun _ => rfl) le_rfl le_rfl rfl)
  obtain ⟨a, b⟩ := weak_bytes _ D () (·, false) (pair_inj _) () 0 (pair_honest 0) (mem_univ _) (fun _ _ => notMem_empty _) ()
  have e := terms_le D hd (c (n := 0) (n' := 0) (fun _ _ _ => rfl) (fun _ => rfl) le_rfl le_rfl rfl)
  have u : beside D (Proof.Deals.derived D) (finds D (guess D () (·, false) () ()) (0, false) ()) ≤ 1 / Fintype.card (ZMod 16) := by
    refine (on_guess D _ (pair_inj _) (pair_honest 0) ()).trans_le (toReal_le (mean_le _ fun r hr => ?_))
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [drawn, ro_none _ rfl, mean_map]
    exact (mean_mono _ fun k _ => ind_mono fun z => by simpa [kept, eq_comm, D] using z.2).trans
      (one_value (f := id) injective_id (x.2 (.inr ())))
  have v : 0 ≤ beside D (unif _) (finds D (guess D () (·, false) () ()) (0, false) ()) := ENNReal.toReal_nonneg
  have := b (dealtSimulator D)
  simp only [ZMod.card, Fintype.card_fin] at u this k
  norm_num at u this k
  linarith

/-- **The term for names that repeat is needed.** With one name only, two holders take keys from two deals. -/
theorem names_needed : ¬ ∀ (P : Setup.Setting), P.Ok → ∀ (D : Dealing P) (A : D.Network Prop) (d q : ℕ),
    A.Calls (Sum.elim Post.deals fun _ => false) d → A.Calls (Sum.elim Post.hashes fun _ => false) q →
    dealtFresh D A ≤ (idealWith Post.opens (dealtSimulator D)).Pr A + dealtTerms D A d + d * (q + d) / Fintype.card D.Fresh := fun h => by
  let D := plain Unit (Fin 64)
  let A := Setup.Witness.compare (split D () (·, false) (·, true) (0, false) (1, true)) (0, false) (1, true)
  have c {o : D.Post ⊕ (pair Unit).Look → Bool} {n} (a : ∀ m i τ, o (.inl (.wait m i τ)) = false) (b : ∀ m, o (.inl (.take m)) = false)
      (c : ∀ runs, (o (.inl (.deal () runs))).toNat ≤ n) (f : ∀ m, o (.inr (.result m)) = false) : A.Calls o (2 * n) :=
    Prog.Calls.bind (b := 0) ((both_calls D _ a c).bind (b := 0) fun _ => ⟨by simp [b], fun _ => calls_ask _ (by simp [b])⟩)
      fun _ => ⟨by simp [f], fun _ => calls_ask _ (by simp [f])⟩
  have hd := c (o := Sum.elim Post.deals fun _ => false) (n := 1) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) fun _ => rfl
  have hq := c (o := Sum.elim Post.hashes fun _ => false) (n := 0) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) fun _ => rfl
  have k := h _ (pair_ok _) D A 2 0 hd hq
  have e := terms_le D hd (c (n := 0) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) fun _ => rfl)
  have s {μ} (h : Spread μ (.inr ())) : 1 - 1 / (Fintype.card (ZMod 16) : ℝ) ≤ beside D μ A := split_differs D (pair_inj _) (pair_inj _)
    (fun _ _ e => Bool.false_ne_true (congrArg Prod.snd e)) (pair_honest 0) (pair_honest 1) (by decide) (mem_univ _) (mem_univ _) h
  have u := s (spread_unif _)
  have v := s (spread_derived D (fun _ => injective_id) _)
  have w := le_fresh D hd hq
  have y : beside D (Proof.Deals.derived D) A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ _)
  rw [Env.Pr, never_differ] at k
  have f : Fintype.card D.Fresh = 64 := Fintype.card_fin 64
  rw [f] at w k
  change dealtTerms D A 2 ≤ _ at e
  simp only [ZMod.card, Fintype.card_fin] at u v w k
  norm_num at u v w k
  linarith

/-- **A holder that takes keys twice lets two deals meet.** With one name only and no test, a party always holds the results of two deals under
this name. The true code never allows this (`taken_once`). -/
theorem greedy_twice (P : Setup.Setting) [Subsingleton P.Dg] (D : Dealing P) (τ : P.Terms) (runs runs' : P.H → P.Id) (inj : Injective runs)
    (inj' : Injective runs') (apart : ∀ i j, runs i ≠ runs' j) (j : P.H) (hj : j ∈ honestOf τ) :
    realWith D (greedy D) (twice D (split D τ runs runs' (runs j) (runs' j)) (runs j) (runs' j)) = 1 := by
  let make : ℕ → P.Terms → Prog D.Hash (Hash.Ans D) (Lot P) := fun _ τ => sample (unif D.Fresh) >>= given D τ
  obtain ⟨after, k, e⟩ := on_both D (fun x T => lawWith (ro (Hash.law D)) (Proof.Deals.both make call x) T) (t := fun _ => none) (τ := τ)
    inj inj' apart
  have n : (Deal.both D τ runs runs').Calls (taking D) (2 * 0) := both_calls D _ (fun _ _ _ => rfl) fun _ => le_rfl
  have d : desk D make call = fun c s => (asking D c s).via (Proof.Deals.both make call) := by
    funext c s; rw [desk_via]; congr 1 <;> funext <;> exact (via_call ..).symm
  rw [Deal.realWith, Env.pr_eq_mean]
  refine (congrArg _ ((mean_pure (fun _ => none) _).trans ?_)).trans ENNReal.toReal_one
  refine (mean_congr _ fun r hr => ind_pos ?_).trans (mean_const _ 1)
  obtain ⟨r, h₀, rfl⟩ := mem_lawWith_map.1 hr
  clear hr
  rw [twice, Deal.split, LawfulMonad.bind_assoc, serve_seq, serve_greedy D _ _ n] at h₀
  obtain ⟨x, hx, hr⟩ := (mem_lawWith_seq (h := ro (Hash.law D))).1 h₀
  rw [d, ← via_serve, lawWith_via, lawWith_serve, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have e' := e _ pure
  rw [bind_pure] at e'
  erw [e'] at hy
  obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨a', -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := mem_lawWith_pure.1 hy
  obtain ⟨u, v⟩ := (k a.1 a'.1).1 j hj
  simp only [LawfulMonad.bind_assoc, Prog.ask_seq, Prog.ret_seq, pure_bind, Prog.serve, greedy, u, Prog.pure_eq, Prog.bind_ret_left,
    update_of_ne (apart j j).symm, v, desk, shows, update_self, update_of_ne (apart j j)] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  exact ⟨apart j j, _, rfl, _, rfl, rfl, Subsingleton.elim _ _⟩

/-- **The ideal step never gives a party two results under one name,** whatever the simulator does. -/
theorem twice_ideal (P : Setup.Setting) (D : Dealing P) (S : P.Simulator D.Post Post.Ans) (p : D.Network Unit) (m m' : P.Id) :
    (idealWith Post.opens S).law (twice D p m m') True = 0 := never _ S fun s r h => by
  have I := Promise.run_inv _ Promise.inv_first _ h
  simp only [twice, serve_seq, serve_pure] at h
  obtain ⟨x, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  have l := Promise.run_le _ _ _ h
  obtain ⟨w, hw, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  rintro ⟨n, a, ha, b, hb, e, e'⟩
  exact n ((((Promise.holds_of_result (mem_result _ S hy) a ha).mono l).agree I
    (Promise.holds_of_result (mem_result _ S hw) b hb) e').2.1 e)

/-- **A setting for this control.** One environment always wins against the code with no test, and never against the true code. -/
theorem greedy_apart : ∃ (P : Setup.Setting) (D : Dealing P) (A : D.Network Prop), P.Ok ∧ realWith D (greedy D) A = 1 ∧ dealtFresh D A = 0 :=
  ⟨pair Unit, plain Unit (Fin 64), _, pair_ok _, greedy_twice (pair Unit) _ () (·, false) (·, true) (pair_inj _) (pair_inj _)
    (fun _ _ e => Bool.false_ne_true (congrArg Prod.snd e)) 0 (pair_honest 0), taken_once ..⟩

set_option exponentiation.threshold 600 in
/-- **The price at real sizes.** With 64 fresh bytes, names of 64 bytes, `2⁶⁴` deals and `2¹²⁸` calls of the hashes it is under `2⁻³¹⁸`. -/
theorem cost_at_size (P : Setup.Setting) (D : Dealing P) (a : Fintype.card D.Fresh = 2 ^ 512) (b : Fintype.card P.Dg = 2 ^ 512) (d q : ℕ)
    (hd : d ≤ 2 ^ 64) (hq : q ≤ 2 ^ 128) : dealtCost D d q < 1 / 2 ^ 318 := by
  have hd' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have hq' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  rw [dealtCost, a, b]
  push_cast
  calc _ ≤ (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr <;> norm_num
    _ < _ := by norm_num

end SeedEngine.Specified.Witness
