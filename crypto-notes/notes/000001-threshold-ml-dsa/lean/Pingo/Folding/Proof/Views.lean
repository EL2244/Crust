import Pingo.Folding.Proof.Escape

/-! # Soundness with coins from a hash

Whether the answer to a call is bad may depend on later calls: the system of a first input may read other labels, and the
calls under fold for the proofs of a view may follow the call on the view. So the potential sums, over all new calls, the
chance that the answer turns out to be bad when the missing calls are made from the present table. A new answer leaves each
earlier term unchanged in the mean, and its own term is at most `2ε` in the mean. -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

section General
variable {Z α σ : Type} {V : Z → Type}

/-- A run that never calls `x` does not read the table at `x`. -/
theorem ro_unread (ν : (z : Z) → PMF (V z)) {o : Z → Bool} {x : Z} (hx : o x = true) (w : Option (V x)) (φ : α → ℝ≥0∞)
    {p : Prog Z V α} (hp : p.Calls o 0) (T : Tab V) :
    mean (lawWith (ro ν) p (update T x w)) (fun r => φ r.1) = mean (lawWith (ro ν) p T) fun r => φ r.1 := by
  induction p generalizing T with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b (hp b) T)
  | ask z k ih =>
    have ne : z ≠ x := by rintro rfl; have := hp.1; simp [hx] at this
    have hk : ∀ r, (k r).Calls o 0 := fun r => by simpa using hp.2 r
    have e : update T x w z = T z := update_of_ne ne _ _
    simp only [lawWith, mean_bind]
    rcases h : T z with _ | a
    · rw [ro_none ν h, ro_none ν (e.trans h), mean_map, mean_map]
      refine congrArg _ (funext fun a => ?_)
      rw [update_comm ne.symm]
      exact ih a (hk a) _
    · rw [ro_some ν h, ro_some ν (e.trans h), mean_pure, mean_pure]
      exact ih a (hk a) T

theorem run_known {ν : (z : Z) → PMF (V z)} {T : Tab V} {x : Z} {a : V x} (e : T x = some a) (k : V x → Prog Z V α) :
    lawWith (ro ν) (call x >>= k) T = lawWith (ro ν) (k a) T := by rw [lawWith_call_seq, ro_some ν e, PMF.pure_bind]

theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem lawWith_each_pure {h : (z : Z) → σ → PMF (V z × σ)} {s : σ} : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α},
    (∀ i, lawWith h (f i) s = .pure (v i, s)) → lawWith h (each n f) s = .pure (v, s)
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; rfl
  | n + 1, f, v, e => by
    rw [each_succ, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, lawWith_each_pure (v := Fin.tail v) fun i => e i.succ,
      PMF.pure_bind, lawWith_pure, Fin.cons_self_tail]
end General

variable {S : Shape} {F α : Type}

theorem calls_levels {o : Call S F → Bool} {t : ℕ} (ho : ∀ l h v, (o (.level l h v)).toNat ≤ t) :
    ∀ (r l : ℕ) (h : S.Digest) (v : Fin r → F × F), (levels r l h v).Calls o (r * t)
  | 0, _, _, _ => trivial
  | r + 1, l, h, v => Prog.Calls.bind_le ((Prog.Calls.call _).mono (ho l h (v 0)))
      (fun _ => Prog.Calls.bind (calls_levels ho r _ _ _) fun _ => Prog.Calls.pure _ 0) (by ring_nf; rfl)

theorem calls_coins {o : Call S F → Bool} {t : ℕ} (h₀ : ∀ y, (o (.first y)).toNat ≤ t)
    (h₁ : ∀ l h v, (o (.level l h v)).toNat ≤ t) (h₂ : ∀ h x, (o (.last h x)).toNat ≤ t) (π : Proof S F) :
    (coins π).Calls o ((S.n + 2) * t) :=
  Prog.Calls.bind_le ((Prog.Calls.call _).mono (h₀ _)) (fun _ => Prog.Calls.bind (calls_levels h₁ _ _ _ _) fun _ =>
    Prog.Calls.bind ((Prog.Calls.call _).mono (h₂ _ _)) fun _ => Prog.Calls.pure _ 0) (by ring_nf; rfl)

theorem run_levels {ν : (c : Call S F) → PMF (Ans S F c)} {T : Tab (Ans S F)} :
    ∀ (r l : ℕ) (h : Fin (r + 1) → S.Digest) (v : Fin r → F × F) (s : Fin r → F),
      (∀ i : Fin r, T (.level (l + i) (h i.castSucc) (v i)) = some (h i.succ, s i)) →
      lawWith (ro ν) (levels r l (h 0) v) T = .pure ((h, s), T)
  | 0, l, h, v, s, _ => by
    have e : (fun _ => h 0) = h := funext fun i => congrArg h (Fin.ext (by omega))
    rw [Subsingleton.elim s Fin.elim0, levels, e]; rfl
  | r + 1, l, h, v, s, e => by
    have ih := run_levels (ν := ν) (T := T) r (l + 1) (Fin.tail h) (Fin.tail v) (Fin.tail s) fun i => by
      have := e i.succ
      rwa [Fin.val_succ, ← add_assoc, add_right_comm] at this
    refine (run_known (show T (.level l (h 0) (v 0)) = some (h 1, s 0) from e 0) _).trans ?_
    refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ih).trans ?_)
    rw [PMF.pure_bind, lawWith_pure, Fin.cons_self_tail, Fin.cons_self_tail]

theorem run_coins {ν : (c : Call S F) → PMF (Ans S F c)} {L : Log S F} {T : Tab (Ans S F)} (hu : Agree (L, T))
    {π : Proof S F} {c : Coins S F} (ch : Chain L π c) : lawWith (ro ν) (coins π) T = .pure (c, T) := by
  have ih := run_levels (ν := ν) (T := T) S.n 0 c.h π.v c.s fun i => by rw [zero_add]; exact (hu _ _).1 (ch.2.1 i)
  refine (run_known ((hu _ _).1 ch.1) _).trans ?_
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ih).trans ((PMF.pure_bind ..).trans ?_))
  exact run_known ((hu _ _).1 ch.2.2) _

/-- A program on the other labels as a program on all calls. -/
def lift {β : Type} (p : Prog S.Other S.Reply β) : Prog (Call S F) (Ans S F) β := p.via fun z => call (Call.other z)

theorem lift_calls {β : Type} {o : Call S F → Bool} (ho : ∀ z, o (.other z) = false) (p : Prog S.Other S.Reply β) :
    (lift p).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨by simp [ho], fun r => (ih r).mono (Nat.zero_le _)⟩

theorem run_lift {β : Type} {ν : (c : Call S F) → PMF (Ans S F c)} {L : Log S F} {T : Tab (Ans S F)} (hu : Agree (L, T))
    {p : Prog S.Other S.Reply β} {b : β} (h : Reads L p b) : lawWith (ro ν) (lift p) T = .pure (b, T) := by
  induction p with
  | ret a => cases h; rfl
  | draw l k ih => cases h
  | ask z k ih => obtain ⟨r, x, y⟩ := h; exact (run_known ((hu _ _).1 x) _).trans (ih r y)

variable [Field F]

/-- The values `Δ` that a checker computes at the cheaters' places, with zeros at the honest places. -/
def deltas (g : Fin S.k → Option (Proof S F × System F S.m S.n)) : Prog (Call S F) (Ans S F) (Fin S.k → F) :=
  each S.k fun p => (g p).elim (pure 0) fun a => delta a.2 a.1 <$> coins a.1

/-- The calls on views. -/
def Call.isView : Call S F → Bool
  | .view _ => true
  | _ => false

theorem deltas_calls (g : Fin S.k → Option (Proof S F × System F S.m S.n)) : (deltas g).Calls Call.isView 0 := by
  have := Prog.Calls.each (o := Call.isView) (a := 0)
    (f := fun p => (g p).elim (pure 0) fun a => delta a.2 a.1 <$> coins a.1) fun p => by
      cases g p
      · trivial
      · exact (calls_coins (t := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) _).map
  exact this

variable (sys : Log S F → S.In → Prog S.Other S.Reply (System F S.m S.n))
  (see : Log S F → S.View → Prog S.Other S.Reply (Fin S.k → Option (Proof S F × System F S.m S.n)))

/-- The answers by which a call under fold escapes, for the system that its origin has. -/
def outs (A : Log S F) (c : Call S F) : Prog (Call S F) (Ans S F) (Ans S F c → Prop) :=
  (origin A c).elim (pure fun _ => False) fun o => (fun E a => ¬ Clash A ∧ escapes E A ⟨c, a⟩) <$> lift (sys o.1 o.2)

/-- Finds the bad answers to the call `c` after the log `A`. For a view these are the weights that cancel values `Δ` which are
not all zero. -/
def bad (A : Log S F) : (c : Call S F) → Prog (Call S F) (Ans S F) (Ans S F c → Prop)
  | .view u => do
    let Δ ← deltas (← lift (see A u))
    pure fun a => (∃ p, Δ p ≠ 0) ∧ total (Prod.snd a) Δ = 0
  | c => outs sys A c

theorem bad_calls (A : Log S F) (c : Call S F) : ∃ o : Call S F → Bool, o c = true ∧ (bad sys see A c).Calls o 0 := by
  have out : ∀ c, (outs sys A c).Calls Call.counts 0 := fun c => by
    unfold outs
    cases origin A c
    · trivial
    · exact (lift_calls (fun _ => rfl) _).map
  rcases c with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | z
  case view => exact ⟨Call.isView, rfl, Prog.Calls.bind (a := 0) (b := 0) (lift_calls (fun _ => rfl) _) fun g =>
    Prog.Calls.bind (a := 0) (b := 0) (deltas_calls g) fun _ => trivial⟩
  case other => exact ⟨fun _ => true, rfl, trivial⟩
  all_goals exact ⟨Call.counts, rfl, out _⟩

theorem bad_rare (two : (2 : F) ≠ 0) {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {ε : ℝ≥0∞}
    (hν : ∀ a, ν a ≤ ε) (A : Log S F) (c : Call S F) :
    Leaves (fun W => mean (answers D ν O c) (fun a => ind (W a)) ≤ c.counts.toNat * (2 * ε)) (bad sys see A c) := by
  have out : ∀ c, Leaves (fun W => mean (answers D ν O c) (fun a => ind (W a)) ≤ c.counts.toNat * (2 * ε)) (outs sys A c) :=
    fun c => by
      unfold outs
      cases origin A c
      · exact (by simp : mean (answers D ν O c) (fun _ => ind False) ≤ _)
      · refine leaves_bind (leaves_true _) fun E _ => ?_
        by_cases hC : Clash A
        · exact (mean_le _ fun _ _ => (ind_neg fun x => x.1 hC).le).trans zero_le
        · exact (mean_ind_mono _ fun _ _ x => x.2).trans (mean_escapes two hν E hC c)
  rcases c with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | z
  case view =>
    refine leaves_bind (leaves_true _) fun g _ => leaves_bind (leaves_true _) fun Δ _ => ?_
    refine (mean_view D ν O u _).le.trans (mean_le _ fun d _ => ?_)
    by_cases n : ∃ p, Δ p ≠ 0
    · refine ((mean_ind_mono _ fun γ _ x => x.2).trans (mean_weights n hν)).trans ?_
      simp only [Call.counts, Bool.toNat_true, Nat.cast_one, one_mul, two_mul]
      exact le_self_add
    · simp [n]
  all_goals exact out _

variable (ν : (c : Call S F) → PMF (Ans S F c))

/-- The chance from the table `T` that the answer of the entry `e` turns out to be bad. -/
def term (A : Log S F) (e : Entry S F) (T : Tab (Ans S F)) : ℝ≥0∞ :=
  mean (lawWith (ro ν) (bad sys see A e.1) T) fun r => ind (r.1 e.2)

/-- The sum of these chances over all new calls. -/
def pot : Log S F → Tab (Ans S F) → ℝ≥0∞
  | [], _ => 0
  | e :: A, T => pot A T + if New A e.1 then term sys see ν A e T else 0

theorem pot_new {T : Tab (Ans S F)} {x : Call S F} (hx : T x = none) :
    ∀ L : Log S F, mean (ν x) (fun a => pot sys see ν L (update T x (some a))) = pot sys see ν L T
  | [] => mean_const _ _
  | e :: A => by
    simp only [pot, mean_add, pot_new hx A]
    split_ifs
    · exact congrArg _ (ro_early ν x _ T hx fun _ _ _ => rfl).symm
    · rw [mean_const]

theorem le_pot {A : Log S F} {e : Entry S F} (T : Tab (Ans S F)) :
    ∀ {L : Log S F}, Enters L A e → term sys see ν A e T ≤ pot sys see ν L T
  | [], h => by simpa using h.1
  | e' :: L, h => by
    rcases enters_cons h with x | ⟨rfl, rfl, n⟩
    · exact (le_pot T x).trans le_self_add
    · rw [pot, if_pos n]; exact le_add_self

variable {ν sys see}

theorem term_fresh (two : (2 : F) ≠ 0) {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {ε : ℝ≥0∞}
    (hν : ∀ a, ν a ≤ ε) (A : Log S F) (c : Call S F) (T : Tab (Ans S F)) :
    mean (answers D ν O c) (fun a => term sys see (answers D ν O) A ⟨c, a⟩ (update T c (some a))) ≤
      c.counts.toNat * (2 * ε) := by
  obtain ⟨o, ho, hc⟩ := bad_calls sys see A c
  refine (congrArg _ (funext fun a => ro_unread _ ho _ (fun W : Ans S F c → Prop => ind (W a)) hc T)).le.trans ?_
  rw [mean_comm]
  exact mean_le _ fun r hr => lawWith_leaves (bad_rare sys see two hν A c) T r hr

theorem fooled_le {L : Log S F} {T : Tab (Ans S F)} (hu : Agree (L, T)) :
    ind (FooledRead sys see L ∧ ¬ Clash L) ≤ pot sys see ν L T := by
  by_cases h : FooledRead sys see L ∧ ¬ Clash L
  swap
  · simp [ind_neg h]
  obtain ⟨⟨A, u, d, γ, Δ, g, he, hg, all, p, π, E, hp, n, pass⟩, hC⟩ := h
  refine (ind_le_one _).trans ?_
  by_cases z : Δ p = 0
  · obtain ⟨c, B, ch, e, hB, rd⟩ := all p π E hp
    obtain ⟨A', e', he', ho, esc⟩ := esc_of_chain hC hu.single ch hB n (e ▸ z)
    refine le_trans ?_ (le_pot sys see ν T he')
    have : bad sys see A' e'.1 = outs sys A' e'.1 := by
      obtain ⟨_ | _ | _ | _ | _, a⟩ := e'
      case view => cases ho
      all_goals rfl
    simp only [term, this, outs, ho, Option.elim, lawWith_map, run_lift hu rd, PMF.pure_map, mean_pure]
    rw [ind_pos ⟨he'.clean hC, esc⟩]
  · obtain ⟨hon, tot⟩ := pass.resolve_left z
    have run : lawWith (ro ν) (deltas g) T = .pure (Δ, T) := lawWith_each_pure fun q => by
      rcases e : g q with _ | ⟨π', E'⟩
      · rw [hon q e]; rfl
      · obtain ⟨c, B, ch, e', -⟩ := all q π' E' e
        simp only [Option.elim, lawWith_map, run_coins hu ch, PMF.pure_map, e']
    refine le_trans ?_ (le_pot sys see ν T he)
    simp only [term, bad, lawWith_seq, run_lift hu hg, PMF.pure_bind, run, lawWith_pure, mean_pure]
    rw [ind_pos ⟨⟨p, z⟩, tot⟩]

theorem fiatShamirRead : FiatShamirRead := by
  intro S F α _ two D ν O ε hν sys see P Q hP
  rw [chance_eq]
  refine (mean_le_budget (Ψ := fun m u => pot sys see (answers D ν O) u.1 u.2 + m * (2 * ε))
    (φ := fun u => ind (FooledRead sys see u.1 ∧ ¬ Clash u.1)) agree_host ?_
    (fun u _ hu => (fooled_le hu).trans le_self_add) hP agree_start).trans_eq (zero_add _)
  rintro c ⟨L, T⟩ m hu
  rcases e : T c with _ | a
  · rw [mean_host_none e fun u => pot sys see (answers D ν O) u.1 u.2 + m * (2 * ε), mean_add_const, Nat.cast_add, add_mul,
      add_comm ((m : ℝ≥0∞) * _), ← add_assoc, ← pot_new sys see _ e L]
    gcongr
    refine le_trans ?_ (add_le_add le_rfl (term_fresh (sys := sys) (see := see) (D := D) (O := O) two hν L c T))
    rw [← mean_add]
    refine mean_mono _ fun a _ => ?_
    rw [pot]; gcongr; split_ifs <;> simp
  · rw [mean_host_some e fun u => pot sys see (answers D ν O) u.1 u.2 + m * (2 * ε), pot, if_neg (hu.not_new e), add_zero]
    gcongr
    exact Nat.le_add_right _ _

theorem fooledRead_of_fooled {sys : S.In → System F S.m S.n} {see : S.View → Fin S.k → Option (Proof S F)} {L : Log S F}
    (hS : Single L) (h : Fooled sys see L) :
    FooledRead (fun _ y => pure (sys y)) (fun _ u => pure fun p => (see u p).map fun π => (π, sys π.y)) L := by
  obtain ⟨u, d, γ, Δ, hv, all, p, π, hp, n, pass⟩ := h
  obtain ⟨A, hA⟩ := exists_enters hS hv
  refine ⟨A, u, d, γ, Δ, _, hA, rfl, fun q π' E e => ?_, p, π, _, by simp [hp], n, by simpa using pass⟩
  obtain ⟨π'', e', x⟩ := Option.map_eq_some_iff.1 e
  cases x
  obtain ⟨c, ch, z⟩ := all q _ e'
  obtain ⟨B, hB⟩ := exists_enters hS ch.1
  exact ⟨c, B, ch, z, hB, rfl⟩

theorem fiatShamir : FiatShamir := by
  intro S F α _ two D ν O ε η hν hD sys see P Q hP
  have a : chance D ν O P (fun L => Fooled sys see L ∧ ¬ Clash L) ≤ Q * (2 * ε) :=
    (chance_mono fun L hS x => ⟨fooledRead_of_fooled hS x.1, x.2⟩).trans (fiatShamirRead two D ν O ε hν _ _ P Q hP)
  refine ⟨a, le_trans ?_ (add_le_add a (clashes D ν O η hD P Q hP))⟩
  exact (mean_ind_mono _ fun r _ x => by tauto).trans (mean_ind_or_le _ _ _)

end Pingo.Folding
