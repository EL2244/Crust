import Selection.Spec.Hidden
import Selection.Proof.Ratio.Fresh
/-! The lemma on hidden calls. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {α β : Type}

section
variable {O : Sig} (C : CipherIn O κ n)

theorem loggedFrom_bind (p : Prog O α) (k : α → Prog O β) (Q) :
    loggedFrom C (p.bind k) Q = (loggedFrom C p Q).bind fun r => loggedFrom C (k r.1) r.2 := simulate_bind ..

@[simp] theorem loggedFrom_pure (a : α) (Q) : loggedFrom C (.pure a) Q = .pure (a, Q) := rfl

theorem loggedFrom_coinsOnly (p : P0 α) (Q) :
    loggedFrom C (coinsOnly p) Q = (coinsOnly p).bind fun a => .pure (a, Q) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

/-- The log does not change the output. -/
theorem expect_loggedFrom (f) (p : Prog O α) (Q) (g : α → Rat) :
    (withFns f (loggedFrom C p Q)).expect (fun r => g r.1) = (withFns f p).expect g := by
  induction p generalizing Q with
  | pure a => rfl
  | unif n k ih => simp only [loggedFrom, simulate_unif, withFns_unif, expect_unif]; exact avg_congr fun i => ih i Q
  | query q k ih => exact ih _ _
end

theorem vec_dominated {V : Type} {s : P0 (α × V)} {r : P0 α} {W : V → Rat} {Ws : List V → Rat} (hW : ∀ vs, 0 ≤ Ws vs)
    (h0 : Ws [] = 1) (hWs : ∀ vs v, Ws (vs ++ [v]) = Ws vs * W v)
    (h : ∀ G : α → Rat, (∀ a, 0 ≤ G a) → s.expect (fun x => W x.2 * G x.1) ≤ r.expect G) (m : Nat)
    (G : List α → Rat) (hG : ∀ l, 0 ≤ G l) :
    (vec s m).expect (fun xs => Ws (xs.toList.map (·.2)) * G (xs.toList.map (·.1))) ≤
      (vec r m).expect fun xs => G xs.toList := by
  induction m generalizing G with
  | zero => simp [vec, h0]
  | succ m ih =>
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, List.map_append, List.map_cons, List.map_nil, hWs,
      Rat.mul_assoc, expect_mul_left]
    refine Rat.le_trans (expect_mono _ fun xs => Rat.mul_le_mul_of_nonneg_left
      (h (fun a => G (xs.toList.map (·.1) ++ [a])) fun _ => hG _) (hW _)) ?_
    exact ih (fun l => r.expect fun a => G (l ++ [a])) fun _ => expect_nonneg _ fun _ => hG _

theorem vec_law {s : P0 β} {r : P0 α} (φ : β → α) (h : ∀ G : α → Rat, s.expect (fun x => G (φ x)) = r.expect G)
    (m : Nat) (G : List α → Rat) :
    (vec s m).expect (fun xs => G (xs.toList.map φ)) = (vec r m).expect fun xs => G xs.toList := by
  induction m generalizing G with
  | zero => simp [vec]
  | succ m ih =>
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, List.map_append, List.map_cons, List.map_nil]
    rw [← ih fun l => r.expect fun a => G (l ++ [a])]
    congr 1; funext xs
    exact h fun a => G (xs.toList.map φ ++ [a])

variable {S : Scheme} (T : Transcripts S κ n) (C : CipherIn S.O κ n)

noncomputable def weight (E : Cipher κ n) (H : List (Call κ n)) : Rat := ind (E.Holds H) * 2 ^ (n * H.length)

theorem weight_nonneg (E : Cipher κ n) (H) : 0 ≤ weight E H :=
  Rat.mul_nonneg (ind_nonneg _) (Rat.le_of_lt (two_pow_pos _))

theorem weight_append (E : Cipher κ n) (H H') : weight E (H ++ H') = weight E H * weight E H' := by
  simp only [weight, holds_append, ind_and, List.length_append, Nat.mul_add, pow_add']; grind

theorem expect_allHidden_cons (pk w v vs) (g : List (Call κ n) → Rat) :
    (T.allHidden pk w (v :: vs)).expect g =
      (T.further v).expect fun b => (T.allHidden pk w vs).expect fun H => g (T.hidden pk w v b ++ H) := by
  simp [Transcripts.allHidden, mapList, expect_bind]

theorem expect_allHidden_nil (pk w) (g : List (Call κ n) → Rat) : (T.allHidden pk w []).expect g = g [] := rfl

theorem weight_snoc (E pk w vs v) : (T.allHidden pk w (vs ++ [v])).expect (weight E) =
    (T.allHidden pk w vs).expect (weight E) * (T.further v).expect fun b => weight E (T.hidden pk w v b) := by
  induction vs with
  | nil => simp [expect_allHidden_cons, expect_allHidden_nil, weight, ind_true, Cipher.Holds]
  | cons u vs ih =>
    simp only [List.cons_append, expect_allHidden_cons, weight_append, expect_mul_left, ih]
    simp only [← Rat.mul_assoc, expect_mul_right]

variable {T C}

theorem session_dominated {sim E pk w ch} (h : T.FitAt C sim E pk w ch) (G : S.Triple → Rat) (hG : ∀ t, 0 ≤ G t) :
    (T.seen ch).expect (fun v => (T.further v).expect (fun b => weight E (T.hidden pk w v b)) *
      (withFns (C.fns E) (T.hybrid pk w ch v)).expect G) ≤ (withFns (C.fns E) (S.realTriple pk w ch)).expect G := by
  rw [h.real G]
  simp only [bind_eq, withFns_bind, withFns_coinsOnly, expect_bind]
  let pair : P0 (T.Seen × T.Further) := (T.seen ch).bind fun v => (T.further v).bind fun b => .pure (v, b)
  have hm (v b) : mass pair (v, b) = mass (T.seen ch) v * mass (T.further v) b := mass_pair ..
  have := expect_le_of_inj (p := pair) (q := T.coins ch)
    (f := fun x => weight E (T.hidden pk w x.1 x.2) * (withFns (C.fns E) (T.hybrid pk w ch x.1)).expect G)
    (g := fun ρ => (withFns (C.fns E) (T.real pk w ch ρ)).expect G) (fun _ => expect_nonneg _ hG)
    (fun x => T.Holds E pk w ch x.1 x.2) (fun x => T.roots pk w x.1 x.2) (fun x y => h.unique _ _ _ _)
    (fun x hx hn => ?_) fun x hx => ?_
  · refine Rat.le_trans (le_of_eq' ?_) this
    simp only [pair, expect_bind, expect_pure]
    congr 1; funext v
    rw [Rat.mul_comm, ← expect_mul_left]; simp only [Rat.mul_comm]
  · have : All (fun x => 0 < mass (T.seen ch) x.1 ∧ 0 < mass (T.further x.1) x.2) pair :=
      (all_mass_pos _).bind fun v hv => (all_mass_pos _).bind fun b hb => ⟨hv, hb⟩
    have ⟨h1, h2⟩ := All.of_mass this hx
    rw [weight, ind_false fun h3 => hn ⟨h1, h2, h3⟩]; simp
  · rw [h.yields _ _ hx G, hm, weight, ind_true hx.2.2, Rat.one_mul, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (h.count _ _ hx) (expect_nonneg _ hG)

variable (T)

/-- The ideal world, the output of the distinguisher, and the hidden calls. -/
def named (qp : Nat) (D : S.Distinguisher) : Prog S.O (Bool × List (Call κ n)) :=
  S.gen.bind fun k => (vec (T.idealSession k.1 k.2) qp).bind fun ss => (D k.1 (ss.toList.map (·.1))).bind fun o =>
    (coinsOnly (T.allHidden k.1 k.2 (ss.toList.map (·.2)))).bind fun H => .pure (o, H)

variable {T}

theorem clashProb_eq (E qp D) : T.clashProb C E qp D =
    (withFns (C.fns E) (C.logged (named T qp D))).expect fun r => ind (clashes r.1.2 r.2 = true) := by
  simp [Transcripts.clashProb, Transcripts.idealWorld, named, prob_eq, logged_eq, loggedFrom_bind,
    loggedFrom_coinsOnly, expect_bind]

theorem expect_zkGame (f triple qp D) (g : Bool → Rat) : (withFns f (S.zkGame triple qp D)).expect g =
    (withFns f S.gen).expect fun k => (vec ((vec (bits S.h) S.c).bind fun R => (withFns f (S.sel R)).bind fun ch =>
      (withFns f (triple k.1 k.2 ch)).bind fun t => .pure (R, t)) qp).expect fun ss =>
        (withFns f (D k.1 ss.toList)).expect g := by
  simp [Scheme.zkGame, expect_bind]

theorem named_ideal {sim} (h : T.Fit C sim) {E} (hE : E.Valid) (qp D) (g : Bool → Rat) :
    (withFns (C.fns E) (named T qp D)).expect (fun r => g r.1) =
      (withFns (C.fns E) (S.zkGame (fun pk _ => sim pk) qp D)).expect g := by
  simp only [expect_zkGame, named, withFns_bind, expect_bind, withFns_pure, expect_pure, expect_const, withFns_vec]
  refine expect_congr_on (all_mass_pos _) fun k hk => vec_law Prod.fst (fun G => ?_) qp
    fun l => (withFns (C.fns E) (D k.1 l)).expect g
  simp only [Transcripts.idealSession, bind_eq, pure_eq, withFns_bind, expect_bind, withFns_pure, expect_pure,
    withFns_vec, withFns_bits, withFns_coinsOnly]
  congr 1; funext R; congr 1; funext ch
  rw [(h E k.1 k.2 ch hE hk).ideal]
  simp [expect_bind]

theorem named_real {sim} (h : T.Fit C sim) {E} (hE : E.Valid) (qp D) (g : Bool → Rat) (hg : ∀ b, 0 ≤ g b) :
    (withFns (C.fns E) (named T qp D)).expect (fun r => weight E r.2 * g r.1) ≤
      (withFns (C.fns E) (S.zkGame S.realTriple qp D)).expect g := by
  simp only [expect_zkGame, named, withFns_bind, expect_bind, withFns_pure, expect_pure, withFns_vec,
    withFns_coinsOnly]
  refine expect_mono_on (all_mass_pos _) fun k hk => Rat.le_trans (le_of_eq' ?_) (vec_dominated
    (s := withFns (C.fns E) (T.idealSession k.1 k.2))
    (fun vs => expect_nonneg _ (weight_nonneg E)) ?_ (weight_snoc T E k.1 k.2)
    (fun G hG => ?_) qp
    (fun l => (withFns (C.fns E) (D k.1 l)).expect g) fun _ => expect_nonneg _ hg)
  · congr 1; funext ss
    rw [← expect_mul_left]; congr 1; funext o
    rw [Rat.mul_comm, ← expect_mul_left]; simp only [Rat.mul_comm]
  · simp [expect_allHidden_nil, weight, ind_true, Cipher.Holds]
  · simp only [Transcripts.idealSession, bind_eq, pure_eq, withFns_bind, expect_bind, withFns_pure, expect_pure,
      withFns_vec, withFns_bits, withFns_coinsOnly, expect_mul_left]
    exact expect_mono _ fun R => expect_mono _ fun ch =>
      session_dominated (h E k.1 k.2 ch hE hk) (fun t => G (R, t)) fun _ => hG _

theorem expect_false (p : P0 Bool) : p.expect (fun o => ind (o = false)) = 1 + -1 * p.expect fun o => ind (o = true) := by
  rw [← expect_mul_left, ← expect_const p 1, ← expect_add]
  congr 1; funext o; cases o <;> simp [ind] <;> grind

/-- `p` runs the ideal world and names the hidden calls. -/
theorem adv_le_clash {O : Sig} (C : CipherIn O κ n) (p : Prog O (Bool × List (Call κ n))) {real ideal : Prog O Bool}
    {clash : Cipher κ n → Rat}
    (hi : ∀ E : Cipher κ n, E.Valid → ∀ g : Bool → Rat,
      (withFns (C.fns E) p).expect (fun r => g r.1) = (withFns (C.fns E) ideal).expect g)
    (hr : ∀ E : Cipher κ n, E.Valid → ∀ g : Bool → Rat, (∀ b, 0 ≤ g b) →
      (withFns (C.fns E) p).expect (fun r => weight E r.2 * g r.1) ≤ (withFns (C.fns E) real).expect g)
    (hc : ∀ E, (withFns (C.fns E) (C.logged p)).expect (fun r => ind (clashes r.1.2 r.2 = true)) ≤ clash E) :
    let adv := icm fun E => (withFns (C.fns E) real).prob - (withFns (C.fns E) ideal).prob
    adv ≤ icm clash ∧ -adv ≤ icm clash := by
  have key (b : Bool) : icm (fun E => (withFns (C.fns E) ideal).expect fun o => ind (o = b)) ≤
      icm (fun E => (withFns (C.fns E) real).expect fun o => ind (o = b)) + icm clash := by
    have h1 := freshCalls _ κ n C _ p (·.2) (fun r => ind (r.1 = b)) fun _ => ind_nonneg _
    have h2 := expect_mono_on (all_valid κ n) fun E hE => hr E hE (fun o => ind (o = b)) fun _ => ind_nonneg _
    have h3 : icm (fun E => (withFns (C.fns E) ideal).expect fun o => ind (o = b)) ≤
        icm (fun E => (withFns (C.fns E) (C.logged p)).expect fun r =>
          if clashes r.1.2 r.2 then 0 else ind (r.1.1 = b)) + icm clash := by
      simp only [icm, ← expect_add]
      refine expect_mono_on (all_valid κ n) fun E hE => Rat.le_trans ?_ (Rat.add_le_add_left.2 (hc E))
      rw [← hi E hE, ← expect_loggedFrom C _ _ [], ← expect_add]
      refine expect_mono _ fun r => ?_
      split
      · rename_i hc; rw [ind_true hc]; have := ind_le_one (r.1.1 = b); grind
      · rename_i hc; rw [ind_false hc]; simp
    refine Rat.le_trans h3 (Rat.add_le_add_right.2 (Rat.le_trans h1 (Rat.le_trans (le_of_eq' ?_) h2)))
    unfold icm
    congr 1; funext E; congr 1; funext r
    unfold weight; split <;> rename_i hc
    · rw [ind_true hc, Rat.one_mul]
    · rw [ind_false hc]; simp
  have h1 := key true
  have h2 := key false
  have h3 (x y : Rat) : x - y = x + -1 * y := by grind
  simp only [expect_false, icm, prob_eq, h3, expect_add, expect_mul_left, expect_const] at h1 h2 ⊢
  grind

theorem hiddenCalls : HiddenCalls := fun _ _ _ C T _ h qp D =>
  adv_le_clash C (named T qp D) (fun _ hE => named_ideal h hE qp D) (fun _ hE => named_real h hE qp D)
    fun E => le_of_eq' (clashProb_eq E qp D).symm

end Selection.Ratio
