import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingVeil
/-! # Hidden names whose rests are known at their first use alone

A handle may read any rest until its first use fixes the rests that it fits. One use of hiding makes all values under its name private. A second use gives
the rests that it does not fit back to the oracle. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Many
open Classical Function Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (Upto both_ask)
open MoulinMajority.Sealed (own_of_cost weighs_zero near_then near_widen)
open MoulinMajority.Sealed.Many (grown grown_at)
open Common hiding put put_self put_ne
open scoped ENNReal
variable {N K X Z Q α β σ : Type} {Y : X → Type} {V : Z → Type} {R : Q → Type}

def isEval : Ask N K X ⊕ Z → Bool | .inl (.eval ..) => true | _ => false
section
variable {may fits : K → X → Prop} {m : ℕ} {d₀ : List K} [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x)) (μ : (z : Z) → PMF (V z))
  (r : (q : Q) → σ → Prog _ (Up N K Y V) (R q × σ)) (p₀ : PMF β) (s₀ : β → σ)
/-- The way back, if no call reads under a hidden name. -/
theorem unveiled [∀ x, Countable (Y x)] (free : ∀ k ∉ d₀, ∀ x, may k x) (nd : d₀.Nodup) (o : Q → Bool)
    (marked : ∀ q s, o q → ∃ c, ∃ f : Up N K Y V c → R q, r q s = .ask c (fun y => .ret (f y, s)) ∧ isOpen c)
    (quiet : ∀ q s, ¬ o q → Upto isAsk (r q s) 0) (plain : ∀ q s, ¬ o q → Upto isEval (r q s) 0) (B : Caller R) (v : Gains) (hv : v.Bounds o B)
    (h : ∀ b, Fair may fits m (runOut (B ()) r (s₀ b)) ⟨d₀, [], []⟩ fun _ _ => True) :
    Near (avg p₀ fun b => lazy (lowLaw ν μ) (runOut (runOut (B ()) r (s₀ b)) (low may fits true) []) (fun _ => none) true).toReal
      (avg p₀ fun b => lazy (lowLaw ν μ) (runOut (runOut (B ()) r (s₀ b)) (low may fits false) []) (fun _ => none) true).toReal (v.hideX 1 0 (m / Fintype.card N))
      (v.hideE 1 0 (m / Fintype.card N) + m ^ 2 / (2 * Fintype.card N)) := by
  let junk (x : X) : Y x := (ν x).support_nonempty.some
  have start : Agree (N := N) (Y := Y) (V := V) fits m d₀ ⟨d₀, [], []⟩ [] [] (fun _ => none) fun _ => none :=
    ⟨nd, List.prefix_refl _, nofun, rfl, .nil, nofun, fun _ _ u => heq_none (by cases u <;> rfl), fun _ _ => rfl, fun _ _ => rfl⟩
  have prof (o' : Hop.Keyed.Call N (mayAt may m d₀) → Bool) (w : ∀ n x, o' (.ask n x) = true) :
      (numbering may m d₀ junk μ r p₀ s₀).Profile o o' (max · 1) := fun q s u => by
    obtain ⟨c, f, e, n⟩ := marked q s.1 u
    rcases c with (⟨a, x⟩ | ⟨a, x⟩ | a | a) | z
    · exact ⟨.ask (.inl (.ask a x)) fun y => .ret (f y), by simp only [numbering, Law.nest, e]; rfl, fun k => And.intro (w a x) ⟨le_max_left .., fun _ => trivial⟩⟩
    · cases n
    · cases n
    · cases w : s.2.2.find? (·.1 = a) with
      | some p => exact ⟨.ret (f p.2), by simp only [numbering, Law.nest, e, Prog.serve, step, w]; rfl, fun k => trivial⟩
      | none => exact ⟨.ask (.inr (.inr a)) fun y => .ret (f y), by simp only [numbering, Law.nest, e, Prog.serve, step, w]; rfl,
          fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · exact ⟨.ask (.inr (.inl z)) fun y => .ret (f y), by simp only [numbering, Law.nest, e]; rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
  have own (c : Ask N K X ⊕ Z → Bool) (o' : Hop.Keyed.Call N (mayAt may m d₀) → Bool) (a : ∀ n x, c (.inl (.ask n x)) = false → o' (.ask n x) = false)
      (b : ∀ k x, c (.inl (.eval k x)) = false → ∀ j ok, o' (.eval j x ok) = false) (s : ∀ j, o' (.show j) = false) (calls : ∀ q s, ¬ o q → Upto c (r q s) 0) :
      (numbering may m d₀ junk μ r p₀ s₀).Own o (onBelow o') B 0 := by
    have calm {β : Type} (p : Prog _ (Up N K Y V) β) (u : Law.Calls c p 0) (d) : Upto (onBelow o') (p.serve (step may m d₀ junk) d) 0 := by
      induction p generalizing d with
      | ret a => exact .ret _
      | draw q k ih => exact ⟨fun b w => (ih b (u b w) d).1⟩
      | ask x k ih =>
        refine Upto.then (p := step may m d₀ junk x d) ?_ fun y => ih y.1 (Law.calls_mono (u.2 y.1) (Nat.sub_le ..)) y.2
        have z : c x = false := by simpa using u.1
        rcases x with (⟨n, x⟩ | ⟨n, x⟩ | n | n) | z
        · exact ⟨(congrArg Bool.toNat (a n x z)).le, fun _ => trivial⟩
        · simp only [step]; split_ifs; exacts [⟨(congrArg Bool.toNat (b n x z ..)).le, fun _ => trivial⟩, .ret _]
        · simp only [step]; split_ifs; exacts [⟨(congrArg Bool.toNat (s _)).le, fun _ => trivial⟩, .ret _]
        · simp only [step]; split; exacts [.ret _, ⟨le_rfl, fun _ => trivial⟩]
        · exact ⟨le_rfl, fun _ => trivial⟩
    exact own_of_cost (numbering may m d₀ junk μ r p₀ s₀) o _ (fun _ => 0) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
      (fun q s u _ => (calm _ (calls q s.1 u).1 s.2).map _) (fun _ _ => .ret _) B 0 (fun _ => weighs_zero _) fun _ => MoulinMajority.Sessions.calls_none _
  let o' : Hop.Keyed.Call N (mayAt may m d₀) → Bool := (· matches .ask ..)
  have gains := (tools.passes _ _ _ _ _ _ _ _ (numbering may m d₀ junk μ r p₀ s₀) o o' _ (prof o' fun _ _ => rfl)).1 ⟨(s₀ p₀.support_nonempty.some, [], [])⟩ B v 0
    (own isAsk o' nofun (fun _ _ _ _ _ => rfl) (fun _ => rfl) quiet) hv
  have e' : (fun q : Hop.Keyed.Call N (mayAt may m d₀) => !!Veil.isEval _ q) = Veil.isEval _ := funext fun _ => Bool.not_not _
  have none := (tools.passes _ _ _ _ _ _ _ _ (numbering may m d₀ junk μ r p₀ s₀) o (!Veil.isEval _ ·) _ (prof _ fun _ _ => rfl)).2.1 B 0
    (by rw [e']; exact own isEval _ (fun _ _ _ => rfl) nofun (fun _ => rfl) plain) ()
  rw [e'] at none
  have k := Veil.back (mayAt may m d₀) ν m ((numbering may m d₀ junk μ r p₀ s₀).run B) (v.under (max · 1) 0)
    (fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) (by convert gains using 2; rename_i x; cases x <;> rfl) none
  simp only [Gains.under, max_self, mul_zero, add_zero, Fintype.card_fin] at k
  have e (late) := (lazy_drawn p₀ _ _).symm.trans
    (numbered junk ν μ free late (.draw p₀ fun b => runOut (B ()) r (s₀ b)) ⟨d₀, [], []⟩ [] [] _ _ (fun b _ => h b) start)
  rwa [box_eq, box_eq, ← e, ← e] at k
end

/-! ## The second layer -/
abbrev Wider (K : Type) (Y : X → Type) (V : Z → Type) : Z ⊕ K × X → Type := Two V fun z => Y z.2
variable (fits : K → X → Prop)
/-- The first handle shown with the name n, if it fits x. -/
def fitting (s : List (K × N)) (n : N) (x : X) : Option (K × N) := (s.find? (·.2 = n)).filter (fits ·.1 x)
/-- Private values are read beside the box. -/
def parted : (c : Ask N K X ⊕ Z) → List (K × N) → Prog _ (Up N K Y (Wider K Y V)) (Up N K Y V c × List (K × N))
  | .inl (.ask n x), s => match fitting fits s n x with
    | some p => .ask (.inr (.inr (p.1, x))) fun y => .ret (y, s)
    | none => .ask (.inl (.ask n x)) fun y => .ret (y, s)
  | .inl (.eval k x), s => .ask (.inr (.inr (k, x))) fun y => .ret (y, s)
  | .inl (.show k), s => .ask (.inl (.show k)) fun n => .ret (n, s ++ [(k, n)])
  | .inl (.peek k), s => .ask (.inl (.peek k)) fun n => .ret (n, s)
  | .inr z, s => .ask (.inr (.inl z)) fun y => .ret (y, s)
/-- A call at a shown name reads the oracle if the first handle with this name does not fit. -/
def loose : (c : Ask N K X ⊕ Z) → List (K × N) → Prog _ (Low N K Y V) (Up N K Y V c × List (K × N))
  | .inl (.ask n x), s => match fitting fits s n x with
    | some p => .ask (.inl (.own p.1 x)) fun y => .ret (y, s)
    | none => .ask (.inl (.base n x)) fun y => .ret (y, s)
  | c, s => low fits (fun _ _ => True) true c s
def moved : Spot N K X ⊕ Z → Spot N K X ⊕ Z ⊕ K × X | .inl (.own k x) => .inr (.inr (k, x)) | .inl c => .inl c | .inr z => .inr (.inl z)
def movedAs : (z : Spot N K X ⊕ Z) → Low N K Y (Wider K Y V) (moved z) → Low N K Y V z
  | .inl (.own ..), y | .inl (.base ..), y | .inl (.name _), y | .inl (.near ..), y | .inr _, y => y
def moving (z : Spot N K X ⊕ Z) : Prog _ (Low N K Y (Wider K Y V)) (Low N K Y V z) := movedAs z <$> call (moved z)
theorem parted_eq (late : Bool) (h : (c : Ask N K X ⊕ Z) → List (K × N) → Prog _ (Low N K Y V) (Up N K Y V c × List (K × N)))
    (u : ∀ x s, (parted fits x s).serve (low (fun _ _ => True) (fun _ _ => False) late) s = (fun y => (y, y.2)) <$> (h x s).via moving)
    (p : Prog _ (Up N K Y V) α) : runOut (runOut p (parted fits) []) (low (fun _ _ => True) (fun _ _ => False) late) [] = (runOut p h []).via moving :=
  (MoulinMajority.Sessions.via_call' _).symm.trans (runOut_joint (a := id) (b := id)
    (fun x s => ⟨(h x s).via moving, (MoulinMajority.Sessions.via_call' _).trans (u x s), (LawfulFunctor.id_map _).symm⟩) p [])
theorem parted_late (x : Ask N K X ⊕ Z) (s) : (parted (Y := Y) (V := V) fits x s).serve (low (fun _ _ => True) (fun _ _ => False) true) s =
    (fun y => (y, y.2)) <$> (low (fun _ _ => True) fits true x s).via moving := by
  rcases x with (⟨n, x⟩ | _ | _ | _) | _
  any_goals rfl
  rw [low_late (P := (·.2 = n)) (by simp)]
  simp only [parted, fitting]
  cases e : s.find? (·.2 = n) with
  | none =>
    show (low _ _ true (.inl (.ask n x)) s).bind _ = _
    rw [low_late (P := (·.2 = n)) (by simp), e]; rfl
  | some p =>
    by_cases f : fits p.1 x
    · simp only [Option.filter_some, f, decide_true, if_true]; rfl
    · simp only [Option.filter_some, f, decide_false, Bool.false_eq_true, if_false]
      show (low _ _ true (.inl (.ask n x)) s).bind _ = _
      rw [low_late (P := (·.2 = n)) (by simp), e]; simp only [if_false]; rfl
theorem parted_early (x : Ask N K X ⊕ Z) (s) : (parted (Y := Y) (V := V) fits x s).serve (low (fun _ _ => True) (fun _ _ => False) false) s =
    (fun y => (y, y.2)) <$> (loose fits x s).via moving := by
  rcases x with (⟨n, x⟩ | _ | _ | _) | _
  any_goals rfl
  simp only [parted, loose]
  cases fitting fits s n x <;> rfl
variable {fits} {m : ℕ}
theorem grown_le {d d' : List K} (nd : d.Nodup) (h : d ⊆ d') (k : K) : (grown d k).length ≤ (grown d' k).length :=
  ((grown_nodup nd k).subperm fun _ u => mem_grown.2 ((mem_grown.1 u).imp_left (h ·))).length_le
theorem parted_fair (p : Prog _ (Up N K Y V) α) : ∀ g d s, Fair (fun _ _ => True) fits m p g (fun _ _ => True) → d.Nodup → d ⊆ g.d →
    Fair (fun _ _ => True) (fun _ _ => False) m (runOut p (parted fits) s) { g with d := d } fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => trivial
  | draw q k ih => exact fun g d s h nd u b w => ih b g d s (h b w) nd u
  | ask x k ih =>
    intro g d s h nd u
    rw [runOut_ask]
    rcases x with (⟨n, x⟩ | ⟨a, x⟩ | a | a) | z
    · simp only [parted]
      cases fitting fits s n x <;> exact ⟨trivial, fun y => ih y g d s (h.2 y) nd u⟩
    · exact ⟨trivial, fun y => ih y { g with d := grown g.d a } d s (h.2 y) nd fun _ w => mem_grown.2 (.inl (u w))⟩
    · exact ⟨⟨h.1.1, (grown_le nd u a).trans h.1.2⟩, fun y => ih y _ _ _ (h.2 y) (grown_nodup nd a) fun _ w => mem_grown.2 ((mem_grown.1 w).imp_left (u ·))⟩
    · refine ⟨h.1.imp_right (mt (u ·)), fun y => ?_⟩
      have := ih y _ d s (h.2 y) nd (by rw [Ghost.next]; split_ifs <;> exact u)
      simp only [Ghost.next] at this ⊢
      split_ifs at this ⊢ <;> exact this
    · exact ⟨trivial, fun y => ih y g d s (h.2 y) nd u⟩

/-! ## Equal names -/
/-- The shown names are in the table and differ, and no other name of a handle that may be shown has been read. -/
structure Unlike (g : Ghost K) (s : List (K × N)) (T : Tab (Low N K Y V)) : Prop where
  (nodup : g.d.Nodup) (out : g.out = s.map (·.1)) (used : g.out ⊆ g.d)
  known : ∀ p ∈ s, T (.inl (.name p.1)) = some p.2
  fresh : ∀ k ∉ g.out, k ∉ g.dead → T (.inl (.name k)) = none
  apart : ∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 → p.1 = q.1
theorem Unlike.find {g : Ghost K} {s : List (K × N)} {T : Tab (Low N K Y V)} (h : Unlike g s T) (n : N) (x : X) :
    fitting fits s n x = s.find? fun p => p.2 = n ∧ fits p.1 x := by
  have apart := h.apart
  unfold fitting
  clear h
  induction s with
  | nil => rfl
  | cons p s ih =>
    by_cases e : p.2 = n
    · by_cases f : fits p.1 x
      · simp [e, f]
      · rw [List.find?_cons_of_pos (by simpa using e), Option.filter_some, if_neg (by simpa using f), eq_comm, List.find?_eq_none]
        intro q w c
        obtain ⟨a, b⟩ : q.2 = n ∧ fits q.1 x := by simpa using c
        exact f (apart q w p (.head _) (a.trans e.symm) ▸ b)
    · rw [List.find?_cons_of_neg (by simpa using e), List.find?_cons_of_neg (by simp [e])]
      exact ih fun a u b w => apart a (.tail _ u) b (.tail _ w)
variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x)) (μ : (z : Z) → PMF (V z))
theorem loose_le (p : Prog _ (Up N K Y V) Bool) : ∀ g s T, Fair (fun _ _ => True) fits m p g (fun _ _ => True) → Unlike g s T →
    lazy (lowLaw ν μ) (runOut p (loose fits) s) T true ≤ lazy (lowLaw ν μ) (runOut p (low fits (fun _ _ => True) true) s) T true +
      (m - g.out.toFinset.card : ℕ) * (m * (Fintype.card N : ℝ≥0∞)⁻¹) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => le_self_add
  | draw q k ih =>
    intro g s T c h
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T).ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b w => ih b g s T (c b w) h
  | ask x k ih =>
    intro g s T c h
    rw [runOut_ask, runOut_ask]
    have off (z : Spot N K X ⊕ Z) (n : ∀ k, z ≠ .inl (.name k)) (v) {d} (nd : d.Nodup) (u : g.d ⊆ d) : Unlike { g with d := d } s (put T z v) :=
      ⟨nd, h.out, fun _ w => u (h.used w), fun p w => (put_ne _ _ (n _).symm).trans (h.known p w), fun k a b => (put_ne _ _ (n _).symm).trans (h.fresh k a b), h.apart⟩
    have seen {a} (o : a ∈ g.out) : ∃ n, (a, n) ∈ s := by
      rw [h.out] at o; obtain ⟨p, w, rfl⟩ := List.mem_map.1 o; exact ⟨p.2, w⟩
    rcases x with (⟨n, x⟩ | ⟨a, x⟩ | a | a) | z
    · rw [low_late (P := fun p => p.2 = n ∧ fits p.1 x) (by simp), loose, h.find]
      cases s.find? fun p => p.2 = n ∧ fits p.1 x with
      | none =>
        exact both_ask (ν := lowLaw (N := N) (K := K) ν μ) (ν' := lowLaw (N := N) (K := K) ν μ) (z := .inl (.base n x)) (z' := .inl (.base n x)) (fun v => v) (PMF.map_id _) Option.map_id'
          fun v => ih v g s _ (c.2 v) (off _ (by nofun) v h.nodup fun _ => id)
      | some p =>
        simp only [if_true]
        exact both_ask (ν := lowLaw (N := N) (K := K) ν μ) (ν' := lowLaw (N := N) (K := K) ν μ) (z := .inl (.own p.1 x)) (z' := .inl (.own p.1 x)) (fun v => v) (PMF.map_id _) Option.map_id'
          fun v => ih v g s _ (c.2 v) (off _ (by nofun) v h.nodup fun _ => id)
    · exact both_ask (ν := lowLaw (N := N) (K := K) ν μ) (ν' := lowLaw (N := N) (K := K) ν μ) (z := .inl (.own a x)) (z' := .inl (.own a x)) (fun v => v) (PMF.map_id _) Option.map_id'
        fun v => ih v { g with d := grown g.d a } s _ (c.2 v) (off _ (by nofun) v (grown_nodup h.nodup a) fun _ w => mem_grown.2 (.inl w))
    · have used : g.out ++ [a] ⊆ grown g.d a := fun _ w => mem_grown.2 ((List.mem_append.1 w).imp (h.used ·) List.mem_singleton.1)
      have out (n : N) : g.out ++ [a] = (s ++ [(a, n)]).map (·.1) := by simp [h.out]
      show lazy _ (.ask (.inl (.name a)) fun n : N => runOut (k n) (loose fits) (s ++ [(a, n)])) T true ≤
        lazy _ (.ask (.inl (.name a)) fun n : N => runOut (k n) (low fits (fun _ _ => True) true) (s ++ [(a, n)])) T true + _
      by_cases o : a ∈ g.out
      · obtain ⟨n, w⟩ := seen o
        have all (p) (u : p ∈ s ++ [(a, n)]) : p ∈ s := (List.mem_append.1 u).elim id fun u => List.mem_singleton.1 u ▸ w
        rw [lazy_ask_some _ (h.known _ w), lazy_ask_some _ (h.known _ w)]
        refine (ih n _ _ T (c.2 n) ⟨grown_nodup h.nodup a, out n, used, fun p u => h.known p (all p u),
          fun k u => h.fresh k fun v => u (List.mem_append_left _ v), fun p u q v => h.apart p (all p u) q (all q v)⟩).trans_eq ?_
        simp [Ghost.next, Finset.insert_eq_of_mem (List.mem_toFinset.2 o)]
      have new := h.fresh a o c.1.1
      have few : g.out.toFinset.card + 1 ≤ m := by
        have : (g.out ++ [a]).toFinset.card ≤ (grown g.d a).length :=
          (Finset.card_le_card fun _ w => List.mem_toFinset.2 (used (List.mem_toFinset.1 w))).trans (List.toFinset_card_le _)
        have e : (g.out ++ [a]).toFinset.card = g.out.toFinset.card + 1 := by simp [o]
        exact (e ▸ this).trans c.1.2
      let named (k : K) : N := (T (.inl (.name k))).getD (Classical.arbitrary N)
      let hit (n : N) : ℝ≥0∞ := ∑ k ∈ g.out.toFinset, indB (decide (n = named k))
      have rare : avg (unif N) hit ≤ m * (Fintype.card N : ℝ≥0∞)⁻¹ := by
        rw [Key.avg_sum]
        simp only [Key.avg_point, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast (Nat.le_succ _).trans few) le_rfl
      rw [lazy_new _ new, lazy_new _ new, show m - g.out.toFinset.card = m - (g.out.toFinset.card + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ← add_assoc, ← avg_plus]
      refine le_trans (avg_le_avg fun n _ => ?_) ((avg_sum (unif N) _ hit).trans_le (add_le_add le_rfl rare))
      by_cases old : ∃ p ∈ s, p.2 = n
      · obtain ⟨p, w, rfl⟩ := old
        refine (PMF.coe_le_one ..).trans (le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun k => indB (decide (p.2 = named k))) (fun _ _ => zero_le)
          (List.mem_toFinset.2 (h.out ▸ List.mem_map_of_mem w)))))
        simp [named, h.known p w, indB]
      refine le_trans ((ih n _ _ _ (c.2 n) ⟨grown_nodup h.nodup a, out n, used, fun p u => ?_, fun k u v => ?_, fun p u q v e => ?_⟩).trans_eq ?_) le_self_add
      · rcases List.mem_append.1 u with w | w
        · have : p.1 ∈ g.out := h.out ▸ List.mem_map_of_mem w
          exact (put_ne _ _ fun e => o (by cases e; exact this)).trans (h.known p w)
        · cases List.mem_singleton.1 w; exact put_self ..
      · exact (put_ne _ _ fun e => u (by cases e; exact List.mem_append_right _ (.head _))).trans (h.fresh k (fun w => u (List.mem_append_left _ w)) v)
      · rcases List.mem_append.1 u with u | u <;> rcases List.mem_append.1 v with v | v
        · exact h.apart p u q v e
        · cases List.mem_singleton.1 v; exact absurd ⟨p, u, e⟩ old
        · cases List.mem_singleton.1 u; exact absurd ⟨q, v, e.symm⟩ old
        · rw [List.mem_singleton.1 u, List.mem_singleton.1 v]
      · simp [Ghost.next, o]
    · have c₂ := c.2
      show lazy _ (.ask (.inl (.name a)) fun n : N => runOut (k n) (loose fits) s) T true ≤
        lazy _ (.ask (.inl (.name a)) fun n : N => runOut (k n) (low fits (fun _ _ => True) true) s) T true + _
      by_cases o : a ∈ g.out
      · obtain ⟨n, w⟩ := seen o
        rw [Ghost.next, if_pos o] at c₂
        rw [lazy_ask_some _ (h.known _ w), lazy_ask_some _ (h.known _ w)]
        exact ih n g s T (c₂ n) h
      rw [Ghost.next, if_neg o] at c₂
      exact both_ask (ν := lowLaw (N := N) (K := K) ν μ) (ν' := lowLaw (N := N) (K := K) ν μ) (z := .inl (.name a)) (z' := .inl (.name a)) (fun v => v) (PMF.map_id _) Option.map_id' fun v => ih v { g with dead := a :: g.dead } s _ (c₂ v)
        ⟨h.nodup, h.out, h.used, fun p u => (put_ne _ _ fun e => o (by cases e; exact h.out ▸ List.mem_map_of_mem u)).trans (h.known p u),
          fun k u w => (put_ne _ _ fun e => w (by cases e; exact .head _)).trans (h.fresh k u fun v => w (.tail _ v)), h.apart⟩
    · exact both_ask (ν := lowLaw (N := N) (K := K) ν μ) (ν' := lowLaw (N := N) (K := K) ν μ) (z := .inr z) (z' := .inr z) (fun v => v) (PMF.map_id _) Option.map_id' fun v => ih v g s _ (c.2 v) (off _ (by nofun) v h.nodup fun _ => id)

/-! ## Both steps -/
omit [Fintype N] [Nonempty N] in
/-- Calls of the oracle at a name are marked, and so are the other open calls that carry the flag. -/
def flagged (q : (Ask N K X ⊕ Z) × Bool) : Bool := isAsk q.1 || (q.2 && isOpen q.1)
omit [Fintype N] [Nonempty N] in
def strip (q : (Ask N K X ⊕ Z) × Bool) : Prog _ (Up N K Y V) (Up N K Y V q.1) := .ask q.1 .ret
omit [Fintype N] [Nonempty N] in
theorem runOut_strip {Z' : Type} {W : Z' → Type} (h : (c : Ask N K X ⊕ Z) → σ → Prog Z' W (Up N K Y V c × σ))
    (p : Prog _ (fun q : (Ask N K X ⊕ Z) × Bool => Up N K Y V q.1) α) (s : σ) : runOut p (fun q => h q.1) s = runOut (p.via strip) h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (runOut_ask ..).trans ((congrArg (h x.1 s >>= ·) (funext fun y => ih y.1 y.2)).trans (runOut_ask x.1 (fun y => (k y).via strip) h s).symm)
omit [Fintype N] [Nonempty N] in
theorem runOut_same (p : Prog _ (Up N K Y V) α) : runOut p (fun c (s : Unit) => .ask c fun y => .ret (y, s)) () = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (runOut_ask ..).trans (congrArg (Prog.ask x) (funext ih))
/-- Names are hidden until they are shown, and a shown name leads to private values at the rests that its handle fits. -/
theorem precise [∀ x, Countable (Y x)] (fits : K → X → Prop) (m : ℕ)
    (B : Caller fun q : (Ask N K X ⊕ Z) × Bool => Up N K Y V q.1) (v : Gains) (hv : v.Bounds flagged B)
    (pos : 0 ≤ v.hideX 1 0 (m / Fintype.card N) ∧ 0 ≤ v.hideE 1 0 (m / Fintype.card N))
    (h : Fair (fun _ _ => True) fits m ((B ()).via strip) ⟨[], [], []⟩ fun _ _ => True) :
    Near (lazy (lowLaw ν μ) (runOut ((B ()).via strip) (low fits (fun _ _ => True) false) []) (fun _ => none) true).toReal
      (lazy (lowLaw ν μ) (runOut ((B ()).via strip) (low fits (fun _ _ => True) true) []) (fun _ => none) true).toReal
      (2 * v.hideX 1 0 (m / Fintype.card N)) (2 * v.hideE 1 0 (m / Fintype.card N) + 2 * m ^ 2 / Fintype.card N) := by
  have opens (q : (Ask N K X ⊕ Z) × Bool) (u : flagged q) : isOpen q.1 := by
    rcases q with ⟨(_ | _ | _ | _) | _, _ | _⟩ <;> first | rfl | cases u
  have asks (q : (Ask N K X ⊕ Z) × Bool) (u : ¬ flagged q) : isAsk q.1 = false := by
    rcases q with ⟨(_ | _ | _ | _) | _, _ | _⟩ <;> first | rfl | exact absurd rfl u
  have a := hidden (may := fun _ _ => True) (fits := fits) (m := m) (d₀ := []) ν μ (fun (q : (Ask N K X ⊕ Z) × Bool) (s : Unit) => .ask q.1 fun y => .ret (y, s))
    (.pure ()) id (fun _ _ _ => trivial) .nil flagged (fun q s u => ⟨q.1, id, rfl, opens q u⟩)
    (fun q s u => ⟨(congrArg Bool.toNat (asks q u)).le, fun _ => trivial⟩) B v hv
    fun _ => by rw [runOut_strip fun c (s : Unit) => .ask c fun y => .ret (y, s), id, runOut_same]; exact h
  let μ' : (z : Z ⊕ K × X) → PMF (Wider K Y V z) := laws μ fun z => ν z.2
  have b := unveiled (may := fun _ _ => True) (fits := fun _ _ => False) (m := m) (d₀ := []) ν μ' (fun (q : (Ask N K X ⊕ Z) × Bool) => parted fits q.1)
    (.pure ()) (fun _ => []) (fun _ _ _ => trivial) .nil flagged (fun q s u => ?_) (fun q s u => ?_) (fun q s u => ?_) B v hv
    fun _ => by rw [runOut_strip (parted fits)]; exact parted_fair _ ⟨[], [], []⟩ [] [] h .nil fun _ => id
  rotate_left
  · rcases q with ⟨(⟨n, x⟩ | _ | _ | k) | z, _ | _⟩ <;> try cases u
    iterate 2
      simp only [parted]
      cases fitting fits s n x with
      | none => exact ⟨.inl (.ask n x), id, rfl, rfl⟩
      | some p => exact ⟨.inr (.inr (p.1, x)), id, rfl, rfl⟩
    exacts [⟨.inl (.peek k), id, rfl, rfl⟩, ⟨.inr (.inl z), id, rfl, rfl⟩]
  · rcases q with ⟨(_ | _ | _ | _) | _, _ | _⟩ <;> first | exact absurd rfl u | exact ⟨le_rfl, fun _ => trivial⟩
  · rcases q with ⟨(_ | _ | _ | _) | _, _ | _⟩ <;> first | exact absurd rfl u | exact ⟨le_rfl, fun _ => trivial⟩
  have same (p : Prog _ (Low N K Y V) Bool) := tools.tables.1 _ _ _ _ _ (lowLaw ν μ) (lowLaw ν μ') moved movedAs p
    (by rintro ((_ | _ | _ | _) | _) ((_ | _ | _ | _) | _) e <;> cases e <;> rfl) (by rintro ((_ | _ | _ | _) | _) <;> exact PMF.map_id _)
  simp only [avg_pure, id, runOut_strip fun c (s : Unit) => (.ask c fun y => .ret (y, s) : Prog _ (Up N K Y V) _), runOut_same] at a
  simp only [avg_pure, runOut_strip (parted fits)] at b
  rw [parted_eq fits true _ (parted_late fits), parted_eq fits false _ (parted_early fits)] at b
  unfold moving at b
  rw [same, same] at b
  have c := loose_le ν μ _ ⟨[], [], []⟩ [] (fun _ => none) h ⟨.nil, rfl, fun _ => id, nofun, fun _ _ _ => rfl, nofun⟩
  have card : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have c' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))⟩) c
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp)))] at c'
  simp only [List.toFinset_nil, Finset.card_empty, Nat.sub_zero, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv] at c'
  have q : (0 : ℝ) ≤ m ^ 2 / (2 * Fintype.card N) := by positivity
  have e : low (N := N) (Y := Y) (V := V) fits (fun _ _ => True) false = low (fun _ _ => True) fits false := by
    funext c s; rcases c with (_ | _ | _ | _) | _ <;> rfl
  rw [e]
  refine near_widen (near_then a b (add_nonneg pos.2 q) pos.1 (add_nonneg ENNReal.toReal_nonneg (add_nonneg pos.2 q))) le_rfl ?_ (two_mul _).ge
  have w : (2 : ℝ) * m ^ 2 / Fintype.card N = m * (m * (Fintype.card N : ℝ)⁻¹) + 2 * (m ^ 2 / (2 * Fintype.card N)) := by field_simp; ring
  rw [w]; linarith
end MoulinMajority.Adaptive.Sealed.Many
