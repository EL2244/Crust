import Common.Hops.Proof.ToolsHold
import MoulinMajority.Sessions.Proof.Sys
open Common.Hop MoulinMajority.Linking.Guess
noncomputable section
namespace MoulinMajority.Sessions
open Classical Function MoulinMajority.Linking.Guess Moulin.Proof
open Shared.Gauss hiding Dig Key Ora Ora.Ans Ora.law
open Shared.Games
open Common hiding put put_self put_ne
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

abbrev Shown' (G : Setup) := Unit × List (Pair' G × PairKey)
def hidden : (x : Sys G) → Shown' G → Prog (Ora ⊕ Cell G) (Boxed G) (x.Ans × Shown' G)
  | .ora z, s => .ask (.inl z) fun y => .ret (y, s)
  | .ask k x, s => match s.2.find? fun p => p.2 = k ∧ p.1 = x.pair with
    | some p => .ask (.inr (.own p.1 x)) fun y => .ret (y, s)
    | none => .ask (.inr (.base k x)) fun y => .ret (y, s)
  | .key p, s => if Open p then match s.2.find? (·.1 = p) with
      | some q => .ret (q.2, s)
      | none => .draw (unif PairKey) fun k => .ret (k, (), s.2 ++ [(p, k)])
    else .ret (0, s)
  | .eval x, s => .ask (.inr (.own x.pair x)) fun y => .ret (y, s)
  | .check x l past e y, s => .ask (.inr (.own (pairOf x.a x.b) (.tag x l past e))) fun v => .ret (decide (y = v), s)
theorem late_eq (B : Caller (Sys.Ans (G := G))) : (Keyed.late may Use.law).chance ((toBox G).run B) =
    (lazy (boxLaw G) ((B ()).serve hidden ((), []) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  refine box_layer _ _ _ (funext fun x => funext fun s => ?_) B
  cases x with
  | key p =>
    simp only [Law.nest, toBox, hidden]; split_ifs
    swap; · rfl
    simp only [Prog.serve, Hop.under]
    split <;> rename_i e <;> rw [show (s.2.find? fun q => decide (q.1 = p)) = _ from
      (congrArg (List.find? · s.2) (funext fun _ => decide_eq_decide.2 Iff.rfl)).trans e] <;> rfl
  | ask k x =>
    simp only [hidden, Law.nest, toBox, Prog.serve, Hop.under]
    split <;> rename_i e <;> rw [show (s.2.find? fun p => decide (p.2 = k ∧ p.1 = x.pair)) = _ from
      (congrArg (List.find? · s.2) (funext fun _ => decide_eq_decide.2 Iff.rfl)).trans e] <;> rfl
  | _ => rfl
def Tabled : Cell G → Prop | .own p (.stream x) => p = pairOf x.a x.b ∧ ¬ Open p | _ => False
structure Agree (s : Shown' G) (T : Tab (Boxed G)) (t : Ideal G) (T' : Tab (Cells G)) : Prop where
  (shown : s.2 = t.shown) (opened : ∀ p ∈ t.shown, Open p.1) (ora : ∀ z, T (.inl z) = T' (.inr z))
  cell : ∀ c, ¬ Tabled c → T (.inr c) = T' (.inl c)
  tabs : ∀ x : Link G, ¬ Open (pairOf x.a x.b) →
    T (.inr (.own (pairOf x.a x.b) (.stream x))) = (t.tabs.lookup (x.n, x.t)).map (· x.a x.b)
  fresh : ∀ (x : Link G) l past e, ¬ Open (pairOf x.a x.b) → .tag x l past e ∉ t.made → T (.inr (.own (pairOf x.a x.b) (.tag x l past e))) = none
variable {s : Shown' G} {T : Tab (Boxed G)} {t : Ideal G} {T' : Tab (Cells G)}
theorem Agree.put (h : Agree s T t T') (c : Cell G) (n : ¬ Tabled c) (v) {made} (sub : t.made ⊆ made)
    (u : ∀ (x : Link G) l past e, c = .own (pairOf x.a x.b) (.tag x l past e) → Open (pairOf x.a x.b) ∨ .tag x l past e ∈ made) :
    Agree s (Linking.Guess.put T (.inr c) v) { t with made := made } (Linking.Guess.put T' (.inl c) v) := by
  refine ⟨h.shown, h.opened, fun z => ?_, fun c' n' => ?_, fun x o => ?_, fun x l past e o m => ?_⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.ora z
  · by_cases e : c' = c
    · cases e; rw [put_self, put_self]
    · rw [put_ne _ _ fun w => e (Sum.inr.inj w), put_ne _ _ fun w => e (Sum.inl.inj w)]; exact h.cell c' n'
  · rw [put_ne _ _ fun e => n (by cases e; exact ⟨rfl, o⟩)]; exact h.tabs x o
  · rw [put_ne _ _ fun w => (u x l past e (Sum.inr.inj w).symm).elim o m]; exact h.fresh x l past e o fun w => m (sub w)
theorem priced : Priced (boxLaw G) (cellLaw G) hidden ideal Agree checks (.ofReal (1 / 2 ^ 256)) := by
  intro x s T t T' W W' d A h
  have read (c : Cell G) (n : ¬ Tabled c) {β} (f : c.Ans Use.Ans → β) {W : β → Prog _ _ Bool} {W' : β → Prog _ _ Bool} (made)
      (sub : t.made ⊆ made)
      (u : ∀ (x : Link G) l past e, c = .own (pairOf x.a x.b) (.tag x l past e) → Open (pairOf x.a x.b) ∨ .tag x l past e ∈ made)
      (h : ∀ r T T', Agree s T { t with made := made } T' → lazy (boxLaw G) (W r) T true ≤ lazy (cellLaw G) (W' r) T' true + d) (e) :
      lazy (boxLaw G) (.ask (.inr c) fun y => W (f y)) T true ≤ lazy (cellLaw G) (.ask (.inl c) fun y => W' (f y)) T' true + (d + e) :=
    (both_ask (ν := boxLaw G) (ν' := cellLaw G) (z := .inr c) (z' := .inl c) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (A.cell c n))
      fun v => h _ _ _ (A.put c n v sub u)).trans (add_le_add le_rfl le_self_add)
  have same {r} : lazy (boxLaw G) (W (r, s)) T true ≤ lazy (cellLaw G) (W' (r, t)) T' true + (d + (checks x).toNat * .ofReal (1 / 2 ^ 256)) :=
    (h r _ _ _ _ A).trans (add_le_add le_rfl le_self_add)
  cases x with
  | ora z =>
    refine (both_ask (ν := boxLaw G) (ν' := cellLaw G) (z := .inl z) (z' := .inr z) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (A.ora z)) fun v => h _ _ _ _ _
      ⟨A.shown, A.opened, fun z' => ?_, fun c n => ?_, fun x o => ?_, fun x l past e o m => ?_⟩).trans (add_le_add le_rfl le_self_add)
    · by_cases e : z' = z
      · cases e; rw [put_self, put_self]
      · rw [put_ne _ _ fun w => e (Sum.inl.inj w), put_ne _ _ fun w => e (Sum.inr.inj w)]; exact A.ora z'
    · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact A.cell c n
    · rw [put_ne _ _ (by nofun)]; exact A.tabs x o
    · rw [put_ne _ _ (by nofun)]; exact A.fresh x l past e o m
  | ask k x =>
    simp only [hidden, ideal, A.shown]
    cases e : t.shown.find? fun p => decide (p.2 = k ∧ p.1 = x.pair) with
    | none => exact read (.base k x) id (fun y => y) _ (List.Subset.refl _) nofun (fun r T T' u => h r _ T _ T' u) _
    | some p =>
      have o := A.opened p (List.mem_of_find?_eq_some e)
      refine read (.own p.1 x) (fun n => ?_) (fun y => y) _ (List.Subset.refl _) (fun x l past e u => .inl ?_) (fun r T T' u => h r _ T _ T' u) _
      · cases x
        exacts [n.2 o, n]
      · exact (Keyed.Cell.own.inj u).1 ▸ o
  | key p =>
    simp only [hidden, ideal, A.shown]
    split_ifs with o
    swap; · exact same
    cases t.shown.find? (·.1 = p) with
    | some q => exact same
    | none =>
      refine (lazy_drawn _ _ _).trans_le (le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_self_add))
      rw [← avg_plus]
      exact avg_le_avg fun k _ => h _ _ _ _ _ ⟨rfl, fun q m => (List.mem_append.1 m).elim (A.opened q) fun m => by
        cases List.mem_singleton.1 m; exact o, A.ora, A.cell, A.tabs, A.fresh⟩
  | check x l past e y =>
    simp only [hidden, ideal]
    split_ifs with o
    · exact read (.own _ (.tag x l past e)) id (fun v => decide (y = v)) _ (List.Subset.refl _) (fun _ _ _ _ u => by cases (Keyed.Cell.own.inj u).2; exact o)
        (fun r T T' u => h r _ T _ T' u) _
    have n := A.fresh x l past e (fun u => o (.inl u)) fun u => o (.inr u)
    refine (lazy_new _ n).trans_le (le_trans ?_ (le_trans (add_le_add (h false _ _ _ _ A) le_rfl) (add_assoc ..).le))
    rw [← fill_true (W (false, s)) n]
    have price : avg (unif Mac) (fun v => if y = v then 1 else 0) ≤ (checks (G := G) (.check x l past e y)).toNat * .ofReal (1 / 2 ^ 256) := by
      simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, checks, Bool.toNat_true, Nat.cast_one, one_mul]
      rw [tsum_eq_single y fun b u => if_neg (Ne.symm u), if_pos rfl]
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
      norm_num
    refine le_trans ?_ (add_le_add le_rfl price)
    refine le_of_le_of_eq (avg_le_avg fun v _ => ?_) (avg_sum (unif Mac) _ _)
    by_cases c : y = v
    · rw [if_pos c]; exact (PMF.coe_le_one _ _).trans le_add_self
    · rw [if_neg c, add_zero]; exact le_of_eq (congrArg (fun b => lazy (boxLaw G) (W (b, s)) _ true) (decide_eq_false c))
  | eval x => cases x with
    | tag x l past e =>
      exact read (.own _ (.tag x l past e)) id (fun y => y) _ (List.subset_cons_self _ _) (fun _ _ _ _ u => by cases (Keyed.Cell.own.inj u).2; exact .inr (.head _))
        (fun r T T' u => h r _ T _ T' u) _
    | stream x =>
      simp only [hidden, ideal]
      split_ifs with o
      · exact read (.own _ (.stream x)) (fun n => n.2 o) (fun y => y) _ (List.Subset.refl _) (fun _ _ _ _ u => by cases (Keyed.Cell.own.inj u).2) (fun r T T' u => h r _ T _ T' u) _
      have u := A.tabs x o
      cases w : t.tabs.lookup (x.n, x.t) with
      | some τ => rw [w] at u; refine le_of_eq_of_le (congrArg (· true) (lazy_ask_some _ u)) ?_; exact same
      | none =>
        let e (p : Pair' G) : Ora ⊕ Cell G := .inr (.own (pairOf p.1 p.2) (.stream ⟨x.n, x.t, p.1, p.2⟩))
        have inj : Injective e := fun ⟨_, _⟩ ⟨_, _⟩ u => by cases (Keyed.Cell.own.inj (Sum.inr.inj u)).2; rfl
        let l := (Finset.univ.filter fun p : Pair' G => ¬ Open (pairOf p.1 p.2)).toList
        have mem (p) : p ∈ l ↔ ¬ Open (pairOf p.1 p.2) := by simp [l]
        refine (fill_all (ν := boxLaw G) (X := Table G) (Y := PairStreams) (e := e) (m := fun p τ => τ p.1 p.2) (l := l) inj (fun p τ => τ p.1 p.2)
          (fun p τ y => update τ p.1 (update (τ p.1) p.2 y)) (fun _ y => y) (fun _ _ => rfl) (fun _ => PMF.map_id _)
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun p p' τ y n => ?_) _ (Finset.nodup_toList _)
          fun p m => (A.tabs ⟨x.n, x.t, p.1, p.2⟩ ((mem p).1 m)).trans (by rw [w]; rfl)).ge.trans
          (le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_self_add))
        · by_cases c : p'.1 = p.1
          · rw [c, update_self, update_of_ne fun u => n (Prod.ext c u)]
          · rw [update_of_ne c]
        rw [← avg_plus]
        refine avg_le_avg fun τ _ => (congrArg (· true) (lazy_ask_some _ (puts_at inj ((mem (x.a, x.b)).2 o)))).trans_le
          (h (τ x.a x.b) s _ { t with tabs := ((x.n, x.t), τ) :: t.tabs } T' ⟨A.shown, A.opened, fun z => ?_, fun c n => ?_, fun x' o' => ?_, fun x l past e o m => ?_⟩)
        · rw [puts_off fun _ _ u => by cases u]; exact A.ora z
        · rw [puts_off fun p m u => n (by cases u; exact ⟨rfl, (mem p).1 m⟩)]; exact A.cell c n
        · by_cases c : (x'.n, x'.t) = (x.n, x.t)
          · obtain ⟨n', t', a, b⟩ := x'
            cases c
            exact (puts_at inj ((mem (a, b)).2 o')).trans (by simp)
          · rw [puts_off fun p _ u => c (by cases (Keyed.Cell.own.inj (Sum.inr.inj u)).2; rfl), A.tabs x' o', List.lookup_cons, beq_false_of_ne c]
        · rw [puts_off fun _ _ u => by cases (Keyed.Cell.own.inj (Sum.inr.inj u)).2]; exact A.fresh x l past e o m
theorem late_le (B : Caller (Sys.Ans (G := G))) (c : ℕ) (h : Law.Calls checks (B ()) c) :
    (Keyed.late may Use.law).chance ((toBox G).run B) ≤ (ideal' G).chance B + c / 2 ^ 256 := by
  rw [late_eq, ideal', chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mul_one_div,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact Linking.Guess.counted priced (l := fun b _ => b) (l' := fun b _ => b) (fun _ _ _ _ _ _ => rfl) (B ()) c _ _ _ _ h
    ⟨rfl, nofun, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
def isAsk : Keyed.Call PairKey (may (G := G)) → Bool | .ask .. => true | _ => false
theorem hops (B : Caller (Sys.Ans (G := G))) (v : Gains) (c : ℕ) (hv : v.Bounds isAsk ((toBox G).run B))
    (h : Law.Calls checks (B ()) c) : Near ((real' G).chance B) ((ideal' G).chance B) (v.hideX 1 0 (1 / 2 ^ 512))
      (v.hideE 1 0 (1 / 2 ^ 512) + (G.n ^ 4 / 2 ^ 513 + c / 2 ^ 256)) := by
  have : ∀ x : Use G, Countable x.Ans := fun x => by cases x <;> infer_instance
  have k := tools.keyed PairKey (Pair' G) (Use G) Use.Ans may Use.law 1 ((toBox G).run B) v
    (fun x => Finset.card_le_one.2 fun a ma b mb => (Finset.mem_filter.1 ma).2.trans (Finset.mem_filter.1 mb).2.symm)
    (by convert hv using 2; rename_i x; cases x <;> rfl)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at k
  have e : ((256 ^ 64 : ℕ) : ℝ) = 2 ^ 512 := by norm_num
  rw [e, Nat.cast_one] at k
  refine (Real.sqrt_le_sqrt (eager_le B)).trans (le_trans k (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  have := late_le B c h
  have : ((G.n * G.n : ℕ) : ℝ) ^ 2 / (2 * 2 ^ 512) = G.n ^ 4 / 2 ^ 513 := by push_cast; ring
  linarith
end MoulinMajority.Sessions
