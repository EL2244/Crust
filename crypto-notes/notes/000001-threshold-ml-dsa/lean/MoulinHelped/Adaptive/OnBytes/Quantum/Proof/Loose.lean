import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.LooseTie
import Common.Hops.Proof.On
/-! # The table game on places in use is the ideal ring, but for equal ciphertexts or secrets -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Loose
open Classical Common Function Shared.Games Moulin.Proof Common.Hop
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair)
open Common.Hop.Key (lv lv_ret lv_draw lv_now lv_coin lv_cell lv_le_one avg_cell avg_redraw avg_comm avg_mono avg_add lazy_end)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

variable {sd : Party G → Dig} {z : Spot k → MoulinMajority.Coins} {l : List (Bytes × ℕ)} {σ : Eager k} {s : Ring G}
abbrev tabled : (x : RingCall G) → Eager k → Prog (Entry k) (fun _ => Stream) (x.Reply × Eager k) := direct (tablePoint inUse) inUse
theorem Rel.count (R : Rel sd z l σ s) (p : Party G × Party G) : uses s p = σ.1.made.countP (·.1.1 = p) := by
  rw [uses, R.made, List.countP_map]
  exact List.countP_congr fun e _ => by simp only [comp, cap, Prod.ext_iff, decide_eq_true_eq]; exact decide_eq_true_iff
theorem Rel.next (R : Rel sd z l σ s) {g h : Party G} (m : s.May k g h) : σ.1.next g h = some (spot m) := by
  have c := R.count (g, h)
  have u : ((g, h) ∈ k.pairs ∧ σ.1.made.countP (·.1.1 = (g, h)) < k.r) ∧ k.host h = h ∧ g ∉ σ.1.down ∧ h ∉ σ.1.down :=
    ⟨⟨m.1, c ▸ m.2.2.2.2⟩, m.2.1, R.down ▸ m.2.2.1, R.down ▸ m.2.2.2.1⟩
  exact (dif_pos u).trans (congrArg some (Prod.ext rfl (Fin.ext c.symm)))
theorem Rel.stop (R : Rel sd z l σ s) {g h : Party G} (m : ¬ s.May k g h) : σ.1.next g h = none :=
  dif_neg fun u => m ⟨u.1.1, u.2.1, R.down ▸ u.2.2.1, R.down ▸ u.2.2.2, (R.count (g, h)).trans_lt u.1.2⟩
theorem Rel.grow (R : Rel sd z l σ s) {g h : Party G} (m : s.May k g h) :
    Rel sd z (((cap sd (spot m) (z (spot m))).ct, s.made.length) :: l) ({ σ.1 with made := σ.1.made ++ [spot m] }, σ.2) (grown s (spot m) (z (spot m))) ∧
      spot m ∉ σ.1.made := by
  have new : spot m ∉ σ.1.made := fun u => lt_irrefl _ (R.used.2 _ u)
  have up : ¬ Down σ.1.down (spot m) := fun u => u.elim (R.down ▸ m.2.2.1) (R.down ▸ m.2.2.2.1)
  have len : s.made.length = σ.1.made.length := by rw [R.made, List.length_map]
  refine ⟨⟨R.pub, R.st, R.seeds, by simp only [grown, R.made, R.seeds, List.map_append, List.map_cons, List.map_nil], R.down,
    ⟨List.nodup_append.2 ⟨R.used.1, List.nodup_singleton _, fun a u b v e => new (by rw [← List.mem_singleton.1 v, ← e]; exact u)⟩, fun e u => ?_⟩,
    fun n => (R.shown n).trans ⟨fun ⟨e, u, d⟩ => ⟨e, ?_, d⟩, fun ⟨e, u, d⟩ => ⟨e, ?_, d⟩⟩, ⟨R.seen.1, fun e u d => ?_⟩, fun c u => ?_⟩, new⟩
  · unfold Used; rw [uses_grown]
    rcases List.mem_append.1 u with u | u
    · exact (R.used.2 e u).trans_le (Nat.le_add_right ..)
    · obtain rfl := List.mem_singleton.1 u; rw [if_pos rfl]; exact Nat.lt_succ_self _
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1).trans u
  · rcases lt_or_ge n σ.1.made.length with w | w
    · exact (List.getElem?_append_left w).symm.trans u
    · rw [List.getElem?_append_right w] at u
      obtain rfl : e = spot m := by simpa using List.mem_of_getElem? u
      exact (up d).elim
  · rcases List.mem_append.1 u with u | u
    · exact R.seen.2 e u d
    · obtain rfl := List.mem_singleton.1 u; exact (up d).elim
  · rcases List.mem_cons.1 u with rfl | u
    · exact ⟨spot m, by simp [len], rfl⟩
    · obtain ⟨e, v, w⟩ := R.got c u
      exact ⟨e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1).trans v, w⟩
theorem down_snoc {d : List (Party G)} {h : Party G} {e : Spot k} : Down (d ++ [h]) e ↔ Down d e ∨ e.1.1.1 = h ∨ e.1.1.2 = h := by
  simp only [Down, List.mem_append, List.mem_singleton]; tauto
theorem Rel.fall (R : Rel sd z l σ s) (h : Party G) : Rel sd z l
    ({ σ.1 with down := σ.1.down ++ [h] }, { σ.2 with seen := σ.2.seen ∪ {e | e.1.1.2 = h} ∪ {e | e ∈ σ.1.made ∧ e.1.1.1 = h} })
    { s with down := s.down ++ [h]
             shown := s.shown ++ (List.range s.made.length).filter fun n => n ∉ s.shown ∧ ∃ c ∈ s.made[n]?, c.sender = h ∨ c.host = h } := by
  refine ⟨R.pub, by rw [R.st], R.seeds, R.made, by rw [R.down], R.used, fun n => ?_, ⟨fun e u => down_snoc.2 ?_, fun e u d => ?_⟩, R.got⟩
  · simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq, down_snoc, Option.mem_def]
    constructor
    · rintro (u | ⟨-, -, c, u, v⟩)
      · obtain ⟨e, u, d⟩ := (R.shown n).1 u; exact ⟨e, u, .inl d⟩
      · obtain ⟨e, u', rfl⟩ := R.at.1 u; exact ⟨e, u', .inr v⟩
    · rintro ⟨e, u, d | d⟩
      · exact .inl ((R.shown n).2 ⟨e, u, d⟩)
      · have w := R.at.2 ⟨e, u, rfl⟩
        exact (Classical.em (n ∈ s.shown)).imp_right fun c => ⟨(List.getElem?_eq_some_iff.1 w).1, c, _, w, d⟩
  · rcases u with (u | u) | u
    exacts [.inl (R.seen.1 e u), .inr (.inr u), .inr (.inl u.2)]
  · rcases down_snoc.1 d with d | d | d
    exacts [.inl (.inl (R.seen.2 e u d)), .inr ⟨u, d⟩, .inl (.inr d)]
theorem Rel.leak (R : Rel sd z l σ s) (h : Party G) :
    (σ.2.coins.1 h, ((σ.1.made.map fun e => if e.1.1.1 = h then List.ofFn (σ.2.coins.2 e) else []).getD · [])) =
      (s.seeds h, fun n => (s.made[n]?.filter (·.sender = h)).elim [] (·.coins)) := by
  have c : σ.2.coins = (sd, z) := by rw [R.st]; rfl
  rw [c, R.seeds, R.made]
  refine Prod.ext rfl (funext fun n => ?_)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases σ.1.made[n]? with
  | none => rfl
  | some e => by_cases u : e.1.1.1 = h <;> simp [Option.filter, cap, u]
theorem allows_open (t : (box k).State) (key y : Bytes) : t.Allows (fun _ => (inOpen (k := k) key y).1) (inOpen key y).2 := fun j e u => by
  unfold inOpen at u; split_ifs at u <;> rcases u with u | u <;> cases u
theorem allows_named (t : (box k).State) {q : (box k).Place} {e : Spot k} {y : Bytes} (h : q = .sent e ∨ q = .got e) (b : t.pub.2 e ∈ tails y) :
    t.Allows (fun _ => q) (y, none) := fun j e' v => by
  rcases h with rfl | rfl <;> rcases v with v | v <;> cases v <;> exact ⟨rfl, b⟩
theorem Rel.theirs (R : Rel sd z l σ s) (un : ¬ (dealt sd z).Tangled) (h : Party G) {ct y : Bytes} (f : ct ∈ tails y) :
    ∃ w, ren σ.1.made (theirsAt k s h ct y) = some w ∧ tabled (.theirs h ct y) σ = .ask w fun u => .ret (u, σ) := by
  have pub : σ.2.pub = (dealt sd z).pub := by rw [R.st]
  unfold theirsAt
  cases i : s.made.findIdx? fun c => true ∧ c.host = h ∧ c.ct = ct with
  | some n =>
    obtain ⟨a, b, -⟩ := List.findIdx?_eq_some_iff_getElem.1 i
    obtain ⟨e, he, u⟩ := R.at.1 (List.getElem?_eq_getElem a)
    simp only [← u, true_and, decide_eq_true_eq] at b
    have b' : (dealt sd z).pub.2 e = ct := b.2
    refine ⟨_, R.under un he (b' ▸ f), ?_⟩
    simp only [tabled, direct]
    rw [pick_eq (e := e) ⟨fun _ => List.mem_of_getElem? he, b.1, pub ▸ b'⟩ fun e' v => ct_inj un ((pub ▸ v.2.2).trans b'.symm), Option.elim,
      if_pos (allows_named σ.2 (.inr rfl) (pub ▸ b' ▸ f))]
    rfl
  | none =>
    have e : (inOpen (s.decaps k h ct) y : (box k).Place × (box k).X) = (.str (Box.decaps h ct σ.2), y, none) := by
      unfold inOpen Ring.decaps; rw [if_pos List.length_ofFn, getD_ofFn, R.seeds, R.st]; rfl
    refine ⟨_, R.point un _ y, ?_⟩
    simp only [tabled, direct]
    rw [pick_none fun e' v => ?_, Option.elim, ← e,
      if_pos (show σ.2.Allows (fun _ => .str (Box.decaps h ct σ.2)) (y, none) from fun j e v => by rcases v with v | v <;> cases v)]
    · rfl
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem (v.1 rfl)
      have := List.findIdx?_eq_none_iff.1 i _ (List.mem_of_getElem? (R.at.2 ⟨e', hn, rfl⟩))
      simp only [true_and, decide_eq_false_iff_not] at this
      exact this ⟨v.2.1, (congrArg (·.2 e') pub).symm.trans v.2.2⟩
theorem run_le (len : ∀ y m, (k.K.enc y m).1.length = 1568) (un : ¬ (dealt sd z).Tangled) (p : Caller' G) : ∀ l σ s T T', RingFair l p →
    Rel sd z l σ s → Tie σ.1.made T T' → lv flat tabled won p σ T ≤ lv flat (mid z) won p s T' := by
  induction p with
  | ret a => intro l σ s T T' _ _ _; rw [lv_ret, lv_ret]
  | draw q f ih => intro l σ s T T' h R t; rw [lv_draw, lv_draw]; exact avg_le_avg fun b m => ih b l σ s T T' (h b m) R t
  | ask x f ih =>
    intro l σ s T T' h R t
    cases x with
    | ask key y =>
      have e : tabled (.ask key y) σ = .ask (tablePoint inUse σ (inOpen key y)) fun u => .ret (u, σ) := by
        simp only [tabled, direct]; rw [if_pos (allows_open σ.2 key y)]; rfl
      rw [lv_cell f e, lv_cell (h := mid z) f rfl]
      exact t.read R.used.1 (R.point un key y) fun u T T' t => ih u l σ s T T' (h.2 u trivial) R t
    | mine n y =>
      obtain ⟨c, m, b⟩ := h.1
      obtain ⟨e, he, rfl⟩ := R.got _ m
      have pub : σ.2.pub = (dealt sd z).pub := by rw [R.st]
      have e' : tabled (.mine n y) σ = .ask (fun _ => .inl e, y, none) fun u => .ret (u, σ) := by
        simp only [tabled, direct, Book.under, show σ.1.made[n]? = some e from he, Option.elim]
        rw [if_pos (allows_named σ.2 (.inl rfl) (pub ▸ b))]; rfl
      rw [lv_cell f e', lv_cell (h := mid z) f rfl]
      exact t.read R.used.1 (R.under un he b) fun u T T' t => ih u l σ s T T' (h.2 u trivial) R t
    | theirs g ct y =>
      obtain ⟨w, a, e⟩ := R.theirs un g h.1
      obtain ⟨tr, e'⟩ := theirs_eq (k := k) s g ct y
      rw [lv_cell f e, lv_cell (h := mid z) f e']
      exact t.read R.used.1 a fun u T T' t => ih u l σ _ T T' (h.2 u trivial) { R with } t
    | fall g =>
      rw [lv_now f rfl, lv_now (h := mid z) f rfl]
      refine le_of_eq_of_le (congrArg (fun r => lv flat tabled won (f r) _ T) (R.leak g)) ?_
      exact ih _ l _ _ T T' (h.2 _ trivial) (R.fall g) t
    | enc g g' c =>
      by_cases m : s.May k g g'
      · have e : tabled (.enc g g' c) σ = .ret (some ((cap sd (spot m) (z (spot m))).ct, s.made.length),
            { σ.1 with made := σ.1.made ++ [spot m] }, σ.2) := by
          simp only [tabled, direct, R.next m, Option.elim, R.pub, R.made, List.length_map]; rfl
        rw [lv_now f e, lv_now (h := mid z) f (dif_pos m), R.seeds]
        exact ih _ _ _ _ T T' (h.2 _ fun y u => by cases u; exact len ..) (R.grow m).1 (t.grow (R.grow m).2)
      · have e : tabled (.enc g g' c) σ = .ret (none, σ) := by simp only [tabled, direct, R.stop m]; rfl
        rw [lv_now f e, lv_now (h := mid z) f (dif_neg m)]
        exact ih _ _ σ s T T' (h.2 _ nofun) R t
theorem avg_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (F : A × B → ℝ≥0∞) :
    avg (unif (A × B)) F = avg (unif A) fun a => avg (unif B) fun b => F (a, b) := by
  unfold avg
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]
theorem avg_event {A : Type} (p : PMF A) (P : A → Prop) : avg p (fun a => if P a then 1 else 0) = ENNReal.ofReal (Quantum.Textbook.pr p P) := by
  unfold Quantum.Textbook.pr
  have e : p.toOuterMeasure {a | P a} = avg p fun a => if P a then 1 else 0 := by
    rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases c : P a <;> simp [c, Set.indicator]
  rw [ENNReal.ofReal_toReal, e]
  exact e ▸ ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono _ fun a => by split_ifs <;> simp).trans_eq (Key.avg_const ..))
theorem _root_.MoulinHelped.Adaptive.OnBytes.Superposed.looseRing : LooseRing := fun G k B len fair => by
  have pr0 (p : PMF (box k).Coins) (P) : 0 ≤ Quantum.Textbook.pr p P := ENNReal.toReal_nonneg
  unfold Box.twins Box.clashes
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (chance_nonneg ..) (pr0 ..)) (pr0 ..)),
    ENNReal.ofReal_add (add_nonneg (chance_nonneg ..) (pr0 ..)) (pr0 ..), ENNReal.ofReal_add (chance_nonneg ..) (pr0 ..), ofReal_chance, ofReal_chance]
  have a : lazy (tableBox k true).ν ((tableBox k true).play B) (fun _ => none) true = avg (unif (box k).Coins) fun y =>
      lv flat tabled won (B (dealt y.1 y.2).pub.1) ({ pub := (dealt y.1 y.2).pub }, dealt y.1 y.2) fun _ => none := by
    unfold tableBox eager; rw [play_on]
    exact (bind_true ..).trans (congrArg _ (funext fun y => lazy_end _ fun b _ => b))
  have b : lazy (loose k).ν ((loose k).play B) (fun _ => none) true = avg (unif (box k).Coins) fun y =>
      lv flat (mid y.2) won (B (dealt y.1 y.2).pub.1) { seeds := y.1 } fun _ => none := by
    unfold loose; rw [play_on, avg_pair]
    refine (bind_true ..).trans (congrArg _ (funext fun sd => (lazy_end _ fun b _ => b).trans ?_))
    exact (late len _ [] _ _ (fair _)).symm
  rw [a, b, ← avg_event, ← avg_event]
  have sum {p p₁ p₂ : PMF (box k).Coins} {F A B C} (e₁ : p₁ = p) (e₂ : p₂ = p) (h : ∀ y, F y ≤ A y + B y + C y) :
      avg p F ≤ avg p A + avg p₁ B + avg p₂ C := by rw [e₁, e₂, ← avg_add, ← avg_add]; exact avg_mono _ h
  refine sum (by congr!) (by congr!) fun y => ?_
  by_cases un : (dealt y.1 y.2).Tangled
  · refine (lv_le_one _ fun a _ => by unfold won indB; split_ifs <;> simp).trans ?_
    rcases un with u | u
    · rw [if_pos u]; exact le_add_self
    · rw [if_pos u]; exact le_add_self.trans le_self_add
  · refine (run_le len un _ [] ({ pub := (dealt y.1 y.2).pub }, dealt y.1 y.2) { seeds := y.1 } _ _ (fair _) ⟨rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, fun _ m => (List.not_mem_nil m).elim⟩,
      fun n => by simp, ⟨fun _ m => False.elim m, fun _ m => (List.not_mem_nil m).elim⟩, nofun⟩
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).trans (le_self_add.trans le_self_add)
end MoulinHelped.Adaptive.OnBytes.Superposed.Loose
