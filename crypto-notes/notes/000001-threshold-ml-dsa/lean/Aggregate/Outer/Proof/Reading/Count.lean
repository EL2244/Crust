import Aggregate.Outer.Proof.Opening.Each
import Aggregate.Outer.Proof.Opening.Local
import Aggregate.Outer.Statement.Reading

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Aggregate.Iop.Compile Aggregate.Iop.Chains

section Runs
variable {S S' : Type}

theorem rounds_bind {q : S → Prot S'} {b : ℕ} (hq : ∀ s, Rounds (q s) b) :
    ∀ {p : Prot S} {a : ℕ}, Rounds p a → Rounds (p.bind q) (a + b)
  | .done none, _, _ => trivial
  | .done (some s), a, h => by
      obtain rfl : a = 0 := h
      rw [Nat.zero_add]
      exact hq s
  | .send _ _, _, h => fun m => rounds_bind hq (h m)
  | .chal _ _ k, a, h => by
      refine ⟨by have := h.1; omega, fun x => ?_⟩
      have e : a + b - 1 = a - 1 + b := by have := h.1; omega
      rw [e]
      exact rounds_bind hq (h.2 x)

theorem rounds_check {b : Prop} [Decidable b] {k : Prot S} {n : ℕ} (h : Rounds k n) :
    Rounds (check b k) n := by
  unfold check
  split
  · exact h
  · trivial

theorem rounds_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {n : ℕ}
    (h : ∀ x, Rounds (k x) n) : Rounds (draw C k) (n + 1) := ⟨Nat.succ_pos n, h⟩

theorem rounds_ground {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {n gv : ℕ}
    (h : ∀ x, Rounds (k x) n) : Rounds (ground gv C k) (n + 1) :=
  rounds_draw fun x => rounds_check (h x.2)

theorem rounds_sends {p p' : Prot S} {n : ℕ} (h : Sends p p') : Rounds p n → Rounds p' n := by
  induction h with
  | refl => exact id
  | step m _ ih => exact fun hd => ih (hd m)

theorem walk_none {U Y Row : Type} (ws : ℕ → ℕ → Row) : ∀ tr : List ((ℕ → U) × Y),
    (FlatQ.done none : FlatQ U Y Row S).walk ws tr = .done none
  | [] => rfl
  | _ :: tr => walk_none ws tr

theorem length_of_accepts {U Y Row : Type} [Fintype Y] [Nonempty Y] (ws : ℕ → ℕ → Row) (m : ℕ → U) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S) (n : ℕ), q.Fair → Rounds (q.iop.tree ws) n →
      q.Accepts ws tr m → tr.length = n
  | [], q, n, hq, hr, ha => by
      have ha' : (q.ends ws m).isSome := ha
      rcases (Local.walk_sends ws q m hq).1 with ⟨hs, -⟩ | ⟨C, μ, k, take, -, -, he, -⟩
      · obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 ha'
        have := rounds_sends hs hr
        rw [hs'] at this
        exact Eq.symm this
      · rw [he] at ha'
        cases ha'
  | a :: tr, q, n, hq, hr, ha => by
      have ha' : (q.step ws a.2 a.1).Accepts ws tr m := ha
      obtain ⟨h1, h2⟩ := Local.walk_sends ws q a.1 hq
      rcases h1 with ⟨-, hn⟩ | ⟨C, μ, k, take, hs, -, -, hk⟩
      · rw [hn, FlatQ.Accepts, walk_none] at ha'
        cases ha'
      · have h3 := rounds_sends hs hr
        have := length_of_accepts ws m tr _ (n - 1) (h2 a.2) (by rw [hk]; exact h3.2 _) ha'
        have h4 := h3.1
        rw [List.length_cons]
        omega

end Runs

section Core
variable {E : Type} [Field E] [Fintype E] {nz : ℕ}

theorem rounds_folds : ∀ (c : ℕ) (st : St E nz), Rounds (folds c st) (2 * c + 1)
  | 0, _ => fun _ => rounds_ground fun _ => rounds_check rfl
  | c + 1, _ => fun _ => rounds_ground (n := 2 * c + 1 + 1) fun _ => rounds_check fun _ =>
      rounds_ground fun _ => rounds_folds c _

theorem rounds_final (om0 : (ℕ → E) → E) (n : ℕ) (G : ℕ → E) :
    ∀ (i : ℕ) (st : St E nz), Rounds (final om0 n G i st) i
  | 0, _ => rounds_check rfl
  | i + 1, _ => fun _ => rounds_ground fun _ => rounds_final om0 n G i _

theorem length_linesFolds (q nz n : ℕ) (l : Lv) : ∀ c, (linesFolds q nz n l c).length = 2 * c + 1
  | 0 => rfl
  | c + 1 => by simp only [linesFolds, List.length_cons, length_linesFolds q nz n l c]; omega

def runsFrom : ℕ → List Lv → ℕ
  | _, [] => 0
  | before, [l] => 2 * (l.k - 1) + 1 + (before - l.k + 1)
  | before, l :: l' :: rest => 2 * (l.k - 1) + 1 + (runsFrom (before - l.k) (l' :: rest) + 1 + 1)

theorem length_linesLevels (q nz : ℕ) : ∀ (ls : List Lv) (before : ℕ),
    (linesLevels q nz before ls).length = runsFrom before ls
  | [], _ => rfl
  | [l], before => by
      simp only [linesLevels, runsFrom, List.length_append, length_linesFolds, List.length_cons,
        List.length_replicate]
  | l :: l' :: rest, before => by
      simp only [linesLevels, runsFrom, List.length_append, length_linesFolds, List.length_cons,
        length_linesLevels q nz (l' :: rest)]

theorem length_linesCheck (q nz : ℕ) {kd : Kind} (h : kd.levels ≠ []) (fl : List ℚ) :
    (linesCheck q nz kd fl).length = fl.length + runsFrom kd.mu kd.levels + 1 := by
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil h
  unfold linesCheck
  rw [hl]
  simp only [List.cons_append, List.length_cons, List.length_append, length_linesLevels]

theorem rounds_levels (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (before : ℕ) (f : ℕ → ℕ → E) (st : St E nz),
      Rounds (levels cm om0 before ls f st) (runsFrom before ls)
  | [], _, _, _ => trivial
  | [lv], before, f, st => by
      rw [levels, runsFrom]
      refine rounds_bind (fun s => ?_) (rounds_folds _ _)
      intro Go
      refine rounds_ground fun d => ?_
      exact rounds_check (rounds_final _ _ _ _ _)
  | lv :: lv' :: rest, before, f, st => by
      rw [levels, runsFrom]
      refine rounds_bind (fun s => ?_) (rounds_folds _ _)
      intro go
      refine rounds_draw fun pt => rounds_check ?_
      intro hv
      refine rounds_ground fun d => ?_
      exact rounds_levels cm om0 (lv' :: rest) _ _ _

theorem rounds_outerCheck (cm : ℕ → E) (kd : Kind) {front : Prot (E × (ℕ → E))} {F : ℕ}
    (h : Rounds front F) (f : ℕ → ℕ → E) :
    Rounds (outerCheck nz cm kd front f) (F + runsFrom kd.mu kd.levels + 1) :=
  rounds_draw fun _ => rounds_check fun _ => rounds_bind (fun _ => rounds_levels _ _ _ _ _ _) h

variable {T : Sorts} {U : Type} (c : Reading T U (ℕ → E))

omit [Field E] [Fintype E] in
theorem timed_after {S : Type} {g : S → Iop (ℕ → E) Unit} :
    ∀ {p : Prot S} {a r : ℕ}, Rounds p a → (∀ s, c.Timed (g s) (r + a)) → c.Timed (Iop.after p g) r
  | .done none, _, _, _, _ => trivial
  | .done (some s), a, r, h, hg => by
      obtain rfl : a = 0 := h
      exact hg s
  | .send _ _, _, _, h, hg => fun m => timed_after (h m) hg
  | .chal _ _ k, a, r, h, hg => fun x => timed_after (h.2 x) fun s => by
      have e : r + 1 + (a - 1) = r + a := by have := h.1; omega
      rw [e]
      exact hg s

omit [Field E] [Fintype E] in
theorem timed_after_done : ∀ (p : Prot Unit) (r : ℕ),
    c.Timed (Iop.after p fun u => .done (some u)) r
  | .done none, _ => trivial
  | .done (some _), _ => trivial
  | .send _ k, r => fun m => timed_after_done (k m) r
  | .chal _ _ k, r => fun x => timed_after_done (k x) (r + 1)

def inner (ls : List Lv) (j : ℕ) : ℕ := ((ls.take j).map fun l => 2 * l.k + 1).sum

theorem timed_levelsQ (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (i before : ℕ) (st : St E nz) (r : ℕ), (∀ l ∈ ls, 1 ≤ l.k) →
      (∀ j, 0 < j → j < ls.length →
        ∃ n ∈ c.commits (c.number (i + j)), n.val + 2 = r + inner ls j) →
      c.Timed (levelsQ cm om0 i before ls st) r
  | [], _, _, _, _, _, _ => trivial
  | [lv], i, before, st, r, _, _ => by
      rw [levelsQ]
      refine timed_after c (rounds_folds _ _) fun s Go => ?_
      exact timed_after c (a := 1) (rounds_ground fun _ => rfl) fun d rows => timed_after_done c _ _
  | lv :: lv' :: rest, i, before, st, r, hk, h => by
      rw [levelsQ]
      have h1 := hk lv (by simp)
      refine timed_after c (rounds_folds _ _) fun s => ⟨?_, fun o => ?_⟩
      · obtain ⟨n, hn, he⟩ := h 1 (by omega) (by simp)
        refine ⟨n, hn, ?_⟩
        simp only [inner, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil] at he
        omega
      · refine timed_after c (a := 1) (rounds_draw fun _ => rounds_check rfl) fun pt hv => ?_
        refine timed_after c (a := 1) (rounds_ground fun _ => rfl) fun d rows => ?_
        refine timed_levelsQ cm om0 (lv' :: rest) _ _ _ _
          (fun l hl => hk l (List.mem_cons_of_mem _ hl)) fun j hj hj' => ?_
        obtain ⟨n, hn, he⟩ := h (j + 1) (by omega) (by simpa using hj')
        refine ⟨n, by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hn, ?_⟩
        simp only [inner, List.take_succ_cons, List.map_cons, List.sum_cons] at he ⊢
        omega

theorem timed_outerCheckQ (cm : ℕ → E) (kd : Kind) {front : Prot (E × (ℕ → E))} {F : ℕ}
    (hf : Rounds front F) (hk : ∀ l ∈ kd.levels, 1 ≤ l.k)
    (h : ∀ j, 0 < j → j < kd.levels.length →
      ∃ n ∈ c.commits (c.number j), n.val + 1 = F + inner kd.levels j) :
    c.Timed (outerCheckQ nz cm kd front) 0 := by
  rw [outerCheckQ]
  refine timed_after c (a := 1) (rounds_draw fun _ => rounds_check rfl) fun pt hv => ?_
  refine timed_after c hf fun o => timed_levelsQ c cm _ _ _ _ _ _ hk fun j hj hj' => ?_
  obtain ⟨n, hn, he⟩ := h j hj hj'
  exact ⟨n, by rw [Nat.zero_add]; exact hn, by omega⟩

end Core

theorem one_le_k {q nz : ℕ} {κ : ℚ} : ∀ (ls : List Lv) (before : ℕ), levelsOk q nz κ before ls →
    ∀ l ∈ ls, 1 ≤ l.k
  | [], _, _, _, hl => by simp at hl
  | l :: rest, _, h, l', hl => by
      rcases List.mem_cons.1 hl with rfl | hl
      · exact h.2.1.1
      · exact one_le_k rest _ h.2.2 l' hl

theorem inner_le : ∀ (ls : List Lv) (before j : ℕ), j < ls.length → inner ls j ≤ runsFrom before ls
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp [inner]
  | [_], _, j + 1, h => by simp at h
  | l :: l' :: rest, before, j + 1, h => by
      have := inner_le (l' :: rest) (before - l.k) j (by simpa using h)
      simp only [inner, List.take_succ_cons, List.map_cons, List.sum_cons, runsFrom] at this ⊢
      omega

theorem inner_lt : ∀ (ls : List Lv) (i j : ℕ), i < j → j ≤ ls.length → inner ls i < inner ls j
  | _, _, 0, h, _ => by omega
  | [], _, j + 1, _, h => by simp at h
  | l :: rest, 0, j + 1, _, _ => by simp [inner]
  | l :: rest, i + 1, j + 1, h, h' => by
      have := inner_lt rest i j (by omega) (by simpa using h')
      simp only [inner, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem treeOf_inj {i j : ℕ} (hi : i < 241) (hj : j < 241) (h : treeOf i = treeOf j) : i = j := by
  have := congrArg Fin.val h
  unfold treeOf at this
  split_ifs at this <;> simp [Fin.ofNat] at this <;> omega

theorem levelOf_spec {nl i : ℕ} {t : Compile.Tree} (h : levelOf nl t = some i) : i < nl ∧ treeOf i = t :=
  ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem levelOf_treeOf {nl j : ℕ} (hn : nl ≤ 241) (hj : j < nl) : levelOf nl (treeOf j) = some j := by
  have h : (levelOf nl (treeOf j)).isSome :=
    List.find?_isSome.2 ⟨j, List.mem_range.2 hj, by simp⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h1, h2⟩ := levelOf_spec hi
  rw [hi, treeOf_inj (by omega) (by omega) h2]

theorem sum_pow_sub (d : ℕ) : ∑ h ∈ range (d + 1), 2 ^ (d - h) = 2 ^ (d + 1) - 1 := by
  have h1 : ∑ h ∈ range (d + 1), 2 ^ (d - h) = ∑ h ∈ range (d + 1), 2 ^ h := by
    simpa using Finset.sum_range_reflect (fun h => 2 ^ h) (d + 1)
  have h2 : ∀ n, ∑ h ∈ range n, 2 ^ h + 1 = 2 ^ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := h2 (d + 1)
  omega

theorem sum_list_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem encard_places (nl : ℕ) (d : ℕ → ℕ) (P : Set Pos)
    (h : ∀ p ∈ P, ∃ i < nl, p.tree = treeOf i ∧ p.height.val ≤ d i ∧
      p.index.val < 2 ^ (d i - p.height.val)) :
    P.encard ≤ (((List.range nl).map fun i => 2 ^ (d i + 1) - 1).sum : ℕ) := by
  let A := (range nl).sigma fun i => (range (d i + 1)).sigma fun h => range (2 ^ (d i - h))
  let f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → Pos := fun a =>
    ⟨treeOf a.1, Fin.ofNat 256 a.2.1, Fin.ofNat (2 ^ 32) a.2.2⟩
  have hsub : P ⊆ (A.image f : Finset Pos) := by
    intro p hp
    obtain ⟨i, hi, ht, hh, hx⟩ := h p hp
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨i, p.height.val, p.index.val⟩, ?_, ?_⟩)
    · simp only [A, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hi, by omega, hx⟩
    · cases p
      simp only [f, Fin.ofNat_val_eq_self]
      simp only at ht
      rw [ht]
  refine le_trans (Set.encard_le_encard hsub) ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.2 (le_trans Finset.card_image_le ?_)
  simp only [A, Finset.card_sigma, Finset.card_range, sum_pow_sub, sum_list_range, le_refl]

theorem lines_nonneg {q nz n : ℕ} {κ : ℚ} {l : Lv} (hok : l.Ok q nz n κ) :
    ∀ x ∈ l.lines q nz n, 0 ≤ x := by
  have hK := OpFold.bigK_lt hok
  intro x hx
  simp only [Lv.lines, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx
  have hp := Each.pass_nonneg
  rcases hx with (rfl | rfl | rfl) | ⟨c, -, rfl⟩
  · exact OpFold.pointsLine_nonneg hK
  · exact div_nonneg (hp _) (by positivity)
  · exact mul_nonneg (by positivity) (hp _)
  · refine mul_nonneg (add_nonneg (by positivity) ?_) (hp _)
    split
    · exact le_rfl
    · exact OpFold.pointsLine_nonneg hK

theorem linesLevels_nonneg {q nz : ℕ} {κ : ℚ} : ∀ (ls : List Lv) (before : ℕ),
    levelsOk q nz κ before ls → ∀ x ∈ linesLevels q nz before ls, 0 ≤ x
  | [], _, _, _, hx => by simp [linesLevels] at hx
  | [l], before, ⟨_, hok, _⟩, x, hx => by
      have h1 : 1 ≤ l.k := hok.1
      rw [linesLevels, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact lines_nonneg hok x (Each.linesFolds_mem _ (by omega) x hx)
      · exact lines_nonneg hok _ (by rw [lines_parts]; simp)
      · rw [List.eq_of_mem_replicate hx]
        exact mul_nonneg (by positivity) (Each.pass_nonneg _)
  | l :: l' :: rest, before, ⟨_, hok, hrest⟩, x, hx => by
      have h1 : 1 ≤ l.k := hok.1
      rw [linesLevels, List.mem_append, List.mem_cons, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact lines_nonneg hok x (Each.linesFolds_mem _ (by omega) x hx)
      · exact lines_nonneg hrest.2.1 _ (by rw [lines_parts]; simp)
      · exact lines_nonneg hok _ (by rw [lines_parts]; simp)
      · exact linesLevels_nonneg (l' :: rest) _ hrest x hx

theorem linesCheck_nonneg {q nz : ℕ} {κ : ℚ} {kd : Kind} {fl : List ℚ}
    (hok : levelsOk q nz κ kd.mu kd.levels) (hfl : ∀ x ∈ fl, 0 ≤ x) :
    ∀ x ∈ linesCheck q nz kd fl, 0 ≤ x := by
  intro x hx
  unfold linesCheck at hx
  split at hx
  · exact hfl x hx
  · rename_i l rest hl
    rw [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rw [hl] at hok
      exact lines_nonneg hok.2.1 _ (by rw [lines_parts]; simp)
    · exact hfl x hx
    · exact linesLevels_nonneg _ _ hok x hx

end Aggregate.Iop.CompileOuter
