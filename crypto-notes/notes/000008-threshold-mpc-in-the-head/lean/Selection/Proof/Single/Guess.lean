import Selection.Proof.Single.Defs
import Faest.Proof.Bits
/-! The probability of `bad`, when each hidden value is drawn at `Fin`. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α τ : Type}

theorem expect_mem_le (P : P0 α) (key : α → Bits) (L : List Bits) {ε : Rat} (hε : 0 ≤ ε)
    (h : ∀ a, P.expect (fun b => ind (key b = key a)) ≤ ε) :
    P.expect (fun a => ind (key a ∈ L)) ≤ L.length * ε := by
  refine Rat.le_trans (expect_mono P (g := fun a => lsum L fun x => ind (key a = x)) fun a => ?_) ?_
  · exact Rat.le_trans (ind_mono fun ha => ⟨_, ha, rfl⟩) (ind_exists_le L fun x => key a = x)
  · rw [expect_lsum]
    refine lsum_le_length_mul fun x _ => ?_
    by_cases hx : ∃ a, key a = x
    · obtain ⟨a, rfl⟩ := hx; exact h a
    · exact expect_le P fun a => by rw [ind_false fun e => hx ⟨a, e⟩]; exact hε

/-- The inputs at which `g_j` was sampled. -/
def inputs (c : Cache S) (j : Nat) : List Bits := (c.g.filter fun e => e.1.1.val = j).map (·.1.2)

def Cache.addG (c : Cache S) (j : Fin S.d) (x : Bits) (y : BitVec S.γ) : Cache S := { c with g := ((j, x), y) :: c.g }

theorem inputs_addG (c : Cache S) (j : Fin S.d) (x : Bits) (y : BitVec S.γ) (i : Nat) :
    inputs (Cache.addG c j x y) i = if j.val = i then x :: inputs c i else inputs c i := by
  by_cases h : j.val = i <;> simp [inputs, Cache.addG, h]

theorem rom_g (f : S.Others) (j : Fin S.d) (x : Bits) (c : Cache S) :
    (x ∈ inputs c j ∧ ∃ y, rom f (.g j x) c = .pure (y, c)) ∨
    rom f (.g j x) c = (bits S.γ).bind fun y => .pure (y, Cache.addG c j x y) := by
  simp only [rom, Scheme.lazy]
  split
  · next y h =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
    exact .inl ⟨by simp [inputs, e], y, rfl⟩
  · exact .inr rfl

theorem run_chain_cons (f : S.Others) (pub a) (j : Fin S.d) (js v c) :
    run f (S.chain pub a (j :: js) v) c =
      (rom f (.g j (S.link j pub a v)) c).bind fun r => run f (S.chain pub a js (toBits (n := S.γ) r.1)) r.2 := rfl

theorem chain_inputs (f : S.Others) (pub a) (js : List (Fin S.d)) (v c) :
    All (fun r => ∀ i, (inputs r.2 i).length ≤ (inputs c i).length + (js.map (·.val)).count i)
      (run f (S.chain pub a js v) c) := by
  induction js generalizing v c with
  | nil => exact fun i => Nat.le_refl _
  | cons j js ih =>
    rw [run_chain_cons]
    rcases rom_g f j (S.link j pub a v) c with ⟨-, y, e⟩ | e <;> rw [e]
    · exact (ih _ c).mono fun r h i => by have := h i; simp only [List.map_cons, List.count_cons]; omega
    · rw [bind_assoc']
      refine (all_of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => (ih _ _).mono fun r h i => ?_
      have := h i
      rw [inputs_addG] at this
      simp only [List.map_cons, List.count_cons, beq_iff_eq]
      split at this <;> simp_all <;> omega

/-- The strings that step `j` of `in` must miss. -/
def seen (c : Cache S) (L : List Bits) (j : Nat) : List Bits := if j = S.d then L else inputs c j

theorem chain_hit (f : S.Others) (pub a) (L : List Bits) (N : Nat) (js : List (Fin S.d)) (i : Nat) (v c)
    (hjs : js.map (·.val) = List.range' i js.length) (hi : i + js.length = S.d)
    (hN : ∀ j, i < j → (seen c L j).length ≤ N) :
    (run f (S.chain pub a js v) c).expect (fun r => ind (S.link S.d pub a r.1 ∈ L)) ≤
      ind (S.link i pub a v ∈ seen c L i) + js.length * (N * (1 / 2 ^ S.γ)) := by
  have h0 : (0 : Rat) ≤ 1 / 2 ^ S.γ := by
    have := avg_nonneg (α := BitVec S.γ) (f := fun w => ind (w = 0)) fun _ => ind_nonneg _
    rw [avg_ind_eq] at this; simpa using this
  have h1 : (0 : Rat) ≤ N * (1 / 2 ^ S.γ) := Rat.mul_nonneg Rat.natCast_nonneg h0
  induction js generalizing i v c with
  | nil =>
    obtain rfl : i = S.d := by simpa using hi
    simp [Scheme.chain, seen]
  | cons j js ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hjs hi
    obtain ⟨rfl, hjs⟩ := hjs
    rw [run_chain_cons]
    rcases rom_g f j (S.link j pub a v) c with ⟨hx, -⟩ | e
    · rw [ind_true (p := _ ∈ seen _ _ _) (by rw [seen, ite_eq_right (by omega)]; exact hx)]
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (j :: js).length)) h1
      exact expect_le _ fun r => by have := ind_le_one (S.link S.d pub a r.1 ∈ L); grind
    · have hs : ∀ y k, j.val < k → seen (Cache.addG c j (S.link j pub a v) y) L k = seen c L k := fun y k hk => by
        simp only [seen, inputs_addG, ite_eq_right (Nat.ne_of_lt hk)]
      rw [e, bind_assoc', expect_bind]
      refine Rat.le_trans (expect_mono _ fun y => ih (j + 1) _ _ hjs (by omega)
        fun k hk => by rw [hs y k (by omega)]; exact hN k (by omega)) ?_
      simp only [hs _ _ (Nat.lt_succ_self _), expect_add, expect_const]
      have hit := expect_mem_le (bits S.γ) (fun y => S.link (j + 1) pub a (toBits y)) (seen c L (j + 1)) h0 fun y => by
        refine Rat.le_trans (expect_mono _ (g := fun w => ind (w = y)) fun w => ind_mono fun h => ?_) ?_
        · have h := congrArg (S.place (j + 1)) h
          rwa [S.place_link _ _ _ _ (by omega) (by simp), S.place_link _ _ _ _ (by omega) (by simp), toBits_inj] at h
        · rw [expect_bits, avg_ind_eq]; simp
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (hN (j + 1) (by omega))) h0
      have := ind_nonneg (S.link j pub a v ∈ seen c L j)
      simp only [List.length_cons, Rat.natCast_add, Rat.add_mul]
      grind

/-- No hash was called at more than `m` strings. -/
def Small (r : Rest S) (m : Nat) : Prop := r.1.called.length ≤ m ∧ ∀ j, (inputs r.2 j).length ≤ m

theorem Small.mono {r : Rest S} {m m' : Nat} (h : Small r m) (hm : m ≤ m') : Small r m' :=
  ⟨Nat.le_trans h.1 hm, fun j => Nat.le_trans (h.2 j) hm⟩

theorem call_small (f : S.Others) (q : S.All.Q) {r : Rest S} {m : Nat} (h : Small r m) :
    All (fun x => Small x.2 (m + if q.isHash then 1 else 0) ∧ x.2.1.bad = r.1.bad)
      (inRom f (S.callBook q r.1) r.2) := by
  cases q with
  | other q => exact ⟨h, rfl⟩
  | g j x =>
    change All _ (((rom f (.g j x) r.2).bind _).bind _)
    rcases rom_g f j x r.2 with ⟨-, y, e⟩ | e <;> rw [e]
    · exact ⟨h.mono (Nat.le_succ _), rfl⟩
    · refine fun y => ⟨⟨Nat.le_succ_of_le h.1, fun i => ?_⟩, rfl⟩
      have := h.2 i
      simp only [inputs_addG, Query.isHash]
      split <;> simp <;> omega
  | last ι μ ctr =>
    simp only [Scheme.callBook]
    cases r.1.programmed.lookup (ι, μ)
    rotate_left
    · exact ⟨h.mono (Nat.le_succ _), rfl⟩
    · change All _ (((rom f (.last ι μ ctr) r.2).bind _).bind _)
      simp only [rom, Scheme.lazy]
      cases r.2.last.lookup (ι, μ, ctr)
      rotate_left
      · exact ⟨⟨Nat.succ_le_succ h.1, fun i => Nat.le_succ_of_le (h.2 i)⟩, rfl⟩
      · exact fun y => ⟨⟨Nat.succ_le_succ h.1, fun i => Nat.le_succ_of_le (h.2 i)⟩, rfl⟩

theorem inRom_finBook (f : S.Others) (u : S.Session) (μ : Bits) (b : Book S) (c : Cache S) :
    inRom f (S.finBook u μ b) c =
      (run f (S.chain u.2.1 u.2.2.1 (List.finRange S.d) (vecBits u.2.2.1)) c).bind fun r =>
        let ι := S.link S.d u.2.1 u.2.2.1 r.1
        .pure (u.2.2, ⟨μ :: b.signed, (ι, μ) :: b.called, ((ι, μ), u.1) :: b.programmed,
          b.bad || b.called.contains (ι, μ)⟩, r.2) := by
  simp only [inRom, Scheme.finBook, Scheme.inp, bind_eq, pure_eq, run_bind, bind_assoc', run_pure, pure_bind']

theorem map_val_finRange (n : Nat) : (List.finRange n).map (·.val) = List.range' 0 (List.finRange n).length := by
  apply List.ext_getElem <;> simp

theorem fin_small (f : S.Others) (u : S.Session) (μ : Bits) {r : Rest S} {m : Nat} (h : Small r m) :
    All (fun x => Small x.2 (m + 1)) (inRom f (S.finBook u μ r.1) r.2) := by
  rw [inRom_finBook]
  refine (chain_inputs ..).bind fun x hx => ⟨Nat.succ_le_succ h.1, fun j => Nat.le_trans (hx j) ?_⟩
  rw [map_val_finRange]
  exact Nat.add_le_add (h.2 j) (List.nodup_iff_count.1 (List.nodup_range' ..) j)

theorem fin_bad (f : S.Others) (late : P0 S.Session) {p : Rat} (hp : 0 ≤ p)
    (hlate : ∀ a, late.expect (fun u => ind (u.2.2.1 = a)) ≤ p) (μ : Bits) {r : Rest S} {N : Nat} (h : Small r N) :
    (late.bind fun u => inRom f (S.finBook u μ r.1) r.2).expect (fun x => ind (x.2.1.bad = true)) ≤
      ind (r.1.bad = true) + N * (p + S.d / 2 ^ S.γ) := by
  let L := r.1.called.map (·.1)
  have hN : ∀ j, (seen r.2 L j).length ≤ N := fun j => by
    unfold seen; split
    · simpa [L] using h.1
    · exact h.2 j
  have hit := expect_mem_le late (fun u => S.link 0 u.2.1 u.2.2.1 (vecBits u.2.2.1)) (seen r.2 L 0) hp fun u => by
    refine Rat.le_trans (expect_mono _ fun w => ind_mono fun h => ?_) (hlate u.2.2.1)
    have len : ∀ a : S.Hidden, (vecBits a).length = if 0 = 0 then S.k * S.lam else S.γ := fun a =>
      (bitsK_length a.toList).trans (by simp)
    have h := congrArg (S.place 0) h
    rw [S.place_link _ _ _ _ (Nat.zero_le _) (len _), S.place_link _ _ _ _ (Nat.zero_le _) (len _)] at h
    exact Vector.toList_inj.1 (bitsK_inj (by simp) h)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (hN 0)) hp
  rw [expect_bind]
  refine Rat.le_trans (expect_mono _ (g := fun u => ind (r.1.bad = true) +
    (ind (S.link 0 u.2.1 u.2.2.1 (vecBits u.2.2.1) ∈ seen r.2 L 0) + S.d * (N * (1 / 2 ^ S.γ)))) fun u => ?_) ?_
  · have hc := chain_hit f u.2.1 u.2.2.1 L N _ 0 (vecBits u.2.2.1) r.2 (map_val_finRange _) (by simp) fun j _ => hN j
    rw [List.length_finRange] at hc
    rw [inRom_finBook, expect_bind]
    refine Rat.le_trans (expect_mono _ (g := fun x => ind (r.1.bad = true) + ind (S.link S.d u.2.1 u.2.2.1 x.1 ∈ L))
      fun x => Rat.le_trans (ind_mono fun hb => ?_) (ind_or_le _ _)) ?_
    · simp only [Bool.or_eq_true, List.contains_iff_mem] at hb
      exact hb.imp id fun hm => List.mem_map.2 ⟨_, hm, rfl⟩
    · rw [expect_add, expect_const]; exact Rat.add_le_add_left.2 hc
  · simp only [expect_add, expect_const]; grind

theorem countP_set_none {l : List (Option τ)} {j : Nat} {t : τ} (h : l.getD j none = some t) :
    (l.set j none).countP (·.isSome) + 1 = l.countP (·.isSome) := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero => obtain rfl : a = some t := by simpa using h
              simp
    | succ j => have := ih (j := j) (by simpa using h)
                simp only [List.set_cons_succ, List.countP_cons]; omega

theorem bad_le (f : S.Others) (src : Bool → P0 τ) (pub : τ → S.Pub) (late : τ → P0 S.Session) (p : Rat)
    (hlate : ∀ t a, (late t).expect (fun u => ind (u.2.2.1 = a)) ≤ p) (hp : 0 ≤ p)
    (A : Prog S.PreSig α) (q qp : Nat) (hq : A.AtMost PreQ.isHash q) (hqp : A.AtMost PreQ.isPre qp) :
    (booked f src pub late).value A [] ({}, {}) (fun _ r => ind (r.1.bad = true)) ≤ S.guessTerm q qp p := by
  let ε : Rat := (q + qp : Nat) * (p + S.d / 2 ^ S.γ)
  have hε : 0 ≤ ε := by
    refine Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg hp ?_)
    have := div_le_div_right' (a := 0) (b := S.d) (c := 2 ^ S.γ) (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg
    simpa [Rat.div_def] using this
  have key := potential_simulate (h := (booked f src pub late).serve) [true]
    (fun b => if b then PreQ.isPre else PreQ.isHash) (fun _ => ε) (fun _ => hε)
    (fun s n => ∃ m, Small s.2.2 m ∧ m + s.2.1.countP (·.isSome) + n true + n false ≤ q + qp)
    (fun s => ind (s.2.2.1.bad = true) + s.2.1.countP (·.isSome) * ε) ?_ ?_ (A := A)
    (n := fun b => if b then qp else q) (by intro b; cases b <;> assumption) (s := ([], [], {}, {}))
    ⟨0, ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩, by simp; omega⟩
  · refine Rat.le_trans (expect_mono _ fun x => ?_) (Rat.le_trans key ?_)
    · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := x.2.2.1.countP (·.isSome))) hε
      grind
    · simp [ind_false, Scheme.guessTerm, ε, Rat.mul_assoc]
  · rintro x s n ⟨m, hs, hm⟩ hn
    have h1 := hn true
    have h2 := hn false
    cases x with
    | fn x =>
      refine (call_small f x hs).bind fun y hy => ⟨_, hy.1, ?_⟩
      cases e : x.isHash <;> simp [decBudget, PreQ.isPre, PreQ.isHash, e] at h2 ⊢ <;> omega
    | pre =>
      refine (all_of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => ⟨m, hs, ?_⟩
      simp [decBudget, PreQ.isPre, PreQ.isHash] at *
      omega
    | fin j μ =>
      simp only [Signer.serve]
      cases e : s.2.1.getD j none with
      | none => exact ⟨m, hs, hm⟩
      | some t =>
        have := countP_set_none e
        refine All.bind (P := fun x => Small x.2 (m + 1)) ((all_of_forall (P := fun _ => True) (fun _ => trivial) _).bind
          fun u _ => fin_small f u μ hs) fun y hy => ⟨m + 1, hy, ?_⟩
        simp [decBudget, PreQ.isPre, PreQ.isHash]
        omega
  · rintro x s n ⟨m, hs, hm⟩ -
    cases x with
    | fn x =>
      simp only [Signer.serve, expect_bind, expect_pure]
      exact expect_le_on (call_small f x hs) fun y hy => by simp [hy.2, PreQ.isPre]
    | pre =>
      simp only [Signer.serve, expect_bind, expect_pure]
      exact expect_le _ fun y => by simp [PreQ.isPre, Rat.add_mul, Rat.add_assoc]
    | fin j μ =>
      simp only [Signer.serve]
      cases e : s.2.1.getD j none with
      | none => simp [PreQ.isPre]
      | some t =>
        have hb := fin_bad f (late t) hp (hlate t) μ (hs.mono (show m ≤ q + qp by omega))
        rw [← countP_set_none e]
        simp only [Option.elim, expect_bind _ fun _ => Prog.pure _, expect_pure, expect_add, expect_const]
        change _ ≤ _ + ε at hb
        simp only [booked, Rat.natCast_add, Rat.add_mul]
        clear_value ε
        simp [PreQ.isPre]
        grind

end Selection.Single
