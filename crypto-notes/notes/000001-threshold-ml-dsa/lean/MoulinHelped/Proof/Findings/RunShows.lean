import MoulinHelped.Proof.Findings.DealSum
import MoulinHelped.Proof.Findings.RunFlow
open MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin (Fp)
variable {G : Setup} {β γ : Type} (t : Task G) (o : Party G → PartyState G)

def TrueFor (q : Party G → PreCommit G β) (L : List (Broadcast G)) : Prop := ∀ (m : ℕ) (r : Broadcast G), L[m]? = some r →
  r.sum = ∑ j ∈ t.dealers.toFinset, (((replayed (q j) L)[m]?).elim ({} : Message G) fun (s : Outgoing G (PartyState G)) => s.body (o j)).sum ∧
    ∀ j ∈ t.parties, r.list j = (((replayed (q j) L)[m]?).elim ({} : Message G) fun (s : Outgoing G (PartyState G)) => s.body (o j)).entry j

variable {t o}
theorem trueFor_tail {s : Party G → Outgoing G (PartyState G)} {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G β} {r : Broadcast G}
    {L : List (Broadcast G)} (h : TrueFor t o (fun j => .send (s j) (k j)) (r :: L)) : TrueFor t o (fun j => k j r r.list) L :=
  fun m r' hm => h (m + 1) r' (by simpa using hm)

theorem trueFor_head {s : Party G → Outgoing G (PartyState G)} {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G β} {r : Broadcast G}
    {L : List (Broadcast G)} (h : TrueFor t o (fun j => .send (s j) (k j)) (r :: L)) :
    r.sum = ∑ j ∈ t.dealers.toFinset, ((s j).body (o j)).sum ∧ ∀ j ∈ t.parties, r.list j = ((s j).body (o j)).entry j :=
  h 0 r rfl

theorem trueFor_drop {p : Party G → PreCommit G β} {f : Party G → β → PreCommit G γ} {L : List (Broadcast G)} {k : ℕ} {b : β}
    (he : ∀ j, Ends (p j) L k b) (h : TrueFor t o (fun j => p j >>= f j) L) : TrueFor t o (fun j => f j b) (L.drop k) := by
  intro m r hm
  have hm' : L[k + m]? = some r := by rw [← hm, List.getElem?_drop]
  have e (j : Party G) : (replayed (p j >>= f j) L)[k + m]? = (replayed (f j b) (L.drop k))[m]? := by
    obtain ⟨e1, e2⟩ := replayed_of_ends (f := f j) (he j)
    rw [e1, List.getElem?_append_right (by omega), e2, Nat.add_sub_cancel_left]
  obtain ⟨h1, h2⟩ := h (k + m) r hm'
  exact ⟨by rw [h1]; simp only [e], fun j hj => by rw [h2 j hj, e]⟩

variable (t o) in
theorem sum_padded (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) (fl : ℕ) (l : List (List (Affine × Affine) × Affine))
    (idx : ℕ) (h : idx < l.length) :
    ((∑ j ∈ t.dealers.toFinset, (o j).padded t j fl l.length (fun k => l[k]?.elim 0 (onPoints (t.plan.eval t j (o j))))) idx).1 =
      onPoints (read (totals t o)) l[idx] := by
  have hpad := congrFun (pads_cancel hA (s := t.dealers.toFinset) (subset_refl _) (.opening (.ofNat 32 fl))) idx
  rw [← sum_claim hG ht hn hA l[idx]]
  simp only [PartyState.padded, Finset.sum_apply, Prod.fst_sum, cut, if_pos h, Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul, ofP, Prod.fst_mul]
  have hp' : ∑ j ∈ t.dealers.toFinset, (padOver j t.dealers.toFinset (o j).streams (.opening (.ofNat 32 fl)) idx).1 = 0 := by
    have := congrArg Prod.fst hpad
    rw [Finset.sum_apply, Prod.fst_sum] at this
    simpa using this
  rw [hp', add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [List.getElem?_eq_getElem h]

theorem assign_length (cl : List (Relation Affine)) (n : Bool → ℕ) : (assign cl n).1.length = cl.length := by
  induction cl generalizing n with
  | nil => rfl
  | cons a cl ih => simp [assign, ih]

theorem assign_none (cl : List (Relation Affine)) (n : Bool → ℕ) (idx : ℕ) (h : idx < cl.length) (hm : (cl[idx]'h).mask = none) :
    (assign cl n).1[idx]'(by rw [assign_length]; exact h) = 0 := by
  induction cl generalizing n idx with
  | nil => exact absurd h (by simp)
  | cons a cl ih =>
    cases idx with
    | zero => simp only [List.getElem_cons_zero] at hm; simp [assign, hm]
    | succ idx => simp only [assign, List.getElem_cons_succ]; exact ih _ idx (by simpa using h) (by simpa using hm)

theorem read_sub (v : Dealt) (a b : Affine) : read v (a - b) = read v a - read v b := rfl
theorem read_add (v : Dealt) (a b : Affine) : read v (a + b) = read v a + read v b := rfl
theorem read_smul_one (v : Dealt) (y : Fp) : read v (y • (1 : Affine)) = y := by
  show y • (1 : Affine) v = y
  rw [smul_eq_mul]; exact mul_one y

theorem claims_met (v : Dealt) (cl : List (Relation Affine)) (M : List Affine) (y : List Fp) (hM : M.length = cl.length)
    (hy : y.length = cl.length) (h0 : ∀ idx (h : idx < cl.length), (cl[idx]'h).mask = none → M[idx]'(by omega) = 0)
    (hv : ∀ idx (h : idx < cl.length), y[idx]'(by omega) = onPoints (read v) ((cl[idx]'h).pairs, (cl[idx]'h).v - M[idx]'(by omega))) :
    List.Forall₂ (MeetsAt v) cl (List.zipWith (fun r y => (y, r + y • (1 : Affine))) M y) ∧
    (∀ z ∈ cl.zip (List.zipWith (fun r y => (y, r + y • (1 : Affine))) M y), z.1.mask = none → z.2.1 = z.1.truth v) ∧
    Met v ((List.zipWith (fun c r => (c.pairs, c.v - r)) cl M).zip y) := by
  have truth (idx) (h : idx < cl.length) : y[idx]'(by omega) = (cl[idx]'h).truth v - read v (M[idx]'(by omega)) := by
    rw [hv idx h, Relation.truth, onPoints, onPoints, read_sub]; ring
  refine ⟨List.forall₂_iff_get.2 ⟨by simp [hM, hy], fun idx h1 h2 => ?_⟩, fun z hz hm => ?_, fun e he => ?_⟩
  · have h1' : idx < cl.length := h1
    simp only [List.get_eq_getElem, List.getElem_zipWith]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · simp [h0 idx h1' hm]
    · rw [read_add, read_smul_one, truth idx h1']; ring
  · obtain ⟨idx, h1, rfl⟩ := List.getElem_of_mem hz
    simp only [List.getElem_zip, List.getElem_zipWith] at hm ⊢
    have h1' : idx < cl.length := by simp at h1; omega
    rw [truth idx h1', h0 idx h1' hm]; simp [read]
  · obtain ⟨idx, h1, rfl⟩ := List.getElem_of_mem he
    have h1' : idx < cl.length := by simp at h1; omega
    simp only [List.getElem_zip, List.getElem_zipWith]
    rw [hv idx h1']

theorem trueFor_tail' {q : Party G → PreCommit G β} {s : Party G → Outgoing G (PartyState G)} {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G β}
    {r : Broadcast G} {L : List (Broadcast G)} (hq : ∀ j, q j = .send (s j) (k j)) (h : TrueFor t o q (r :: L)) :
    TrueFor t o (fun j => k j r r.list) L := by
  have e : q = fun j => .send (s j) (k j) := funext hq
  subst e; exact trueFor_tail h

theorem trueFor_head' {q : Party G → PreCommit G β} {s : Party G → Outgoing G (PartyState G)} {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G β}
    {r : Broadcast G} {L : List (Broadcast G)} (hq : ∀ j, q j = .send (s j) (k j)) (h : TrueFor t o q (r :: L)) :
    r.sum = ∑ j ∈ t.dealers.toFinset, ((s j).body (o j)).sum := by
  have e : q = fun j => .send (s j) (k j) := funext hq
  subst e; exact (trueFor_head h).1

variable (t o) in
theorem shows_walk (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) (Q : γ → List (Broadcast G) → Prop) (i : Party G) :
    ∀ (p : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : Party G → PartyState G → Message G) (L : List (Broadcast G))
      (g : Party G → β × List OpenedRelation × ℕ → PreCommit G γ),
      Sure (totals t o) p → Met (totals t o) seen → TrueFor t o (fun j => t.plan.openings t j p at' seen n (x j) >>= g j) L →
      (∀ k b seen', (∀ j, Ends (t.plan.openings t j p at' seen n (x j)) L k (b, seen', n + k)) → Met (totals t o) seen' →
        TrueFor t o (fun j => g j (b, seen', n + k)) (L.drop k) → Walks Q (g i (b, seen', n + k)) (L.drop k)) →
      Walks Q (t.plan.openings t i p at' seen n (x i) >>= g i) L := by
  intro p
  induction p with
  | done b =>
    intro at' seen n x L g _ hm hT hK
    exact hK 0 b seen (fun j => rfl) hm hT
  | fail => intro _ _ _ _ _ _ hs; exact hs.elim
  | step c k ih =>
    intro at' seen n x L g hs hm hT hK
    cases L with
    | nil => trivial
    | cons r L =>
      let m := assign c at'
      let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c m.1
      let y := (List.range l.length).map fun idx => (r.sum idx).1
      have hlen : l.length = c.length := by simp [l, m, assign_length]
      have hsum := trueFor_head' (r := r) (L := L)
        (s := fun j => ({ body := fun o' => { x j o' with
          sum := o'.padded t j n l.length fun idx => l[idx]?.elim 0 (onPoints (t.plan.eval t j o')) } } : Outgoing G (PartyState G)))
        (k := fun j r' _ => t.plan.openings t j (k (List.zipWith (fun r y => (y, r + y • (1 : Affine))) m.1
          ((List.range l.length).map fun idx => (r'.sum idx).1))) m.2
          (seen ++ l.zip ((List.range l.length).map fun idx => (r'.sum idx).1)) (n + 1) (fun _ => {}) >>= g j)
        (fun j => rfl) hT
      have hy : ∀ idx (h : idx < c.length), y[idx]'(by simp [y, hlen]; exact h) =
          onPoints (read (totals t o)) (l[idx]'(by omega)) := by
        intro idx h
        simp only [y, List.getElem_map, List.getElem_range]
        rw [hsum]
        exact sum_padded t o hG ht hn hA n l idx (by omega)
      obtain ⟨hmt, hun, hmet⟩ := claims_met (totals t o) c m.1 y (assign_length c at') (by simp [y, hlen])
        (fun idx h hm => assign_none c at' idx h hm) (fun idx h => by rw [hy idx h]; simp [l, List.getElem_zipWith])
      refine ih _ m.2 (seen ++ l.zip y) (n + 1) (fun _ _ => {}) L g (hs _ hmt hun) ?_ ?_ ?_
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hm e he
        · exact hmet e he
      · exact trueFor_tail' (fun j => rfl) hT
      · intro k' b seen' hE hM' hT''
        have e : n + (k' + 1) = n + 1 + k' := by omega
        have := hK (k' + 1) b seen' (fun j => by rw [e]; exact hE j) hM' (by rw [e]; exact hT'')
        rw [e] at this
        exact this

end MoulinHelped.Find
