import Refine.Stateless.Proof.RelaySeven
/-! # The reading of a message of step 7 -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

/-- A claim on the polynomials ps, with no value on the others. -/
def On (cl : Claim) (ps : Finset Sessions.Poly) : Prop := cl.ps = ps ∧ ∀ r, r ∉ ps → cl.val r = 0
theorem entry_on (i : Item) (ps : List Sessions.Poly) (test : Test) (x : Bytes) (rest : Bytes → Reading) :
    entry i ps test x rest = stop .Malformed ∨ ∃ cl y, On cl ps.toFinset ∧
      entry i ps test x rest = (⟨i, cl, test⟩ :: (rest y).1, (rest y).2) :=
  (entry_cases i ps test x rest).imp id fun ⟨cl, y, h1, h2, h3⟩ => ⟨cl, y, ⟨h1, fun r hr => h2 r (by simpa using hr)⟩, h3⟩
/-- The entries of a whole message of step 7. -/
inductive Read7 : List Item → List Index → List Entry → Prop
  | nil o : Read7 [] o []
  | skip {i l o es} : i.1 ∈ o → Read7 l o es → Read7 (i :: l) o es
  | window {i l o es cl} (r : Fin 6) : i.1 ∉ o → On cl {.inr r} → Read7 l o es → Read7 (i :: l) o (⟨i, cl, .window⟩ :: es)
  | low {i l o es cl} : i.1 ∉ o → On cl lowPolys → Read7 l o es → Read7 (i :: l) o (⟨i, cl, .low⟩ :: es)
  | pass {i l o es cl cl'} : i.1 ∉ o → On cl lowPolys → On cl' respPolys → Read7 l (i.1 :: o) es →
      Read7 (i :: l) o (⟨i, cl, .pass⟩ :: ⟨i, cl', .none⟩ :: es)
/-- The test of the entry reads ψ' alone. -/
def LowTest (e : Entry) : Prop :=
  (e.test = .window ∧ ∃ r, e.claim.ps = {.inr r}) ∨ e.test = .low ∨ e.test = .pass ∨ e.test = .none
theorem read7_entries (l : List Item) (o : List Index) (x : Bytes) :
    (∀ e ∈ (read7 l o x).1, e.i ∈ l ∧ LowTest e) ∧ ((read7 l o x).2 = none → Read7 l o (read7 l o x).1) := by
  induction l generalizing o x with
  | nil => exact ⟨by simp [read7, close], fun _ => .nil o⟩
  | cons i l ih =>
    have tail : ∀ o y, ∀ e ∈ (read7 l o y).1, e.i ∈ i :: l ∧ LowTest e :=
      fun o y e he => ⟨List.mem_cons_of_mem _ ((ih o y).1 e he).1, ((ih o y).1 e he).2⟩
    have halt : (∀ e ∈ (stop .Malformed).1, e.i ∈ i :: l ∧ LowTest e) ∧
      ((stop .Malformed).2 = none → Read7 (i :: l) o (stop .Malformed).1) := by simp [stop]
    by_cases ho : i.1 ∈ o
    · rw [read7_skip ho]; exact ⟨tail o x, fun h => .skip ho ((ih o x).2 h)⟩
    rw [read7.eq_def]
    dsimp only
    rw [if_neg ho]
    split
    · split_ifs with hp
      · rcases entry_on i [.inr ⟨_, hp⟩] .window _ (read7 l o) with h | ⟨cl, y, h1, h⟩ <;> rw [h]
        · exact halt
        · refine ⟨List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., .inl ⟨rfl, _, h1.1⟩⟩, tail o y⟩, fun h2 => ?_⟩
          exact .window _ ho h1 ((ih o y).2 h2)
      · exact halt
    · rcases entry_on i lows .low _ (read7 l o) with h | ⟨cl, y, h1, h⟩ <;> rw [h]
      · exact halt
      · exact ⟨List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., .inr (.inl rfl)⟩, tail o y⟩,
          fun h2 => .low ho (lows_toFinset ▸ h1) ((ih o y).2 h2)⟩
    · rcases entry_on i lows .pass _ (fun x => entry i highs .none x (read7 l (i.1 :: o))) with h | ⟨cl, y, h1, h⟩ <;> rw [h]
      · exact halt
      · rcases entry_on i highs .none y (read7 l (i.1 :: o)) with h' | ⟨cl', y', h1', h'⟩ <;> simp only [h']
        · exact ⟨List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., .inr (.inr (.inl rfl))⟩, halt.1⟩, by simp [stop]⟩
        · exact ⟨List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., .inr (.inr (.inl rfl))⟩, List.forall_mem_cons.mpr
            ⟨⟨List.mem_cons_self .., .inr (.inr (.inr rfl))⟩, tail _ y'⟩⟩,
            fun h2 => .pass ho (lows_toFinset ▸ h1) (highs_toFinset ▸ h1') ((ih _ y').2 h2)⟩
    · exact halt

/-- The entries on an attempt up to the first that opens. -/
inductive Shape (es : List Entry) (i : Item) : Prop
  | window (cl r) : es.filter (·.i = i) = [⟨i, cl, .window⟩] → On cl {.inr r} → Shape es i
  | low (cl) : es.filter (·.i = i) = [⟨i, cl, .low⟩] → On cl lowPolys → Shape es i
  | pass (cl cl') : es.filter (·.i = i) = [⟨i, cl, .pass⟩, ⟨i, cl', .none⟩] → On cl lowPolys → On cl' respPolys → Shape es i
theorem Shape.of_filter {es es' : List Entry} {i : Item} (h : es'.filter (·.i = i) = es.filter (·.i = i)) :
    Shape es i → Shape es' i
  | .window cl r h1 h2 => .window cl r (h.trans h1) h2
  | .low cl h1 h2 => .low cl (h.trans h1) h2
  | .pass cl cl' h1 h2 h3 => .pass cl cl' (h.trans h1) h2 h3
def Passing (es : List Entry) (i : Item) : Prop := ∃ e ∈ es, e.i = i ∧ e.test = .pass
theorem Read7.mem {l o es} (h : Read7 l o es) : ∀ e ∈ es, e.i ∈ l := by
  induction h <;> simp_all
theorem Read7.off {l o es} (h : Read7 l o es) {i : Item} (hi : i ∉ l) : es.filter (·.i = i) = [] :=
  List.filter_eq_nil_iff.mpr fun e he => by simpa using fun (x : e.i = i) => hi (x ▸ h.mem e he)
theorem Read7.shape {l o es} (h : Read7 l o es) (hn : l.Nodup) {pre post : List Item} {i : Item} (e : l = pre ++ i :: post) :
    let blocked := i.1 ∈ o ∨ ∃ j ∈ pre, j.1 = i.1 ∧ Passing es j
    (blocked ∧ es.filter (·.i = i) = []) ∨ (¬ blocked ∧ Shape es i) := by
  induction h generalizing pre with
  | nil => simp at e
  | @skip j l o es ho h ih =>
    rw [List.nodup_cons] at hn
    cases pre with
    | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .inl ⟨.inl ho, h.off hn.1⟩
    | cons j' pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have hj : ¬ Passing es j := fun ⟨x, hx, h1, _⟩ => hn.1 (h1 ▸ h.mem x hx)
      simpa [hj] using ih hn.2 rfl
  | @window j l o es cl r ho hc h ih =>
    rw [List.nodup_cons] at hn
    cases pre with
    | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .inr ⟨by simpa using ho, .window cl r (by simp [h.off hn.1]) hc⟩
    | cons j' pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have hne : j ≠ i := fun x => hn.1 (by simp [x])
      have hj : ¬ Passing es j := fun ⟨x, hx, h1, _⟩ => hn.1 (h1 ▸ h.mem x hx)
      have hp : ∀ k, Passing (⟨j, cl, .window⟩ :: es) k ↔ Passing es k := fun k => by simp [Passing]
      have hf : (⟨j, cl, .window⟩ :: es : List Entry).filter (·.i = i) = es.filter (·.i = i) := by simp [hne]
      simp only [hp, hf, List.mem_cons, exists_eq_or_imp, hj, and_false, false_or]
      exact (ih hn.2 rfl).imp id fun x => ⟨x.1, x.2.of_filter hf⟩
  | @low j l o es cl ho hc h ih =>
    rw [List.nodup_cons] at hn
    cases pre with
    | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .inr ⟨by simpa using ho, .low cl (by simp [h.off hn.1]) hc⟩
    | cons j' pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have hne : j ≠ i := fun x => hn.1 (by simp [x])
      have hj : ¬ Passing es j := fun ⟨x, hx, h1, _⟩ => hn.1 (h1 ▸ h.mem x hx)
      have hp : ∀ k, Passing (⟨j, cl, .low⟩ :: es) k ↔ Passing es k := fun k => by simp [Passing]
      have hf : (⟨j, cl, .low⟩ :: es : List Entry).filter (·.i = i) = es.filter (·.i = i) := by simp [hne]
      simp only [hp, hf, List.mem_cons, exists_eq_or_imp, hj, and_false, false_or]
      exact (ih hn.2 rfl).imp id fun x => ⟨x.1, x.2.of_filter hf⟩
  | @pass j l o es cl cl' ho hc hc' h ih =>
    rw [List.nodup_cons] at hn
    cases pre with
    | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .inr ⟨by simpa using ho, .pass cl cl' (by simp [h.off hn.1]) hc hc'⟩
    | cons j' pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have hne : j ≠ i := fun x => hn.1 (by simp [x])
      have hp : ∀ k, Passing (⟨j, cl, .pass⟩ :: ⟨j, cl', .none⟩ :: es) k ↔ j = k ∨ Passing es k := fun k => by simp [Passing]
      have hf : (⟨j, cl, .pass⟩ :: ⟨j, cl', .none⟩ :: es : List Entry).filter (·.i = i) = es.filter (·.i = i) := by simp [hne]
      have hb : (i.1 ∈ o ∨ ∃ k ∈ j :: pre, k.1 = i.1 ∧ Passing (⟨j, cl, .pass⟩ :: ⟨j, cl', .none⟩ :: es) k) ↔
          (i.1 ∈ j.1 :: o ∨ ∃ k ∈ pre, k.1 = i.1 ∧ Passing es k) := by
        simp only [hp, List.mem_cons, exists_eq_or_imp, true_or, and_true]
        constructor
        · rintro (x | x | ⟨k, hk, h1, rfl | h2⟩)
          · exact .inl (.inr x)
          · exact .inl (.inl x.symm)
          · exact .inl (.inl h1.symm)
          · exact .inr ⟨k, hk, h1, h2⟩
        · rintro ((x | x) | ⟨k, hk, h1, h2⟩)
          · exact .inr (.inl x.symm)
          · exact .inl x
          · exact .inr (.inr ⟨k, hk, h1, .inr h2⟩)
      simp only [hb, hf]
      exact (ih hn.2 rfl).imp id fun x => ⟨x.1, x.2.of_filter hf⟩
theorem claimsOf_nil {es : List Entry} {i : Item} (h : es.filter (·.i = i) = []) : claimsOf es i = none := by
  simp [claimsOf, h]
theorem claimsOf_pair {es : List Entry} {i : Item} {cl cl' : Claim} (h : es.filter (·.i = i) = [⟨i, cl, .pass⟩, ⟨i, cl', .none⟩])
    (hc : On cl lowPolys) (hc' : On cl' respPolys) : claimsOf es i = some ⟨univ, cl.val + cl'.val, cl.tag + cl'.tag⟩ := by
  simp only [claimsOf, h, List.foldr_cons, List.foldr_nil, hc.1, hc'.1, low_union_resp, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
theorem passing_filter {es : List Entry} {i : Item} : Passing es i ↔ ∃ e ∈ es.filter (·.i = i), e.test = .pass := by
  simp [Passing, and_assoc]
theorem opens_iff {es : List Entry} {i : Item} (h : es.filter (·.i = i) = [] ∨ Shape es i) :
    Opens (claimsOf es) i ↔ Passing es i := by
  rw [passing_filter, Opens]
  rcases h with h | ⟨cl, r, h, hc⟩ | ⟨cl, h, hc⟩ | ⟨cl, cl', h, hc, hc'⟩
  · simp [claimsOf_nil h, h]
  · simp [claimsOf_single h, h, hc.1, (inr_ne r).1]
  · simp [claimsOf_single h, h, hc.1, low_ne_univ]
  · simp [claimsOf_pair h hc hc', h]
/-- In a whole message of step 7, the attempts up to the first that opens have entries, and no others. -/
theorem Read7.upTo {S : Session} {items : List Item} (Y : Lays S items) {es : List Entry} (h : Read7 items [] es) (i : Item) :
    (¬ UpTo S (Opens (claimsOf es)) i ∧ es.filter (·.i = i) = []) ∨ (UpTo S (Opens (claimsOf es)) i ∧ Shape es i) := by
  have any : ∀ j, es.filter (·.i = j) = [] ∨ Shape es j := fun j => by
    by_cases hj : j ∈ items
    · obtain ⟨pre, post, e⟩ := List.append_of_mem hj
      exact (h.shape Y.nodup e).imp (·.2) (·.2)
    · exact .inl (h.off hj)
  rw [show Opens (claimsOf es) = Passing es from funext fun j => propext (opens_iff (any j))]
  by_cases hi : i ∈ items
  · obtain ⟨pre, post, e⟩ := List.append_of_mem hi
    rw [Y.upTo e.symm]
    rcases h.shape Y.nodup e with ⟨x, y⟩ | ⟨x, y⟩
    · exact .inl ⟨fun z => x.elim (by simp) fun ⟨j, hj, h1, h2⟩ => z j hj h1 h2, y⟩
    · exact .inr ⟨fun j hj h1 h2 => x (.inr ⟨j, hj, h1, h2⟩), y⟩
  · exact .inl ⟨fun x => hi ((Y.lists i).mp x.1), h.off hi⟩

end Refine.Stateless.Code
