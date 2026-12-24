import ExactSeeds.Statement.Rounds
import ExactSeeds.Proof.BatchForms
import ExactSeeds.Proof.BatchPlain
import ExactSeeds.Proof.Sorting
/-! # Witnesses for one batch: sound programs, true entries, and parts that give output -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Lines ExactSeeds.Batch ExactSeeds.Proof
open ExactSeeds.Sorter (Layout lowLayout keptLayout freshLayout)
open ExactSeeds.Proof.Batch

variable {N : ℕ}
/-- The layouts of the design. -/
def layouts : Part → Layout | .low => lowLayout | .kept => keptLayout | .fresh => freshLayout
/-- The program on codes, whose lines have `k` digits above digit 22. -/
@[reducible] def onCodes (N f k : ℕ) (lines : BatchReq N → ℕ) (digits : BatchReq N → Use → ℕ) : Program N :=
  ⟨8191, folded, rounded k, layouts, f, lines, digits⟩
/-- The program on leaders, with one ripple for the nonce from column `c`. -/
def onLeaders (N f c : ℕ) (lines : BatchReq N → ℕ) (digits : BatchReq N → Use → ℕ) : Program N :=
  ⟨8192 + f, rippled f c, if f = 1 then roundedOne else rounded 2, layouts, f, lines, digits⟩
/-- The integers of all lines, for a program on codes. -/
structure Numbers where (nonce : ℕ → ℕ) (round : ℕ → Vec 6 ℕ) (digit : Use → ℕ → ℕ) (mask : ℕ → PerSlot ℕ)
def Numbers.entries (y : Numbers) {f k : ℕ} {lines : BatchReq N → ℕ} {digits : BatchReq N → Use → ℕ} :
    Entries (onCodes N f k lines digits) := ⟨y.nonce, y.round, y.digit, y.mask⟩
theorem layouts_cover (P : Part) : P.width * P.height = 8 * (layouts P).size := by cases P <;> rfl
theorem onCodes_sound (f : ℕ) {k : ℕ} (h : 2 ≤ k) (h' : k ≤ 6) (lines : BatchReq N → ℕ) (digits : BatchReq N → Use → ℕ) :
    (onCodes N f k lines digits).Sound := ⟨forms.1, forms.2.2.1 k h h', layouts_cover⟩
/-- All of `2 f + 1` holders prepare and are online, and `f + 1` approve. -/
@[reducible] def allOnline (f : ℕ) : Profile :=
  ⟨2 * f + 1, f, 2 * f + 1, 2 * f + 1, f + 1, design, false, true, false, false, false, fun O _ P => O ⊆ P⟩
theorem allOnline_valid {f : ℕ} (h : f ≤ 127) : (allOnline f).Valid where
  online := ⟨le_rfl, le_rfl, le_rfl⟩
  approvers := ⟨le_rfl, by show f + 1 ≤ 2 * f + 1; omega⟩
  meet := .inr (by show 2 * f + 1 + f < 2 * (2 * f + 1); omega)
  fast := nofun
  approval := nofun
  late := nofun
  opens O _ := ⟨subset_rfl, fun P _ P' _ e a b => by
    have : #O ≤ #(P ∩ P') := card_le_card (subset_inter a b)
    have e : #O = 2 * f + 1 := e
    show f < _
    omega⟩
  small := by show 2 * f + 1 ≤ 255; omega

/-- The programs of the design are sound and have the design's slots, for any numbers of lines: on codes among 9, 17 and 25
holders, and on leaders among 3, 5 and 7. The profiles with all holders online are valid and fit them. -/
theorem designPrograms (f : ℕ) (lines : BatchReq (2 * f + 1) → ℕ) (digits : BatchReq (2 * f + 1) → Use → ℕ) :
    (∀ k, (f, k) ∈ [(4, 3), (8, 4), (12, 5)] → let G := onCodes _ f k lines digits
      (allOnline f).Valid ∧ G.Sound ∧ G.slots = (allOnline f).σ ∧ G.f = (allOnline f).f) ∧
    ∀ c, (f, c) ∈ [(1, 18), (2, 18), (3, 17)] → let G := onLeaders _ f c lines digits
      (allOnline f).Valid ∧ G.Sound ∧ G.slots = (allOnline f).σ ∧ G.f = (allOnline f).f := by
  refine ⟨fun k h => ?_, fun c h => ?_⟩ <;> simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  · exact ⟨allOnline_valid (by omega), onCodes_sound f (by omega) (by omega) .., rfl, rfl⟩
  · refine ⟨allOnline_valid (by omega), ⟨forms.2.2.2 f c (by omega) ?_, ?_, layouts_cover⟩, rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · show Rounds (if f = 1 then roundedOne else rounded 2)
      split_ifs
      exacts [forms.2.1, forms.2.2.1 2 le_rfl (by norm_num)]

/-- Under a sound program some rule picks entries with true ties, whatever the batch carries. -/
theorem picksMet (G : Program N) (hG : G.Sound) (s : Start G) : ∃ rule, Picks G s rule := by
  choose T hT using exists_true hG s
  exact ⟨fun ξ => pure (T ξ), fun ξ _ h => (PMF.mem_support_pure_iff _ _).1 h ▸ hT ξ⟩

theorem pick_all {n t : ℕ} {keep : ℕ → Prop} (h : ∀ l < n, keep l) (ht : t < n) : pick n keep t = some t := by
  rw [pick, List.filter_eq_self.2 fun l hl => by simpa using h l (List.mem_range.1 hl), List.getElem?_range ht]
/-- A request for one kept part, one fresh part, one gate and one attempt on the two new parts. -/
def oneAttempt (N : ℕ) : BatchReq N := ⟨∅, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
/-- With all lines kept, the first part of each kind is filled. -/
theorem fills_first {G : Program N} {o : Opened} {r : BatchReq N} {P : Part} (hP : 0 < made r P)
    (hl : P ≠ .low → first r P 0 + P.width * P.height ≤ G.lines r) (hd : ∀ s, (G.lay P).slots ≤ G.digits r (P, s))
    (ht : ∀ l < G.lines r, o.top l ≠ 0) (hs : ∀ u, ∀ l < G.digits r u, o.digit u l ≠ none) : o.Fills G r P 0 := by
  refine ⟨hP, fun s j hj => ?_, fun h t h' => ?_⟩
  · rw [digitAt, if_pos ⟨hP, hj⟩, pick_all (hs _) (by simpa using hj.trans_le (hd s))]
    exact Option.some_ne_none _
  · rw [lineAt, if_pos ⟨hP, h'⟩, pick_all ht (by have := hl h; omega)]
    exact Option.some_ne_none _

/-- With 1,280 nonce lines and 26 digit lines for each use there is a run with true ties in which a kept part, a fresh part and
an attempt give output, under each matrix. -/
theorem givesOutput (f : ℕ) (A : Mat) : let G := onCodes N f 4 (fun _ => 1280) fun _ _ => 26
    ∃ x : Run G, x.A = A ∧ (∀ F, x.True F) ∧ ∀ P, x.opened.Gives G x.b x.r P 0 := by
  intro G
  have hG : G.Sound := onCodes_sound f (by norm_num) (by norm_num) ..
  let s : Start G := ⟨A, 0, oneAttempt N, 0, fun _ _ => none, fun _ _ _ => 0⟩
  let ξ : Residues := ⟨fun _ => 1048576, 0, fun _ _ => 100, 0, 0, 0⟩
  obtain ⟨T, hT⟩ := exists_true hG s ξ
  refine ⟨⟨s, ξ, T⟩, rfl, hT, fun P => ?_⟩
  rw [opened_eq hG hT]
  have fills (P : Part) : (openedBy s ξ).Fills G s.r P 0 := by
    refine fills_first (by cases P <;> exact Nat.one_pos)
      (show P ≠ .low → first (oneAttempt N) P 0 + P.width * P.height ≤ 1280 by cases P <;> simp [first, oneAttempt, Part.width, Part.height])
      (fun _ => show (layouts P).slots ≤ 26 by cases P <;> decide) (fun l hl => ?_) fun u l hl => ?_
    · show topOf G s.r ξ.nonce l ≠ 0
      rw [topOf, if_pos hl]
      show window 8191 1048576 ≠ 0
      decide +kernel
    · show shownOf G s.r ξ.digit u l ≠ none
      rw [shownOf, if_pos hl]
      show Lines.shown u.bits ((100 : Fp).val + 3) ≠ none
      rw [Lines.shown, if_neg (by decide +kernel)]
      exact Option.some_ne_none _
  exact ⟨fills P, fun _ => ⟨fun _ => fills .kept, fun _ => fills .fresh⟩⟩

/-- Control: a batch with no nonce line fills no part of a nonce, so the pattern of outputs is not constant. -/
theorem shortGivesNothing (G : Program N) (o : Opened) (b : ℕ) (r : BatchReq N) (h : G.lines r = 0) (i : ℕ) :
    ¬ o.Gives G b r .kept i := fun g => g.1.2.2 (by decide) 0 (by decide) (by simp [lineAt, pick, h])
end ExactSeeds.Witness
