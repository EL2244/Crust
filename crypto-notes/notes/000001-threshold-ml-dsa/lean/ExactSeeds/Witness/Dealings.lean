import ExactSeeds.Proof.RealDealers
import ExactSeeds.Proof.LinesRankSmall
import ExactSeeds.Proof.LinesRankCycle
import ExactSeeds.Witness.Batch
import ExactSeeds.Witness.LinesChains
import ExactSeeds.Witness.LinesHidden
import ExactSeeds.Witness.RunsGames
/-! # Witnesses for the dealers of the design: the codes and leaders of each group size, and controls -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Function Common Matrix ExactSeeds.Lines ExactSeeds.Batch ExactSeeds.Proof
open ExactSeeds.Proof.Batch
open ExactSeeds.Sorter (Row)
open scoped BigOperators

/-- Each set of at most `f` of `N ≥ f` holders is the corrupt set of valid sets, where a leader of a gate adds the bits of all sets that
lack it. -/
theorem setsExist {N f : ℕ} (C : Finset (Fin N)) (hC : #C ≤ f) (hN : f ≤ N) :
    ∃ S : Sets N f, S.C = C ∧ S.Valid ∧ ∀ ℓ j, S.family ℓ j = (powersetCard f univ).filter (ℓ j ∉ ·) := by
  obtain ⟨H, h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ C) hC (by simpa using hN)
  have one (ℓ : Fin f ↪ Fin N) (T : Finset (Fin N)) : ∃ o : Option (Fin f),
      #T = f → (o = none ↔ T = univ.map ℓ) ∧ ∀ j, o = some j → ℓ j ∉ T := by
    by_cases h : ∃ j, ℓ j ∉ T
    · obtain ⟨j, hj⟩ := h
      exact ⟨some j, fun _ => ⟨⟨nofun, fun e => absurd (e ▸ mem_map_of_mem ℓ (mem_univ j)) hj⟩, by rintro _ ⟨⟩; exact hj⟩⟩
    · push Not at h
      exact ⟨none, fun hT => ⟨⟨fun _ => (eq_of_subset_of_card_le (fun d hd => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hd; exact h j) (by simp [hT])).symm, fun _ => rfl⟩, nofun⟩⟩
  choose o ho using one
  refine ⟨⟨C, H, o, fun ℓ j => (powersetCard f univ).filter (ℓ j ∉ ·)⟩, rfl,
    ⟨h1, h2, ho, fun ℓ => ⟨fun j T h => (mem_filter.1 h).2, fun T hT ne => ?_⟩⟩, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (mt (ho ℓ T hT).1.1 ne)
  exact ⟨j, by simpa [hT] using (ho ℓ T hT).2 j hj⟩

/-! ## The codes -/

/-- With these chains and columns, the code is valid beside any `f` holders, wherever its positions lie among the holders. The inverse
reads the pool and the positions alone. -/
def Serves {K : ℕ} [NeZero K] {P ι : Type} [Fintype ι] (code : Code P (ZMod K) ι) (chain : ZMod K → Chain ι) (takes : ZMod K ↪ ι)
    (f k : ℕ) : Prop := ∀ (N : ℕ) (H : Finset (Fin N)), #H ≤ f → ∃ R : (s : Pool) → (P ↪ Fin N) → Matrix ι (ZMod K) (ZMod s.m),
  ∀ party : BatchReq N → Pool → ℕ → P ↪ Fin N,
    (⟨code, chain, takes, fun r s g => party r s g, fun r s g => R s (party r s g)⟩ : Coded N K P ι).Valid H k
theorem serves_of {K f k : ℕ} [NeZero K] {P ι : Type} [Fintype ι] {code : Code P (ZMod K) ι} {chain : ZMod K → Chain ι}
    {takes : ZMod K ↪ ι} {Q : ℕ} (hk : k ≤ 6) (hQ : Q < 2 ^ k) (forms : ∀ i, (chain i).row = code.E i ∧
      (chain i).most 23 / 2 ^ 23 = Q ∧ ((chain i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19) (hides : code.Hides q f ∧ code.Hides 1021 f)
    (unit : ∀ m, IsUnit ((code.mod m).submatrix id takes).det) : Serves code chain takes f k := by
  intro N H hH
  have one (s : Pool) (party : P ↪ Fin N) : ∃ R : Matrix ι (ZMod K) (ZMod s.m),
      code.mod s.m * R = 1 ∧ ∀ d, party (code.dealer d) ∈ H → R d = 0 := by
    have : Fact s.m.Prime := by cases s <;> first | exact Rank.primeQ | infer_instance
    obtain ⟨R, a, b⟩ := inverses s.m f N P _ ι code party H (by cases s <;> first | exact hides.1 | exact hides.2) hH
    exact ⟨R, by convert a, b⟩
  choose R hR using one
  exact ⟨R, fun party => ⟨hk, fun i => ⟨(forms i).1, (forms i).2.1 ▸ hQ, (forms i).2.2⟩, fun s => ⟨by convert unit s.m, fun r g => by
    convert hR s (party r s g)⟩⟩⟩
/-- Four columns of the code for thirteen parties that form a matrix of determinant 1. -/
def takes13 : Fin 4 ↪ Fin 13 := ⟨![6, 2, 1, 0], by decide⟩
theorem unit13 (m : ℕ) : IsUnit ((code13.mod m).submatrix id takes13).det := by
  have := (Int.castRingHom (ZMod m)).map_det (code13.E.submatrix id takes13)
  rw [det_four, show detFour _ _ _ _ = 1 by decide, map_one] at this
  exact this ▸ isUnit_one
/-- The codes for 4 of 9, 6 of 13, 8 of 17, and 8 or 12 of 25 parties serve, with three, three, four, four and five digits above
digit 22. -/
theorem designCodes : Serves code9 chain9 (firstPart 9 1) 4 3 ∧ Serves (K := 4) code13 chain13 takes13 6 3 ∧
    Serves code17 chain17 (firstPart 17 2) 8 4 ∧ Serves code25 chain25 (firstPart 25 1) 8 4 ∧
    Serves code25' chain25wide (firstPart 25 2) 12 5 :=
  ⟨serves_of (by norm_num) (by norm_num) chain9_forms rank9 fun _ => circulant_part ..,
    serves_of (K := 4) (by norm_num) (by norm_num) chain13_forms rank13 unit13,
    serves_of (by norm_num) (by norm_num) chain17_forms rank17 fun _ => circulant_part ..,
    serves_of (by norm_num) (by norm_num) chain25_forms rank25.1 fun _ => circulant_part ..,
    serves_of (by norm_num) (by norm_num) chain25wide_forms rank25.2 fun _ => circulant_part ..⟩

/-! ## The premises of the claims on real dealers -/

/-- All of `N` holders prepare and are the fixed online set, and `f + 1` approve. -/
@[reducible] def allOf (N f : ℕ) : Profile := ⟨N, f, N, N, f + 1, design, true, true, false, false, false, fun O _ P => O ⊆ P⟩
theorem allOf_valid {N f : ℕ} (a : 2 * f + 1 ≤ N) (b : N ≤ 255) : (allOf N f).Valid := by
  refine ⟨⟨a, le_rfl, le_rfl⟩, ⟨le_rfl, by show f + 1 ≤ N; omega⟩, .inr (by show N + f < 2 * N; omega), nofun, nofun,
    nofun, fun O _ => ⟨subset_rfl, fun P _ P' _ e x y => ?_⟩, b⟩
  have : #O ≤ #(P ∩ P') := card_le_card (subset_inter x y)
  have e : #O = N := e
  show f < _
  omega
/-- Among `N` holders that are all online, with holder `i` at position `i` and one inverse for each pool, the premises of `CodesRealize` hold
beside any `f` holders and for any numbers of lines. -/
def CodeRow (N f k : ℕ) {K : ℕ} [NeZero K] {ι : Type} [Fintype ι] (code : Code (Fin N) (ZMod K) ι) (chain : ZMod K → Chain ι)
    (takes : ZMod K ↪ ι) : Prop := ∀ lines digits (C : Finset (Fin N)), #C ≤ f →
  (onCodes N f k lines digits).Under (allOf N f) ∧ 2 ≤ k ∧ ∃ (S : Sets N f) (R : (s : Pool) → Matrix ι (ZMod K) (ZMod s.m)),
    S.C = C ∧ S.Valid ∧ (⟨code, chain, takes, fun _ _ _ => id, fun _ s _ => R s⟩ : Coded N K (Fin N) ι).Valid S.H k
/-- The same for the premises of `LeadersRealize`, among `2 f + 1` holders. -/
def LeaderRow (f c : ℕ) : Prop := ∀ lines digits (C : Finset (Fin (2 * f + 1))), #C ≤ f →
  (onLeaders (2 * f + 1) f c lines digits).Under (allOf (2 * f + 1) f) ∧ (∃ S : Sets (2 * f + 1) f, S.C = C ∧ S.Valid) ∧ f ≤ 3 ∧ c ≤ 20 ∧
    (f + 1) * 2 ^ c + 8191 * (f + 1) + (8192 + f) ≤ 2 ^ 20
/-- The rows of the table of codes for leaders and for these codes meet the premises. -/
theorem designRows : (LeaderRow 1 18 ∧ LeaderRow 2 18 ∧ LeaderRow 3 17) ∧ CodeRow 9 4 3 code9 chain9 (firstPart 9 1) ∧
    CodeRow (K := 4) 13 6 3 code13 chain13 takes13 ∧ CodeRow 17 8 4 code17 chain17 (firstPart 17 2) ∧
    CodeRow 25 8 4 code25 chain25 (firstPart 25 1) ∧ CodeRow 25 12 5 code25' chain25wide (firstPart 25 2) := by
  have lead (f c) (h : f ≤ 3 ∧ c ≤ 20 ∧ (f + 1) * 2 ^ c + 8191 * (f + 1) + (8192 + f) ≤ 2 ^ 20) : LeaderRow f c := fun _ _ C hC =>
    ⟨⟨allOf_valid le_rfl (by omega), rfl, rfl, layouts_cover⟩, (setsExist C hC (by omega)).imp fun _ e => ⟨e.1, e.2.1⟩, h⟩
  have row {N f k K : ℕ} [NeZero K] {ι : Type} [Fintype ι] {code : Code (Fin N) (ZMod K) ι} {chain takes}
      (h : Serves code chain takes f k) (a : 2 * f + 1 ≤ N ∧ N ≤ 255 ∧ 2 ≤ k) : CodeRow N f k code chain takes := fun _ _ C hC => by
    obtain ⟨S, e, hS, -⟩ := setsExist C hC (by omega)
    obtain ⟨R, hR⟩ := h N S.H hS.2.1.le
    exact ⟨⟨allOf_valid a.1 a.2.1, rfl, rfl, layouts_cover⟩, a.2.2, S, (R · (.refl _)), e, hS, hR fun _ _ _ => .refl _⟩
  obtain ⟨a, b, c, d, e⟩ := designCodes
  exact ⟨⟨lead _ _ (by norm_num), lead _ _ (by norm_num), lead _ _ (by norm_num)⟩, row a (by norm_num), row b (by norm_num),
    row c (by norm_num), row d (by norm_num), row e (by norm_num)⟩
/-- A forger with no bound on its work picks a valid signature, and wins both games with real dealers with chance 1. -/
theorem realGameWon (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) {G : Program Γ.N} (X : Dealers G) (S : Sets Γ.N G.f)
    (h : X.Sound) (cap : ℕ) (msg : Bytes) (strong : Bool) :
    (World.plain H expandA).Pr (X.game _ Γ S h cap strong fun pk => pure (msg, pick H pk msg)) = 1 := pr_one fun x hx => by
  obtain ⟨a, -, hx⟩ := mem_seq hx
  obtain ⟨s, hs, hx⟩ := mem_seq hx
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  replace hx : x ∈ (LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 (.of a (image a.2 s)) msg (pick H (a, image a.2 s) msg) >>=
    fun y => pure (y ∧ if strong then (msg, pick H (a, image a.2 s) msg) ∉ [] else msg ∉ []))).support := hx
  erw [pick_verifies H a (Stock.key_short hs).1 (Stock.key_short hs).2 msg, pure_bind] at hx
  exact mem_pure hx ▸ ⟨trivial, by cases strong <;> exact List.not_mem_nil⟩

theorem diff_congr {N : ℕ} {G : Program N} {s : Start G} {ξ : Residues} {T T' : Entries G}
    (h : Run.top ⟨s, ξ, T⟩ = Run.top ⟨s, ξ, T'⟩) : Run.diff ⟨s, ξ, T⟩ = Run.diff ⟨s, ξ, T'⟩ := by
  unfold Run.diff Run.wires Run.whole Run.part Run.wire
  rw [h]
/-- For all bits and all aims, which may read the tops, some targets and differences meet the premises of `TrueTargets`. -/
theorem targetsMet {N c : ℕ} {G : Program N} (S : Sets N G.f) (s : Start (G.onLeaders c)) (p : Sets.Led G) (x : Cells Unit) (μ hidden)
    (v : Pool → ℕ → Option (Fin G.f) → Row) (aim : (ℕ → ℕ) → ℕ → Fin (6 * 256) → Option (Fin G.f) → Fq) : let X := S.targets G c
    ∃ y D, let z : Run (G.onLeaders c) := ⟨s, .of G (X.line s.r p x) μ hidden, X.entries s.r p x (fun _ => some y) D⟩
      y.1 = v ∧ z.diff = D ∧ ∀ a k, y.2 (1536 * a + k.val) = aim z.top a k := by
  intro X
  let z (t D) : Run (G.onLeaders c) := ⟨s, .of G (X.line s.r p x) μ hidden, X.entries s.r p x (fun _ => some (v, t)) D⟩
  have top (t D) : (z t D).top = (z 0 0).top := by
    have : (z t D).T.nonce = (z 0 0).T.nonce := by
      dsimp only [z, X, Sets.targets, Sets.operands, Entries.of]
      simp only [update_of_ne (show Pool.nonce ≠ .round from nofun)]
      rfl
    funext l
    simp only [Run.top, this]
    rfl
  refine ⟨(v, fun l => aim (z 0 0).top (l / 1536) (.ofNat _ l)), (z 0 0).diff, rfl, ?_, fun a k => ?_⟩
  · exact diff_congr (top _ _)
  · exact (at_place (aim _) a k).trans (congrArg (aim · a k) (top _ _).symm)

/-! ## Controls -/

/-- Control: if a row of a code reads columns of dealers in `H` alone, its first nonce line has a known residue, and the residues
of real dealers are not uniform. -/
theorem knownRowFails {N K k : ℕ} [NeZero K] {P ι : Type} [Fintype ι] (G : Program N) (S : Sets N G.f) (c : Coded N K P ι)
    (r : BatchReq N) (hr : 0 < G.lines r) (row : ∀ d, c.party r .nonce 0 (c.code.dealer d) ∉ S.H → c.code.E 0 d = 0) (p : Gates N G.f) :
    ((c.dealers G S k).deal S r ((0 : Cells ι), p)).map Prod.snd ≠ draw (G.onCodes k) r := fun same => by
  have := congrArg (mean · fun ξ => ind (ξ.nonce 0 ≠ 0)) same
  simp only [mean_map, mean_const, mean_deal_raw, mean_draw, Residues.of] at this
  refine (mean_ind_eq_zero (lines (G.onCodes k) r) fun y => y .nonce 0 ≠ 0).1
    (this.symm.trans ((mean_ind_eq_zero _ _).2 fun x _ => not_not.2 ?_))
    (fun s => spread 0 fun _ => 1) ((PMF.mem_support_map_iff ..).2 ⟨fun _ _ => 1, PMF.mem_support_uniformOfFintype _, rfl⟩) ?_
  · refine (if_pos hr).trans (sum_eq_zero fun d _ => ?_)
    by_cases e : c.party r .nonce 0 (c.code.dealer d) ∈ S.H
    · simp [Coded.value, e]
    · simp [Code.mod, row d e]
  · exact (spread_of_lt _ _ hr).trans_ne (show (1 : Fq) ≠ 0 by decide)
/-- Control: five of nine holders know a line of the code for nine. -/
theorem fiveOfNineKnow (G : Program 9) (S : Sets 9 G.f) (hS : S.H = {0, 1, 2, 4, 8}) (inverse) (r : BatchReq 9) (hr : 0 < G.lines r)
    (p : Gates 9 G.f) : let c : Coded 9 9 (ZMod 9) _ := ⟨code9, chain9, firstPart 9 1, fun _ _ _ => id, inverse⟩
    ((c.dealers G S 3).deal S r ((0 : Cells _), p)).map Prod.snd ≠ draw (G.onCodes 3) r :=
  have h : ∀ d, code9.dealer d ∉ ({0, 1, 2, 4, 8} : Finset (ZMod 9)) → code9.E 0 d = 0 := by decide +kernel
  knownRowFails G S _ r hr (hS ▸ h) p
/-- Control: if the value of `H` goes into the summand of a leader in `H`, true ties need not give true lines. -/
theorem enteredSummandFails {N c : ℕ} (G : Program N) (S : Sets N G.f) (ℓ : Fin G.f ↪ Fin N) (r : BatchReq N) (u : Use)
    (hr : 0 < G.digits r u) (bad : S.Enters ℓ (S.summandOf ℓ S.H)) : ¬ (S.leaders G c).Sound := fun sound => by
  have zero (s : Pool) (o) : S.part ℓ (0 : Finset (Fin N) → ZMod s.m) 0 o = 0 := by simp [Sets.part]
  have := (sound r (fun _ _ => ℓ, 0) 0 ⟨0, 0, fun _ _ => 1, 0, 0, 0⟩ (fun _ => some fun _ _ _ => 0) 0 .digit (fun _ _ _ => 0) rfl (fun s _ l _ o h => by
    obtain ⟨j, rfl, -⟩ := h
    simp [Sets.aim, zero, num]) u 0 hr).2
  dsimp only [Sets.leaders, Sets.operands, Entries.of] at this
  refine zero_ne_one ((Nat.cast_zero.symm.trans (congrArg _ (sum_eq_zero fun o _ => ?_).symm)).trans this)
  split_ifs with e
  · simp [num]
  · simp [Sets.aim, part_of_ne (S := S) _ _ 0 (show o ≠ S.summandOf ℓ S.H from fun a => e (a ▸ bad)), zero, Pool.absorbs, num]
/-- Control: at the first place of a gate let no family hold `H` while the leaders are not `H`, or let the first family that holds `H` be that of
a leader in `H`. Then the summand that counts as hidden is known, and the residues of real dealers are not uniform. -/
theorem knownGateFails {N : ℕ} {G : Program N} (X : Dealers G) (S : Sets N G.f) (r : BatchReq N) (hr : 0 < r.gates) (p)
    (bad : (S.hides (p.2.lead 0 0)).elim (S.H ≠ univ.map (p.2.lead 0 0)) (p.2.lead 0 0 · ∈ S.H)) :
    (X.deal S r p).map Prod.snd ≠ draw G r := fun same => by
  let c := S.gate p.2 0 0 (S.hides (p.2.lead 0 0))
  have := congrArg (mean · fun ξ => ind (ξ.hidden 0 0 ≠ c)) same
  simp only [mean_map, mean_const, mean_deal_raw, mean_draw, Residues.of, mean_many_unif (α := Gate)] at this
  refine (mean_ind_eq_zero (unif (Fin r.gates → Gate)) fun v => spread 0 v 0 0 ≠ c).1
    (this.symm.trans ((mean_ind_eq_zero _ _).2 fun b _ => not_not.2 ((if_pos hr).trans ?_)))
    (fun _ _ => c + 1) (PMF.mem_support_uniformOfFintype _) ?_
  · dsimp only [c]
    cases e : S.hides (p.2.lead 0 0) <;> rw [e] at bad
    · simp [Sets.gate, Gates.add, Ne.symm bad]
    · simp [Sets.gate, Gates.add, show p.2.lead 0 0 _ ∈ S.H from bad]
  · rw [spread_of_lt _ _ hr]
    simp
end ExactSeeds.Witness
