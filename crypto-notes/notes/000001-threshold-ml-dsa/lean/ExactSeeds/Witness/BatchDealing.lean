import ExactSeeds.Witness.Batch
import ExactSeeds.Witness.LinesChains
import ExactSeeds.Witness.LinesHidden
import ExactSeeds.Proof.BatchDealt
import ExactSeeds.Proof.LinesRankCodes
/-! # Witnesses for dealers: one corrupt leader, and codes with several rows -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Matrix ExactSeeds.Lines ExactSeeds.Batch ExactSeeds.Proof
open scoped BigOperators

variable {N f k : ℕ} {lines : BatchReq N → ℕ} {digits : BatchReq N → Use → ℕ}

/-! ## One corrupt leader -/

theorem two_summands {m n V : ℕ} [NeZero m] {p s : ZMod m} (hm : m ≤ 2 ^ n) (hV : V < 2 ^ n) (tie : (V : ZMod m) = p) :
    (V + (s - p).val) / 2 ^ n ≤ 1 ∧ ((V + (s - p).val : ℕ) : ZMod m) = s :=
  ⟨Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by have := ZMod.val_lt (s - p); omega)), by rw [Nat.cast_add, tie, ZMod.natCast_zmod_val, add_sub_cancel]⟩
/-- Each line sums the number of a corrupt leader, tied to a piece that it knows, and the hidden value of its set, which takes
the public value. The residues fix all hidden values, so there is no rest. -/
def oneLeader (hk : 1 ≤ k) : Dealing (onCodes N f k lines digits) where
  Pieces := Residues × Known f
  Rest := Unit
  Named := Numbers
  rest _ := pure ()
  known := Prod.snd
  Tie _ p F y _ := match F with
    | .nonce => ∀ l, y.nonce l < 2 ^ 23 ∧ (y.nonce l : Fq) = p.1.nonce l
    | .round => ∀ a i, y.round a i < 2 ^ 23 ∧ (y.round a i : Fq) = p.1.round a i
    | .digit => ∀ u l, y.digit u l < 2 ^ 10 ∧ (y.digit u l : Fp) = p.1.digit u l
    | .mask => ∀ i P j, y.mask i P j < 2 ^ 10 ∧ (y.mask i P j : Fp) = -p.1.mask i P j
  entries _ p _ ξ e D := Numbers.entries
    { nonce l := (e .nonce).elim 0 (·.nonce l) + (ξ.nonce l - p.1.nonce l).val
      round a i := (e .round).elim 0 (·.round a i) + (ξ.round a i + D a i - p.1.round a i).val
      digit u l := (e .digit).elim 0 (·.digit u l) + (ξ.digit u l - p.1.digit u l).val
      mask i P j := (e .mask).elim 0 (·.mask i P j) +
        ((-ξ.mask i P j - if P = .low then 516 else 514) - -p.1.mask i P j).val }
  sound r p _ ξ e D F y he tie := by
    have hq : q ≤ 2 ^ 23 := by decide
    have hp : 1021 ≤ 2 ^ 10 := by decide
    have one {T : ℕ} (h : T / 2 ^ 10 ≤ 1) : (T + 1024) / 2 ^ 10 ≤ 19 := by omega
    cases F <;> simp only [he, Option.elim_some]
    · intro l _
      obtain ⟨a, b⟩ := two_summands (s := ξ.nonce l) hq (tie l).1 (tie l).2
      exact ⟨a.trans (by norm_num), b⟩
    · intro a _ i
      obtain ⟨a, b⟩ := two_summands (s := ξ.round a i + D a i) hq (tie a i).1 (tie a i).2
      exact ⟨a.trans_lt (Nat.one_lt_two_pow (by omega)), b⟩
    · intro u l _
      obtain ⟨a, b⟩ := two_summands (s := ξ.digit u l) hp (tie u l).1 (tie u l).2
      exact ⟨a.trans (by norm_num), b⟩
    · intro P i _ j _
      obtain ⟨a, b⟩ := two_summands (s := -ξ.mask i P j - if P = .low then 516 else 514) hp (tie i P j).1 (tie i P j).2
      exact ⟨one a, b⟩

/-- The leader can meet all ties, whatever its pieces are. On pieces that are 0 it meets them with zeros and also with the
moduli, which are second names, and the lines then differ. The number 1 breaks these ties. -/
theorem oneLeaderNames (hk : 1 ≤ k) (r : BatchReq N) : let Δ := oneLeader (f := f) (lines := lines) (digits := digits) hk
    (∀ p F D, ∃ y, Δ.Tie r p F y D) ∧ ∀ (K : Known f) (ξ : Residues) D,
      let p : Δ.Pieces := (⟨0, 0, 0, 0, 0, 0⟩, K)
      let y (a b : ℕ) : Δ.Named := ⟨fun _ => a, fun _ _ => a, fun _ _ => b, fun _ _ _ => b⟩
      (∀ F, Δ.Tie r p F (y 0 0) D ∧ Δ.Tie r p F (y q 1021) D ∧ ¬ Δ.Tie r p F (y 1 1) D) ∧
        (Δ.entries r p () ξ (fun _ => some (y 0 0)) D).nonce 0 ≠ (Δ.entries r p () ξ (fun _ => some (y q 1021)) D).nonce 0 := by
  refine ⟨fun p F D => ⟨⟨fun l => (p.1.nonce l).val, fun a i => (p.1.round a i).val, fun u l => (p.1.digit u l).val,
    fun i P j => (-p.1.mask i P j).val⟩, ?_⟩, fun K ξ D => ⟨fun F => ?_, ?_⟩⟩
  · have a (x : Fq) : x.val < 2 ^ 23 ∧ (x.val : Fq) = x := ⟨(ZMod.val_lt _).trans (by decide), ZMod.natCast_zmod_val _⟩
    have b (x : Fp) : x.val < 2 ^ 10 ∧ (x.val : Fp) = x := ⟨(ZMod.val_lt _).trans (by decide), ZMod.natCast_zmod_val _⟩
    cases F
    exacts [fun _ => a _, fun _ _ => a _, fun _ _ => b _, fun i P j => b (-p.1.mask i P j)]
  · have a : ((1 : ℕ) : Fq) ≠ 0 := by decide
    have b : ((1 : ℕ) : Fp) ≠ 0 := by decide
    have c : ((1 : ℕ) : Fp) ≠ -0 := by decide
    have z : 0 < 2 ^ 23 ∧ ((0 : ℕ) : Fq) = 0 := by decide
    have z' : q < 2 ^ 23 ∧ ((q : ℕ) : Fq) = 0 := ⟨by decide, ZMod.natCast_self _⟩
    cases F
    exacts [⟨fun _ => z, fun _ => z', fun h => a (h 0).2⟩, ⟨fun _ _ => z, fun _ _ => z', fun h => a (h 0 0).2⟩,
      ⟨fun _ _ => show 0 < 2 ^ 10 ∧ ((0 : ℕ) : Fp) = 0 by decide, fun _ _ => show 1021 < 2 ^ 10 ∧ ((1021 : ℕ) : Fp) = 0 by decide,
        fun h => b (h (.low, true) 0).2⟩,
      ⟨fun _ _ _ => show 0 < 2 ^ 10 ∧ ((0 : ℕ) : Fp) = -0 by decide,
        fun _ _ _ => show 1021 < 2 ^ 10 ∧ ((1021 : ℕ) : Fp) = -0 by decide, fun h => c (h 0 .low 0).2⟩]
  · have : 0 < q := by decide
    exact fun h => this.ne (Nat.add_right_cancel (m := (ξ.nonce 0 - 0).val) h)

/-! ## Codes with several rows -/

/-- A code with `M` rows, its chains of adders, the columns that take public values, and a corrupt set that it hides from. -/
structure Coded (M : ℕ) [NeZero M] (P ι : Type) [Fintype ι] (f k : ℕ) where
  (code : Code P (ZMod M) ι) (chain : ZMod M → Chain ι) (S : ZMod M ↪ ι) (C : Finset P) (few : #C ≤ f)
  rows : ∀ i, (chain i).row = code.E i
  hides : code.Hides q f ∧ code.Hides 1021 f
  unit : ∀ m, IsUnit ((code.mod m).submatrix id S).det
  most : ∀ i, (chain i).most 23 / 2 ^ 23 < 2 ^ k ∧ ((chain i).most 10 + 1024) / 2 ^ 10 ≤ 19
namespace Coded
variable {M : ℕ} [NeZero M] {P ι : Type} [Fintype ι] (c : Coded M P ι f k) (m n : ℕ) [Fact m.Prime]
/-- The values on the rows of group `g`, where line `l` is row `l mod M` of group `l / M`. -/
def group {α : Type} (x : ℕ → α) (g : ℕ) (i : ZMod M) : α := x (M * g + i.val)
/-- What the columns take of the public values `D`. -/
def shift (D : ZMod M → ZMod m) : ι → ZMod m :=
  Function.extend c.S (((c.code.mod m).submatrix id c.S)⁻¹ *ᵥ (D - fun i => ((c.chain i).off n : ZMod m))) 0
/-- The bits `v` of corrupt dealers meet their ties in all groups. -/
def Ties (known : ℕ → ι → ZMod m) (D : ℕ → ZMod m) (v : ℕ → ι → ℕ → Bit) : Prop :=
  ∀ g d, c.code.dealer d ∈ c.C → (num n (v g d) : ZMod m) = known g d + c.shift m n (group D g) d
variable (h : c.code.Hides m f) (hm : m ≤ 2 ^ n)
/-- The hidden pieces of one group, from the residues of its rows and a rest. -/
def piece (known : ι → ZMod m) : (Unit → ZMod M → ZMod m) → (Unit → ι → ZMod m) → Unit → ι → ZMod m :=
  (dealt m n P (ZMod M) ι Unit c.code f c.C (fun _ => known) c.chain c.S h c.few hm c.rows (by convert c.unit m)).choose
/-- The integer of line `l`. Honest dealers enter their values, and corrupt ones the bits `v`. -/
def line (known rest : ℕ → ι → ZMod m) (ξ D : ℕ → ZMod m) (v : ℕ → ι → ℕ → Bit) (l : ℕ) : ℕ :=
  let g := l / M
  num ((c.chain l).most n).size ((c.chain l).bits n fun d => if c.code.dealer d ∈ c.C then v g d else
    bit ((known g d + if c.code.dealer d ∈ c.C then 0 else c.piece m n h hm (known g) (fun _ => group ξ g) (fun _ => rest g) () d) +
      c.shift m n (group D g) d).val)
theorem line_true {known rest : ℕ → ι → ZMod m} {ξ D : ℕ → ZMod m} {v : ℕ → ι → ℕ → Bit} (tie : c.Ties m n known D v) (l : ℕ) :
    c.line m n h hm known rest ξ D v l ≤ (c.chain l).most n ∧ (c.line m n h hm known rest ξ D v l : ZMod m) = ξ l + D l := by
  obtain ⟨T, e, hT, hv⟩ := ((dealt m n P (ZMod M) ι Unit c.code f c.C (fun _ => known (l / M)) c.chain c.S h c.few hm c.rows
    (by convert c.unit m)).choose_spec.2 (fun _ => group ξ (l / M)) (fun _ => rest (l / M)) ()).2 (group D (l / M)) (v (l / M))
    (fun d hd => by convert tie _ d hd; unfold shift; congr!) l
  have : c.line m n h hm known rest ξ D v l = T := by
    rw [← Nat.mod_eq_of_lt (hT.trans_lt (Nat.lt_size_self _)), ← num_bit, ← e]
    unfold line shift piece
    congr!
  rw [this, hv, group, group, ZMod.val_natCast, Nat.div_add_mod]
  exact ⟨hT, rfl⟩
theorem ties_met (known : ℕ → ι → ZMod m) (D : ℕ → ZMod m) (hm : m ≤ 2 ^ n) : ∃ v, c.Ties m n known D v :=
  ⟨fun g d => bit (known g d + c.shift m n (group D g) d).val, fun _ _ _ => by
    rw [num_bit, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hm), ZMod.natCast_zmod_val]⟩
end Coded

instance : Fact (Nat.Prime q) := Rank.primeQ
/-- A value modulo `q` for each column of each group of nonce or rounding lines, and modulo `p` for digit or mask lines. -/
abbrev Columns' (ι : Type) := (Bool → ℕ → ι → Fq) × (Use ⊕ Part → ℕ → ι → Fp)
/-- The differences in the order of their lines. -/
def flat (D : ℕ → Vec 6 Fq) (l : ℕ) : Fq := D (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by norm_num)⟩
theorem flat_at (D : ℕ → Vec 6 Fq) (a : ℕ) (i : Fin (6 * 256)) : flat D (1536 * a + i) = D a i := by
  have := i.2
  unfold flat
  congr 1
  · omega
  · exact Fin.ext (by show _ % 1536 = _; omega)
/-- All lines come from a code, in groups of `M`. The rest is uniform on the columns of the first `groups r` groups. -/
def Coded.dealing {M : ℕ} [NeZero M] {P ι : Type} [Fintype ι] (c : Coded M P ι f k) (hk : k ≤ 6) (groups : BatchReq N → ℕ) :
    Dealing (onCodes N f k lines digits) where
  Pieces := Columns' ι × Known f
  Rest := Columns' ι
  Named := Use ⊕ Part → ℕ → ι → ℕ → Bit
  rest r := (fun x => (fun b g => if h : g < groups r then x.1 b ⟨g, h⟩ else 0,
    fun u g => if h : g < groups r then x.2 u ⟨g, h⟩ else 0)) <$>
    unif ((Bool → Fin (groups r) → ι → Fq) × (Use ⊕ Part → Fin (groups r) → ι → Fp))
  known := Prod.snd
  Tie _ p F y D := match F with
    | .nonce => c.Ties q 23 (p.1.1 false) 0 (y (.inr .low))
    | .round => c.Ties q 23 (p.1.1 true) (flat D) (y (.inr .low))
    | .digit => ∀ u, c.Ties 1021 10 (p.1.2 (.inl u)) 0 (y (.inl u))
    | .mask => ∀ P, c.Ties 1021 10 (p.1.2 (.inr P)) (fun _ => -if P = .low then 516 else 514) (y (.inr P))
  entries _ p κ ξ e D :=
    let Q := c.line q 23 c.hides.1 (by decide)
    let R := c.line 1021 10 c.hides.2 (by decide)
    Numbers.entries {
      nonce := Q (p.1.1 false) (κ.1 false) ξ.nonce 0 ((e .nonce).getD 0 (.inr .low))
      round a i := Q (p.1.1 true) (κ.1 true) (flat ξ.round) (flat D) ((e .round).getD 0 (.inr .low)) (1536 * a + i)
      digit u := R (p.1.2 (.inl u)) (κ.2 (.inl u)) (ξ.digit u) 0 ((e .digit).getD 0 (.inl u))
      mask i P j := R (p.1.2 (.inr P)) (κ.2 (.inr P)) (fun l => -ξ.mask (l / (layouts P).slots) P (l % (layouts P).slots))
        (fun _ => -if P = .low then 516 else 514) ((e .mask).getD 0 (.inr P)) ((layouts P).slots * i + j) }
  sound r p κ ξ e D F y he tie := by
    have two : 2 ^ k ≤ 126 := (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
    cases F <;> simp only [he, Option.getD_some]
    · intro l _
      obtain ⟨a, b⟩ := c.line_true q 23 c.hides.1 (by decide) (rest := κ.1 false) (ξ := ξ.nonce) tie l
      exact ⟨(Nat.div_le_div_right a).trans ((c.most l).1.le.trans two), b.trans (add_zero _)⟩
    · intro a _ i
      obtain ⟨a, b⟩ := c.line_true q 23 c.hides.1 (by decide) (rest := κ.1 true) (ξ := flat ξ.round) tie (1536 * a + i)
      rw [if_pos rfl, flat_at, flat_at] at b
      exact ⟨(Nat.div_le_div_right a).trans_lt (c.most _).1, b⟩
    · intro u l _
      obtain ⟨a, b⟩ := c.line_true 1021 10 c.hides.2 (by decide) (rest := κ.2 (.inl u)) (ξ := ξ.digit u) (tie u) l
      exact ⟨(Nat.div_le_div_right (a.trans (Nat.le_add_right _ _))).trans (c.most l).2, b.trans (add_zero _)⟩
    · intro P i _ j hj
      obtain ⟨a, b⟩ := c.line_true 1021 10 c.hides.2 (by decide) (rest := κ.2 (.inr P))
        (ξ := fun l => -ξ.mask (l / (layouts P).slots) P (l % (layouts P).slots)) (tie P) ((layouts P).slots * i + j)
      refine ⟨(Nat.div_le_div_right (Nat.add_le_add_right a _)).trans (c.most _).2, b.trans ?_⟩
      rw [Nat.mul_add_div (layouts P).pos, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero, sub_eq_add_neg]
/-- The code among nine holders, against four corrupt ones. -/
def nine (C : Finset (ZMod 9)) (h : #C ≤ 4) : Coded 9 (ZMod 9) (Option (Fin 1) × ZMod 9) 4 3 :=
  ⟨code9, chain9, firstPart 9 1, C, h, fun i => (chain9_forms i).1, rank9, fun _ => circulant_part .., fun i =>
    ⟨by rw [(chain9_forms i).2.1]; norm_num, (chain9_forms i).2.2⟩⟩
/-- The code among seventeen holders, against eight corrupt ones. -/
def codedSeventeen (C : Finset (ZMod 17)) (h : #C ≤ 8) : Coded 17 (ZMod 17) (Option (Fin 2) × ZMod 17) 8 4 :=
  ⟨code17, chain17, firstPart 17 2, C, h, fun i => (chain17_forms i).1, rank17, fun _ => circulant_part .., fun i =>
    ⟨by rw [(chain17_forms i).2.1]; norm_num, (chain17_forms i).2.2⟩⟩

/-- Each code that hides its rows gives a dealing, in which corrupt dealers can meet all ties. -/
theorem codedTies {M : ℕ} [NeZero M] {P ι : Type} [Fintype ι] (c : Coded M P ι f k) (hk : k ≤ 6) (groups : BatchReq N → ℕ)
    (r : BatchReq N) (p F D) : ∃ y, (c.dealing (lines := lines) (digits := digits) hk groups).Tie r p F y D := by
  cases F with
  | nonce => obtain ⟨v, h⟩ := c.ties_met q 23 (p.1.1 false) 0 (by decide); exact ⟨fun _ => v, h⟩
  | round => obtain ⟨v, h⟩ := c.ties_met q 23 (p.1.1 true) (flat D) (by decide); exact ⟨fun _ => v, h⟩
  | digit =>
    choose v h using fun u => c.ties_met 1021 10 (p.1.2 (.inl u)) 0 (by decide)
    exact ⟨Sum.elim v 0, h⟩
  | mask =>
    choose v h using fun P => c.ties_met 1021 10 (p.1.2 (.inr P)) (fun _ => -if P = .low then 516 else 514) (by decide)
    exact ⟨Sum.elim 0 v, h⟩
/-- The premises of the simulation hold among nine holders with any four corrupt, and among seventeen with any eight, with
the circulant codes as dealings in which all ties can be met. -/
theorem simulatedMet :
    (∀ (lines digits groups) (C : Finset (ZMod 9)) (h : #C ≤ 4), let G := onCodes 9 4 3 lines digits
      (allOnline 4).Valid ∧ G.Sound ∧ G.slots = (allOnline 4).σ ∧ G.f = (allOnline 4).f ∧
      ∀ r p F D, ∃ y, ((nine C h).dealing (lines := lines) (digits := digits) (by norm_num) groups).Tie r p F y D) ∧
    ∀ (lines digits groups) (C : Finset (ZMod 17)) (h : #C ≤ 8), let G := onCodes 17 8 4 lines digits
      (allOnline 8).Valid ∧ G.Sound ∧ G.slots = (allOnline 8).σ ∧ G.f = (allOnline 8).f ∧
      ∀ r p F D, ∃ y, ((codedSeventeen C h).dealing (lines := lines) (digits := digits) (by norm_num) groups).Tie r p F y D :=
  ⟨fun _ _ _ _ _ => ⟨allOnline_valid (by norm_num), onCodes_sound _ (by norm_num) (by norm_num) .., rfl, rfl, codedTies _ _ _⟩,
    fun _ _ _ _ _ => ⟨allOnline_valid (by norm_num), onCodes_sound _ (by norm_num) (by norm_num) .., rfl, rfl, codedTies _ _ _⟩⟩
end ExactSeeds.Witness
