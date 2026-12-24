import SeedEngine.Witness.GameTools
import SeedEngine.Witness.ProgramAtSize
import SeedEngine.Proof.HonestIdeal
import SeedEngine.Proof.Game.MendAgreeLayer
/-! # Control in the game: the link with no tie

At the sizes in use, a corrupt dealer notes a residue, and one tie asks that the note is a bit that the dealer knows. If parties leave
the ties out of the link, honest holders pass on the note 2. In each use of the functionality the note of a pass is 0 or 1. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise Proof.Plain Sizes
open scoped ENNReal

section Variant
variable {G : Setting}

/-- The program with the factors and sides of all ties set to zero. -/
@[reducible] def untied (P : G.Program) : G.Program := { P with factor := 0, side := fun ι => .public' (P.side ι).slot 0 }

/-- The profile that gives these programs. -/
@[reducible] def tieless (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := untied y.prog } }

/-- **No ties in the link.** All other steps of the link and the check stay. -/
def noTies (G : Setting) [G.Chosen] (X : G.Profile) : Engine G := engine (tieless X)
end Variant

section Tools
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {β : Type} {J : G.Func → Prop}

theorem always_each {R : β → Prop} : ∀ (n : ℕ) (f : Fin n → Prog G.Call (Call.Ans G) β),
    (∀ i s, J s.1 → Always X M (f i) s fun a s' => J s'.1 ∧ R a) → ∀ s, J s.1 →
      Always X M (each n f) s fun a s' => J s'.1 ∧ ∀ i, R (a i)
  | 0, _, _, _, h => ⟨h, fun i => i.elim0⟩
  | n + 1, _, k, s, h => Always.bind ((k 0 s h).mono fun _ s₁ h₁ =>
      Always.bind ((always_each n _ (fun i => k i.succ) s₁ h₁.1).mono fun _ _ h₂ => ⟨h₂.1, Fin.cases h₁.2 h₂.2⟩))

/-- The results of an honest batch are results in the state of the functionality. -/
theorem always_run {R : G.Result → Prop} (k : ∀ c a s s', J s.1 → Step X M s s' c a → J s'.1)
    (hR : ∀ u, J u → ∀ i n out, u.stand i n = .passed out → R out) (X' : G.Profile) (p : G.Plan) {s} (h : J s.1) :
    Always X M (p.run X') s fun r _ => ∀ j out, r.2.2 j = some out → R out := by
  have skip {γ δ : Type} (q : Prog G.Call (Call.Ans G) γ) {f : γ → Prog G.Call (Call.Ans G) δ} {s Q} (h : J s.1)
      (next : ∀ a s', J s'.1 → Always X M (f a) s' Q) : Always X M (q >>= f) s Q :=
    Always.bind ((always_inv (o := fun _ => false) (fun c a s s' _ => k c a s s') (.none _ _) h).mono next)
  iterate 7 refine skip _ (by assumption) fun _ _ _ => ?_
  split
  · exact nofun
  refine Always.bind ?_
  iterate 2 refine skip _ (by assumption) fun _ _ _ => ?_
  refine Always.bind ((always_each (J := J) (R := fun a => ∀ out, a = some out → R out) _ _ (fun i s hs => ?_) _
    (by assumption)).mono fun a _ h j => h.2 _)
  dsimp only
  split_ifs
  · rintro _ _ ⟨rfl, rfl⟩
    refine ⟨hs, fun out e => hR _ hs (Fintype.equivFin G.H |>.symm i) 1 out ?_⟩
    revert e
    cases Func.stand _ _ 1 <;> simp [outcome]
  · exact ⟨hs, nofun⟩

/-- All records hold the program `P`, and all results meet `R`. -/
def Only (P : G.Program) (R : G.Result → Prop) (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → B.req.prog = P) ∧ ∀ i n out, s.stand i n = .passed out → R out

section Only
variable {P : G.Program} {R : G.Result → Prop} (hX : ∀ x y, X.parse x = some y → y.prog = P)
  (hR : ∀ (B : G.Record) t x e rid i g got y, B.req.prog = P → B.Allows t x e → R (B.result t x rid i g got y))
include hX hR

theorem Only.move {s T c a s'} (h : Only P R s) (m : Move X M s T c a s') : Only P R s' := by
  have rc : ∀ rid (B : G.Record), B.req.prog = P → ∀ rid' B', update s.records rid (some B) rid' = some B' → B'.req.prog = P := by
    intro rid B e rid' B' k
    by_cases n : rid' = rid
    · subst n; rw [update_self] at k; cases k; exact e
    · rw [update_of_ne n] at k; exact h.1 _ _ k
  have st : ∀ i n (y : G.Stand), (∀ out, y = .passed out → R out) → ∀ i' n' out, put s.stand i n y i' n' = .passed out → R out :=
    fun i n y e i' n' out k => by
      rcases put_cases s.stand i n y i' n' with ⟨-, -, k'⟩ | ⟨-, k'⟩
      exacts [e _ (k'.symm.trans k), h.2 _ _ _ (k'.symm.trans k)]
  cases m with
  | start i x priv y rid B e _ _ hB =>
    refine ⟨rc _ _ ?_, st _ _ _ nofun⟩
    rcases hB with hB | ⟨-, rfl⟩
    exacts [h.1 _ B hB, hX _ _ e]
  | go i n rid B => exact ⟨h.1, st _ _ _ nofun⟩
  | name rid e B hB => exact ⟨rc _ _ (h.1 _ B hB), h.2⟩
  | enter i n e offset rid r B x y u _ _ hB => exact ⟨rc _ _ (h.1 _ B hB), st _ _ _ nofun⟩
  | spoil rid B hB => exact ⟨rc _ _ (h.1 _ B hB), h.2⟩
  | pass i n g e got y rid r B x _ hB _ ok =>
    exact ⟨rc _ _ (h.1 _ B hB), st _ _ _ fun out k => by cases k; exact hR B _ _ _ _ _ _ _ _ (h.1 _ B hB) ok⟩
  | fail i n o => exact ⟨h.1, st _ _ _ nofun⟩
  | _ => exact h

theorem Only.step {c a s s'} (h : Only P R s.1) (m : Step X M s s' c a) : Only P R s'.1 := by
  have mv : ∀ {u}, Only P R u.1 → Moves X M u s' → Only P R s'.1 := fun hu k => k.inv (fun _ _ _ _ _ => Only.move hX hR) hu
  cases c with
  | store => exact h.move hX hR m.1
  | draw => exact h.move hX hR m.1
  | start => obtain ⟨_, _, m, -, k, -⟩ := m; exact mv (h.move hX hR m) k
  | result => exact m.2 ▸ h
  | peek => exact m.2 ▸ h
  | join => exact mv (by exact h) m
  | reply => exact mv (by exact h) m
  | _ => exact mv h m
end Only

theorem node_small {Z : Sizes} {n : Names} {P : (Z.setting n).Program} {X} (h : P.Shape X) : P.nodeChance ≤ .ofReal (1 / 2 ^ 243) := by
  have each (c : (Z.setting n).Rg) : ((P.blocks c).length : ℝ≥0∞) * (15 / residues ((Z.setting n).ring c).Λ) ≤ 6 * (15 / 2 ^ 252) := by
    have a : ((P.blocks c).length : ℝ≥0∞) ≤ 6 := by exact_mod_cast (h.blocks c).1
    have b : (2 ^ 252 : ℝ≥0∞) ≤ residues ((Z.setting n).ring c).Λ := by exact_mod_cast (Z.setting_sizes n).2.2.2.2.2 c
    gcongr
  have three : (univ : Finset (Z.setting n).Rg) = {.two, .odd (), .more ()} := by ext c; cases c <;> simp
  rw [SeedEngine.Setting.Program.nodeChance, three, sum_insert (by simp), sum_pair (by simp)]
  refine (add_le_add (each _) (add_le_add (each _) (each _))).trans ?_
  have e : (6 * (15 / 2 ^ 252) : ℝ≥0∞) = .ofReal (90 / 2 ^ 252) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc]; norm_num
  rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Tools

namespace NoTies

/-- The names: one note, one tie, and one number of one bit. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Unit
  Claim := Empty
  Tie := Unit
  Num := Unit
  Digit := Unit
  sort _ := .res
  claimSort _ := .res
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  Stream := ZMod 2
  Priv := ZMod q
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := ZMod 2
  Name := Fin N → Digest

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

/-- A drawn bit that holder 0 knows. -/
def bit : (G Z).Wire (G Z).bits := .known 0 0 fun t => ⟨Z.bit.up t, Z.bit.up_mem _⟩

/-- The program without the positions of its leaves. -/
def core : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := 1, role := fun _ => .note 0 fun o _ _ => o.priv, depth := 5, dealers := {0}, numbers := fun _ => univ, weight := 1
    bit := fun _ _ _ => bit Z, factor := 1, side := fun _ => .public' 0 fun e => ⟨e (), trivial⟩ }

/-- Holder 0 notes its private value, and the tie asks that the note is the bit. -/
def program : (G Z).Program := { core Z with leafAt := leaves (core Z) }

/-- The profile. -/
abbrev X : (G Z).Profile := profile (n := names Z.N) (fun x => some ⟨program Z, x, fun _ c => c.elim⟩) Z.N

/-- The matching with no piece. The gap reads the streams of the sets without holder 0. -/
def matching (tie : Bool) : (G Z).Matching where
  piece := 0
  rest t := t Z.plus
  rank := 0
  gap t _ e _ := if tie then (program Z).gap ⟨fun U => (t U).getD 0, fun _ _ => none, 0, 0⟩ e else 0

variable {Z}

theorem gap_eq (h : (G Z).Hand) (e : (G Z).Replies) (ι) : (program Z).gap h e ι =
    (decide ((∑ U : (G Z).Sets, if 0 ∈ U.1 then 0 else Z.bit.up (h.t U)) ≠ 0)).toNat - e () := by
  have a : (program Z).num h e 0 () = (decide ((∑ U : (G Z).Sets, if 0 ∈ U.1 then 0 else Z.bit.up (h.t U)) ≠ 0)).toNat := by
    have w := wire_known_none (program Z) h ((program Z).before 2 e) 0 0 fun t => (⟨Z.bit.up t, Z.bit.up_mem _⟩ : (G Z).bits.W)
    show ∑ _i : Unit, 1 * (decide ((program Z).wire (bit Z) none h ((program Z).before 2 e) ≠ 0)).toNat = _
    rw [Fintype.sum_unique, one_mul, bit, w]
  rw [← a]
  refine congrArg₂ (· - ·) ((sum_singleton ..).trans ?_) (wire_public (program Z) none h _ _ _)
  show ∑ l : Unit, (1 : ZMod q) * ((program Z).num h e 0 l : ZMod q) = _
  rw [Fintype.sum_unique, one_mul]

theorem gap_untied (h : (G Z).Hand) (e : (G Z).Replies) : (untied (program Z)).gap h e = 0 := funext fun ι => by
  refine (congrArg₂ (· - ·) (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => zero_mul _)
    (wire_public (untied (program Z)) none h _ _ _)).trans (sub_zero _)

/-- Both programs meet all rules, given their gaps. -/
theorem good_of {c side parse tie}
    (sides : ∀ ι, Program.Placed { program Z with factor := c, side := side } False (side ι))
    (gaps : Program.Gaps { program Z with factor := c, side := side } (matching Z tie)) :
    Program.Good { program Z with factor := c, side := side } (matching Z tie) (profile parse Z.N) := by
  have fr : Framed (Z := Z) (n := names Z.N) { program Z with factor := c, side := side } :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have same : ∀ h h' : (G Z).Hand, (matching Z tie).Alike h h' → h = h' := by
    rintro ⟨t, v, a, l⟩ ⟨t', v', a', l'⟩ ⟨k₁, k₂, rfl, rfl⟩
    obtain rfl : l = l' := funext fun _ => funext fun c => c.elim
    obtain rfl : t = t' := funext fun U => by
      by_cases e : U = Z.plus
      · exact e ▸ k₂
      · simpa [known, show U ≠ (G Z).plus from e] using congrFun k₁ U
    rfl
  refine ⟨fr.shape _ _ (by simp) ⟨fun p S φ _ h => ?_, fun c => c.elim⟩ (fun _ => .inl rfl)
      (fun p => ⟨⟨le_rfl, mem_univ _⟩, (by decide : 1 ≤ 5)⟩) (by decide : 1 ≤ 5) (fun c => c.elim) (fun _ o => o.elim)
      (fun _ => ⟨le_rfl, le_rfl, by simp, by simp⟩)
      (fun j hj l _ => ⟨(by decide : ∑ _i : Unit, 1 < 2 ^ 23), fun i => ⟨placed_known _ _ _ _, ?_⟩⟩) sides,
    fr.separates, fun _ _ _ c => c.elim, fun t => ⟨fun b k _ => ?_, fun m => ⟨t Z.plus, ?_, fun _ k => k.elim⟩⟩,
    fun _ _ _ _ _ _ _ _ k => k.elim, ⟨fun h h' _ k => ?_, fun _ _ _ => trivial⟩, fun h h' x named r _ k _ => ?_,
    fun k => absurd (fun _ => trivial) k, gaps⟩
  · rcases h with h | ⟨_, h⟩ <;> cases h
  · cases mem_singleton.1 hj
    exact known_known _ _ _
  · exact (if_pos rfl).symm.trans k
  · exact if_pos rfl
  · obtain rfl := same _ _ k
    exact ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => (by cases k), fun _ _ _ _ _ _ _ k => (by cases k), by simp, by simp, by simp⟩
  · obtain rfl := same _ _ k
    simp

theorem good (h0 : 0 ∈ Z.corrupt) : (program Z).Good (matching Z true) (X Z) :=
  good_of (c := 1) (fun _ => placed_public _ _ _) fun _ h x y e _ _ _ => funext fun ι => by
    refine (gap_eq h e ι).trans (Eq.trans ?_ (gap_eq _ e ι).symm)
    congr 5
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rfl
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within h0)
      simp [known, this]

theorem good_untied : (untied (program Z)).Good (matching Z false) (tieless (X Z)) :=
  good_of (c := 0) (fun _ => placed_public _ _ _) fun _ h _ _ e _ _ _ => gap_untied h e

theorem profile_ok (h0 : 0 ∈ Z.corrupt) : (X Z).Ok fun _ => matching Z true :=
  Sizes.profile_ok _ _ _ (by have := Z.one; have := Z.many; omega) fun x y hy => by
    cases hy
    exact ⟨good h0, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩

variable (Z) in
/-- The batch in which holder 0 notes the value 2. -/
def plan : (G Z).Plan where
  prog := untied (program Z)
  known := Classical.arbitrary _
  lasting _ c := c.elim
  priv _ := (2 : ZMod q)
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := 0

theorem fits : (plan Z).Fits (tieless (X Z)) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ c := c.elim
  shared _ c := c.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

variable (Z) in
/-- The environment runs this batch, and its event is a result with the note 2. -/
def attack : Prog (G Z).Call (Call.Ans (G Z)) Prop :=
  (fun r => ∃ j out, r.2.2 j = some out ∧ out.shown () = (2 : ZMod q)) <$> (plan Z).run (tieless (X Z))

theorem real : 1 - .ofReal (1 / 2 ^ 243) ≤ (realWith (X Z) (noTies _ (X Z))).law (attack Z) True := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Z.corrupt := by
    by_contra! all
    have := card_le_card (show (univ : Finset (Fin Z.N)) ⊆ Z.plus.1 from fun j _ => Z.within (all j))
    rw [card_fin, Z.plus.2] at this
    have := Z.many
    omega
  have : mean ((Setting.real (tieless (X Z))).law (attack Z)) (fun a => ind (¬ a)) ≤ .ofReal (1 / 2 ^ 243) := by
    rw [attack, Env.law_map, mean_map, Env.mean_law]
    refine (mean_bind _ _ _).le.trans (mean_le _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
    refine le_trans ?_ ((Proof.Honest.passes _ (Z.setting_ok _) _ _ (plan Z) good_untied fits hid).trans (node_small good_untied.shape))
    refine mean_ind_mono _ fun r _ h k => h ?_
    obtain ⟨⟨d, -, f⟩, e, g, y, -, out⟩ := k.resolve_right (by
      rintro (⟨_, -, -, -, k⟩ | ⟨-, -, k⟩)
      exacts [k trivial, k (gap_untied ..)])
    exact ⟨j, _, out j ⟨mem_univ _, hj⟩, (congrFun e ()).symm.trans (f () (by decide : 1 ≤ 5))⟩
  rw [← mean_ind_true, tsub_le_iff_right, ← mean_ind_add_not ((Setting.real (tieless (X Z))).law (attack Z)) id]
  exact add_le_add_right this _

theorem tie_holds (B : (G Z).Record) (t x e rid i g got y) (hB : B.req.prog = program Z) (ok : B.Allows t x e) :
    (B.result t x rid i g got y).shown () ≠ (2 : ZMod q) := fun two => by
  have tie := ok.2.2.2.2.2.2.1
  simp only [Record.result, hB] at two tie
  have := (gap_eq ..).symm.trans (congrFun (tie (singleton_nonempty _)) ⟨(), ()⟩)
  rw [show B.run t x () = (2 : ZMod q) from two] at this
  have no : ∀ b : Bool, ((b.toNat : ZMod q) - 2 : ZMod q) ≠ 0 := by decide
  exact no _ this

theorem ideal (M t) : Always (X Z) M (attack Z) (first t, fun _ => none) fun a _ => ¬ a :=
  Always.bind ((always_run (J := Only (program Z) fun out => out.shown () ≠ (2 : ZMod q))
    (fun _ _ _ _ => Only.step (fun _ _ e => by cases e; rfl) tie_holds) (fun _ h => h.2) _ _
    ⟨fun _ _ k => (by cases k), fun _ _ _ k => (by cases k)⟩).mono fun _ _ h ⟨j, out, e, k⟩ => h j out e k)

theorem small : ∃ N : Counts, N.Bound (attack Z) ∧ N.Capped (X Z) := by
  have s := (good_untied (Z := Z)).shape
  have c : (untied (program Z)).last ≤ 12 := by
    have : (untied (program Z)).height ≤ 6 := Finset.sup_le fun c _ => (s.blocks c).1
    have : (untied (program Z)).depth = 5 := rfl
    rw [Program.last_eq_closing rfl]
    unfold Program.closing
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 255 := (Fintype.card_fin _).trans_le Z.few
  have a : (plan Z).calls ≤ 2 ^ 26 := by
    change 2 + Fintype.card ((s : Row4) × Empty) + Fintype.card (Fin Z.N) * (4 + Fintype.card Unit) +
      ((untied (program Z)).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 10)) ≤ _
    rw [show parts 10 = 55 from rfl, @Fintype.card_eq_zero _ _ ⟨fun c => c.2.elim⟩, Fintype.card_unit]
    calc _ ≤ 2 + 0 + 255 * (4 + 1) + (12 + 1) * ((255 + 1) * (2 + 255 * 55)) := by gcongr
      _ ≤ _ := by norm_num
  have k {c} : (attack Z).Calls c (plan Z).calls := .map (Proof.Honest.run_calls s)
  refine ⟨⟨_, _, _, _, 1⟩, ⟨k, k, k, k, Proof.Game.Layer.few_map _ Proof.Honest.run_names⟩, ?_, by norm_num,
    a.trans (by norm_num), a.trans (by norm_num), Z.few.trans (by norm_num)⟩
  change (plan Z).calls + (2 + (Fintype.card (Fin Z.N) + 1) * parts 10) * (plan Z).calls ≤ _
  rw [show parts 10 = 55 from rfl]
  calc _ ≤ 2 ^ 26 + (2 + (255 + 1) * 55) * 2 ^ 26 := by gcongr
    _ ≤ _ := by norm_num

/-- **Ties are needed in the link.** Let holder 0 be corrupt. The profile meets all rules and its program has a link. The event comes
in the variant but for `2⁻²⁴³` and never in any use of the functionality, at counts for which the bound is under `2⁻¹²⁰`. -/
theorem control (h0 : 0 ∈ Z.corrupt) : (G Z).Ok ∧ ((X Z).Ok fun _ => matching Z true) ∧ (program Z).Linked ∧
    1 - .ofReal (1 / 2 ^ 243) ≤ (realWith (X Z) (noTies _ (X Z))).law (attack Z) True ∧
    (∀ S : Use (G Z), (idealWith (X Z) (fun _ => matching Z true) S).law (attack Z) True = 0) ∧
    ∃ N : Counts, N.Bound (attack Z) ∧ bound (X Z) N (q ^ 11) 1 < 1 / 2 ^ 120 := by
  obtain ⟨N, b, cap⟩ := small (Z := Z)
  obtain ⟨ok, sized, rings, -⟩ := close_of_rings (X := X Z) (Z.few.trans (by norm_num)) ⟨_, profile_ok h0⟩
  exact ⟨ok, profile_ok h0, singleton_nonempty _, real, never (ideal _), N, b, Proof.wholeBound _ _ _ sized rings N 1 le_rfl cap⟩

/-- The theorem fails for the variant. -/
theorem fails : ¬ RealizesWith noTies := fun k => by
  obtain ⟨Z, h0⟩ : ∃ Z : Sizes, 0 ∈ Z.corrupt :=
    ⟨⟨3, 1, le_rfl, le_rfl, by norm_num, {0}, ⟨{0}, rfl⟩, Subset.rfl⟩, mem_singleton_self _⟩
  obtain ⟨ok, hX, -, re, id, N, b, lt⟩ := control h0
  obtain ⟨-, sized, rings, -⟩ := close_of_rings (X := X Z) (Z.few.trans (by norm_num)) ⟨_, hX⟩
  have a := k _ ok _ _ hX (q ^ 11) 1 (by norm_num) (Proof.least sized rings) (.inl rfl) _ (attack Z) N b
  have c := abs_apply_sub_le ((realWith (X Z) (noTies _ (X Z))).law (attack Z))
    ((Setting.ideal (X Z) fun _ => matching Z true).law (attack Z)) True
  rw [← idealWith_own, id, idealWith_own, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at c
  have d := ENNReal.toReal_mono (PMF.apply_ne_top _ _) re
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at d
  have := (d.trans (c.trans a)).trans_lt lt
  norm_num at this

end NoTies
end SeedEngine.Witness
