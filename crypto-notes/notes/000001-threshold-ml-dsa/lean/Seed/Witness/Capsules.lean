import Seed.Statement.Capsules
import Seed.Witness.Controls
import Common.Laws
/-! # Real capsules: a forged ciphertext is read, and the KEM's secrecy is needed

All runs are on the specification's setup (Seed.Witness.Text): the parties 1 to 20 are counted, 21 to 25 are missing, and
1 to 17 form the base and the listed helpers. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq

section General
variable {Q α β ι St : Type} {R : Q → Type} {h : (x : Q) → St → R x × St}
/-- Runs q i for each i of the list and hands the results on. -/
def gather (q : ι → (β → Prog Q R α) → Prog Q R α) : List ι → (ι → β) → ((ι → β) → Prog Q R α) → Prog Q R α
  | [], g, k => k g
  | i :: L, g, k => q i fun y => gather q L (Function.update g i y) k
theorem gather_runs (I : St → Prop) (q : ι → (β → Prog Q R α) → Prog Q R α) (val : ι → β) : ∀ (L : List ι),
    (∀ i ∈ L, ∀ s, I s → ∃ s', I s' ∧ ∀ k r, Runs h (k (val i)) s' r → Runs h (q i k) s r) → ∀ g s, I s →
      ∃ g' s', I s' ∧ (∀ i, g' i = if i ∈ L then val i else g i) ∧
        ∀ k r, Runs h (k g') s' r → Runs h (gather q L g k) s r
  | [], _, g, s, hs => ⟨g, s, hs, by simp, fun _ _ a => a⟩
  | i :: L, hq, g, s, hs => by
    obtain ⟨s₁, h1, r1⟩ := hq i (by simp) s hs
    obtain ⟨g', s', h2, e, r2⟩ := gather_runs I q val L (fun j hj => hq j (by simp [hj])) (Function.update g i (val i)) s₁ h1
    refine ⟨g', s', h2, fun j => ?_, fun k r a => r1 _ r (r2 k r a)⟩
    rw [e]
    by_cases c : j = i
    · subst c; simp
    · simp [c]
theorem Runs.at {x : Q} {k : R x → Prog Q R α} {s s' : St} {y : R x} {r : α × St} (e : (h x s).1 = y)
    (e' : (h x s).2 = s') (hr : Runs h (k y) s' r) : Runs h (.ask x k) s r := Runs.ask (e ▸ e' ▸ hr)
end General

section AnySetup
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
abbrev rhost (real : Bool) (r : p.RDraws K Y Sd Cn) (x : p.RCall K C) (σ : p.RState K C) :=
  (rReply (kem := kem) real r (rStep Safe x σ) x, rStep Safe x σ)
variable {s : S} {v : V} {D : p.Deal} {X : p.Fix C} {W : Finset F} {real : Bool} {r : p.RDraws K Y Sd Cn}

/-- The dealing and the record of files, from a state with no record and no test. -/
theorem records {σ : p.State K} (h0 : σ.deal s = none) (h0' : σ.fix s = none) (h1 : σ.seedTests = ∅)
    (h2 : σ.tailTests = ∅) (hD : DealOk σ s D) (hX : FixOk σ s (shape (K := K) X)) (hc : #(corruptIn σ s) ≤ p.f s) :
    (rStep (C := C) Safe (.game (.deal s D)) (σ, fun _ => none)).1.deal s = some D ∧
      rStep Safe (.fix s X) (rStep Safe (.game (.deal s D)) (σ, fun _ => none)) =
        (started s D (shape X) σ, Function.update (fun _ => none) s (some X)) := by
  have m1 : move σ (.deal s D) = { σ with deal := Function.update σ.deal s D } := by simp [move, h0, hD]
  have m2 : move { σ with deal := Function.update σ.deal s D } (.fix s (shape X)) = started s D (shape X) σ := by
    have a : FixOk { σ with deal := Function.update σ.deal s D } s (shape (K := K) X) := hX
    have b : #(corruptIn { σ with deal := Function.update σ.deal s D } s) ≤ p.f s := hc
    simp only [move]
    rw [if_pos ⟨by simp, h0', a⟩, if_pos b]; rfl
  have s1 := (step_free (rule := Safe) (by rw [m1]; exact h1) (by rw [m1]; exact h2)).trans m1
  have s2 := (step_free (rule := Safe) (by rw [m2]; exact h1) (by rw [m2]; exact h2)).trans m2
  simp only [rStep, s1, s2]
  simp [started, h0']

variable (s v D X W) in
/-- Both records are held, nothing is tested, and only parties of W have voted on the row v. -/
structure Calm (σ : p.RState K C) : Prop where
  deal : σ.1.deal s = some D
  fix : σ.1.fix s ≠ none
  real : σ.2 s = some X
  seeds : σ.1.seedTests = ∅
  tails : σ.1.tailTests = ∅
  votes : ∀ j, (s, v, j) ∈ σ.1.votes → j ∈ W
theorem calm_started (σ : p.State K) (h1 : σ.seedTests = ∅) (h2 : σ.tailTests = ∅) (h3 : σ.votes = ∅) :
    Calm s v D X W (started s D (shape X) σ, Function.update (fun _ => none) s (some X)) :=
  ⟨started_deal _, by simp [started], by simp, h1, h2, by simp [started, h3]⟩
theorem Calm.vote {σ : p.RState K C} (a : Calm s v D X W σ) {j : F} (h1 : j ∈ p.committee s) (h2 : j ∈ W) :
    let σ' := rStep Safe (.game (.vote s v j)) σ
    Calm s v D X W σ' ∧ σ'.1.corrupt = σ.1.corrupt ∧ σ'.1.exposed = σ.1.exposed ∧ ∀ h ∈ places D (shape (K := K) X) j,
      rReply (kem := kem) real r σ' (.game (.vote s v j)) h =
        some (rDerived (realize p kem r) (decOf (kem := kem) r s j) X s v j h) := by
  have m : move σ.1 (.vote s v j) = { σ.1 with votes := insert (s, v, j) σ.1.votes } := if_pos ⟨a.fix, h1⟩
  simp only [rStep]
  rw [step_free (by rw [m]; exact a.seeds) (by rw [m]; exact a.tails), m]
  refine ⟨⟨a.deal, a.fix, a.real, a.seeds, a.tails, fun i hi =>
    (mem_insert.1 hi).elim (fun e => by cases e; exact h2) (a.votes i)⟩, rfl, rfl, fun h hh => ?_⟩
  simp [rReply, rVote, a.deal, a.real, hh]
theorem Calm.pad {σ : p.RState K C} (a : Calm s v D X W σ) (j h : F) (κ : K) :
    let σ' := rStep Safe (.game (.hashPad s v j h κ)) σ
    Calm s v D X W σ' ∧ σ'.1.corrupt = σ.1.corrupt ∧ σ'.1.exposed = σ.1.exposed := by
  simp only [rStep]
  rw [step_free (x := .hashPad s v j h κ) a.seeds a.tails]
  exact ⟨⟨a.deal, a.fix, a.real, a.seeds, a.tails, a.votes⟩, rfl, rfl⟩

variable (s v) in
/-- Party j votes, and its key gives its pad. -/
def ownPad (k₀ : K) (j : F) (k : p.Pair v → p.RAdversary K Y Sd Cn EK C α) : p.RAdversary K Y Sd Cn EK C α :=
  .ask (.game (.vote s v j)) fun r => .ask (.game (.hashPad s v j 0 ((r 0).getD k₀))) k
variable (s v) in
/-- The key that leak reads from public values gives the pad of helper h for party j. -/
def leakedPad (leak : EK → C → K) (j h : F) (k : p.Pair v → p.RAdversary K Y Sd Cn EK C α) :
    p.RAdversary K Y Sd Cn EK C α :=
  .ask (.publicKey (p.party s j)) fun ek => .ask (.capsule s j h) fun ct =>
    .ask (.game (.hashKey s v j h (leak ek ct))) fun κ => .ask (.game (.hashPad s v j h κ)) k

variable (s) in
/-- The test, then a call of H(seed; ·) on a guess y of the head of P(0), and whether the two agree. -/
def rCompare (u : U) (y : p.Head) : p.RAdversary K Y Sd Cn EK C Bool :=
  .ask (.game (.testSeed s u)) fun a => .ask (.game (.hashSeed s u y)) fun z => .ret (decide (a = some z))

variable (s v D X W) in
def Clean (σ : p.RState K C) : Prop := Calm s v D X W σ ∧ σ.1.corrupt = ∅ ∧ σ.1.exposed s = ∅
theorem ownPad_runs (k₀ : K) {j : F} (h1 : j ∈ p.committee s) (h2 : j ∈ W) (h3 : j ∈ D.dealers) (σ : p.RState K C)
    (a : Clean s v D X W σ) : ∃ σ', Clean s v D X W σ' ∧ ∀ (k : _ → p.RAdversary K Y Sd Cn EK C α) y,
      Runs (rhost kem real r) (k (truePad (realize p kem r) s v j 0)) σ' y →
        Runs (rhost kem real r) (ownPad s v k₀ j k) σ y := by
  obtain ⟨b1, b2, b3, b4⟩ := a.1.vote kem (real := real) (r := r) h1 h2
  obtain ⟨c1, c2, c3⟩ := b1.pad j 0 (trueKey (realize p kem r) s v j 0)
  refine ⟨_, ⟨c1, c2.trans (b2.trans a.2.1), by rw [c3, b3]; exact a.2.2⟩, fun k y hy => Runs.ask (Runs.ask ?_)⟩
  dsimp only [rhost]
  rw [b4 0 (by simp [places, h3]), rDerived, if_pos rfl]
  exact hy
theorem leakedPad_runs {leak : EK → C → K} (hl : ∀ sd cn,
    leak (kem.keygen sd).1 (kem.encaps (kem.keygen sd).1 cn).1 = (kem.encaps (kem.keygen sd).1 cn).2) (j : F) {h : F}
    (h0 : h ≠ 0) (σ : p.RState K C) (a : Clean s v D X W σ) : ∃ σ', Clean s v D X W σ' ∧
      ∀ (k : _ → p.RAdversary K Y Sd Cn EK C α) y, Runs (rhost kem real r) (k (truePad (realize p kem r) s v j h)) σ' y →
        Runs (rhost kem real r) (leakedPad s v leak j h k) σ y := by
  obtain ⟨c1, c2, c3⟩ := a.1.pad j h (trueKey (realize p kem r) s v j h)
  refine ⟨_, ⟨c1, c2.trans a.2.1, by rw [c3]; exact a.2.2⟩, fun k y hy => Runs.ask (Runs.ask (Runs.ask (Runs.ask ?_)))⟩
  have key : r.1.key s v j h (leak (kem.keygen (r.2.1 (p.party s j))).1 (capsuleOf p kem r s j h).1) =
      trueKey (realize p kem r) s v j h := by
    rw [trueKey, Setup.name, if_neg h0]
    exact congrArg _ (hl _ _)
  have st : ∀ κ, rStep Safe (.game (.hashKey s v j h κ)) σ = σ := fun κ => Prod.ext (ite_self _) rfl
  set κ := leak (kem.keygen (r.2.1 (p.party s j))).1 (capsuleOf p kem r s j h).1
  show Runs _ (k (r.1.pad s v j h (r.1.key s v j h κ)))
    (rStep Safe (.game (.hashPad s v j h (r.1.key s v j h κ))) (rStep Safe (.game (.hashKey s v j h κ)) σ)) y
  rw [key, st]
  exact hy
/-- On a clean state with fewer than T voters, the test is answered. -/
theorem compare_clean {u : U} {σ : p.RState K C} (a : Clean s (p.row u) D X W σ) (hW : #W < p.T s) :
    ∃ y, Runs (rhost kem real r) (rCompare s u (point (realize p kem r) s D (p.row u) 0).1) σ y ∧
      (y.1 = true ↔ real = true ∨ r.1.freshSeed s u = r.1.seed s u (point (realize p kem r) s D (p.row u) 0).1) := by
  have safe : Safe { σ.1 with seedTests := {(s, u)} } s (p.row u) false :=
    ⟨by simp [a.2.2], (card_le_card fun j hj =>
      (mem_filter.1 hj).2.elim (fun b => by simp [a.2.1] at b) (a.1.votes j)).trans_lt hW⟩
  refine ⟨_, Runs.ask (Runs.ask (Runs.ret _ _ _)), ?_⟩
  simp only [rReply, rStep, test_step a.1.deal a.1.seeds a.1.tails, if_pos safe, reply, a.1.deal, decide_eq_true_eq]
  cases real <;> simp [realize]
variable (s v D) in
/-- The corrupt helper h encapsulates afresh to the party j, on its own coins cn, among the listed helpers L; j votes. -/
def forger (L : Finset F) (j h : F) (cn : Cn) : p.RAdversary K Y Sd Cn EK C (Option K) :=
  .ask (.publicKey (p.party s j)) fun ek => .ask (.game (.corrupt (p.party s h))) fun _ => .ask (.game (.deal s D)) fun _ =>
    .ask (.fix s ⟨L, {h}, fun _ _ => some (kem.encaps ek cn).1, fun _ _ _ => 0⟩) fun _ =>
      .ask (.game (.vote s v j)) fun r => .ret (r h)
theorem one_corrupt (hi : Function.Injective (p.party s)) {j : F} (hj : j ∈ p.committee s) :
    corruptIn (move ({} : p.State K) (.corrupt (p.party s j))) s = {j} := by
  ext i
  simp only [corruptIn, move, mem_filter, mem_insert, notMem_empty, or_false, mem_singleton, hi.eq_iff]
  exact ⟨(·.2), fun e => ⟨e ▸ hj, e⟩⟩
theorem forger_runs (hi : Function.Injective (p.party s)) {L : Finset F} {j h : F} (cn : Cn) (hD : ∀ σ : p.State K, DealOk σ s D)
    (hL : L ⊆ p.committee s) (hn : #L = 2 * p.f s + 1) (hf : 1 ≤ p.f s) (hj : j ∈ p.committee s) (hj' : j ∉ D.dealers)
    (hh : h ∈ L) (h0 : h ≠ 0) : ∃ y, Runs (rhost kem real r) (forger kem s v D L j h cn) ({}, fun _ => none) y ∧
      y.1 = some (r.1.key s v j h (kem.decaps (kem.keygen (r.2.1 (p.party s j))).2
        (kem.encaps (kem.keygen (r.2.1 (p.party s j))).1 cn).1)) := by
  set σ : p.State K := move {} (.corrupt (p.party s h))
  have c1 : corruptIn σ s = {h} := one_corrupt hi (hL hh)
  have s0 : rStep (C := C) Safe (.game (.corrupt (p.party s h))) (({} : p.State K), fun _ => none) =
      (σ, fun _ => none) := congrArg (·, fun _ => none) (step_free (x := .corrupt (p.party s h)) rfl rfl)
  set X : p.Fix C := ⟨L, {h}, fun _ _ => some (kem.encaps (kem.keygen (r.2.1 (p.party s j))).1 cn).1, fun _ _ _ => 0⟩
  have s2 := (records (σ := σ) (X := X) rfl rfl rfl rfl (hD _) ⟨hL, hn, c1.ge⟩ (by rwa [c1, card_singleton])).2
  have vote := ((calm_started (s := s) (v := v) (D := D) (X := X) (W := {j}) σ rfl rfl rfl).vote kem
    (real := real) (r := r) hj (mem_singleton_self _)).2.2.2 h (by rw [places, if_neg hj']; exact hh)
  refine ⟨(_, rStep Safe (.game (.vote s v j)) (started s D (shape X) σ, Function.update (fun _ => none) s (some X))),
    ?_, vote.trans ?_⟩
  · refine Runs.at (y := (kem.keygen (r.2.1 (p.party s j))).1) (s' := ({}, fun _ => none)) rfl rfl ?_
    refine Runs.at rfl s0 (Runs.at rfl (s' := rStep Safe (.game (.deal s D)) (σ, fun _ => none)) rfl ?_)
    exact Runs.at rfl s2 (Runs.ask (Runs.ret _ _ _))
  · rw [rDerived, if_neg h0, if_pos (show h ∈ X.forged from mem_singleton_self _)]
    rfl
end AnySetup

variable {U V Sd Cn EK DK C : Type} {row : U → V} {keyed : V → Prop} (kem : Kem Sd Cn EK DK C Key)
abbrev RAdv (row : U → V) (keyed : V → Prop) (Sd Cn EK C : Type) := (text row keyed).RAdversary Key Key Sd Cn EK C
/-- The listed helpers, all honest. -/
def listed : (text row keyed).Fix C := ⟨pts 17, ∅, fun _ _ => none, fun _ _ _ => 0⟩

theorem out21 : (21 : Zp) ∉ pts 20 := fun h => by
  obtain ⟨i, hi, e⟩ := mem_image.1 h
  have := (ZMod.natCast_eq_natCast_iff' (i + 1) 21 3329).1 e
  have := mem_range.1 hi
  omega
theorem in21 : (21 : Zp) ∈ pts 25 := mem_image.2 ⟨20, by simp, by simp⟩
theorem in1 {n : ℕ} (h : 0 < n) : (1 : Zp) ∈ pts n := mem_image.2 ⟨0, by simpa, by simp⟩

/-- T - 1 parties vote, and nine leaked capsules give the point of party 21, which has not voted. -/
def eavesdrop (leak : EK → C → Key) (u : U) : RAdv row keyed Sd Cn EK C Bool :=
  .ask (.game (.deal () deal)) fun fl => .ask (.fix () listed) fun _ =>
    gather (ownPad () (row u) 0) (pts 16).toList 0 fun g => gather (leakedPad () (row u) leak 21) (pts 9).toList 0 fun g' =>
      rCompare () u (through (pts 16 ∪ {21}) (fun j =>
        if j = 21 then (through (pts 9) (fun h => g' h + fl.getD 0 (row u) 21 h) 0).1 else (g j).1) 0).1

variable [Fintype U] [Fintype V] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
/-- The corrupt helper 1 encapsulates afresh to the missing party 21. The vote of 21 shows the short key under what it
decapsulates from the forged ciphertext, on every draw. -/
theorem forged_read (v : V) (cn : Cn) (real : Bool) :
    rPlay (p := text row keyed) (Y := Key) (kem := kem) Safe real (forger kem () v deal (pts 17) 21 1 cn)
      (fun y r _ => y = some (r.1.key () v 21 1
        (kem.decaps (kem.keygen (r.2.1 21)).2 (kem.encaps (kem.keygen (r.2.1 21)).1 cn).1))) = 1 :=
  (chance_of_runs (G := fun _ => True) fun r => (forger_runs kem (p := text row keyed) (fun _ _ e => e) cn deal_ok
    (pts_mono (m := 17) (by norm_num)) (card_pts (n := 17) (by norm_num)) (by norm_num : 1 ≤ 8) in21 out21 (in1 (by norm_num))
    one_ne_zero).imp fun _ a => ⟨a.1, iff_true_intro a.2⟩).trans share_true

/-- Secrecy needs the KEM's: if public values show the shared keys, T - 1 votes tell the seed from a uniform value. -/
theorem needs_kem (leak : EK → C → Key) (hl : ∀ sd cn,
    leak (kem.keygen sd).1 (kem.encaps (kem.keygen sd).1 cn).1 = (kem.encaps (kem.keygen sd).1 cn).2) (u : U) :
    1 - 1 / 2 ^ 256 ≤
      |rPlay (kem := kem) Safe true (eavesdrop (row := row) (keyed := keyed) leak u) (fun b _ _ => b = true) -
        rPlay (kem := kem) Safe false (eavesdrop (row := row) (keyed := keyed) leak u) fun b _ _ => b = true| := by
  let G (r : (text row keyed).RDraws Key Key Sd Cn) : Prop :=
    r.1.freshSeed () u = r.1.seed () u (point (realize _ kem r) () deal (row u) 0).1
  have run : ∀ real r, ∃ y, Runs (rhost kem real r) (eavesdrop leak u) ({}, fun _ => none) y ∧
      (y.1 = true ↔ real = true ∨ G r) := fun real r => by
    set ω := realize _ kem r
    set X : (text row keyed).Fix C := listed
    obtain ⟨s1, s2⟩ := records (σ := ({} : (text row keyed).State Key)) (X := X) rfl rfl rfl rfl (deal_ok _)
      ⟨pts_mono (by norm_num), card_pts (by norm_num), empty_subset _⟩ (by simp [corruptIn])
    obtain ⟨g, σ₁, i1, e1, r1⟩ := gather_runs (α := Bool) (h := rhost kem real r) (Clean () (row u) deal X (pts 16))
      (ownPad () (row u) 0) (fun j => truePad ω () (row u) j 0) (pts 16).toList (fun j hj => ownPad_runs kem 0
        (voters (by norm_num) j hj).1 (mem_toList.1 hj) (voters (by norm_num) j hj).2) 0 _
      ⟨calm_started {} rfl rfl rfl, rfl, rfl⟩
    obtain ⟨g', σ, a, e2, r2⟩ := gather_runs (α := Bool) (h := rhost kem real r) (Clean () (row u) deal X (pts 16))
      (leakedPad () (row u) leak 21) (fun h => truePad ω () (row u) 21 h) (pts 9).toList (fun h hh =>
        leakedPad_runs kem hl 21 fun e => zero_notMem_pts (e ▸ (voters (by norm_num) h hh).1)) 0 σ₁ i1
    have out : (21 : Zp) ∉ pts 16 := fun b => out21 (pts_mono (by norm_num) b)
    have head : ∀ fl : (v : V) → Zp → Zp → (text row keyed).Pair v,
        (∀ h ∈ pts 9, fl (row u) 21 h = trueFile ω () deal (row u) 21 h) → through (pts 16 ∪ {21}) (fun j =>
        if j = 21 then (through (pts 9) (fun h => g' h + fl (row u) 21 h) 0).1 else (g j).1) 0 =
          point ω () deal (row u) 0 := fun fl hf => by
      refine (through_congr (fun j hj => ?_) 0).trans (through_poly (poly_point ω () deal (row u)) (by
        rw [card_union_of_disjoint (disjoint_singleton_right.2 out), card_pts (by norm_num)]
        exact (card_pts (n := 17) (by norm_num)).le) 0)
      split_ifs with e
      · rw [e, through_congr (y' := column ω () deal (row u) 21) (fun h hh => by
          rw [e2, if_pos (mem_toList.2 hh), hf h hh, trueFile, add_sub_cancel]),
          through_poly (poly_column ω () deal (row u) 21) (card_pts (n := 9) (by norm_num)).ge]
        rfl
      · have hj := (mem_union.1 hj).resolve_right fun b => e (mem_singleton.1 b)
        rw [e1, if_pos (mem_toList.2 hj), point, column,
          through_node (show j ∈ deal.base from pts_mono (by norm_num) hj), dealt,
          if_neg (show j ∉ deal.forged from notMem_empty j), honest_zero]
    obtain ⟨y, h1, h2⟩ := compare_clean kem (real := real) (r := r) (u := u) a
      ((card_pts (by norm_num)).trans_lt (by norm_num : 16 < 17))
    refine ⟨y, Runs.ask (Runs.ask ?_), h2⟩
    dsimp only [rhost]
    rw [s2]
    refine r1 _ _ (r2 _ _ ?_)
    rw [head _ fun h hh => by
      simp only [rReply, reply, s1, Option.map_some, Option.getD_some]
      exact if_pos (by simpa [text, deal, in21, out21] using pts_mono (by norm_num) hh)]
    exact h1
  have h1 : rPlay (kem := kem) Safe true (eavesdrop (row := row) (keyed := keyed) leak u) (fun b _ _ => b = true) = 1 :=
    (chance_of_runs (G := fun _ => True) fun r => (run true r).imp fun _ a => ⟨a.1, by simpa using a.2⟩).trans share_true
  have h2 : rPlay (kem := kem) Safe false (eavesdrop (row := row) (keyed := keyed) leak u) (fun b _ _ => b = true) =
      share G := chance_of_runs fun r => (run false r).imp fun _ a => ⟨a.1, by simpa using a.2⟩
  have h3 : share G ≤ 1 / 2 ^ 256 := by
    have := Tree.card_meets_le (Ω := (text row keyed).RDraws Key Key Sd Cn) (fun r => r.1.freshSeed () u)
      (fun r g => ({ r.1 with freshSeed := fun _ => Function.update (r.1.freshSeed ()) u g }, r.2))
      (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) univ (fun _ _ _ => mem_univ _)
      (fun r => {r.1.seed () u (point (realize _ kem r) () deal (row u) 0).1}) (fun _ _ _ => rfl) 1 (fun _ _ => by simp)
    simp only [mem_singleton, card_univ, Fintype.card_fin] at this
    have h : (#{r | G r} : ℝ) * (2 ^ 256 : ℕ) ≤ 1 * Fintype.card ((text row keyed).RDraws Key Key Sd Cn) := by
      exact_mod_cast this
    unfold share
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact le_of_eq_of_le (by congr!) h
  exact le_trans (by linarith) (le_abs_self _)

/-- A KEM whose ciphertext holds its key. -/
def openCt : Kem Sd Cn EK DK (C × Key) Key :=
  ⟨kem.keygen, fun ek cn => (kem.encaps ek cn, (kem.encaps ek cn).2), fun _ ct => ct.2⟩
/-- A KEM whose public key holds its secret key. -/
def openKey : Kem Sd Cn (EK × DK) DK C Key :=
  ⟨fun sd => (kem.keygen sd, (kem.keygen sd).2), fun ek => kem.encaps ek.1, kem.decaps⟩
/-- Secrecy fails with a KEM whose ciphertext holds its key. -/
theorem needs_hidden_key (u : U) : 1 - 1 / 2 ^ 256 ≤
    |rPlay (kem := openCt kem) Safe true (eavesdrop (row := row) (keyed := keyed) (fun _ ct => ct.2) u)
        (fun b _ _ => b = true) -
      rPlay (kem := openCt kem) Safe false (eavesdrop (row := row) (keyed := keyed) (fun _ ct => ct.2) u)
        fun b _ _ => b = true| := needs_kem _ _ (fun _ _ => rfl) u
/-- Secrecy fails with a KEM that never fails and whose public key holds its secret key. -/
theorem needs_secret_key (exact : ∀ sd cn, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 cn).1 =
    (kem.encaps (kem.keygen sd).1 cn).2) (u : U) : 1 - 1 / 2 ^ 256 ≤
    |rPlay (kem := openKey kem) Safe true (eavesdrop (row := row) (keyed := keyed) (fun ek => kem.decaps ek.2) u)
        (fun b _ _ => b = true) -
      rPlay (kem := openKey kem) Safe false (eavesdrop (row := row) (keyed := keyed) (fun ek => kem.decaps ek.2) u)
        fun b _ _ => b = true| := needs_kem (openKey kem) _ exact u
end Seed.Witness
