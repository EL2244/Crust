import Nunatak.Engine.Proof.Posterior.Box
import Nunatak.Engine.Proof.Posterior.Table
/-! # Facts about one view

What a view of one batch reads: the settings of a batch agree when the hidden pieces of its old nonces do; the honest
signer's halves read the halves received below their place alone; the chance of a view does not depend on the old nonces; and
on the hidden values that give a view, the tables of the corrupt signer's proof are those that the view fixes. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open Nunatak.Adder (Bit)
open scoped ENNReal
variable {F : Field₂} {M : EtaMac}
attribute [local instance] sidEq

/-- A signer's half of an opening reads the opened bits below it alone. -/
def HalfReadsBelow (F : Field₂) (M : EtaMac) : Prop :=
  ∀ (I : Inputs F M) (P : Part F M) (st st' : RunState F M) (o : ℕ),
    (∀ o' < o, Inputs.opened st o' = Inputs.opened st' o') → I.myHalf P st o = I.myHalf P st' o

theorem setting_congr (A : Mat) (D : Known F M) {X X' : Sid → Fin cap → NoncePiece} (g : ℕ → Vec 5 (ZMod 8))
    (h : ∀ x ∈ D.rq.plan.old, X x.1 x.2 = X' x.1 x.2) : D.setting A X g = D.setting A X' g := by
  have e : (fun s n => if (s, n) ∈ D.rq.plan.old then X s n else 0) =
      fun s n => if (s, n) ∈ D.rq.plan.old then X' s n else 0 := by
    funext s n
    split
    · next hx => exact h (s, n) hx
    · rfl
  unfold Known.setting
  simp only [fun s => congrFun e s]

theorem setting_ok (A : Mat) (D : Known F M) (X) (g) (h : D.rq.plan.Ok) (h' : ∀ x ∈ D.rq.plan.old, x.1 ≠ D.sid) :
    (D.setting A X g).Ok := ⟨h, h'⟩

theorem setting_A (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).A = A := rfl
theorem setting_rq (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).rq = D.rq := rfl
theorem setting_sid (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).sid = D.sid := rfl
theorem setting_i (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).i = D.i := rfl
theorem setting_own (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).own = D.own := rfl
theorem setting_seedC (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).seedC = D.seedC := rfl
theorem setting_key (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).key = D.key := rfl
theorem setting_gOld (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).gOld = g := rfl
theorem setting_total (A : Mat) (D : Known F M) (X) (g) : (D.setting A X g).total = D.total := rfl

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
theorem map_toward (i : Signer) : (unif (Omega M)).map (·.toward i) = unif (Hidden M) := by
  refine ext_mean fun φ => ?_
  rw [mean_map]
  refine (mean_unif_prod (α := Fields M) fun ω : Omega M => φ (ω.toward i)).trans ?_
  refine Eq.trans ?_ (mean_unif_prod (α := Fields M) (β := (s : Side) → Halves s) φ).symm
  refine mean_congr _ fun f _ => ?_
  rw [mean_unif_prod]
  unfold Omega.toward
  by_cases hi : i = 1 <;> simp [hi]
end

theorem halvesOf_true (m t : List (Opening .commit)) : Inputs.halvesOf (runState (F := F) (M := M) m t) true = m := by
  simp [Inputs.halvesOf, runState]
theorem halvesOf_false (m t : List (Opening .commit)) : Inputs.halvesOf (runState (F := F) (M := M) m t) false = t := by
  simp [Inputs.halvesOf, runState]

theorem length_sent (S : Setting F M) (ω : Hidden M) (t) (o : ℕ) : (S.sent ω t o).length = o := by
  induction o with
  | zero => rfl
  | succ o ih => simp [Setting.sent, ih]

theorem sent_congr (hC : HalfReadsBelow F M) (S : Setting F M) (ω : Hidden M) {t t' : List (Opening .commit)} (o : ℕ)
    (h : ∀ j, j + 1 < o → t.getD j 0 = t'.getD j 0) : S.sent ω t o = S.sent ω t' o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    have e := ih fun j hj => h j (by omega)
    unfold Setting.sent
    rw [e, hC _ _ (runState (S.sent ω t' o) t) (runState (S.sent ω t' o) t') o]
    intro j hj
    funext k c
    simp only [Inputs.opened, halvesOf_true, halvesOf_false, h j (by omega)]

theorem cons_prefix (hC : HalfReadsBelow F M) (S : Setting F M) {t t' : List (Opening .commit)} {o : ℕ} (hp : t <+: t')
    (ho : o ≤ t.length + 1) (U h m) (ω : Hidden M) : S.Cons t o U h m ω ↔ S.Cons t' o U h m ω := by
  unfold Setting.Cons
  rw [sent_congr hC S ω o (t := t) (t' := t')]
  intro j hj
  obtain ⟨r, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ (by omega)]

theorem cons_succ (S : Setting F M) (t : List (Opening .commit)) (U h) (m : List (Opening .commit)) (y) (ω : Hidden M) :
    S.Cons t (m ++ [y]).length U h (m ++ [y]) ω ↔
      S.Cons t m.length U h m ω ∧ (S.inputs ω).myHalf (S.part ω) (runState m t) m.length = y := by
  rw [List.length_append, List.length_singleton]
  unfold Setting.Cons
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨c1, c2⟩ := List.append_inj c (length_sent S ω t _)
    refine ⟨⟨a, b, c1⟩, ?_⟩
    rw [c1] at c2
    exact List.singleton_inj.1 c2
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨a, b, ?_⟩
    show S.sent ω t m.length ++ [_] = _
    rw [c, d]

theorem half_of_cons {S : Setting F M} {t o U h m} {ω : Hidden M} (hc : S.Cons t o U h m ω) :
    S.half ω t o = (S.inputs ω).myHalf (S.part ω) (runState m t) o := by
  unfold Setting.half; rw [hc.2.2]

/-- The chance that uniform hidden values give a view. -/
def mass (S : Setting F M) (t : List (Opening .commit)) (U : Tags M) (h : (s : Side) → Halves s)
    (m : List (Opening .commit)) : ℝ≥0∞ := mean (unif (Hidden M)) fun ω => ind (S.Cons t m.length U h m ω)

theorem mass_ne_zero {S : Setting F M} {t U h m} : mass S t U h m ≠ 0 ↔ ∃ ω, S.Cons t m.length U h m ω := by
  unfold mass
  rw [mean_ind, event_ne_zero_iff]
  exact ⟨fun ⟨ω, a, _⟩ => ⟨ω, a⟩, fun ⟨ω, a⟩ => ⟨ω, a, PMF.mem_support_uniformOfFintype ω⟩⟩

theorem mass_concat (hN : Setting.Next F M) {S : Setting F M} (hS : S.Ok) (t U h) (m : List (Opening .commit)) (y)
    (hm : m.length < S.total) :
    mass S t U h (m ++ [y]) = mass S t U h m * ((unif (Opening .commit)).map (S.shapeOpening m.length)) y := by
  by_cases h0 : mass S t U h m = 0
  · rw [h0, zero_mul]
    by_contra h1
    obtain ⟨ω, hω⟩ := mass_ne_zero.1 h1
    exact mass_ne_zero.2 ⟨ω, ((cons_succ S t U h m y ω).1 hω).1⟩ h0
  · rw [← (hN S hS).2 t m.length U h m hm (mass_ne_zero.1 h0), ← mean_ind_eq, mean_map]
    unfold mass
    rw [mean_ind (unif (Hidden M)) fun ω => S.Cons t m.length U h m ω, mul_mean_given']
    refine mean_congr _ fun ω _ => ?_
    rw [ind_congr (cons_succ S t U h m y ω), ind_and]
    by_cases hc : S.Cons t m.length U h m ω
    · rw [half_of_cons hc]
    · simp [ind_neg hc]

theorem mass_nil (hN : Setting.Next F M) {S : Setting F M} (hS : S.Ok) (t U h) :
    mass S t U h [] = ((unif (Tags M × ((s : Side) → Halves s))).map fun x => (S.shapeTags x.1, S.shapeDealt x.2)) (U, h) := by
  rw [← (hN S hS).1, ← mean_ind_eq, mean_map]
  refine mean_congr _ fun ω _ => ind_congr ?_
  simp [Setting.Cons, Setting.sent]

/-- The chance of a view does not read the hidden pieces of the old nonces. -/
theorem mass_old (hN : Setting.Next F M) (A : Mat) (D : Known F M) (hD : D.rq.plan.Ok) (hD' : ∀ x ∈ D.rq.plan.old, x.1 ≠ D.sid)
    (X X' g t U h) (m : List (Opening .commit)) (hm : m.length ≤ D.total) :
    mass (D.setting A X g) t U h m = mass (D.setting A X' g) t U h m := by
  induction m using List.reverseRecOn with
  | nil => rw [mass_nil hN (setting_ok A D X g hD hD'), mass_nil hN (setting_ok A D X' g hD hD')]; rfl
  | append_singleton m y ih =>
    rw [List.length_append, List.length_singleton] at hm
    rw [mass_concat hN (setting_ok A D X g hD hD') t U h m y hm, mass_concat hN (setting_ok A D X' g hD hD') t U h m y hm,
      ih (by omega)]
    rfl

theorem batchTables_congr (rq : Request) {rel rel' : (s : Side) → Fin cap → Fin s.coords → List (List Bit × Bit)}
    (h : ∀ (s : Side) (k : Fin cap), k.val < rq.plan.items s → rel s k = rel' s k) :
    batchTables rq rel = batchTables rq rel' := by
  unfold batchTables
  congr 1
  funext x
  unfold lane
  have key (s : Side) (c : ℕ) (hc : c < rq.plan.items s * s.coords) : ((split s c).1 : ℕ) < rq.plan.items s :=
    lt_of_le_of_lt (Nat.mod_le _ _) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hc))
  congr 1
  · refine List.flatMap_congr fun c hc => ?_
    have := List.mem_range.1 (List.mem_filter.1 hc).1
    simp only [h .nonce _ (key .nonce c this)]
  · refine List.flatMap_congr fun c hc => ?_
    have := List.mem_range.1 (List.mem_filter.1 hc).1
    simp only [h .commit _ (key .commit c this)]

section SeedD
variable (A : Mat) (rq : Request) (sd : Sid) (me : Signer) (a a' b b' sC : Sid → Seed F M) (g g' : ℕ → Vec 5 (ZMod 8))
theorem localAtDealer_zero (s : Side) (k c) (h : Adder.Seed s.n) : localAtDealer A rq sd a b 0 s k c =
    localOf s.n 0 (dealerCoord A rq sd a a s k c).1 (dealerCoord A rq sd a a s k c).2.2.1 h := by
  cases s <;> rfl
theorem localAtDealer_one (s : Side) (k : Fin cap) (c) (hk : k.val < rq.plan.items s) : localAtDealer A rq sd a b 1 s k c =
    localOf s.n 1 (dealerCoord A rq sd b b s k c).2.1 (dealerCoord A rq sd b b s k c).2.2.2 (dealtHalves A rq sd a b s k c) := by
  have e : dealtHalves A rq sd a b s k c = dealtOf s.shape (dealerCoord A rq sd a b s k c).1
      (dealerCoord A rq sd a b s k c).2.1 (dealerCoord A rq sd a b s k c).2.2.1 (dealerCoord A rq sd a b s k c).2.2.2 :=
    if_pos hk
  rw [e]
  cases s <;> rfl
theorem secondTables_seedD (st : RunState F M) (j : Signer) :
    (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).secondTables st j = (⟨A, rq, sd, me, a', sC, g⟩ : Inputs F M).secondTables st j := by
  unfold Inputs.secondTables
  refine congrArg (batchTables rq) ?_
  funext s k c
  cases s <;> rfl
theorem gFresh_seedD (st : RunState F M) (k) :
    (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).gFresh st k = (⟨A, rq, sd, me, a', sC, g'⟩ : Inputs F M).gFresh st k := rfl
theorem w1Hat_seedD (st : RunState F M) (k) :
    (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).w1Hat st k = (⟨A, rq, sd, me, a', sC, g'⟩ : Inputs F M).w1Hat st k := rfl
end SeedD

theorem seeds_own (S : Setting F M) (ω : Hidden M) : S.seeds ω (pieceOf S.i) = S.own := by simp [Setting.seeds]

theorem firstP_eq (A : Mat) (D : Known F M) (X g) (ω : Hidden M) :
    (D.setting A X g).firstP ω = D.firstTables A ((D.setting A X g).viewDealt ω) := by
  unfold Setting.firstP Known.firstTables
  refine batchTables_congr _ fun s k hk => ?_
  funext c
  have ho := seeds_own (D.setting A X g) ω
  have hi : D.i = 0 ∨ D.i = 1 := by generalize D.i = i; fin_cases i <;> simp
  show Engine.Adder.signerRel₁ s.shape D.i (localAtDealer A D.rq D.sid _ _ D.i s k c) = _
  rcases hi with hi | hi
  · have ho' : (D.setting A X g).seeds ω 0 = D.own := by
      have : (0 : Piece) = pieceOf (D.setting A X g).i := by show _ = pieceOf D.i; rw [hi]; rfl
      rw [this]; exact ho
    rw [ho']
    simp only [hi, if_true]
    rw [localAtDealer_zero]
  · have ho' : (D.setting A X g).seeds ω 1 = D.own := by
      have : (1 : Piece) = pieceOf (D.setting A X g).i := by show _ = pieceOf D.i; rw [hi]; rfl
      rw [this]; exact ho
    have hv : (D.setting A X g).viewDealt ω = dealtHalves A D.rq D.sid ((D.setting A X g).seeds ω 0) D.own := by
      unfold Setting.viewDealt Setting.dealt
      rw [if_pos (show (D.setting A X g).i = 1 from hi), ho']; rfl
    rw [hv, ho']
    simp only [hi, one_ne_zero, if_false]
    exact congrArg _ (localAtDealer_one A D.rq D.sid _ _ s k c hk)

theorem secondP_eq (A : Mat) (D : Known F M) (X g) (ω : Hidden M) (m t) :
    (D.setting A X g).secondP ω m t = D.secondTables A g m t := secondTables_seedD ..

theorem gView_eq (A : Mat) (D : Known F M) (X X' g g' m t) :
    (D.setting A X g).gView m t = (D.setting A X' g').gView m t := funext fun _ => gFresh_seedD ..
theorem wView_eq (A : Mat) (D : Known F M) (X X' g g' m t) :
    (D.setting A X g).wView m t = (D.setting A X' g').wView m t := funext fun _ => w1Hat_seedD ..
theorem kernel_gOld (A : Mat) (D : Known F M) (X g g') :
    (D.setting A X g).kernel = (D.setting A X g').kernel := rfl

theorem hiddenSeed_gOld (A : Mat) (D : Known F M) (X g g') :
    (D.setting A X g).hiddenSeed = (D.setting A X g').hiddenSeed := rfl
theorem tags_gOld (A : Mat) (D : Known F M) (X g g') : (D.setting A X g).tags = (D.setting A X g').tags := by
  funext ω
  unfold Setting.tags
  simp only [hiddenSeed_gOld A D X g g', setting_A, setting_rq, setting_sid, setting_i, setting_own, setting_key]
  generalize signingTags A D.rq D.sid D.own _ _ _ = T
  rfl
theorem viewDealt_gOld (A : Mat) (D : Known F M) (X g g') :
    (D.setting A X g).viewDealt = (D.setting A X g').viewDealt := rfl
theorem seeds_gOld (A : Mat) (D : Known F M) (X g g') : (D.setting A X g).seeds = (D.setting A X g').seeds := rfl
theorem w1At_gOld (A : Mat) (D : Known F M) (X g g') : (D.setting A X g).w1At = (D.setting A X g').w1At := rfl
theorem cons_nil (A : Mat) (D : Known F M) (X g g' t t' U h) (ω : Hidden M) :
    (D.setting A X g).Cons t 0 U h [] ω ↔ (D.setting A X g').Cons t' 0 U h [] ω := by
  unfold Setting.Cons
  rw [tags_gOld A D X g g', viewDealt_gOld A D X g g']
  exact Iff.rfl

theorem kernel_congr (S : Setting F M) {g g' : Fin cap → Vec 5 (ZMod 8)} (U : Tags M) {w w' : Fin cap → Eta}
    (hg : ∀ k : Fin cap, k.val < S.rq.plan.fresh → g k = g' k)
    (hw : ∀ a : Fin cap, a.val < S.rq.plan.attempts.length → w a = w' a) : S.kernel g U w = S.kernel g' U w' := by
  unfold Setting.kernel
  have e1 : (fun x : Fin cap → NoncePiece => ∀ k : Fin cap, k.val < S.rq.plan.fresh →
      Nunatak.gOf (fun L => (S.seeds (shell x 0) L S.sid).nonce k) = g k) = fun x => ∀ k : Fin cap,
      k.val < S.rq.plan.fresh → Nunatak.gOf (fun L => (S.seeds (shell x 0) L S.sid).nonce k) = g' k := by
    funext x
    exact propext (forall₂_congr fun k hk => by rw [hg k hk])
  have e2 (x p) (e : Fin cap → Eta) : (fun a : Fin cap => if a.val < S.rq.plan.attempts.length then
      w a - S.w1At (shell x p) a - S.ownEta a else e a) = fun a => if a.val < S.rq.plan.attempts.length then
      w' a - S.w1At (shell x p) a - S.ownEta a else e a := by
    funext a
    split
    · next h => rw [hw a h]
    · rfl
  simp only [e1, e2]

/-- The pieces of a nonce at the batch's own name. -/
theorem seeds_nonce (A : Mat) (D : Known F M) (X g) (ω : Hidden M) (n : Fin cap) :
    (fun L => ((D.setting A X g).seeds ω L D.sid).nonce n) = D.pieces D.sid n (ω.1.nonce n) := by
  funext L
  unfold Setting.seeds Known.pieces
  by_cases h1 : L = pieceOf D.i
  · rw [if_pos h1, if_pos (show L = pieceOf (D.setting A X g).i from h1)]; rfl
  · rw [if_neg h1, if_neg (show ¬ L = pieceOf (D.setting A X g).i from h1)]
    by_cases h2 : L = 2
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]
      unfold Setting.hiddenSeed
      rw [if_pos (show D.sid = (D.setting A X g).sid from rfl)]

/-- The pieces of an old nonce. -/
theorem seeds_old (A : Mat) (D : Known F M) (X g) (ω : Hidden M) {j : ℕ} {x : Sid × Fin cap}
    (hj : D.rq.plan.oldAt j = some x) (hx : x ∈ D.rq.plan.old) (hs : x.1 ≠ D.sid) :
    (fun L => noncePiece ((D.setting A X g).seeds ω L) D.sid D.rq.plan j) = D.pieces x.1 x.2 (X x.1 x.2) := by
  funext L
  have e (v : Sid → Seed F M) : noncePiece v D.sid D.rq.plan j = (v x.1).nonce x.2 := by
    unfold noncePiece; rw [hj]
  rw [e]
  unfold Setting.seeds Known.pieces
  by_cases h1 : L = pieceOf D.i
  · rw [if_pos h1, if_pos (show L = pieceOf (D.setting A X g).i from h1)]; rfl
  · rw [if_neg h1, if_neg (show ¬ L = pieceOf (D.setting A X g).i from h1)]
    by_cases h2 : L = 2
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]
      unfold Setting.hiddenSeed
      rw [if_neg (show ¬ x.1 = (D.setting A X g).sid from hs)]
      exact if_pos hx

theorem oldAt_of_lt {p : Plan} {j : ℕ} (h1 : p.fresh ≤ j) (h2 : j < p.nonces) : ∃ x ∈ p.old, p.oldAt j = some x := by
  unfold Plan.nonces at h2
  have : j - p.fresh < p.old.length := by omega
  exact ⟨p.old[j - p.fresh], List.getElem_mem _, by simp [Plan.oldAt, not_lt.2 h1, this]⟩
end Nunatak.Engine.Posterior
