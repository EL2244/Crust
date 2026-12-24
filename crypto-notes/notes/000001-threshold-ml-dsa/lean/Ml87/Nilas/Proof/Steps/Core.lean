import Ml87.Nilas.Proof.Steps.Plan
import Ml87.Nilas.Proof.LowCalls
-- A copy of `Nilas.Proof.Steps.Core` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The calls of `Nilas.toCore`, and the rules through it

`toCore u` is the run of a layer. A call of an oracle is answered by at most one call of `H` or at most two private calls,
with no draw and no change of state. A message makes at most `coreCost` marked calls: those of the game's own step, the
other parties' pads (private, or kept), and one message to the one-signer game. Showing an opening draws and calls nothing. -/
noncomputable section
namespace Nilas.Steps
open Common ShortLived Classical Function Nilas.Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

variable (P I) in
/-- The first state of `toCore`'s desk. -/
def _root_.Nilas.Desk.start (keys : List (I.PK × I.SK)) : Desk P I :=
  ⟨⟨keys, [], fun _ => none, 0, []⟩, fun _ => none, fun _ => none, fun _ => 0, fun _ => 0, fun _ => none, fun _ => none,
    fun _ => 0⟩
variable (P I) in
/-- `toCore u` as a layer, with the matrix kept in its state. -/
def coreLayer (n U u : ℕ) : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
    (ShortLived.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (Bytes × List Sig) where
  σ := (Rho × Mat) × Desk P I
  Z := Priv I.PK P.b
  V := Priv.Ans
  ν := Priv.law
  first a := do
    let keys := List.ofFn (← each n fun _ => I.keygen.via fun y => core P I (.hash y))
    pure ((a, keys.map (·.1)), (a, Desk.start P I keys))
  host x s := (fun r => (r.1, s.1, r.2)) <$> coreHost P I U u s.1 x s.2
  last o _ := pure (formatted o.ctx o.M, o.sigs)

theorem toCore_eq (n U u : ℕ) (𝒜 : Adversary P I) : toCore P I n U u 𝒜 = (coreLayer P I n U u).run 𝒜 := by
  funext a
  unfold toCore Layer.run coreLayer
  dsimp only
  congr 1
  rw [LawfulMonad.bind_assoc]
  refine congrArg (fun f => (each n fun _ => Prog.via (fun y => core P I (Move.hash y)) I.keygen) >>= f) (funext fun ks => ?_)
  rw [LawfulMonad.pure_bind]
  dsimp only
  rw [serve_const (fun c x d => coreHost P I U u c x d) a (𝒜 (a, List.map (fun x => x.1) (List.ofFn ks)))
    (Desk.start P I (List.ofFn ks))]
  simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp]
  rfl

theorem coreHost_point (U u : ℕ) (a : Rho × Mat) (x : Point I.PK P.b) (d : Desk P I) :
    coreHost P I U u a (.point x) d = (·, d) <$> answerG P I d x := by
  simp [coreHost, generic, host, lift]
  rfl

theorem weigh_answerG (d : Desk P I) (x : Point I.PK P.b) (k : ℕ) :
    Hop.Weigh ShortLived.Move.isHash k (answerG P I d x) (max k 2) := by
  cases x with
  | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
  | list L => exact ⟨by omega, fun _ => trivial⟩
  | share h i op =>
    simp only [answerG]
    split
    · trivial
    · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  | key h S ds salt terms => exact ⟨by omega, fun _ => trivial⟩
  | turn kid => exact ⟨by omega, fun _ => trivial⟩
  | nonce kid i op =>
    simp only [answerG]
    split
    · trivial
    · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  | spin kid mu salt ds => exact ⟨by omega, fun _ => trivial⟩

theorem profile_core (n U u : ℕ) :
    (coreLayer P I n U u).Profile Move.isOracle ShortLived.Move.isHash (fun k => max k 2) := by
  intro x s hx
  cases x with
  | point x =>
    refine ⟨answerG P I s.2 x, ?_, weigh_answerG s.2 x⟩
    show (fun r => (r.1, s.1, r.2)) <$> coreHost P I U u s.1 (.point x) s.2 = _
    rw [coreHost_point]
    simp only [Functor.map_map]
    rfl
  | _ => cases hx

/-! ## Counts -/
variable {c : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool} {kH kP kM : ℕ}
theorem calls_answerG (m : LowMarks c kH kP kM) (d : Desk P I) (x : Point I.PK P.b) :
    (answerG P I d x).Calls c (if ofH x then kH else 2 * kP) := by
  cases x with
  | h y => exact (Prog.Calls.call (o := c) (.inl (.hash y))).mono (m.hash y)
  | share h i op =>
    unfold answerG; dsimp only; split
    · trivial
    · exact Prog.Calls.bind_le (calls_priv m (.shareDig h i op)) (fun dg => Prog.Calls.bind (b := 0)
        (calls_priv m (.sharePad h i dg)) fun _ => trivial) (by simp [ofH]; omega)
  | nonce h i op =>
    unfold answerG; dsimp only; split
    · trivial
    · exact Prog.Calls.bind_le (calls_priv m (.nonceDig h i op)) (fun dg => Prog.Calls.bind (b := 0)
        (calls_priv m (.noncePad h i dg)) fun _ => trivial) (by simp [ofH]; omega)
  | _ => exact (calls_priv m _).mono (by simp [ofH]; omega)
theorem calls_viaG (m : LowMarks c kH kP kM) (d : Desk P I) {α : Type} {p : Code I.PK P.b α} {k k' : ℕ} (h : p.Calls ofH k)
    (h' : p.Calls (!ofH ·) k') : (p.via (answerG P I d)).Calls c (kH * k + 2 * kP * k') :=
  Prog.Calls.via_two (calls_answerG m d) h h'
/-- The game's calls inside `toCore` are those of the game's own signing, with the points answered by `answerG`. -/
theorem answerFull_eq (d : Desk P I) : answerFull P I d = fun x => (signing P I d.g.keys x).via (answerG P I d) := by
  funext x
  rcases x with x | ⟨p, m⟩
  · exact (via_call (answerG P I d) x).symm
  · unfold answerFull signing
    dsimp only
    cases d.g.keys[p]? with
    | none => rfl
    | some k => exact (via_via hashH (answerG P I d) (I.sign k.2 m)).symm
theorem generic_eq (a) (x : Move P I) (d : Desk P I) : generic P I a x d = (fun r => (r.1, { d with g := r.2 })) <$>
    ((host P I a x d.g).via (signing P I d.g.keys)).via (answerG P I d) := by
  unfold generic; rw [answerFull_eq, via_via]
theorem calls_others (m : LowMarks c kH kP kM) (d : Desk P I) (h S) {ds : List Dig} (l : ds.length = P.T) (g place) :
    (othersShare P I d h S ds g place).Calls c (P.T * kP) ∧ (othersNonce P I d h S ds g place).Calls c (P.T * kP) := by
  constructor
  · refine Prog.Calls.bind_le (b := 0) (calls_mapM (c := kP) fun x _ => Prog.Calls.ite trivial (Prog.Calls.map ?_))
      (fun _ => trivial) (by rw [List.length_zipIdx]; exact zip_le S (by omega) kP)
    cases d.sharePads (h, x.1) with
    | none => exact calls_priv m _
    | some _ => trivial
  · refine Prog.Calls.bind_le (b := 0) (calls_mapM (c := kP) fun x _ => Prog.Calls.ite trivial (Prog.Calls.map ?_))
      (fun _ => trivial) (by rw [List.length_zipIdx]; exact zip_le S (by omega) kP)
    cases d.noncePads (h, x.1) with
    | none => exact calls_priv m _
    | some _ => trivial
theorem calls_showShare (ℓ r t) (d : Desk P I) : (showShare P I ℓ r t d).Calls c 0 :=
  Prog.Calls.sample_bind fun _ => trivial
theorem calls_showNonce (ℓ r kid k e t) (d : Desk P I) : (showNonce P I ℓ r kid k e t d).Calls c 0 :=
  Prog.Calls.sample_bind fun _ => trivial
theorem calls_foldlM {β : Type} (l : List β) (f : Desk P I → β → Low P I (Desk P I)) (hf : ∀ d b, (f d b).Calls c 0)
    (d : Desk P I) : (l.foldlM f d).Calls c 0 := by
  induction l generalizing d with
  | nil => trivial
  | cons b l ih => exact Prog.Calls.bind (b := 0) (hf d b) fun d' => ih d'
theorem calls_showRun (a) (d : Desk P I) (ℓ : ℕ) : (showRun P I a d ℓ).Calls c 0 := by
  unfold showRun
  split
  · trivial
  · rename_i r _
    split
    · exact (calls_showShare (c := c) ℓ r _ d).map
    · rename_i o _
      refine calls_foldlM _ _ (fun d k => ?_) d
      split
      · rename_i r' _
        split
        · rename_i e _
          split_ifs
          · trivial
          · exact (calls_showNonce (c := c) ℓ r' o.kid k e _ d).map
        · trivial
      · trivial
/-- The most that a message to `toCore`'s host weighs. -/
def coreCost (T qI kH kP kM : ℕ) : ℕ := kH * (2 + qI) + kP * (3 * T + 6) + kM
variable {qI : ℕ} (m : LowMarks c kH kP kM) (hI : Bounded I qI)
include m hI
theorem calls_generic (a) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I) :
    (generic P I a x d).Calls c (kH * (2 + qI) + kP * (2 * P.T + 6)) := by
  rw [generic_eq]
  refine (calls_viaG m d (calls_host marks_ofH hI a _ hx _) (calls_host marks_notH hI a _ hx _)).map.mono ?_
  unfold cost; nlinarith [Nat.zero_le (kP * P.T)]
theorem calls_coreHost (U u a) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I) :
    (coreHost P I U u a x d).Calls c (coreCost P.T qI kH kP kM) := by
  have gen : kH * (2 + qI) + kP * (2 * P.T + 6) ≤ coreCost P.T qI kH kP kM := by
    unfold coreCost; nlinarith [Nat.zero_le (kP * P.T)]
  have e : kH * cost P.T 1 0 0 + 2 * kP * cost P.T 0 1 1 + (P.T * kP + (kM + 0)) ≤ coreCost P.T qI kH kP kM := by
    unfold cost coreCost; nlinarith [Nat.zero_le (kH * qI)]
  have below {y : ShortLived.Move (Pad P.b) (Mat × Pad P.b)} (h : y.isHash = false) : (core P I y).Calls c kM :=
    (Prog.Calls.call (o := c) (.inl y)).mono (m.msg y h)
  have zero {α : Type} (p : PMF α) : (sample p : Low P I α).Calls c 0 := Prog.Calls.sample _ _
  have cpure {α : Type} (x : α) (k : ℕ) : (pure x : Low P I α).Calls c k := trivial
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    unfold coreHost; dsimp only; split
    · split_ifs
      all_goals first
        | exact cpure _ _
        | exact Prog.Calls.bind_le (b := 0) (calls_priv m _) (fun _ => cpure _ _) (by unfold coreCost; nlinarith)
        | exact Prog.Calls.bind_le (b := 0) (calls_priv m _) (fun _ => Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0)
            fun _ => Prog.Calls.sample_bind fun _ => cpure _ _) (by unfold coreCost; nlinarith)
        | exact Prog.Calls.bind_le (b := 0) (calls_priv m _) (fun _ => Prog.Calls.bind (a := 0) (b := 0) (zero _)
            fun _ => Prog.Calls.sample_bind fun _ => cpure _ _) (by unfold coreCost; nlinarith)
    · exact cpure _ _
  | «open» ℓ S ds salt sum τ =>
    unfold coreHost; dsimp only; split
    · rename_i r hr
      by_cases hc : r.p ∈ d.g.corrupt
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]
        refine (calls_bind_leaves (calls_viaG m d (calls_open marks_ofH ..) (calls_open marks_notH ..))
          (leaves_via (ok_open ..) _) fun y hy => ?_).mono e
        split
        · by_cases hu : ℓ ≠ u
          · rw [if_pos hu]
            exact (Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0) fun _ => (calls_showShare (c := c) ℓ y.2 _ d).map).mono (Nat.zero_le _)
          · rw [if_neg hu]
            exact (Prog.Calls.bind (calls_others m d _ _ (hy _ ‹_›) _ _).1 fun _ => Prog.Calls.bind (below rfl) fun _ =>
              Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0) fun _ => (calls_showShare (c := c) ℓ y.2 _ d).map).mono (by omega)
        · trivial
    · trivial
  | commit ℓ =>
    unfold coreHost; dsimp only; split
    · rename_i r hr
      by_cases hc : r.p ∈ d.g.corrupt
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]
        split
        · split_ifs
          all_goals first
            | exact cpure _ _
            | exact (Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0) fun _ => Prog.Calls.sample_bind fun _ => cpure _ _).mono
                (Nat.zero_le _)
            | exact (Prog.Calls.bind (a := 0) (b := 0) (zero _) fun _ => Prog.Calls.sample_bind fun _ => cpure _ _).mono
                (Nat.zero_le _)
        · exact cpure _ _
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    unfold coreHost; dsimp only; split
    · rename_i r hr
      by_cases hc : r.p ∈ d.g.corrupt
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]
        refine (calls_bind_leaves (calls_viaG m d (calls_reveal marks_ofH ..) (calls_reveal marks_notH ..))
          (leaves_via (ok_reveal ..) _) fun y hy => ?_).mono e
        split
        · by_cases hu : ℓ ≠ u
          · rw [if_pos hu]
            exact (Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0) fun _ => (calls_showNonce (c := c) ℓ y.2 _ n _ _ _).map).mono
              (Nat.zero_le _)
          · rw [if_neg hu]
            exact (Prog.Calls.bind (calls_others m d _ _ (hy _ ‹_›) _ _).2 fun _ => Prog.Calls.bind (below rfl) fun _ =>
              Prog.Calls.bind (a := 0) (b := 0) (cpure _ 0) fun _ => (calls_showNonce (c := c) ℓ y.2 _ n _ _ _).map).mono (by omega)
        · trivial
    · trivial
  | answer ℓ n ops =>
    unfold coreHost
    refine Prog.Calls.bind_le (calls_generic m hI a hx d) (fun y => ?_) (b := kM)
      (by unfold coreCost; nlinarith [Nat.zero_le (kP * P.T)])
    split
    · by_cases hu : ℓ ≠ u
      · rw [if_pos hu]; trivial
      · rw [if_neg hu]; exact Prog.Calls.bind_le (b := 0) (below rfl) (fun _ => trivial) (by omega)
    · trivial
  | corrupt p =>
    unfold coreHost
    exact (Prog.Calls.bind_le (calls_foldlM _ _ (fun d ℓ => calls_showRun a d ℓ) d)
      (fun d' => calls_generic m hI a hx d') (by omega)).mono gen
  | _ => exact (calls_generic m hI a hx d).mono gen
theorem calls_coreFirst (n U u a) : ((coreLayer P I n U u).first a).Calls c (n * (kH * qI)) :=
  Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => Prog.Calls.via
    (fun y => (Prog.Calls.call (o := c) (.inl (.hash y))).mono (by simpa using m.hash y)) hI.1) (fun _ => trivial) le_rfl
/-- The layer's own calls under any such mark, for an adversary with at most `qS` messages. -/
theorem own_core (n U u) {𝒜 : Adversary P I} {qS : ℕ} (h : ∀ i, (𝒜 i).Calls (!·.isOracle) qS) :
    (coreLayer P I n U u).Own Move.isOracle c 𝒜 (n * (kH * qI) + coreCost P.T qI kH kP kM * qS) := by
  intro a
  refine Law.spends_of_calls (calls_coreFirst m hI n U u a).law (Nat.le_add_right _ _) fun y j l =>
    Hop.Pass.mine_mono (mine_of (L := coreLayer P I n U u) (fun _ => 0) (fun _ => True) (w₁ := 0) (N := qS)
      (fun x s hx => Hop.spends_of (calls_coreHost m hI U u s.1 hx s.2).map.law
        (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
      (fun _ _ _ _ => trivial) (Hop.leaves_true _) (h y.1).law (by simp)) (by omega)
omit m hI
theorem leaves_toCore (n U u) {𝒜 : Adversary P I} {w : ℕ} (h : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) (a) :
    Leaves (fun r => r.2.length ≤ w) (toCore P I n U u 𝒜 a) :=
  leaves_aside _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (leaves_out (h _) _ _) fun _ h => h)
theorem coreRules : CoreRules := by
  intro P I n qS U w qI 𝒜 v giv hv u
  refine ⟨?_, leaves_toCore n U u fun i => (giv.2 i).2.2⟩
  rw [toCore_eq]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (coreLayer P I n U u) _ _ _ (profile_core n U u) ⟨((0, 0), Desk.start P I [])⟩ 𝒜 v _
    (fun a => Hop.Pass.spends_up (own_core lowMarks_H giv.1 n U u (fun i => (giv.2 i).1) a) ?_ fun _ _ _ e l =>
      Hop.Pass.mine_mono e (by omega)) hv
  unfold own coreCost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le ((w + P.T) * (12 + qI))]
theorem counts : Counts := by
  intro P I n q qS U w qI 𝒜 hI hA u
  refine ⟨fun a => calls_aside _ ?_, leaves_toCore n U u fun i => (hA i).2.2.2⟩
  refine Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1)
    (fun ks => Prog.Calls.bind (b := 0) (Prog.Calls.serve_two (k := 1) (k' := coreCost P.T qI 1 0 0) (fun x d => ?_) (hA _).1
      (hA _).2.1 _) fun _ => trivial) ?_
  · split_ifs with h
    · cases x with
      | point x => rw [coreHost_point]; exact ((calls_answerG lowMarks_H d x).mono (by split_ifs <;> simp)).map
      | _ => cases h
    · exact calls_coreHost lowMarks_H hI U u a h d
  · unfold calls coreCost
    nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le ((w + P.T) * (12 + qI))]
end Nilas.Steps
