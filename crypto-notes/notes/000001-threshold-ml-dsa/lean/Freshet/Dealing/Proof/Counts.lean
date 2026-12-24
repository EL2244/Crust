import Freshet.Dealing.Statement.Joined
import Freshet.Dealing.Proof.CountsQuiet
import Freshet.Dealing.Proof.Bare
/-! # What the reduction asks of the views game

The proofs of `Counts` and `PlayingDraws`. The count of the first layer goes move by move of the adversary, for any mark `o`
of the views game's moves with at most `eH` for a call of `H`, `eG` for a call of `G`, `eV` for a vote and `eE` for an entry, and
none for the other moves of the dealing (`Mark`). A call of the adversary costs at most `eH + eG`: the first layer passes it on
once, or answers it from its own table. A notarize vote costs `2 eG + eV` (the block's digest and multipliers), a finalize
vote `4 eH + 2 eG + eV` (the digest, the salt, `μ` and the challenge), a request for a table `eH + eG + K eE`, and any other
request `eH + eG`. A signature and an identity key cost what their calls of `H` cost. The second layer passes each move on
once, and calls `G` once more after an entry. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count

variable {G : Setting}

/-- A mark of the views game's moves: at most `eH` for a call of `H`, `eG` for a call of `G`, `eV` for a vote and `eE` for an
entry, and no other move. -/
structure Mark (o : VMove G → Bool) (eH eG eV eE : ℕ) : Prop where
  hash : ∀ x, (o (.hash x)).toNat ≤ eH
  oracle : ∀ z, (o (.oracle z)).toNat ≤ eG
  notarize : ∀ i v M, (o (.notarize i v M)).toNat ≤ eV
  finalize : ∀ i v M φ listed chks, (o (.finalize i v M φ listed chks)).toNat ≤ eV
  entry : ∀ i j extra ents, (o (.entry i j extra ents)).toNat ≤ eE
  loud : ∀ m, o m → loud m

section
variable {σ : Fin G.U} {o : VMove G → Bool} {eH eG eV eE : ℕ} (hm : Mark o eH eG eV eE)
include hm

theorem ask_h (x : Bytes) : Moves o (ask (.h x) : SM G Out) eH := (liftV_le _).mono (hm.hash x)
theorem ask_g (z : Views.GIn G.views) : Moves o (ask (.g z) : SM G z.Ans) eG := (liftV_le _).mono (hm.oracle z)
/-- A call of an oracle of the preparation: one call of `H` or `G` that is passed on, or none. -/
theorem ask_le (z : Point G) : Moves o (ask z) ((eH + eG) * z.passed.toNat) := by
  cases z
  case h x => exact (ask_h hm x).mono (by simp [Point.passed])
  case g z => exact (ask_g hm z).mono (by simp [Point.passed])
  all_goals exact (ask_q _ rfl).quiet hm.loud _
theorem runO_le {α : Type} (p : O G α) {m : ℕ} (hp : p.Calls Point.passed m) : Moves o (runO p) ((eH + eG) * m) :=
  ⟨fun sm => Prog.Calls.serve (fun z s => (ask_le hm z).out s) hp sm⟩
/-- A step of the preparation's game that is not a vote, run by the reduction: one call at most. -/
theorem runAct_le (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (x : Ask G) (hx : x.isVote = false) :
    Moves o (runAct a κ l x) (eH + eG) := by
  have ho := hm.loud
  unfold runAct
  exact Moves.bind0 ((syncV_q _).quiet ho _) fun _ => Moves.bind0 (getL_q.quiet ho _) fun st =>
    Moves.bindL ((runO_le hm _ (act_passed st.s κ l a x hx)).mono (by simp)) fun _ =>
      Moves.bind0 ((modifyL_q _).quiet ho _) fun _ => Moves.pure ..

/-- After a table is formed: one entry for each key. -/
theorem afterTable_le (κ : Fin G.U) (l : Party G) (ex : Bytes) : Moves o (afterTable κ l ex) (G.K * eE) := by
  have ho := hm.loud
  unfold afterTable
  refine Moves.bind0 (getL_q.quiet ho _) fun _ => ?_
  dsimp only
  split
  · exact Moves.bind0 ((ask_q _ rfl).quiet ho _) fun _ => (Moves.forN fun _ =>
      Moves.bindL ((liftV_le _).mono (hm.entry ..)) fun _ => Moves.pure ..).mono (by simp)
  · exact Moves.pure ..

/-- A notarize vote: the block's digest and multipliers, and the vote. -/
theorem simNotarize_le (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) :
    Moves o (simNotarize κ l v M) (2 * eG + eV) := by
  have ho := hm.loud
  unfold simNotarize
  refine Moves.bind0 ((ensureSessionV_q _).quiet ho _) fun _ => Moves.bind0 ((syncV_q _).quiet ho _) fun _ =>
    Moves.bind0 (getL_q.quiet ho _) fun st => ?_
  dsimp only
  split
  · split
    · refine Moves.mono (a := eV + (eG + eG)) (Moves.bind ((liftV_le _).mono (hm.notarize ..)) fun rep => ?_) (by omega)
      split
      · exact Moves.bind (ask_g hm _) fun _ => Moves.bindL (ask_g hm _) fun _ => by
          refine Moves.quiet (o' := loud) ?_ ho _
          repeat' first
            | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _
            | with_reducible exact Moves.set .. | with_reducible exact Moves.modify ..
            | with_reducible exact Moves.sample .. | with_reducible exact getL_q | with_reducible exact modifyL_q _
            | with_reducible exact draw_q _ | with_reducible exact ownRead_q _ | with_reducible exact ownWrite_q ..
            | with_reducible exact hidV_q _ | exact liftV_deal _ rfl | exact ask_q _ rfl
            | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
            | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM | with_reducible apply Moves.ite
            | with_reducible apply Moves.dite | intro _ | split | dsimp only
      · exact Moves.pure ..
    · exact Moves.pure ..
  · exact Moves.pure ..
/-- A finalize vote: the block's digest, the salt, `μ`, the challenge and the vote. -/
theorem simFinalize_le (a : Rho × Mat) (l : Party G) (v : Fin G.V) (M : Bytes) (φ : Row G)
    (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256) :
    Moves o (simFinalize a σ l v M φ listed chks) (4 * eH + 2 * eG + eV) := by
  have ho := hm.loud
  unfold simFinalize
  refine Moves.bind0 ((ensureSessionV_q _).quiet ho _) fun _ => Moves.bind0 ((ensureTabled_q ..).quiet ho _) fun _ =>
    Moves.bind0 ((syncV_q _).quiet ho _) fun _ => Moves.bind0 (Moves.get _) fun sm => ?_
  dsimp only
  split
  · split
    · exact Moves.pure ..
    · split
      · refine Moves.mono (a := eV + (eG + (eG + (2 * eH + (2 * eH + 0)))))
          (Moves.bind ((liftV_le _).mono (hm.finalize ..)) fun rep => ?_) (by omega)
        split
        · exact Moves.bind (ask_g hm _) fun _ => Moves.bind (ask_g hm _) fun _ =>
            Moves.bind (Moves.digest (fun x => ask_h hm x) _ _) fun _ =>
            Moves.bind (Moves.challengeOf (fun x => ask_h hm x) _ _) fun _ => by
              refine Moves.quiet (o' := loud) ?_ ho _
              repeat' first
                | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _
                | with_reducible exact Moves.set .. | with_reducible exact Moves.modify ..
                | with_reducible exact Moves.sample .. | with_reducible exact getL_q
                | with_reducible exact modifyL_q _ | with_reducible exact draw_q _
                | with_reducible exact ownRead_q _ | with_reducible exact ownWrite_q ..
                | with_reducible exact hidV_q _ | exact liftV_deal _ rfl | exact ask_q _ rfl
                | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
                | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM
                | with_reducible apply Moves.mapM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
                | intro _ | split | dsimp only
        · exact Moves.pure ..
      · exact Moves.pure ..
  · exact Moves.pure ..

/-- **A request to an honest process** makes at most `4 eH + 2 eG + eV + K eE` counted moves. A request that is neither a vote
nor one for a table makes those of one step of the preparation's game at most, and its other steps make none; the proof
finds that step on each path. -/
theorem simAct_le (a : Rho × Mat) (l : Party G) (x : Ask G) :
    Moves o (simAct a σ l x) (4 * eH + 2 * eG + eV + G.K * eE) := by
  have ho := hm.loud
  have hE := afterTable_le hm σ l
  generalize G.K * eE = E at hE ⊢
  cases x
  case notarize v M => exact (simNotarize_le hm σ l v M).mono (by omega)
  case finalize v M φ listed chks => exact (simFinalize_le hm a l v M φ listed chks).mono (by omega)
  case table entries ex =>
    unfold simAct
    exact Moves.bind0 ((ensureSessionV_q _).quiet ho _) fun _ => Moves.bind0 ((ensureTabled_q ..).quiet ho _) fun _ =>
      Moves.bind0 (getL_q.quiet ho _) fun _ => ((runAct_le hm _ _ _ _ rfl).bind fun _ =>
        Moves.ite (Moves.pure ..) (Moves.bindL (hE ex) fun _ => Moves.pure ..)).mono (by omega)
  all_goals
    unfold simAct; dsimp only
    repeat' first
      | (refine Moves.quiet (o' := loud) ?_ ho _; (repeat' first
            | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _
            | with_reducible exact Moves.set .. | with_reducible exact Moves.modify ..
            | with_reducible exact Moves.sample .. | with_reducible exact getL_q | with_reducible exact modifyL_q _
            | with_reducible exact draw_q _ | with_reducible exact ownRead_q _ | with_reducible exact ownWrite_q ..
            | with_reducible exact hidV_q _ | with_reducible exact ensureSessionV_q _
            | with_reducible exact ensureKeyed_q .. | with_reducible exact ensureTabled_q ..
            | with_reducible exact drawSentV_q .. | with_reducible exact showSpareV_q ..
            | with_reducible exact ensureMasterV_q ..
            | with_reducible exact syncV_q _ | exact liftV_deal _ rfl | exact ask_q _ rfl
            | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
            | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM | with_reducible apply Moves.ite
            | with_reducible apply Moves.dite | intro _ | split | dsimp only); done)
      | exact (runAct_le hm _ _ _ _ rfl).mono (by omega)
      | (refine Moves.bind0 ?_ ?_; focus (refine Moves.quiet (o' := loud) ?_ ho _; (repeat' first
            | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _
            | with_reducible exact Moves.set .. | with_reducible exact Moves.modify ..
            | with_reducible exact Moves.sample .. | with_reducible exact getL_q | with_reducible exact modifyL_q _
            | with_reducible exact draw_q _ | with_reducible exact ownRead_q _ | with_reducible exact ownWrite_q ..
            | with_reducible exact hidV_q _ | with_reducible exact ensureSessionV_q _
            | with_reducible exact ensureKeyed_q .. | with_reducible exact ensureTabled_q ..
            | with_reducible exact drawSentV_q .. | with_reducible exact showSpareV_q ..
            | with_reducible exact ensureMasterV_q ..
            | with_reducible exact syncV_q _ | exact liftV_deal _ rfl | exact ask_q _ rfl
            | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
            | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM | with_reducible apply Moves.ite
            | with_reducible apply Moves.dite | intro _ | split | dsimp only); done))
      | intro _
      | split

/-- **A move of the adversary**: a call costs at most `eH + eG`, any other move `s + 4 eH + 2 eG + eV + K eE`, where `s` bounds
the cost of a signature. -/
theorem simHost_le (a : Rho × Mat) (sk : Party G → G.Γ.SK) {s : ℕ}
    (hs : ∀ i m, ((G.Γ.sign (sk i) m).via fun x => (vcall (.hash x) : VP G Out)).Calls o s) (x : Move G) (sm : Sim G) :
    (simHost a sk x sm).Calls o (if x.isHash then eH + eG else s + (4 * eH + 2 * eG + eV + G.K * eE)) := by
  have ho := hm.loud
  cases x with
  | call z =>
    have hz : (simHost a sk (.call z) sm).Calls o (eH + eG) := by
      simp only [simHost]
      split
      · exact Prog.Calls.pure _ _
      · split
        · exact Prog.Calls.map (((ask_q _ rfl).quiet ho _).out sm)
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.map (((ask_le hm _).mono (by simpa using Nat.mul_le_mul_left (eH + eG) (Bool.toNat_le _))).out sm)
    exact hz.mono (by split <;> omega)
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [simHost, Move.isHash, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Prog.Calls.pure _ _
    · exact ((simAct_le hm a l x).out sm).mono (by omega)
  | sign i m =>
    simp only [simHost, Move.isHash, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Prog.Calls.map ((hs i m).mono (by omega))
    · exact Prog.Calls.pure _ _

/-- **The first layer** makes at most `N s` counted moves for the identity keys, `eH + eG` for each call of the adversary and
`s + 4 eH + 2 eG + eV + K eE` for each of its other moves, where `s` bounds the cost of a key and of a signature. -/
theorem playing_le {s : ℕ} (hk : (G.Γ.keygen.via fun x => (vcall (.hash x) : VP G Out)).Calls o s)
    (hs : ∀ k m, ((G.Γ.sign k m).via fun x => (vcall (.hash x) : VP G Out)).Calls o s) (𝒜 : Adversary G) {qh qm : ℕ}
    (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh) (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (a : Rho × Mat) :
    (playing 𝒜 a).Calls o (G.N * s + ((eH + eG) * qh + (s + (4 * eH + 2 * eG + eV + G.K * eE)) * qm)) := by
  unfold playing
  refine Prog.Calls.bind (Prog.Calls.each fun _ => hk) fun k => ?_
  exact Prog.Calls.bind_le (Prog.Calls.serve_two (fun x s => simHost_le hm a _ (fun i m => hs _ m) x s) (h1 _) (h2 _) _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
end

/-- Code on `H` alone makes no move that a mark counts, if the mark leaves out the calls of `H`. -/
theorem hashes_none {α : Type} {o : VMove G → Bool} (h : ∀ x, o (.hash x) = false) (p : P α) :
    (p.via fun x => (vcall (.hash x) : VP G Out)).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun x => Prog.Calls.call_zero (h x) _) (Prog.Calls.none _ 0)
/-- The count of the first layer for such a mark. -/
theorem playing_off {o : VMove G → Bool} {eG eV eE : ℕ} (hm : Mark o 0 eG eV eE) (𝒜 : Adversary G) {qh qm : ℕ}
    (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh) (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (a : Rho × Mat) :
    (playing 𝒜 a).Calls o (eG * qh + (2 * eG + eV + G.K * eE) * qm) := by
  have h : ∀ x, o (.hash x) = false := fun x => by simpa using hm.hash x
  exact (playing_le hm (hashes_none h _) (fun _ _ => hashes_none h _) 𝒜 h1 h2 a).mono (le_of_eq (by ring))

/-- **The second layer** passes each move on once, a call of `G` as a call of `G`, and calls `G` once more after an entry. -/
theorem behind_le {o o' : VMove G → Bool} (same : ∀ m, o m → o' m) (oracle : ∀ z z', o (.oracle z) → o' (.oracle z'))
    (entry : ∀ i j extra ents z, (o (.entry i j extra ents)).toNat + (o (.oracle z)).toNat ≤ (o' (.entry i j extra ents)).toNat)
    {𝔅 : Views.Adversary G.views} {a : Rho × Mat} {n : ℕ} (h : (𝔅 a).Calls o' n) : (behind 𝔅 a).Calls o n := by
  have le : ∀ {b b' : Bool}, (b → b') → b.toNat ≤ 1 * b'.toNat := fun {b b'} e => by cases b <;> cases b' <;> simp_all
  have pass : ∀ (m : VMove G) (names : Bytes → ℕ), ((·, names) <$> vcall m).Calls o (1 * (o' m).toNat) := fun m _ =>
    Prog.Calls.map ((Prog.Calls.call m).mono (le (same m)))
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun m names => ?_) h _).mono (by omega))
  cases m
  case oracle z =>
    cases z
    case table extra ents => exact Prog.Calls.map ((Prog.Calls.call _).mono (le (same _)))
    case digest x => exact Prog.Calls.map ((Prog.Calls.call _).mono (le (oracle _ _)))
    all_goals exact pass _ _
  case entry i j extra ents =>
    refine Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.call _) (fun r => ?_)
      ((entry i j extra ents (.table extra ents)).trans (Nat.one_mul _).ge)) (Prog.Calls.pure _ _)
    exact Prog.Calls.ite (Prog.Calls.map (Prog.Calls.map (Prog.Calls.call _))) (Prog.Calls.pure _ _)
  all_goals exact pass _ _

/-- **What `toViews` asks of the views game.** -/
theorem counts : Counts := fun G w hw 𝒜 qh qm h1 h2 => by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have hash : ∀ {α : Type} {p : P α}, p.Calls (fun _ => true) w →
        (p.via fun x => (vcall (.hash x) : VP G Out)).Calls Views.Move.isH w := fun hp =>
      (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hp).mono (by omega)
    refine behind_le (o' := Views.Move.isH) (fun _ e => e) (fun _ _ e => e) (fun _ _ _ _ _ => le_rfl)
      ((playing_le (eH := 1) (eG := 0) (eV := 0) (eE := 0) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (hash hw.1) (fun k m => hash (hw.2 k m))
        𝒜 h1 h2 a).mono (le_of_eq (by ring)))
    all_goals intros; simp_all [Views.Move.isH, loud]
  · refine behind_le (o' := fun m => m.isG || isEntry m) (fun _ e => by simp [e]) (fun _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
      ((playing_off (eG := 1) (eV := 0) (eE := 1) ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ 𝒜 h1 h2 a).mono (le_of_eq (by ring)))
    rotate_right
    · cases m <;> simp [Views.Move.isG, isEntry, loud]
    all_goals intros; simp [Views.Move.isG, isEntry]
  · refine behind_le (o' := Views.Move.isVote) (fun _ e => e) (fun _ _ e => e) (fun _ _ _ _ _ => le_rfl)
      ((playing_off (eG := 0) (eV := 1) (eE := 0) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ 𝒜 h1 h2 a).mono (le_of_eq (by ring)))
    all_goals intros; simp_all [Views.Move.isVote, loud]
/-- **The moves of the first layer that may draw a digest.** -/
theorem playingDraws : PlayingDraws := fun G 𝒜 qh qm h1 h2 a => by
  refine (playing_off (eG := 1) (eV := 1) (eE := 1) ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ 𝒜 h1 h2 a).mono (le_of_eq (by ring))
  rotate_right
  · cases m <;> simp [drawsDigest, Views.Move.isG, Views.Move.isVote, isEntry, loud]
  all_goals intros; simp [drawsDigest, Views.Move.isG, Views.Move.isVote]
end Freshet.Dealing
