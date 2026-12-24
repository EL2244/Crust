import Refine.Glaze.Proof.Untailed.Ends
/-! # Tapes of n bytes at the first length -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Filter
variable {Y : Setup} (K : Funs Y) (A : Reader Y)

def afterCommit (s : Hosted Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) : Option (Except Abort Bytes × Signer) → Option (Except Abort Bytes) × Hosted Y
  | some (y, σ) => (some y, { s with signers := update s.signers i (update (s.signers i) S σ) })
  | none => (none, { s with broke := true })
/-- The step of Commit on the streams c. -/
def commitOn (h : Spot → Flow) (g : Y.Tables) (d : Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (σ : Signer)
    (m : Bytes) (seed : B32) (c : Bytes → Flow) : Option (Except Abort Bytes × Signer) :=
  let X := (K.over h).X g 0
  σ.step (withCommit { programsFor X d i S fun _ => 0 with H := X.H } c) (Y.numbers X d.1) (keyFor X d i S) (.commit m (str seed))
/-- hostBytes, where a Commit reads n bytes of the table and draws the rest. -/
def hostCut (n : ℕ) (h : Spot → Flow) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) :
    (y : Asked Y) → Hosted Y → PMF (Shown₆ Y y × Hosted Y)
  | .inr (.send i S (.commit m)), s => if ¬ HasSigner i S then .pure (none, s) else (Common.unif B32).bind fun seed =>
    (overTail fun f => commitOn K h g (dealt i) i S (s.signers i S) m seed fun y j => if n ≤ j then f j else h ("glaze/commit", y) j).map
      (afterCommit s i S)
  | y, s => hostBytes K h g dealt y s
def winsCut (n : ℕ) (t : (Spot → Flow) × Y.Tables) : ENNReal := ((fixed t.2 Y.S.setup).bind fun d =>
  (lawWith (hostCut K n t.1 t.2 fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins t.2 d.1.1 z.1 z.2) True

theorem over_commit (X : Outer) (h : Spot → Flow) (y : Bytes) : (X.over h).H "glaze/commit" y = h ("glaze/commit", y) := by
  rfl
def Asked.Commits : Asked Y → Prop | .inr (.send _ _ (.commit _)) => True | _ => False
theorem cut_other {y : Asked Y} (c : ¬ y.Commits) (n h g dealt s) : hostCut K n h g dealt y s = hostBytes K h g dealt y s := by
  unfold hostCut; split
  exacts [(c trivial).elim, rfl]
theorem whole_other {y : Asked Y} (c : ¬ y.Commits) (h g dealt s) : hostWhole K h g dealt y s = hostBytes K h g dealt y s := by
  unfold hostWhole; split
  exacts [(c trivial).elim, rfl]
theorem Asked.Commits.form {y : Asked Y} (c : y.Commits) : ∃ i S m, y = .inr (.send i S (.commit m)) := by
  unfold Asked.Commits at c; split at c
  exacts [⟨_, _, _, rfl⟩, c.elim]
theorem reach_host (row : Y.ρ ∈ rows) {h} (e : AllEnd Y h) (g dealt y s) : Reach (hostCut K · h g dealt y s) (hostWhole K h g dealt y s) := by
  by_cases c : y.Commits
  swap
  · exact .late (.of_forall fun n => by rw [cut_other K c, whole_other K c])
  obtain ⟨i, S, m, rfl⟩ := c.form
  simp only [hostCut, hostWhole]
  split
  · exact .late (.of_forall fun _ => rfl)
  refine (Reach.late (P := fun _ => Common.unif B32) (.of_forall fun _ => rfl)).bind fun seed => .late ?_
  let X := (K.over h).X g 0
  let O : Outside := { programsFor X (dealt i) i S fun _ => 0 with H := X.H }
  obtain ⟨j, hj⟩ := commit_near (O := O) (Γ := Y.numbers X (dealt i).1) (κ := keyFor X (dealt i) i S) row (x := Y.Δ.rest (dealt i).2.2.key S i)
    (a := (dealt i).1.1.2) (by simp only [O, programsFor]) (by simp only [O, programsFor, restAt, matrixAt]) (c := fun y => h ("glaze/commit", y))
    (fun y v => e y _ _ v) (s.signers i S) m (str seed)
  have o : withCommit O (fun y => h ("glaze/commit", y)) = O := by
    have : (fun l y => if l = "glaze/commit" then h ("glaze/commit", y) else O.H l y) = O.H := funext fun l => funext fun y => by
      split
      · rename_i c; rw [c]; exact (over_commit (K.X g 0) h y).symm
      · rfl
    unfold withCommit; rw [this]
  refine (eventually_ge_atTop j).mono fun n hn => ?_
  have one (f : Flow) : commitOn K h g (dealt i) i S (s.signers i S) m seed (fun y j => if n ≤ j then f j else h ("glaze/commit", y) j) =
      (s.signers i S).step O (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S) (.commit m (str seed)) := by
    rw [commitOn, hj _ fun y k hk => if_neg (by omega), o]
  rw [overTail_const one, PMF.pure_map, Function.comp_apply]
  generalize (s.signers i S).step O _ _ _ = w
  rcases w with _ | ⟨_, _⟩ <;> rfl
theorem whole_le (row : Y.ρ ∈ rows) {t : (Spot → Flow) × Y.Tables} (e : AllEnd Y t.1) : winsWhole K A t ≤ liminf (winsCut K A · t) atTop := by
  unfold winsWhole winsCut
  refine Reach.at (Reach.bind (.late (.of_forall fun _ => rfl)) fun d => ?_) True
  exact (Reach.run (reach_host K row e _ _) _ _).bind (f := fun _ z => .pure (Wins t.2 d.1.1 z.1 z.2)) fun _ => .late (.of_forall fun _ => rfl)

/-! ## The longer game is the cut game -/
variable (n : ℕ)
def Hosted.longer (s : Hosted Y) : Hosted (Y.longer n) := ⟨s.signers, s.ideal, s.asked, s.answered, s.approved, s.broke⟩
def cutAll (g : (Y.longer n).Tables) : Y.Tables := fun z => cutTo n z (g z)
theorem prog_form (X : Outer) (d i S f) : programsFor (Y := Y.longer n) X d i S f =
    withCommit { programsFor (Y := Y) X d i S fun _ => 0 with H := X.H } fun y j => if n ≤ j then f j else X.H "glaze/commit" y j := by
  simp only [programsFor, withCommit]
  congr 1
  funext l y j
  by_cases c : l = "glaze/commit" <;> simp [c]
variable {K n} {K' : Funs (Y.longer n)}
theorem run_longer (c : OnCut K n K') (h g) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) (nc : ¬ (x matches .commit _)) (seed B σ) (s : Hosted Y) :
    runsTold (K'.over h) g dealt i S x seed B σ (s.longer n) =
      (runsTold (K.over h) (cutAll n g) dealt i S x seed B σ s).map fun r => (r.1, r.2.longer n) := by
  have X : (K'.over h).X g B = (K.over h).X (cutAll n g) B := c.2 h g B
  have p (X : Outer) : programsFor (Y := Y) X (dealt i) i S (fun _ => 0) = _ := prog_form (Y := Y) Y.L X (dealt i) i S fun _ => 0
  have e (X : Outer) : σ.step (programsFor (Y := Y.longer n) X (dealt i) i S fun _ => 0) ((Y.longer n).numbers X (dealt i).1)
      (keyFor (Y := Y.longer n) X (dealt i) i S) (x.call (str seed)) =
      σ.step (programsFor X (dealt i) i S fun _ => 0) (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S) (x.call (str seed)) := by
    rw [prog_form (Y := Y) n, step_other _ _ _ _ _ _ nc]
    exact ((congrArg (σ.step · (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S) (x.call (str seed))) (p X)).trans (step_other _ _ _ _ _ _ nc _)).symm
  unfold runsTold
  dsimp only
  rw [if_neg (by cases x <;> first | exact Bool.false_ne_true | exact nc), if_neg (by cases x <;> first | exact Bool.false_ne_true | exact nc),
    PMF.pure_map, PMF.pure_map, PMF.pure_map, X, e]
  refine congrArg PMF.pure ?_
  generalize σ.step _ (Y.numbers _ _) (keyFor (Y := Y) _ _ _ _) _ = w
  rcases w with _ | ⟨_, _⟩ <;> rfl
theorem host_longer (l : Y.L ≤ n) (c : OnCut K n K') (h g) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (y s) : (hostBytes K' h g dealt (y.longer n) (s.longer n)).map (fun r => (y.back n r.1, r.2)) =
    (hostCut K n h (cutAll n g) dealt y s).map fun r => (r.1, r.2.longer n) := by
  have X : (K'.over h).X g = (K.over h).X (cutAll n g) := funext (c.2 h g)
  rcases y with (z | y) | ⟨i, S, x⟩ | ⟨a, x⟩
  · rw [cut_other K (by exact False.elim), hostBytes, PMF.pure_map]
    exact PMF.pure_map _ _
  · rw [cut_other K (by exact False.elim), hostBytes, PMF.pure_map]
    refine (PMF.pure_map _ _).trans ?_
    exact congrArg (fun x : Fin Y.L → Fin 256 => PMF.pure (x, s.longer n)) (funext fun j => dif_pos (j.isLt.trans_le l))
  swap
  · refine (PMF.map_id _).trans ?_
    show host (K'.over h) g dealt (.inr (.coins a x)) (s.longer n) = (host (K.over h) (cutAll n g) dealt (.inr (.coins a x)) s).map _
    rw [host, host]
    split
    · rw [PMF.map_comp]; rfl
    · rw [PMF.pure_map]
  refine (PMF.map_id _).trans ?_
  show hostTold (K'.over h) g dealt (.inr (.send i S x)) (s.longer n) = _
  have run := run_longer c h g dealt i S
  have hs : HasSigner (Y := Y.longer n) i S = HasSigner i S := rfl
  have pure (s : Hosted Y) : (PMF.pure (none, s.longer n) : PMF (Option (Except Abort Bytes) × Hosted (Y.longer n))) =
      (PMF.pure (none, s)).map fun r => (r.1, r.2.longer n) := by rw [PMF.pure_map]
  cases x
  case commit m =>
    simp only [hostCut, hostTold, hs]
    split
    · exact pure s
    rw [PMF.map_bind]
    refine congrArg _ (funext fun seed => ?_)
    unfold runsTold
    dsimp only
    rw [if_pos rfl, PMF.map_comp, X]
    refine congrArg₂ PMF.map (funext fun w => by rcases w with _ | ⟨_, _⟩ <;> rfl) (congrArg overTail (funext fun f => ?_))
    rw [prog_form (Y := Y) n, commitOn, show ((K.over h).X (cutAll n g) 0).H "glaze/commit" = _ from funext (over_commit (K.X (reread h (cutAll n g)) 0) h)]
    rfl
  all_goals
    rw [cut_other K (by exact False.elim), hostBytes, hostTold, hostTold, hs, apply_ite (PMF.map _), PMF.map_bind]
    refine ite_congr rfl (fun _ => pure s) fun _ => congrArg _ (funext fun seed => ?_)
    dsimp only
  case start m _ =>
    rw [show opening₁ (Y := Y.longer n) S m = opening₁ S m from rfl]
    split
    · rw [apply_ite (PMF.map _), PMF.map_bind]
      refine ite_congr rfl (fun _ => congrArg _ (funext fun r => ?_)) fun _ => pure s
      rw [X]
      exact run (.start m) Bool.false_ne_true seed _ _ { s with ideal := r.2, asked := _ }
    · exact run _ (by exact Bool.false_ne_true) ..
  case answer m _ =>
    rw [apply_ite (PMF.map _)]
    exact ite_congr rfl (fun _ => run _ (by exact Bool.false_ne_true) ..) fun _ => pure s
  case reveal m M _ => exact run (.reveal m M) Bool.false_ne_true seed _ _ { s with approved := _ }
  all_goals exact run _ (by exact Bool.false_ne_true) ..

end Refine.Glaze.Play
