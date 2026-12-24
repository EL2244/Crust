import Refine.RimeOpen.Proof.Model
import Refine.RimeOpen.Statement.Judge
/-! # The model's judge as expressions in the hash -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Rime.Encoding Rime.Open Rime.OpenForm
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) (g : Group (G φ κ)) (j : Fin ℓ.n) (S : SignerSet (G φ κ))

theorem value_mapM {Z ι β δ : Type} {V : Z → Type} (o : (z : Z) → V z) (v : δ) (f : ι → Prog Z V β) :
    ∀ l : List ι, value o v (l.mapM f) = l.map fun x => value o v (f x)
  | [] => rfl
  | x :: l => by simp only [List.mapM_cons, value_bind, value_pure, value_mapM o v f l, List.map_cons]
theorem value_content (c : Blame.Asked ℓ) : value (oracle O) () (Blame.content g S c) = contentAt O g S c.pick c.cms c.sealed c.ctx c.M := by
  simp only [Blame.content, digest, value_bind, value_pure]; rfl
/-- The seed x of nonce k gives its digest, and a good nonce whose high part is w. -/
def AuditOk (tau : Dig) (list : Digests ℓ) (w : Index ℓ → Wrap ℓ.t) (k : Index ℓ) (x : Seed) : Prop :=
  (hs O (.ns g.gid j k x)).1 = (list k).1 ∧ ∃ y ∈ nonceOf (W := φ.world κ) (placeOf ℓ j S.1)
    (xor (hs O (.ns g.gid j k x)).2.1 (hs O (.nonce tau k)).1, xor (hs O (.ns g.gid j k x)).2.2 (hs O (.nonce tau k)).2),
      (encodeHigh (Common.image g.A y)).wrap = w k
/-- The commitments less the pad of the seed sd. -/
def lessPad (sw : Index ℓ → Wrap ℓ.t) (sd : Seed) (k : Index ℓ) : Wrap ℓ.t := sw k - (hs O (.cm g.gid j S sd)).2 k
def RevealOk (tau cm : Dig) (sw : Index ℓ → Wrap ℓ.t) (list : Digests ℓ) (pick : Key) (ct : Dig) (v : Seed × List Seed × B 4627) : Prop :=
  v.2.1.length = 4 ∧ (hs O (.cm g.gid j S v.1)).1 = cm ∧ (∀ k, (unwrap (lessPad O g j S sw v.1 k)).isSome) ∧
    (∃ y ∈ g.vs j, φ.verify y (ascii "rime/open-65/session") (signed g.gid (number (G := G φ κ) j) ct) v.2.2 = true) ∧
    ∀ p ∈ (audited ℓ.K pick).zip v.2.1, AuditOk O g j S tau list (lessPad O g j S sw v.1) p.1 p.2
/-- The residue of a response z to the pick x, for the commitment w. -/
def resOf (w : Wrap ℓ.t) (x : Pick) (z : Vec 5 ℤ) : Vec 6 ℤ :=
  centred (g.A.app (modq z) - scale x.c (rowImage g j S) - decodeHigh ((unwrap w).getD 0))
def Excused (list : Digests ℓ) (ct : Dig) (k : Index ℓ) (cs : Seed) : Prop :=
  (hs O (.cs g.gid j k cs)).1 = (list k).2 ∧ (placeOf ℓ j S.1).Phi ≤ Rime.le (xor (hs O (.cs g.gid j k cs)).2 (hs O (.floor ct j k)))
/-- The test on the outcome of nonce k under its pick. -/
def AttemptOk (list : Digests ℓ) (ct : Dig) (w : Index ℓ → Wrap ℓ.t) (k : Index ℓ) : Option Pick → Outcome → Prop
  | none, y => y = .idle
  | some _, .idle => False
  | some x, .answer z => short (placeOf ℓ j S.1) z (resOf g j S (w k) x z) = true
  | some _, .excuse cs => Excused O g j S list ct k cs
  | some _, .mark => True
def answerAt (w : Wrap ℓ.t) : Option Pick → Outcome → Option (Challenge × Vec 5 ℤ × Vec 6 ℤ)
  | some x, .answer z => some (x.c, z, resOf g j S w x z)
  | _, _ => none
def SignOk (list : Digests ℓ) (ct : Dig) (pick : Key) (w : Index ℓ → Wrap ℓ.t) (p : Fin ℓ.K → Option Pick) (v : Fin ℓ.K → Outcome) : Prop :=
  (∀ m, AttemptOk O g j S list ct w (live ℓ.K pick m) (p m) (v m)) ∧
    sumTest (placeOf ℓ j S.1) ((List.finRange ℓ.K).filterMap fun m => answerAt g j S (w (live ℓ.K pick m)) (p m) (v m)) = true

theorem judge_commit (u salt S' b) (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) :
    value (oracle O) () (Blame.judge none g j (.commit u salt S') b (.commit v)) ↔ hs O (.handle v.2.2.1) = u := by
  simp only [Blame.judge, Blame.Holds, value_bind, value_pure, reduceCtorEq, false_or]; rfl
theorem judge_reveal (u' pick cms sealed ctx M u salt cm sw list) (c : Blame.Asked ℓ) (sd) (v : Seed × List Seed × B 4627) :
    value (oracle O) () (Blame.judge none g j (.reveal u' pick cms sealed ctx M) (some ⟨u, salt, S, some (cm, sw, list), some c, sd⟩) (.reveal v)) ↔
      RevealOk O g j S (hs O (.tau g.gid j u salt S)) cm sw list c.pick (contentAt O g S c.pick c.cms c.sealed c.ctx c.M).ct v := by
  obtain ⟨x, ns, sig⟩ := v
  simp only [Blame.judge, Blame.Holds, value_bind, value_pure, reduceCtorEq, false_or, value_content, value_mapM, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl
theorem sum_members (c : Content ℓ) (sd : Fin ℓ.n → Seed) :
    (∑ k, (if k ∈ S.1 then hs O (.cm g.gid k S (sd k)) else (c.cms k, 0)).2) = ∑ k ∈ S.1, (hs O (.cm g.gid k S (sd k))).2 := by
  simp only [apply_ite Prod.snd, Finset.sum_ite_mem, Finset.univ_inter]
theorem value_picks (c : Content ℓ) (sd : Fin ℓ.n → Seed) :
    value (oracle O) () (picks g Blame.stock c (∑ k ∈ S.1, (hs O (.cm g.gid k S (sd k))).2)) = pickAt O g S c sd := by
  simp only [picks, value_each, value_steer]; rfl
theorem judge_sign (hj : j ∈ S.1) (u' sd sig u salt cm sw list) (c : Blame.Asked ℓ) (sd') (v : Fin ℓ.K → Outcome) :
    value (oracle O) () (Blame.judge none g j (.sign u' sd sig) (some ⟨u, salt, S, some (cm, sw, list), some c, sd'⟩) (.sign v)) ↔
      SignOk O g j S list (contentAt O g S c.pick c.cms c.sealed c.ctx c.M).ct c.pick (lessPad O g j S sw (sd j))
        (pickAt O g S (contentAt O g S c.pick c.cms c.sealed c.ctx c.M) sd) v := by
  have e (c' : Content ℓ) (k) : value (oracle O) () (if k ∈ S.1 then Blame.hash (.cm g.gid k S (sd k)) else pure (c'.cms k, 0)) =
      if k ∈ S.1 then hs O (.cm g.gid k S (sd k)) else (c'.cms k, 0) := by rw [value_ite]; rfl
  rw [Blame.judge, value_bind, value_content]
  generalize hc : contentAt O g S c.pick c.cms c.sealed c.ctx c.M = c'
  rw [show c.pick = c'.pick by rw [← hc]; rfl]
  simp only [Blame.Holds, value_bind, value_pure, reduceCtorEq, false_or, value_each, e, if_pos hj]
  erw [sum_members, value_picks]
  refine and_congr (forall_congr' fun m => ?_) (Eq.congr_left (congrArg _ (List.filterMap_congr fun m _ => ?_)))
  all_goals cases pickAt O g S c' sd m <;> cases v m <;> first | exact Iff.rfl | rfl
end Rime.Tie.OpenTie
