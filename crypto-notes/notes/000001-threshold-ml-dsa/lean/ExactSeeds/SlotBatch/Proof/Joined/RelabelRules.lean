import ExactSeeds.SlotBatch.Proof.Joined.RelabelReads
import ExactSeeds.SlotBatch.Statement.Parties
/-! # Only Join makes a party wait on a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine
open Protocol (Local State settle)

variable {Γ : Profile} {G : Engine Γ}

/-- The party waits on no further batch. -/
def Calm (p p' : Local Γ.N) : Prop := ∀ b, p'.joined b = some true → p.joined b = some true
theorem Calm.refl (p : Local Γ.N) : Calm p p := fun _ => id
theorem Calm.trans {p p' p'' : Local Γ.N} (c : Calm p p') (c' : Calm p' p'') : Calm p p'' := fun b e => c b (c' b e)
theorem Calm.of_eq {p p' : Local Γ.N} (e : p'.joined = p.joined) : Calm p p' := fun _ q => e ▸ q
theorem act_joined (p : Local Γ.N) (n x s) : (p.act Γ n x s).joined = p.joined := by
  unfold Local.act
  dsimp only
  split <;> first | rfl | (split_ifs <;> rfl)
/-- The asks of the rules other than names, joins and steps of the ideal engine. -/
def Mild {ρ : Rule} : Protocol.Ask Γ.N ρ → Prop
  | .approve .. | .verdict .. | .start .. | .approved .. | .reply .. | .closeRun .. | .closeAttempt .. | .drop .. | .restart _ => True
  | _ => False

section Memory
variable {ρ : Rule} {Q : Type} {R : Q → Type}
theorem settle_party {τ : Type} (val : Values Q R Γ.N ρ τ) (r : RunReq Γ.N) (st : State Γ.N τ) :
    Leaves (fun st' => st'.party = st.party) (settle Γ ρ val r st) := by
  unfold settle
  generalize r.attempts = l
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons]
    refine leaves_seq.2 (leaves_mono (P := fun st' => st'.party = st.party) ?_ fun st' e => e ▸ ih st')
    split_ifs
    · exact leaves_seq.2 (leaves_all (fun _ => rfl) _)
    · rfl
theorem calm_put (q : Fin Γ.N → Local Γ.N) (i j) {p : Local Γ.N} (c : Calm (q j) p) : Calm (q i) (update q j p i) := by
  by_cases e : i = j
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _
variable (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (st : State Γ.N (Held ρ)) (i : G.H)
theorem memory_calm {x : Protocol.Ask Γ.N ρ} (m : Mild x) :
    Leaves (fun y => Calm (st.party i) (y.2.party i)) (memory ρ C cap hash a s x st) := by
  have settles (r) (t : Prop) {_ : Decidable t} (st' : State Γ.N (Held ρ)) (c : Calm (st.party i) (st'.party i)) :
      Leaves (fun y : Protocol.Answer ρ × State Γ.N (Held ρ) => Calm (st.party i) (y.2.party i))
        (if t then (.done, ·) <$> settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ a.2 s) r st' else pure (.done, st')) := by
    split_ifs
    · exact leaves_map.2 (leaves_mono (settle_party _ r st') fun _ e => by simpa only [e] using c)
    · exact c
  cases x with
  | start j r =>
    simp only [memory]
    split
    · refine settles _ _ _ ?_
      exact calm_put _ i j (.of_eq rfl)
    · exact .refl _
  | approved j n =>
    simp only [memory]
    split
    · refine settles _ _ _ ?_
      exact calm_put _ i j (.of_eq rfl)
    · exact .refl _
  | reply j n x =>
    simp only [memory]
    split
    · refine leaves_seq.2 (leaves_all (fun c => ?_) _)
      split
      · exact leaves_seq.2 (leaves_all (fun _ => calm_put _ i j (.of_eq (act_joined ..))) _)
      · exact calm_put _ i j (.of_eq (act_joined ..))
    · exact .refl _
  | approve j msg => exact calm_put _ i j (.of_eq rfl)
  | verdict j b pass =>
    simp only [memory, Protocol.host]
    split
    · split_ifs
      · refine calm_put _ i j fun b' e => ?_
        simp only [Local.verdict, update_apply] at e
        split_ifs at e
        · cases e
        · exact e
      · exact .refl _
    · exact .refl _
  | closeRun j n =>
    simp only [memory, Protocol.host]
    split
    · split_ifs
      exacts [calm_put _ i j (.of_eq rfl), .refl _]
    · exact .refl _
  | closeAttempt j x | drop j k x =>
    simp only [memory, Protocol.host]
    split_ifs
    exacts [calm_put _ i j (.of_eq rfl), .refl _]
  | restart j =>
    refine calm_put _ i j fun b e => ?_
    simp at e
  | _ => exact m.elim
end Memory

section Rules
variable {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) (i : G.H) (reqs : List (BatchReq Γ.N))
  (p : Local Γ.N)
theorem rules_calm {x} (m : Mild x) : Leaves (fun y => Calm p y.2) (rules (J := J) H C a s i reqs x p) :=
  leaves_map.2 (memory_calm C 0 _ a s
    { Protocol.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p } i m)
theorem rules_fold (l : List (Protocol.Ask Γ.N noRule)) (m : ∀ x ∈ l, Mild x) :
    Leaves (Calm p) (l.foldlM (fun m x => Prod.snd <$> rules (J := J) H C a s i reqs x m) p) := by
  induction l generalizing p with
  | nil => exact Calm.refl p
  | cons x l ih =>
    rw [List.foldlM_cons]
    exact leaves_seq.2 (leaves_map.2 (leaves_mono (rules_calm H C a s i reqs p (m x (by simp))) fun y c =>
      leaves_mono (ih y.2 fun z e => m z (by simp [e])) fun _ => c.trans))
theorem rules_verdict {b : ℕ} (pass : Bool) (c : i ∉ C) (w : p.joined b = some true) (l : b < reqs.length) :
    Leaves (fun y => y.2.joined b = some false) (rules (J := J) H C a s i reqs (.verdict i b pass) p) := by
  simp only [rules, memory, Protocol.host, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some]
  rw [if_pos ⟨c, w, fun _ => by simp⟩]
  simp [leaves_pure, Local.verdict]
theorem rules_join (b : ℕ) : Leaves (fun y => (∀ b', y.2.joined b' = some true → b' = b ∨ p.joined b' = some true) ∧
    (y.1 = .done → i ∉ C)) (rules (J := J) H C a s i reqs (.join i b) p) := by
  simp only [rules, memory, Protocol.host, leaves_map]
  split
  · split_ifs with c
    · refine ⟨fun b' e => ?_, fun _ => c.1⟩
      simp only [update_self, update_apply] at e
      split_ifs at e with q
      exacts [.inl q, .inr e]
    · exact ⟨fun _ => .inr, nofun⟩
  · exact ⟨fun _ => .inr, nofun⟩
theorem unused_mild {ρ : Rule} (b r gives) : ∀ x ∈ unused (ρ := ρ) i b r gives, Mild x := by
  intro x e
  simp only [unused, List.mem_append, List.mem_map] at e
  rcases e with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial
end Rules

/-- A property of the state behind the order of acts that each part of a side keeps. -/
theorem front_keeps {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
    (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) {S : G.Side ρ Q R τ} {I : τ → Prop}
    (rules : ∀ x y, Mild x → I y → Leaves (fun r => I r.2) (S.rules x y))
    (macs : ∀ m i u y, I y → Leaves (fun r => I r.2) (S.macs m i u y))
    (admits : ∀ m i u z y, I y → Leaves (fun r => I r.2) (S.admits m i u z y))
    (passes : ∀ m i u z y, I y → Leaves (fun r => I r.2) (S.passes m i u z y))
    (sends : ∀ m i u z y, I y → Leaves (fun r => I r.2) (S.sends m i u z y))
    {Ok} {m : G.Mem ρ} {i : G.H} {x : G.Ask ρ} (p : Plain Ok m i x) {y : τ} (o : I y) :
    Leaves (fun r => I r.2.2) (front up oracle hash pk S (.inr x) (m, y)) := by
  have shut (m j n) {y} (o : I y) : Leaves (fun r => I r.2.2) (closes S m j n y) := leaves_map.2 (rules _ y trivial o)
  have speak (m j n u l) {y} (o : I y) : Leaves (fun r => I r.2.2) (speaks pk S m j n u l y) := leaves_map.2 (sends _ _ _ _ y o)
  have fold (j n) (l : List Reply) (z : Protocol.Answer ρ × τ) (o : I z.2) :
      Leaves (fun r => I r.2) (l.foldlM (fun s z => S.rules (.reply j n z) s.2) z) := by
    induction l generalizing z with
    | nil => exact o
    | cons e l ih => rw [List.foldlM_cons]; exact leaves_seq.2 (leaves_mono (rules _ _ trivial o) ih)
  cases x with
  | plain x =>
    cases x with
    | approve | closeAttempt | drop | closeRun | restart => exact leaves_map.2 (rules _ y trivial o)
    | _ => exact p.elim
  | start j r l =>
    simp only [front]
    split_ifs
    all_goals first | exact o | skip
    all_goals
      refine leaves_seq.2 (leaves_mono (rules (.start j r) y trivial o) fun z o' => ?_)
      split
      swap
      · exact o'
      refine leaves_seq.2 (leaves_all (fun g => ?_) _)
    · exact leaves_map.2 (macs _ _ _ _ o')
    · exact speak _ _ _ _ _ o'
  | approved j n z =>
    simp only [front]
    split
    · refine leaves_seq.2 (leaves_mono (admits _ _ _ _ _ o) fun z o' => ?_)
      split_ifs
      · exact leaves_seq.2 (leaves_mono (rules (.approved j n) _ trivial o') fun _ o'' => speak _ _ _ _ _ o'')
      · exact shut _ _ _ o'
    · exact o
  | reply j n e z =>
    simp only [front]
    split
    · rename_i u q
      have rest (ok : Prop) (x : τ) (o : I x) : Leaves (fun r => I r.2.2) (if ¬ ok then closes S m j n x else do
          let e := u.keep pk.2 e
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g e)
          if u.Stops pk.2 y.2 then closes S m j n x else do
            let ch ← Protocol.challenges Γ hash pk u.req (u.view ++ [u.said pk.2 e])
            let (last, x) ← (u.replies pk.2 e ch).foldlM (fun s z => S.rules (.reply j n z) s.2) (.done, x)
            let v := u.next pk.2 e ch y
            if v.step pk.2 = .stop then pure (.stopped, m.put j n none, x) else speaks pk S m j n v last x) := by
        split_ifs
        · refine leaves_seq.2 (leaves_all (fun y => ?_) _)
          split_ifs
          · exact shut _ _ _ o
          refine leaves_seq.2 (leaves_all (fun ch => leaves_seq.2 (leaves_mono (fold j n _ (.done, x) o) fun z o' => ?_)) _)
          dsimp only
          split_ifs
          · exact o'
          · exact speak _ _ _ _ _ o'
        · exact shut _ _ _ o
      split_ifs
      · exact rest True y o
      · refine leaves_seq.2 (leaves_mono (P := fun r : Prop × τ => I r.2) ?_ fun z o' => rest z.1 z.2 o')
        cases z with
        | none => exact o
        | some z => exact passes _ _ _ _ _ o
    · exact o
  | _ => exact p.elim
end ExactSeeds.SlotBatch.Joined.Proof.Label
