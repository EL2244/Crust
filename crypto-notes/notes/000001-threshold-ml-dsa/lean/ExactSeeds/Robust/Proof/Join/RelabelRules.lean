import ExactSeeds.Robust.Proof.Join.RelabelReads
import ExactSeeds.Robust.Statement.JoinParties
/-! # Only Join makes a party wait on a batch, and new tasks keep to the labels of the party -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Label
open Classical Finset Function Common Setup Engine
open SlotBatch.Joined.Proof.Label

variable {Γ : Profile} {G : Engine Γ}

theorem leaves_ite {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (a : Leaves P p)
    (b : Leaves P q) : Leaves P (if c then p else q) := by
  split_ifs
  exacts [a, b]
/-- The party waits on no further batch. -/
def Calm (p p' : Local Γ) : Prop := ∀ b, p'.joined b = some true → p.joined b = some true
theorem Calm.refl (p : Local Γ) : Calm p p := fun _ => id
theorem Calm.trans {p p' p'' : Local Γ} (c : Calm p p') (c' : Calm p' p'') : Calm p p'' := fun b e => c b (c' b e)
theorem Calm.of_eq {p p' : Local Γ} (e : p'.joined = p.joined) : Calm p p' := fun _ q => e ▸ q
theorem act_joined (p : Local Γ) (n x s) : (p.act n x s).joined = p.joined := by
  unfold Local.act
  dsimp only
  split <;> rfl
/-- The asks of the rules other than names, joins and steps of the ideal engine. -/
def Mild {ρ : Rule} : Robust.Ask Γ ρ → Prop
  | .approve .. | .verdict .. | .start .. | .audit .. | .reply .. | .closeRun .. | .closeAttempt .. | .drop .. | .restart _ => True
  | _ => False

section Memory
variable {ρ : Rule} {Q : Type} {R : Q → Type}
theorem settle_party {τ : Type} (val : Values Q R Γ.N ρ τ) (r : Request Γ) (st : Robust.State Γ τ) :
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
theorem calm_put (q : Fin Γ.N → Local Γ) (i j) {p : Local Γ} (c : Calm (q j) p) : Calm (q i) (update q j p i) := by
  by_cases e : i = j
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _
variable (cap : ℕ) (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (st : Robust.State Γ (Held ρ)) (i : G.H)
theorem memory_calm {x : Robust.Ask Γ ρ} (m : Mild x) :
    Leaves (fun y => Calm (st.party i) (y.2.party i)) (memory (G := G) ρ cap hash a s x st) := by
  cases x with
  | start j r =>
    simp only [memory, Robust.host]
    split_ifs
    · exact leaves_map.2 (leaves_mono (settle_party _ r _) fun _ e => by
        dsimp only; rw [e]; exact calm_put _ i j (.of_eq rfl))
    · exact calm_put _ i j (.of_eq rfl)
    · exact .refl _
  | reply j n x =>
    simp only [memory]
    split
    · refine leaves_seq.2 (leaves_all (fun c => ?_) _)
      split
      · refine leaves_seq.2 (leaves_all (fun _ => calm_put st.party i j (.of_eq ?_)) _)
        exact act_joined ..
      · refine calm_put st.party i j (.of_eq ?_)
        exact act_joined ..
    · exact .refl _
  | approve j msg => exact calm_put _ i j (.of_eq rfl)
  | verdict j b pass =>
    simp only [memory, Robust.host]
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
    simp only [memory, Robust.host]
    split
    · split_ifs
      exacts [calm_put _ i j (.of_eq rfl), .refl _]
    · exact .refl _
  | closeAttempt j x | drop j k x | audit j l =>
    simp only [memory, Robust.host]
    split_ifs
    exacts [calm_put _ i j (.of_eq rfl), .refl _]
  | restart j =>
    refine calm_put _ i j fun b e => ?_
    simp at e
  | _ => exact m.elim
end Memory

section Rules
variable {J : Setup Γ G} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (i : G.H) (reqs : List (BatchReq Γ.N)) (p : Local Γ)
theorem rules_calm {x} (m : Mild x) : Leaves (fun y => Calm p y.2) (rules (J := J) H a s i reqs x p) :=
  leaves_map.2 (memory_calm 0 _ a s
    { Robust.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p } i m)
theorem rules_fold (l : List (Robust.Ask Γ noRule)) (m : ∀ x ∈ l, Mild x) :
    Leaves (Calm p) (l.foldlM (fun m x => Prod.snd <$> rules (J := J) H a s i reqs x m) p) := by
  induction l generalizing p with
  | nil => exact Calm.refl p
  | cons x l ih =>
    rw [List.foldlM_cons]
    exact leaves_seq.2 (leaves_map.2 (leaves_mono (rules_calm H a s i reqs p (m x (by simp))) fun y c =>
      leaves_mono (ih y.2 fun z e => m z (by simp [e])) fun _ => c.trans))
theorem rules_verdict {b : ℕ} (pass : Bool) (c : i ∉ G.corrupt) (w : p.joined b = some true) (l : b < reqs.length) :
    Leaves (fun y => y.2.joined b = some false) (rules (J := J) H a s i reqs (.verdict i b pass) p) := by
  simp only [rules, memory, Robust.host, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some]
  rw [if_pos ⟨c, w, fun _ => by simp⟩]
  simp [leaves_pure, Local.verdict]
theorem rules_join (b : ℕ) : Leaves (fun y => (∀ b', y.2.joined b' = some true → b' = b ∨ p.joined b' = some true) ∧
    (y.1 = .done → i ∉ G.corrupt)) (rules (J := J) H a s i reqs (.join i b) p) := by
  simp only [rules, memory, Robust.host, leaves_map]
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

section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) {S : G.Side ρ Q R τ} {I : τ → Prop}
  {T : G.Tag → Prop} {m : G.Mem ρ} {i : G.H} {x : τ}
/-- Each part of the side keeps a property of its state. -/
structure Keeps (S : G.Side ρ Q R τ) (I : τ → Prop) : Prop where
  rules : ∀ x y, Mild x → I y → Leaves (fun r => I r.2) (S.rules x y)
  sends : ∀ m i u z y, I y → Leaves (fun r => I r.2) (S.sends m i u z y)
  commits : ∀ m i u z y, I y → Leaves (fun r => I r.2) (S.commits m i u z y)
  reveals : ∀ i g z y, I y → Leaves (fun r => I r.2) (S.reveals i g z y)
  passes : ∀ i g z y, I y → Leaves (fun r => I r.2) (S.passes i g z y)
/-- The labels of party `i` and the state behind the order of acts have their properties. -/
abbrev Kept (T : G.Tag → Prop) (I : τ → Prop) (i : G.H) (r : G.Answer ρ × G.Mem ρ × τ) : Prop :=
  Open T (r.2.1.tasks · i) (r.2.1.ended i) ∧ I r.2.2

theorem Open.put (o : Open T (m.tasks · i) (m.ended i)) (au n) {y} (q : ∀ u, y = some u → Tagged T u) :
    Open T ((m.put au i n y).tasks · i) ((m.put au i n y).ended i) := by
  refine ⟨fun b u e => ?_, o.ended⟩
  by_cases c : b = au
  · subst c
    simp only [Mem.put, update_self] at e
    exact (List.mem_or_eq_of_mem_set e).elim (o.tasks _ u) fun e => q u e.symm
  · exact o.tasks b u (by simpa only [Mem.put, update_of_ne c] using e)
theorem Open.add (o : Open T (m.tasks · i) (m.ended i)) (au) : Open T ((m.add au i).tasks · i) ((m.add au i).ended i) := by
  refine ⟨fun b u e => o.tasks b u ?_, o.ended⟩
  by_cases c : b = au
  · subst c; simpa [Mem.add] using e
  · simpa [Mem.add, c] using e
variable (k : Keeps S I) (o : Open T (m.tasks · i) (m.ended i)) (c : I x)
include k o c
theorem closes_kept (au n) : Leaves (Kept T I i) (closes S m i au n x) := by
  refine leaves_map.2 ?_
  cases au
  · exact leaves_map.2 (leaves_mono (k.rules (.closeRun i n) x trivial c) fun _ q => ⟨o.put _ _ nofun, q⟩)
  · exact ⟨o.put _ _ nofun, c⟩
theorem speaks_kept {u : G.Sight} (t : Tagged T u) (n last root) : Leaves (Kept T I i) (speaks pk S m i n u last root x) := by
  have note (keep : Prop) : Open T ((m.put u.au i n (if u.Goes pk.2 ∧ keep then some u else none)).tasks · i)
      ((m.put u.au i n (if u.Goes pk.2 ∧ keep then some u else none)).ended i) :=
    o.put _ _ fun v e => by split_ifs at e; cases e; exact t
  refine leaves_seq.2 (leaves_mono (k.sends m i u last x c) fun y c => ?_)
  dsimp only
  by_cases v : u.Reveals pk.2
  · rw [if_pos v]
    refine leaves_seq.2 (leaves_mono (k.reveals _ _ _ _ c) fun z c => ?_)
    split
    exacts [⟨note _, c⟩, closes_kept k o c _ _]
  · rw [if_neg v]
    refine leaves_seq.2 (leaves_mono (P := fun r => I r.2) ?_ fun z c => ⟨note _, c⟩)
    cases u.check pk.2
    exacts [c, k.commits _ _ _ _ _ c]
theorem takes_kept {u : G.Sight} (t : Tagged T u) (n e root) : Leaves (Kept T I i) (takes oracle hash pk S m i n u e root x) := by
  have fold (l : List Reply) (z : Robust.Answer ρ × τ) (o : I z.2) :
      Leaves (fun r => I r.2) (l.foldlM (fun s z => S.rules (.reply i n z) s.2) z) := by
    induction l generalizing z with
    | nil => exact o
    | cons e l ih => rw [List.foldlM_cons]; exact leaves_seq.2 (leaves_mono (k.rules _ _ trivial o) ih)
  refine leaves_seq.2 (leaves_all (fun y => ?_) _)
  split_ifs
  · exact closes_kept k o c _ _
  split
  · dsimp only
    split_ifs
    exacts [closes_kept k o c _ _, speaks_kept pk k o c (t.next _ _ _) _ _ _]
  · rename_i r l q
    refine leaves_seq.2 (leaves_all (fun ch => ?_) _)
    dsimp only
    refine leaves_ite (closes_kept k o c _ _) ?_
    refine leaves_seq.2 (leaves_mono (fold _ (.done, x) c) fun z c => ?_)
    have o' (L : List ℕ) (f : ℕ → Refusal Γ × G.Dg × G.Seen) (hL : ∀ a ∈ L, T (f a).2.2.tag) :
        Open T ({ m with ended := update m.ended i (L.map f ++ m.ended i) : G.Mem ρ }.tasks · i)
          ({ m with ended := update m.ended i (L.map f ++ m.ended i) : G.Mem ρ }.ended i) :=
      ⟨o.tasks, fun z e => by
        simp only [update_self] at e
        rcases List.mem_append.1 e with e | e
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 e
          exact hL a ha
        · exact o.ended z e⟩
    have inside (p : ℕ → Bool) (a) (e : a ∈ (List.range r.attempts.length).filter p) : T (u.seen a).tag := t a fun r' l' q' => by
      obtain ⟨rfl, -⟩ := Task.run.inj (q.symm.trans q')
      exact List.mem_range.1 (List.mem_filter.1 e).1
    exact leaves_ite ⟨(o' _ _ (inside _)).put _ _ nofun, c⟩ (speaks_kept pk k (o' _ _ (inside _)) c (t.next _ _ _) _ _ _)
/-- Each ask on runs, audits or items keeps both properties. -/
theorem front_kept {y : G.Ask ρ} (p : Plain T m i y) : Leaves (Kept T I i) (front up oracle hash pk S (.inr y) (m, x)) := by
  cases y with
  | plain y =>
    cases y with
    | approve | closeAttempt | drop => exact leaves_map.2 (leaves_mono (k.rules _ x trivial c) fun _ q => ⟨o, q⟩)
    | closeRun j n =>
      obtain rfl : j = i := p
      exact leaves_map.2 (leaves_mono (k.rules _ x trivial c) fun _ q => ⟨o.put _ _ nofun, q⟩)
    | restart j =>
      obtain rfl : j = i := p
      exact leaves_map.2 (leaves_mono (k.rules _ x trivial c) fun _ q => ⟨⟨fun b u e => by simp at e, fun z e => by simp at e⟩, q⟩)
    | _ => exact p.elim
  | start j r l =>
    obtain ⟨rfl, p⟩ := p
    simp only [front]
    split_ifs
    · refine leaves_seq.2 (leaves_mono (k.rules (.start j r) x trivial c) fun z c => ?_)
      split
      exacts [leaves_seq.2 (leaves_all (fun g => speaks_kept pk k (o.add _) c (p g) _ _ _) _), ⟨o, c⟩]
    · exact ⟨o, c⟩
  | audit j l =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i q
      refine leaves_seq.2 (leaves_mono (k.rules (.audit j _) x trivial c) fun z c => ?_)
      split
      exacts [leaves_seq.2 (leaves_all (fun g => speaks_kept pk k (o.add _) c (o.audit q g) _ _ _) _), ⟨o, c⟩]
    · exact ⟨o, c⟩
  | reply j au n e root list =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      have t := o.tasks au u (List.mem_of_getElem? q)
      by_cases v : u.Reveals pk.2
      · rw [if_pos v]
        refine leaves_seq.2 (leaves_mono (P := fun r => I r.2) ?_ fun z c => ?_)
        · cases list
          exacts [c, k.passes _ _ _ _ c]
        · split
          · exact closes_kept k o c _ _
          · split
            exacts [⟨o.put _ _ nofun, c⟩, takes_kept oracle hash pk k o c t _ _ _]
      · rw [if_neg v]
        exact takes_kept oracle hash pk k o c t _ _ _
    · exact ⟨o, c⟩
  | _ => exact p.elim
end Front
end ExactSeeds.Robust.Join.Proof.Label
