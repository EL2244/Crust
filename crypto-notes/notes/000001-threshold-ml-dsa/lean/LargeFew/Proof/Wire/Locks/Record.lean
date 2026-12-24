import LargeFew.Proof.Wire.Locks.Views

/-! # What the record of the board keeps, the keys that are open, and the count of answered kits -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Finset Function Classical
open MoulinTables (Name)
open LargeFew.Wire.Sum (Rec Post maskedKits)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Signer) (k : ℕ)

abbrev honest (v : View p) : Finset p.Signer := v.list.signers \ Cs
/-- All honest signers have sent on the view. -/
def Complete (B : Rec R) (v : View p) : Prop := honest Cs v ⊆ B.who v ∧ (B.who v).Nonempty
structure Good (B : Rec R) : Prop where
  jobs : ∀ x J, B.jobs x = some J → Fits x ∧ J.Ok C x
  who : ∀ v j, j ∈ B.who v → j ∈ honest Cs v ∧ Sound R v ∧ ((before v).steps ≠ [] → j ∈ B.who (before v)) ∧ B.jobs v.list.coin.1 ≠ none
  chain : ∀ j v v', j ∈ B.who v → j ∈ B.who v' → v'.list.coin = v.list.coin → (∃ t, v' = upTo v t) ∨ ∃ t, v = upTo v' t
  kits : ∀ v i, Complete Cs B v → Masks v i → (v.list.at i).kit ∈ B.kits
  uniq : ∀ v i v' i', Complete Cs B v → Masks v i → Complete Cs B v' → Masks v' i' → (v.list.at i).kit = (v'.list.at i').kit → v = v'
  card : #B.kits ≤ k
  passed : ∀ v i J, Complete Cs B v → Answers v i → B.jobs v.list.coin.1 = some J → J.Live v i → J.Passes v i → (v.list, i) ∈ B.passed
/-- The record has grown. -/
structure Later (B B' : Rec R) : Prop where
  (who : ∀ v, B.who v ⊆ B'.who v) (jobs : ∀ x J, B.jobs x = some J → B'.jobs x = some J) (kits : B.kits ⊆ B'.kits) (won : B.won ⊆ B'.won)
/-- All numbers that the view answers are true. -/
def Sure (J : Job R) (v : View p) : Prop := ∀ n, Answers v n → v.told[n]? = some (J.number v n)
inductive KeyAt (p : Profile) | xi (v : View p) (l : p.Signer) | sigma (v : View p) (i : ℕ) (l : p.Signer) (b : Bool)
/-- The keys that sums may have shown. -/
def Opened (B : Rec R) : KeyAt p → Prop
  | .xi v l => l ∈ honest Cs v ∧ Complete Cs B v ∧ ∃ J ∈ B.jobs v.list.coin.1, Sure J v
  | .sigma v i l b => l ∈ honest Cs v ∧ Complete Cs B v ∧ Answers v i ∧ ∃ J ∈ B.jobs v.list.coin.1, J.Live v i ∧ (b ↔ J.Passes v i)
/-- The keys in the chain of a body. -/
def chainKeys (v : View p) (i : ℕ) (j : p.Signer) : List (KeyAt p) :=
  .xi v j :: (List.range i).flatMap fun n => [.xi (home v n) j, .sigma (home v n) n j false]
/-- The kits of answers that are complete. -/
def answered (B : Rec R) : Finset Name := {κ ∈ B.kits | ∃ v i, Complete Cs B v ∧ Answers v i ∧ (v.list.at i).kit = κ}
def answers (v : View p) : Finset (Fin 16) := {i | Answers v i.val}
/-- The number of kits that a post answers for the last time. -/
def cost : Post R → ℕ | .step _ v _ (some _) => #(answers v) | _ => 0

variable {C C' Cs k} {B B' : Rec R} {v u : View p} {j : p.Signer} {i n : ℕ} {J : Job R}
theorem Complete.mono (h : Complete Cs B v) (l : Later B B') : Complete Cs B' v := ⟨h.1.trans (l.who v), h.2.mono (l.who v)⟩
theorem Opened.mono {c} (h : Opened Cs B c) (l : Later B B') : Opened Cs B' c := by
  cases c with
  | xi v o => obtain ⟨a, b, J, e, d⟩ := h; exact ⟨a, b.mono l, J, l.jobs _ _ e, d⟩
  | sigma v i o c => obtain ⟨a, b, b', J, e, d⟩ := h; exact ⟨a, b.mono l, b', J, l.jobs _ _ e, d⟩
theorem Later.refl (B : Rec R) : Later B B := ⟨fun _ => le_rfl, fun _ _ => id, le_rfl, le_rfl⟩
theorem later (B : Rec R) (x : Post R) (r) : Later B (B.after x r) := by
  cases x with
  | hand a x J => refine ⟨fun _ => le_rfl, fun y J' e => ?_, le_rfl, le_rfl⟩; show update B.jobs x _ y = _; rw [update_apply]; split_ifs with c; exacts [by rw [← c, e]; rfl, e]
  | step j v y d =>
    refine ⟨fun u => ?_, fun _ _ => id, ?_, fun _ => .inl⟩
    · show _ ⊆ update B.who v _ u; rw [update_apply]; split_ifs with c; exacts [c ▸ subset_insert .., le_rfl]
    · show B.kits ⊆ if d = none then B.kits else B.kits ∪ maskedKits v
      split_ifs; exacts [le_rfl, subset_union_left]
  | _ => exact .refl B
theorem mem_step {y d r o} : o ∈ (B.after (.step j v y d) r).who u ↔ o ∈ B.who u ∨ u = v ∧ o = j := by
  show o ∈ update B.who v _ u ↔ _
  rw [update_apply]; split_ifs with c
  · subst c; simp [or_comm]
  · simp [c]
theorem complete_step {y d r} (a : B.Allows C Cs k (.step j v y d)) : Complete Cs (B.after (.step j v y d) r) u ↔ Complete Cs B u ∨ u = v ∧ d ≠ none := by
  refine ⟨fun h => ?_, fun h => h.elim (·.mono (later ..)) fun ⟨e, z⟩ => ⟨fun o m => mem_step.2 ?_, j, mem_step.2 (.inr ⟨e, rfl⟩)⟩⟩
  · by_cases e : u = v
    · subst e
      exact .inr ⟨rfl, a.2.2.2.2.2.1.2 fun o m => (mem_step.1 (h.1 (mem_of_mem_erase m))).resolve_right fun c => ne_of_mem_erase m c.2⟩
    · obtain ⟨o, m⟩ := h.2
      exact .inl ⟨fun o m => (mem_step.1 (h.1 m)).resolve_right fun c => e c.1, o, (mem_step.1 m).resolve_right fun c => e c.1⟩
  · subst e
    by_cases c : o = j
    · exact .inr ⟨rfl, c⟩
    · exact .inl (a.2.2.2.2.2.1.1 z (mem_erase.2 ⟨c, m⟩))
theorem not_complete {y d} (a : B.Allows C Cs k (.step j v y d)) : ¬ Complete Cs B v := fun h => a.2.1 (h.1 a.1)
theorem Good.start : Good (R := R) C Cs k {} :=
  ⟨nofun, nofun, nofun, fun _ _ h => (h.2.ne_empty rfl).elim, fun _ _ _ _ h => (h.2.ne_empty rfl).elim, Nat.zero_le _, fun _ _ _ h => (h.2.ne_empty rfl).elim⟩
theorem Good.sound (g : Good C Cs k B) (h : Complete Cs B v) : Sound R v := let ⟨_, m⟩ := h.2; (g.who _ _ m).2.1
theorem Good.after (g : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (r) : Good C Cs k (B.after x r) := by
  cases x with
  | hand a' x J Ω done =>
    have l := later B (.hand a' x J Ω done) r
    have old {y J'} (e : (B.after (.hand a' x J Ω done) r).jobs y = some J') : B.jobs y = some J' ∨ B.jobs y = none ∧ y = x ∧ J' = J := by
      have e : update B.jobs x _ y = _ := e
      rw [update_apply] at e; split_ifs at e with c
      · subst c; cases d : B.jobs y <;> simp_all
      · exact .inl e
    refine ⟨fun y J' e => ?_, fun v o m => ?_, g.chain, g.kits, g.uniq, g.card, fun v i J' h b e => ?_⟩
    · rcases old e with e | ⟨-, rfl, rfl⟩
      exacts [g.jobs _ _ e, ⟨a.2.2.1, a.2.2.2.1⟩]
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := g.who v o m
      obtain ⟨J', e⟩ := Option.ne_none_iff_exists'.1 a₄
      exact ⟨a₁, a₂, a₃, by rw [l.jobs _ _ e]; nofun⟩
    · obtain ⟨o, m⟩ := h.2
      exact g.passed v i J' h b ((old e).resolve_right fun c => (g.who v o m).2.2.2 c.1)
  | step j v y d =>
    have l := later B (.step j v y d) r
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, ⟨J, hJ, -, sh⟩, fr⟩ := id a
    have mk {i : ℕ} (m : Masks v i) : (v.list.at i).kit ∈ maskedKits v := mem_image.2 ⟨i, by simpa using ⟨⟨i, m.2.trans_le a₃.small⟩, m, rfl⟩, rfl⟩
    refine ⟨g.jobs, fun u o m => ?_, fun o u u' m m' e => ?_, fun u i h m => ?_, fun u i u' i' h m h' m' e => ?_, ?_, fun u i J' h b e lv ps => ?_⟩
    · rcases mem_step.1 m with m | ⟨rfl, rfl⟩
      · obtain ⟨b₁, b₂, b₃, b₄⟩ := g.who u o m; exact ⟨b₁, b₂, fun c => l.who _ (b₃ c), b₄⟩
      · exact ⟨a₁, a₃, fun c => l.who _ (a₄ c), by rw [show (B.after _ r).jobs _ = _ from hJ]; nofun⟩
    · rcases mem_step.1 m with n | ⟨rfl, rfl⟩ <;> rcases mem_step.1 m' with n' | ⟨rfl, e'⟩
      · exact g.chain o u u' n n' e
      · exact .inr (a₅ u (e' ▸ n) e.symm)
      · exact .inl (a₅ u' n' e)
      · exact .inl ⟨_, (upTo_all le_rfl).symm⟩
    · rcases (complete_step a).1 h with c | ⟨rfl, c⟩
      · exact l.kits (g.kits u i c m)
      · show _ ∈ if d = none then B.kits else B.kits ∪ maskedKits u
        rw [if_neg c]; exact mem_union_right _ (mk m)
    · have dis (h : d ≠ none) : Disjoint (maskedKits v) B.kits := let ⟨d', e⟩ := Option.ne_none_iff_exists'.1 h; (fr d' e).1
      rcases (complete_step a).1 h with c | ⟨rfl, c⟩ <;> rcases (complete_step a).1 h' with c' | ⟨rfl, c'⟩
      · exact g.uniq u i u' i' c m c' m' e
      · exact (disjoint_left.1 (dis c') (mk m') (e ▸ g.kits u i c m)).elim
      · exact (disjoint_left.1 (dis c) (mk m) (e ▸ g.kits u' i' c' m')).elim
      · rfl
    · show #(if d = none then B.kits else B.kits ∪ maskedKits v) ≤ k
      split_ifs with c
      · exact g.card
      · obtain ⟨d', e⟩ := Option.ne_none_iff_exists'.1 c; exact (fr d' e).2.1
    · rcases (complete_step a).1 h with c | ⟨rfl, c⟩
      · exact .inl (g.passed u i J' c b e lv ps)
      · obtain ⟨d', e'⟩ := Option.ne_none_iff_exists'.1 c
        cases hJ.symm.trans e
        refine .inr ⟨d', e', ⟨i, a₃.lt16 b⟩, ?_, rfl⟩
        rw [(sh d' e' _).2, if_pos ⟨b, lv⟩, Job.verdict, if_pos ps]; nofun
  | _ => exact g
theorem Good.who_upTo (g : Good C Cs k B) (m : j ∈ B.who v) {t} (a : 1 ≤ t) (b : t ≤ v.steps.length) : j ∈ B.who (upTo v t) := by
  induction b using Nat.decreasingInduction with
  | self => rwa [upTo_all le_rfl]
  | of_succ t lt ih =>
    have := (g.who _ _ (ih (by omega))).2.2.1
    rw [before_upTo lt] at this
    exact this (by rw [← List.length_pos_iff, len_upTo (by omega)]; omega)
/-- At the last message on a view, the views before it are complete. -/
theorem complete_upTo (g : Good C Cs k B) {y d} (a : B.Allows C Cs k (.step j v y d)) (h : d ≠ none) {t} (lo : 1 ≤ t) (hi : t < v.steps.length) :
    Complete Cs B (upTo v t) := by
  have mine : j ∈ B.who (upTo v t) := by
    have := g.who_upTo (a.2.2.2.1 (by rw [before_eq, ← List.length_pos_iff, len_upTo (by omega)]; omega)) lo (by rw [before_eq, len_upTo (by omega)]; omega)
    rwa [before_eq, upTo_upTo, min_eq_left (by omega)] at this
  refine ⟨fun o m => ?_, j, mine⟩
  by_cases c : o = j
  · exact c ▸ mine
  · exact g.who_upTo (a.2.2.2.2.2.1.1 h (mem_erase.2 ⟨c, m⟩)) lo hi.le
theorem Good.complete_upTo (g : Good C Cs k B) (h : Complete Cs B v) {t} (lo : 1 ≤ t) (hi : t ≤ v.steps.length) : Complete Cs B (upTo v t) :=
  ⟨fun _ m => g.who_upTo (h.1 m) lo hi, let ⟨o, m⟩ := h.2; ⟨o, g.who_upTo m lo hi⟩⟩

/-- A dead body holds a key in its chain that never opens. -/
theorem dead_key (s : Sound R v) (e : B.jobs v.list.coin.1 = some J) (a : Answers v i) (d : ¬ J.Live v i) (j : p.Signer) :
    ∃ c ∈ chainKeys v i j, ¬ Opened Cs B c := by
  by_contra! all
  have mem {n} (h : n < i) (c) (hc : c ∈ [KeyAt.xi (home v n) j, .sigma (home v n) n j false]) :=
    all c (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨n, List.mem_range.2 h, hc⟩))
  refine d ⟨fun n hn => ?_, fun n hn ps => ?_⟩
  · obtain ⟨t, -, -, h, b⟩ := home_spec hn
    have o : Opened Cs B (.xi (home v n) j) := by
      by_cases c : n < i
      · exact mem c _ List.mem_cons_self
      · rw [home_self ⟨a.1.trans (not_lt.1 c), hn⟩]; exact all _ List.mem_cons_self
    obtain ⟨-, -, J', e', su⟩ := o
    rw [h] at su e'
    cases e.symm.trans e'
    rw [← (s.chal_upTo b.2).2, su n b, Job.number, Job.number, (s.chal_upTo b.2).1]; rfl
  · obtain ⟨t, -, -, h, b⟩ := home_spec (hn.trans a.2)
    obtain ⟨-, -, -, J', e', -, su⟩ := mem hn (.sigma (home v n) n j false) (by simp)
    rw [h] at su e'
    cases e.symm.trans e'
    refine Bool.false_ne_true (su.2 ?_)
    rw [Job.Passes, List.getD_eq_getElem?_getD, (s.chal_upTo b.2).2, ← List.getD_eq_getElem?_getD]; exact ps

theorem answered_le' (g : Good C Cs k B) : #(answered Cs B) ≤ k := (card_filter_le ..).trans g.card
/-- Each kit is answered once. -/
theorem answered_step (g : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (r) : #(answered Cs B) + cost x ≤ #(answered Cs (B.after x r)) := by
  have l := later B x r
  have sub : answered Cs B ⊆ answered Cs (B.after x r) := fun κ m =>
    let ⟨m, v, i, b, c⟩ := mem_filter.1 m; mem_filter.2 ⟨l.kits m, v, i, b.mono l, c⟩
  by_cases z : ∃ j v y d, x = .step j v y (some d)
  swap
  · rw [show cost x = 0 by unfold cost; split; exacts [(z ⟨_, _, _, _, rfl⟩).elim, rfl]]; exact card_le_card sub
  obtain ⟨j, v, y, d, rfl⟩ := z
  have s := a.2.2.1
  have lt {i} (b : Answers v i) : i < v.picks.length := b.2.trans_le ((answered_le v).trans s.told_le')
  have two {i} (b : Answers v i) := complete_upTo g a nofun (t := v.steps.length - 2) (by have := (s.masks_of b).1; omega) (by have := (s.masks_of b).1; omega)
  rw [cost, ← card_image_of_injOn (s := answers v) (f := fun i : Fin 16 => (v.list.at i).kit) fun i b i' b' e =>
    Fin.ext (s.at_inj (lt (mem_filter.1 b).2) (lt (mem_filter.1 b').2) (.inl e)), ← card_union_of_disjoint]
  · refine card_le_card (union_subset sub fun κ m => ?_)
    obtain ⟨i, b, rfl⟩ := mem_image.1 m
    have b := (mem_filter.1 b).2
    exact mem_filter.2 ⟨l.kits (g.kits (upTo v (v.steps.length - 2)) i (two b) (s.masks_of b).2.1), v, i, (complete_step a).2 (.inr ⟨rfl, nofun⟩), b, rfl⟩
  · refine disjoint_left.2 fun κ m m' => ?_
    obtain ⟨i, b, rfl⟩ := mem_image.1 m'
    have b := (mem_filter.1 b).2
    obtain ⟨-, u, n, h, c, e⟩ := mem_filter.1 m
    have s' := g.sound h
    have t₁ := (s.masks_of b).1; have t₂ := (s'.masks_of c).1
    have e' := g.uniq _ n _ i (g.complete_upTo h (t := u.steps.length - 2) (by omega) (by omega)) (s'.masks_of c).2.1 (two b) (s.masks_of b).2.1 e
    have len := congrArg (·.steps.length) e'
    simp only [len_upTo (Nat.sub_le _ _)] at len
    have li : u.list = v.list := congrArg (·.list) e'
    obtain ⟨t, rfl⟩ := a.2.2.2.2.1 u (h.1 (li ▸ a.1 :)) (by rw [li])
    refine not_complete a ?_
    rwa [upTo_all (by simp only [upTo, List.length_take] at len t₂; omega)] at h

end LargeFew.Wire.Locks
