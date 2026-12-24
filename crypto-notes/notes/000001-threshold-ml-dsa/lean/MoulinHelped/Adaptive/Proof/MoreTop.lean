import MoulinHelped.Adaptive.Proof.MoreEarly
import MoulinHelped.Adaptive.Proof.MoreMend
/-! # One more party from the matching of runs -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

/-- The states of the machines beside the ideal signer. -/
abbrev Spot' (G : Setup) := Post G × List KeyState
variable (g P j) in
/-- The patch of the right state y gives a last state of the left side, from which the right draws come. -/
def Ties (ω ω' : ℕ → Coins G) (y : Spot' G) : Prop := ∃ zf nf lf Sx Sp τ l₁, Goes (box G g) (mend P j y.1.1) y.2 τ (zf, nf) l₁ ∧ seen τ = [] ∧
  Lane g Sx Sp ω (insert j P) zf nf y.1.2.2 lf ∧ (∀ k, (ω' k).round = turn g P j zf nf y.1.2.2 ω k) ∧ ∀ k, nf.coins.length ≤ k → ω' k = ω k
theorem coins_ext {c c' : Coins G} (h : shorn c' = shorn c) (e : c'.round = c.round) : c' = c := by
  cases c; cases c'; cases e; simp only [shorn, Coins.mk.injEq, and_true] at h ⊢; exact h
theorem Ties.inj {ω₁ : ℕ → Coins G} {y : Spot' G} (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h₁ : Ties g P j ω₁ ω' y)
    (h : Ties g P j ω ω' y) : ω₁ = ω := by
  obtain ⟨zf, nf, lf, Sx, Sp, τ, l₁, go, sn, lane, e, far⟩ := h
  obtain ⟨zf₁, nf₁, lf₁, Sx₁, Sp₁, τ₁, l₂, go₁, sn₁, lane₁, e₁, far₁⟩ := h₁
  cases (go.seen_unique hush go₁ (sn₁.trans sn.symm)).2.1
  funext k
  by_cases lt : k < nf.coins.length
  · refine coins_ext ?_ (turn_inj fit out bears lane lane₁ (fun k => (e₁ k).symm.trans (e k)) k)
    rw [← lane.drawn.shorn, ← lane₁.drawn.shorn, now, now, List.getElem?_eq_getElem lt]; rfl
  · exact (far₁ k (not_lt.1 lt)).symm.trans (far k (not_lt.1 lt))
/-- For each run of the left simulator up to the fall of j there is a run of the right one. -/
def Core : Prop := ∀ (G : Setup) g (P : Finset (Party G)) j, G.Fit → j ∉ P → G.Bears (insert j P) → ∀ (ω : ℕ → Coins G) H z n who l,
  Runs (box G g) (machine ω (insert j P)) start H (((z, n), false, who), l) → z.fallen = P → ¬ Over (insert j P) z →
  n.coins.length ≤ G.maxRuns ∧ ∃ ω' H' z' n' l' τ l₁, Runs (box G g) (machine ω' P) start H' (((z', n'), false, who), l') ∧
    Story.seen Quiet bare H' = Story.seen Quiet bare H ∧ z'.falls = z.falls ∧ z'.w.committed = z.w.committed ∧ z'.links.map (·.1) = z.links.map (·.1) ∧
    Goes (box G g) (mend P j (z', n')) l' τ (z, n) l₁ ∧ seen τ = [] ∧ Alike l l₁ ∧ Ties g P j ω ω' (((z', n'), false, who), l') ∧
    (∀ k, n.coins.length ≤ k → ω' k = ω k) ∧ ∀ k, coinLaw G (ω' k) = coinLaw G (ω k)
theorem patches_keep (L : List ℕ) (y : Stand G × Notes G) :
    (L.foldl (Stand.patchAt D j) y).1.falls = y.1.falls ∧ (L.foldl (Stand.patchAt D j) y).1.w.committed = y.1.w.committed := by
  induction L generalizing y with
  | nil => exact ⟨rfl, rfl⟩
  | cons no L ih =>
    refine ⟨(ih _).1.trans (Stand.patchAt_falls y no), (ih _).2.trans ?_⟩
    rcases Stand.patchAt_form (D := D) (j := j) y no with e | ⟨k, ω, s, e⟩ <;> rw [e]
    rfl
theorem answer_fall {i : Party G} (y : Stand G × Notes G) : Sim.answer D (.fall i) y = if y.1.May i then
    (fun z => (some (z.1.history i), z.1.without i, z.2)) <$> (if i ∈ D then pure y else mend (y.1.fallen ∪ D) i y) else pure (none, y) := rfl
theorem Goes.mend {y y₁ : Stand G × Notes G} (h : Goes (box G g) (mend D j y) l τ y₁ l₁) : ∃ L, y₁.1 = { (patch D j y).1 with links := L } :=
  h.sure ((Stand.patchRounds_sure _ _).run _)
/-- A move keeps the flag and the falls, or adds one party that has not fallen. -/
theorem machine_falls {x : Act G} {r : x.Reply} {y y₁ : Post G} (h : Goes (box G g) (machine ω D x y) l τ (r, y₁) l₁) :
    (y.2.1 = true → y₁.2.1 = true) ∧ (y₁.1.1.falls = y.1.1.falls ∨ ∃ i, x = .fall i ∧ i ∉ y.1.1.falls ∧ y₁.1.1.falls = y.1.1.falls ++ [i]) ∧
      y.1.1.opened <+: y₁.1.1.opened ∧ (y.1.1.Tidy → y₁.1.1.Tidy) := by
  obtain ⟨a, go, e⟩ := goes_map.1 h
  clear h
  cases e
  obtain ⟨d, grew⟩ := lawWith_leaves (told_calm x y.1).2 _ _ go.mem
  refine ⟨fun e => by simp [e], ?_⟩
  cases x with
  | move x =>
    obtain ⟨⟨⟨r, z₁⟩, n₁⟩, h, rfl⟩ := goes_map.1 go
    exact ⟨.inl h.steps.1, grew.2.2.2, fun t => t.step h.steps⟩
  | fall i =>
    rw [told, answer_fall] at go
    split_ifs at go with may hi
    · obtain ⟨-, rfl, -⟩ := goes_pure.1 go
      exact ⟨.inr ⟨i, rfl, fun m => may.1 (List.mem_toFinset.2 m), rfl⟩, grew.2.2.2, fun t => t.without may⟩
    · obtain ⟨y₁, go', rfl⟩ := goes_map.1 go
      obtain ⟨L, e⟩ := go'.mend
      have f : y₁.1.falls = y.1.1.falls := by rw [e]; exact (patches_keep _ _).1
      refine ⟨.inr ⟨i, rfl, fun m => may.1 (List.mem_toFinset.2 m), congrArg (· ++ [i]) f⟩, grew.2.2.2, fun t => Stand.Tidy.without ?_ ?_⟩
      · have t := (Stand.Tidy.patches (D := y.1.1.fallen ∪ D) (j := i) (List.range y.1.1.w.committed.length) y.1 t).1
        rw [e]; exact ⟨t.nodup, t.bears, t.tidy, t.idle⟩
      · rw [Stand.May, Stand.fallen, f]; exact may
    · obtain ⟨-, rfl, -⟩ := goes_pure.1 go
      exact ⟨.inl rfl, grew.2.2.2, id⟩
theorem val_pure {α : Type} {x : Act G} {r : x.Reply} {y y₁ : Post G} (fin : α → Spot' G → ℝ≥0∞) (k : x.Reply → Prog (Act G) Act.Reply α)
    (e : lawWith (box G g) (machine ω D x y) l = PMF.pure ((r, y₁), l₁)) : Hop.val (beside (box G g) (machine ω D)) fin (.ask x k) (y, l) =
      Hop.val (beside (box G g) (machine ω D)) fin (k r) (y₁, l₁) := by
  rw [val_beside, e]; exact avg_pure _ _
theorem calm {z z' : Stand G} (e : z'.w.committed.length ≤ z.w.committed.length) : ¬ z.Spoils z' := fun h => h.1.not_ge e
theorem fall_told (hj : j ∈ D) (may : z.May j) (b : Bool) (who : Who G) :
    machine ω D (.fall j) ((z, n), b, who) = pure (some (z.history j), (z.without j, n), b, who.next z (.fall j) (z.without j)) := by
  have : ¬ z.Spoils (z.without j) := calm le_rfl
  simp only [machine, told, Sim.answer, if_pos may, if_pos hj, map_pure, this, decide_false, Bool.or_false]
theorem fall_refused (may : ¬ z.May j) (b : Bool) (who : Who G) :
    machine ω D (.fall j) ((z, n), b, who) = pure (none, (z, n), b, who.next z (.fall j) z) := by
  have : ¬ z.Spoils z := calm le_rfl
  simp only [machine, told, Sim.answer, if_neg may, map_pure, this, decide_false, Bool.or_false]
theorem fall_patched {l' : List KeyState} (hj : j ∉ P) (may : z'.May j) (all : z'.fallen = P) (go : Goes (box G g) (mend P j (z', n')) l' τ (z, n) l₁)
    (sn : seen τ = []) (cm : z'.w.committed = z.w.committed) (keys : z'.links.map (·.1) = z.links.map (·.1)) (b : Bool) (who : Who G) :
    lawWith (box G g) (machine ω P (.fall j) ((z', n'), b, who)) l' =
      PMF.pure ((some (z.history j), (z.without j, n), b, who.next z (.fall j) (z.without j)), l₁) := by
  have : ¬ z'.Spoils (z.without j) := calm (congrArg List.length cm).ge
  have e : who.next z' (.fall j) (z.without j) = who.next z (.fall j) (z.without j) := by unfold Who.next; rw [keys]; rfl
  refine Goes.law_quiet hush (goes_map.2 ⟨(some (z.history j), z.without j, n), ?_, ?_⟩) sn
  · rw [told, answer_fall, if_pos may, if_neg hj, all, union_self]; exact go.map _
  · simp only [this, decide_false, Bool.or_false, e]

variable (P j) in
/-- The flag is set, no later falls make j the next after P, or the cap on attempts is passed. -/
def Lost (y : Spot' G) : Prop := y.1.2.1 = true ∨ (y.1.1.1.falls.Nodup ∧ ∀ m, (y.1.1.1.falls ++ m).Nodup → ¬ Next P j (y.1.1.1.falls ++ m)) ∨
  y.1.1.1.Tidy ∧ Over (insert j P) y.1.1.1
variable (g P j) in
/-- The payoff on the event. -/
def pay (o : Win) (y : Spot' G) : ℝ≥0∞ := if (shape y).2 = false ∧ Next P j (shape y).1.1.falls then simWin g o (shape y).1 else 0
theorem Over.mono (h : Over D z) (e : z.opened <+: z₁.opened) : Over D z₁ := fun E sub bears => by
  obtain ⟨m, e⟩ := e
  rw [← e, List.filter_append, List.map_append, List.sum_append]
  exact (h E sub bears).trans_le (Nat.le_add_right _ _)
theorem next_fallen {L : List (Party G)} (h : Next P j L) : insert j P ⊆ L.toFinset := insert_subset (List.mem_toFinset.2 (List.mem_of_getElem? h.2))
  fun _ hi => List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 (h.1 ▸ hi)))
theorem nodup_snoc {L : List (Party G)} {i : Party G} (h : L.Nodup) (hi : i ∉ L) : (L ++ [i]).Nodup :=
  List.nodup_append.2 ⟨h, List.nodup_singleton _, fun a ha b hb ab => hi (by rw [← List.mem_singleton.1 hb, ← ab]; exact ha)⟩
theorem Lost.val {y : Spot' G} (h : Lost P j y) (A : Prog (Act G) Act.Reply Win) : Hop.val (beside (box G g) (machine ω D)) (pay g P j) A y = 0 := by
  refine val_dead (Dead := Lost P j) machine_noDraw (fun x y τ r s l h go => ?_) (fun o y h => ?_) A h
  · obtain ⟨flag, falls, opened, tidy⟩ := machine_falls go
    refine h.imp flag (Or.imp (fun ⟨nd, no⟩ => ?_) fun ⟨t, o⟩ => ⟨tidy t, o.mono opened⟩)
    rcases falls with e | ⟨i, -, hi, e⟩ <;> simp only [e]
    · exact ⟨nd, no⟩
    · exact ⟨nodup_snoc nd hi, fun m hm => by rw [List.append_assoc] at hm ⊢; exact no _ hm⟩
  · refine ite_eq_right_iff.2 fun ⟨e, next⟩ => ?_
    rcases h with h | ⟨nd, no⟩ | ⟨t, o⟩
    · exact absurd (e.symm.trans h) Bool.false_ne_true
    · exact absurd (by rw [List.append_nil]; exact next) (no [] (by simpa using nd))
    · exact if_neg fun c => (o _ (next_fallen next) t.bears).not_ge c.1.last.2
theorem next_at {L m : List (Party G)} (nd : (L ++ [j] ++ m).Nodup) (h : Next P j (L ++ [j] ++ m)) : L.toFinset = P := by
  have e : (L ++ [j] ++ m)[L.length]? = some j := by simp
  obtain ⟨lt, e₁⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨lt', e₂⟩ := List.getElem?_eq_some_iff.1 h.2
  have : #P = L.length := (List.Nodup.getElem_inj_iff nd).1 (e₂.trans e₁.symm)
  rw [← h.1, this, List.append_assoc, List.take_left']; rfl
theorem next_sub {L m : List (Party G)} (hj : j ∉ L) (h : Next P j (L ++ m)) : L.toFinset ⊆ P := by
  have le : L.length ≤ #P := not_lt.1 fun lt => hj (by
    have := h.2
    rw [List.getElem?_append_left lt] at this
    exact List.mem_of_getElem? this)
  rw [← h.1, List.take_append, List.take_of_length_le le]
  exact fun i hi => List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hi))
theorem before_fall {H y} (h : Runs (box G g) (machine ω D) start H y) (free : ∀ e ∈ H, ¬ e.1 = .fall j) :
    y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls ∧ y.1.1.1.Tidy := by
  refine h.keeps (I := fun y => y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls ∧ y.1.1.1.Tidy) (fun e he y s l hy go => ?_)
    ⟨List.nodup_nil, List.not_mem_nil, Stand.tidy_init⟩
  obtain ⟨-, falls, -, tidy⟩ := machine_falls go
  refine and_assoc.1 ⟨?_, tidy hy.2.2⟩
  rcases falls with e' | ⟨i, ei, hi, e'⟩ <;> simp only [e']
  · exact ⟨hy.1, hy.2.1⟩
  · refine ⟨nodup_snoc hy.1 hi, fun m => (List.mem_append.1 m).elim hy.2.1 fun m => free e he ?_⟩
    rw [ei, List.mem_singleton.1 m]

theorem oneMore_of (core : Core) : OneMore := by
  intro G g P j A fit out bears
  unfold simOn
  rw [early fit, early fit]
  have at' (v : Fin G.maxRuns → Coins G) (i : Fin G.maxRuns) : spread v i = v i := dif_pos i.2
  refine stories_seen hush _ (fun v => machine (spread v) (insert j P)) (fun v => machine (spread v) P) (pay g P j) (pay g P j) (· = .fall j) start
    (fun v v' y => Ties g P j (spread v) (spread v') y) (fun v₁ v₂ v' y h₁ h₂ => funext fun i => ?_) (fun _ => machine_noDraw)
    (fun v H y o h free => if_neg fun e => ?_) ?_ A
  · rw [← at' v₁, ← at' v₂, h₁.inj fit out bears h₂]
  · exact (before_fall h free).2.1 (List.mem_of_getElem? e.2.2)
  rintro v H ⟨⟨⟨z, n⟩, b, who⟩, l⟩ x k h free rfl ne
  obtain ⟨nd, hj, tidy⟩ : z.falls.Nodup ∧ j ∉ z.falls ∧ z.Tidy := before_fall h free
  obtain rfl : b = false := by
    cases b
    · rfl
    · exact absurd (Lost.val (.inl rfl) _) ne
  have room : ¬ Over (insert j P) z := fun o => ne (Lost.val (.inr (.inr ⟨tidy, o⟩)) _)
  have may : z.May j := by_contra fun no => ne (by
    rw [val_pure _ k (congrArg (lawWith _ · l) (fall_refused no false who))]
    exact Lost.val (.inr (.inl ⟨nd, fun m _ next => no ⟨fun e => hj (List.mem_toFinset.1 e), bears.mono (insert_subset_insert j (next_sub hj next))⟩⟩)) _)
  rw [val_pure _ k (congrArg (lawWith _ · l) (fall_told (mem_insert_self j P) may false who))] at ne ⊢
  have all : z.fallen = P := by_contra fun no => ne (Lost.val (.inr (.inl ⟨nodup_snoc nd hj, fun m hm next => no (next_at hm next)⟩)) _)
  obtain ⟨len, ω', H', z', n', l', τ, l₁, run, sn, falls, cm, keys, go, quiet, alike, ties, same, law⟩ := core G g P j fit out bears _ H z n who l h all room
  have sp : spread (fun i : Fin G.maxRuns => ω' i) = ω' := funext fun k => by
    by_cases lt : k < G.maxRuns
    · simp only [spread, dif_pos lt]
    · rw [same k (len.trans (not_lt.1 lt))]; simp only [spread, dif_neg lt]
  have fallen : z'.fallen = z.fallen := congrArg List.toFinset falls
  refine ⟨fun i => ω' i, H', (((z', n'), false, who), l'), by rwa [sp], sn, by rwa [sp], le_of_eq ?_, ?_⟩
  · simp only [each_apply, law, at']
  · rw [sp, val_pure _ k (fall_patched out (by unfold Stand.May at may ⊢; rwa [fallen]) (fallen.trans all) go quiet cm keys false who),
      after_fall _ _ _ (by rw [Stand.fallen_without, all]) same]
    refine val_alike _ _ (fun o s l l' h => ?_) _ _ alike
    unfold pay
    split_ifs with a b
    · exact simWin_alike o _ _ h
    · exact absurd a b
    · exact zero_le
    · exact le_rfl
end MoulinHelped.Adaptive.More
