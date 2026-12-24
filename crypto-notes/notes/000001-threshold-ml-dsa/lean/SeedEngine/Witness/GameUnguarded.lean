import SeedEngine.Witness.GameShown
/-! # A late read shows a private value

Holder 1, who lies outside `C⁺`, inputs a private value. The next round opens it under a cover, and a party may read the cover after a
pass. The program is sealed and meets all rules, and the choice is fair. It does not guard private values, and `HidesPrivate`
fails for it without this premise. -/
noncomputable section
namespace SeedEngine.Witness.Unguarded
open Common Finset Function Classical Setting Proof.Promise Small
open Shown (Plays code law_ne plays_pure plays_call plays_at code_pass request)

/-- The setting, with two places. A stream holds a mask and a cover, and a party reads out a residue. -/
@[reducible] def U : Setting :=
  { G with
    Place := Bool, places := inferInstance, sort := fun _ => (), Stream := Z × Z, stream := inferInstance,
    stream' := inferInstance, Read := Z }

instance : U.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : U.plus = ⟨{0}, rfl⟩ := rfl

/-- The wire of the input less the cover. -/
def covered : U.Wire res where
  slot := ()
  piece S t _ _ := (if 1 ∈ S.1 then 0 else t.1) - t.2
  carried _ _ _ := none
  lasting _ l := l.elim
  const e := e false
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The places: the input of holder 1, and the open place under the cover. -/
@[reducible] def role : Bool → U.Role res
  | false => .input 1 fun o _ => o.priv
  | true => .opened {0, 1, 2} ⟨[], [covered]⟩ .covered

/-- The program. A party may read a piece of the cover after a pass. -/
@[reducible] def prog : U.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round p := if p then 2 else 1
  role := role
  mask _ t := t.1
  maskSlot _ := ()
  depth := 2
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ l := l.elim
  out _ _ := none
  early _ _ := 0
  late _ t := ((t U.plus).map Prod.snd).getD 0
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := {0, 1, 2}
  narrow := {0, 1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. -/
@[reducible] def profile : U.Profile where
  parse x := some ⟨prog, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The mask and the cover in the hidden stream are the matched pieces, in this order. -/
def matching : U.Matching := ⟨fun t p => if p then (t U.plus).2 else (t U.plus).1, 0, Bool.toNat, 0⟩

theorem not_linked : ¬ prog.Linked := by simp [Program.Linked]

theorem sealed : prog.Sealed := fun p => by cases p <;> trivial

theorem row_none (c o W v l) (h : l ≠ .place true) : prog.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => cases p; exacts [rfl, absurd rfl h]
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : prog.Shape profile where
  preparers := ⟨Subset.refl _, three⟩
  places p := by
    cases p <;> simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.span, covered]
    exact ⟨.odd (), rfl⟩
  depth := one_le_two
  claims c := c.elim
  outputs := nofun
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by
    have this (l : U.Line) : (prog.row c o W v l).prods = [] := by
      by_cases h : l = .place true
      · subst h
        rcases c with _ | _ | r
        exacts [rfl, rfl, r.elim]
      · rw [row_none _ _ _ _ _ h]
    rw [if_neg (by simp [Program.Folds])]
    exact .inl (by simp [Program.entries, this])

/-- The mask of the input and the cover, on values. -/
def mask (h : U.Hand) : Z := ∑ S : U.Sets, if 1 ∈ S.1 then 0 else (h.t S).1
def cover (h : U.Hand) : Z := ∑ S : U.Sets, (h.t S).2

theorem truth_input (h : U.Hand) (x e) : prog.truth h x e false = x 1 - mask h := by
  simp [Program.truth, Program.masked, Program.own, Points.at, without, mask]

theorem truth_open (h : U.Hand) (x e) : prog.truth h x e true = mask h - cover h + e false := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Program.wire, Points.at, covered, mask, cover, Program.before]

theorem truth_run (h : U.Hand) (x named) {r} (hr : 1 ≤ r) : prog.truth h x (prog.run h x named r) true = x 1 - cover h := by
  have f : prog.Formed false := show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide
  rw [truth_open, run_true f le_rfl hr, truth_input]
  ring

theorem run_open (h : U.Hand) (x named) {r} (hr : 2 ≤ r) : prog.run h x named r true = x 1 - cover h := by
  have f : prog.Formed true := trivial
  rw [run_true f one_le_two hr, truth_run _ _ _ (one_le_two.trans hr)]

theorem sum_eq {t t' : U.Sets → Z × Z} (k : known t = known t') (f : U.Sets → Z × Z → Z) :
    ∑ S, f S (t S) = ∑ S, f S (t' S) ↔ f U.plus (t U.plus) = f U.plus (t' U.plus) := by
  rw [← add_sum_erase _ _ (mem_univ U.plus), ← add_sum_erase _ _ (mem_univ U.plus),
    sum_congr rfl fun S hS => show _ = f S (t' S) by
      rw [show t S = t' S by simpa [known, ne_of_mem_erase hS] using congrFun k S], add_left_inj]

theorem mask_eq {h h' : U.Hand} (k : known h.t = known h'.t) : mask h = mask h' ↔ (h.t U.plus).1 = (h'.t U.plus).1 := by
  have := sum_eq k fun S t => if 1 ∈ S.1 then 0 else t.1
  rwa [if_neg (by decide), if_neg (by decide)] at this

theorem cover_eq {h h' : U.Hand} (k : known h.t = known h'.t) : cover h = cover h' ↔ (h.t U.plus).2 = (h'.t U.plus).2 :=
  sum_eq k fun _ t => t.2

theorem good : prog.Good matching profile := by
  have yes (p) : prog.Matched p := by
    cases p
    exacts [show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, trivial]
  refine ⟨shape, fun c W v _ a h l e => ?_, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l _ low => ?_,
    ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k l cov => ?_, fun k => absurd sealed k,
    fun k => absurd k not_linked⟩
  · by_cases k : l = .place true
    · subst k
      rw [sum_eq_single (.place true) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
        (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
      simpa using h
    · simp [row_none _ _ _ _ _ k, Row.value]
  · exact ⟨fun a _ k => Prod.ext (by simpa [pick, matching] using k false (yes _)) (by simpa [pick, matching] using k true (yes _)),
      fun m => ⟨(m false, m true), rfl, fun p _ => by cases p <;> simp [pick, matching]⟩⟩
  · cases p
    · rw [truth_input, truth_input, sub_right_inj, mask_eq k.1]
      rfl
    · rw [truth_open, truth_open, (mask_eq k.1).2 (low false (yes _) Nat.zero_lt_one), add_left_inj, sub_right_inj, cover_eq k.1]
      rfl
  · refine ⟨fun _ _ _ _ p ⟨_, _, k⟩ => ?_, fun _ _ p _ _ _ _ k => ?_, fun _ _ _ _ p => ?_, fun p _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals cases p <;> first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases p <;> cases k), by cases p <;> rfl⟩, fun d => ?_⟩
    have := cov true ⟨_, _, rfl⟩ d
    rw [run_open _ _ _ d, run_open _ _ _ d, sub_right_inj, cover_eq k.1] at this
    refine ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun j => ?_, fun _ => nofun⟩
    by_cases m : j ∈ U.plus.1 <;> simp [Program.held, m, this]

/-- The choice of the values 0 and 1 for holder 1. -/
def choice (x : Name) : U.Choice := ⟨1, x, fun b => b.toNat⟩

theorem blind (a a' : Z) : prog.Blind 1 a a' :=
  ⟨trivial, trivial, fun _ _ p => by cases p <;> exact ⟨nofun, fun _ _ => rfl⟩⟩

theorem fair (x) : (choice x).Fair profile :=
  ⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, fun y k => by cases k; exact ⟨sealed, blind ..⟩⟩

/-- **The program does not guard private values.** -/
theorem unguarded : ¬ prog.Guards matching := fun k => by
  let h : U.Hand := ⟨0, fun _ _ => none, 0, 0⟩
  let h' : U.Hand := ⟨pick (0, 1) 0, fun _ _ => none, 0, 0⟩
  have c : cover h = 0 := by simp [cover, h]
  have c' : cover h' = 1 := by simp [cover, h', pick, apply_ite Prod.snd]
  have := (k sealed h h' 0 (update 0 1 1) 0 2 ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ l => l.elim⟩
    ⟨funext fun S => by by_cases e : S = U.plus <;> simp [known, h, h', pick, e], rfl, rfl, rfl⟩ rfl (fun j => by
      by_cases e : j = 1
      · subst e
        exact .inr ⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, blind ..⟩
      · exact .inl (update_of_ne e ..).symm) le_rfl (by
      rintro (_ | _) (⟨_, _, _, e⟩ | ⟨_, _, e⟩) <;> cases e
      rw [truth_run _ _ _ one_le_two, truth_run _ _ _ one_le_two, c, c']
      simp)).1 1
  simp [Program.held, h, h', pick, plus_eq] at this

/-! ## The batch -/

/-- After the starts: the batch runs up to the pass of holder 1, who then reads. The event: the read is minus the shown value. -/
def rest (rid : Dg) : Prog U.Both (Both.Ans U) Prop := do
  let _ ← call (R := Both.Ans U) (.inr (.go 1 1))
  let _ ← call (R := Both.Ans U) (.inr (.go 2 1))
  let _ ← call (R := Both.Ans U) (.inr (.name rid 0))
  let _ ← call (R := Both.Ans U) (.inr (.name rid 0))
  let τ : U.Replies ← call (R := Both.Ans U) (.inr (.show rid {true}))
  let enter (j : Fin 4) : Prog U.Both (Both.Ans U) U.Replies := do
    let _ ← call (R := Both.Ans U) (.inl (.give j 1 fun _ => 0))
    call (R := Both.Ans U) (.inr (.enter j 1 τ 0))
  let _ ← enter 1
  let _ ← enter 1
  let _ ← enter 1
  let _ ← enter 2
  let _ ← enter 2
  let _ ← enter 2
  let _ ← call (R := Both.Ans U) (.inr (.judge 1 1 (some (rid, τ, fun _ => none, 0))))
  let o : Option Z ← call (R := Both.Ans U) (.inl (.peek 1 1 true))
  pure (o = some (-τ true))

/-- A call that is handed on. -/
abbrev on' (c : U.Both) : U.Choosing (Both.Ans U c) := call (R := Two (Both.Ans U) fun _ => Option (U.Dg × ℕ)) (.inl c)

/-- Holder 1 starts with the value of the choice and holder 2 with zero. Then the batch runs. -/
def reading : U.Choosing Prop := do
  let _ ← on' (.inr (.fix 0))
  let a : Option Dg ← on' (.inl (.draw 1))
  let a' : Option Dg ← on' (.inl (.draw 2))
  let o : Option (Dg × ℕ) ← call (R := Two (Both.Ans U) fun _ => Option (U.Dg × ℕ)) (.inr (choice (request a a')))
  let _ ← on' (.inl (.start 2 (request a a') 0))
  (rest ((o.map Prod.fst).getD default)).via on'

/-- The record of the batch. -/
def record (x : Name) (priv : Fin 4 → Option Z) (stage : ℕ) (given : Fin 4 → ℕ → Option U.Replies) : U.Record :=
  ⟨x, ⟨prog, x.salt, fun _ _ => x.source⟩, 0, 0, priv, 0, stage, given, fun _ _ => none, fun _ => none, False, none⟩

/-- The state of the functionality after the salts. -/
def state (t : Dg → Z × Z) (salt : Fin 4 → Option Dg) (stand : Fin 4 → ℕ → U.Stand) (entry : Fin 4 → ℕ → Option (Z → Unit))
    (went : Fin 4 → ℕ → Option (U.Program × Dg)) (records : Dg → Option U.Record) : U.Func :=
  { first (G := U) t with
    known := some 0, count := update (update 0 1 1) 2 1, salt := salt, stand := stand, entry := entry, went := went
    records := records }

theorem cover_streams (t salt stand entry went records rid) (B : U.Record) :
    cover (B.hand ((state t salt stand entry went records).streams prog rid)) = (t rid).2 := by
  simp [cover, Record.hand, state, first, Func.streams, pick, apply_ite Prod.snd]

theorem enter_record (x priv n given t a j r e y o u) :
    (record x priv n given).enter t a j r e y o u = (0, record x priv n (put (G := U) given j r (some e))) := by
  have no : ¬ (1 = j ∧ j ∈ U.plus.1) := by rintro ⟨rfl, k⟩; revert k; decide
  simp only [Record.enter, record]
  refine Prod.ext (funext fun p => ?_) ?_
  · cases p <;> simp [no]
  · dsimp only
    congr 1 <;> funext p <;> cases p <;> simp [no]

theorem records_self (t salt stand entry went rid) (B : U.Record) :
    (state t salt stand entry went (update (fun _ => none) rid (some B))).records rid = some B := by simp [state]

/-- A party is given an entry and enters its next round. -/
theorem enter_plays {t salt stand entry went rid x priv given a} {j : Fin 4} {r : ℕ} {τ : U.Replies} {T Q}
    (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) (hs : stand j 1 = .going rid r) (hp : priv j = some a) (hr : r ≤ 3)
    (k : ∀ entry e, (r = 3 → e true = τ true) → Q 0 (state t salt (put (G := U) stand j 1 (.going rid (r + 1))) entry went
      (update (fun _ => none) rid (some (record x priv 2 (put (G := U) given j r (some e)))))) T) :
    Plays profile (fun _ => matching) (do
      let _ ← call (R := Both.Ans U) (.inl (.give j 1 fun _ => 0))
      call (R := Both.Ans U) (.inr (.enter j 1 τ 0)))
      (state t salt stand entry went (update (fun _ => none) rid (some (record x priv 2 given)))) T Q := by
  refine plays_pure () rfl ?_
  show Ends (adversary (fun _ => matching) (.enter j 1 τ 0) _) T fun r T' => Q r.1 r.2 T'
  have hp' : (record x priv 2 given).priv j = some a := hp
  simp only [adversary, state, hs, put_self, update_self, hp']
  rw [if_pos ⟨hj, hr, hr⟩]
  intro u
  simp only [enter_record, Func.note, update_idem]
  exact k _ _ fun e => by subst e; rfl

theorem allows {x priv given a v} {u : U.Sets → Z × Z} {τ : U.Replies} (hp : priv 1 = some v)
    (hτ : τ true = v - cover ((record x priv 2 given).hand u))
    (hg : ∀ j : Fin 4, j = 1 ∨ j = 2 → (given j 1).isSome ∧ (given j 2).isSome ∧ ∃ e, given j 3 = some e ∧ e true = τ true) :
    (record x priv 2 given).Allows u a τ := by
  have run : (record x priv 2 given).run u a true = τ true := by
    rw [hτ]
    exact (run_open _ _ _ le_rfl).trans (by simp [Record.privs, record, hp])
  refine ⟨id, le_rfl, funext fun p => by cases p; exacts [rfl, run.symm], fun j hj hc r h₁ h₂ => ?_, nofun, fun c => c.elim,
    fun k => absurd k not_linked, fun _ _ _ => trivial⟩
  obtain ⟨g₁, g₂, e, g₃, he⟩ := hg j (by fin_cases j <;> simp [record] at hj hc ⊢)
  obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by have : r ≤ 3 := h₂; omega
  · obtain ⟨e, k⟩ := Option.isSome_iff_exists.1 g₁
    exact ⟨e, k, funext fun p => by cases p <;> rfl⟩
  · obtain ⟨e, k⟩ := Option.isSome_iff_exists.1 g₂
    exact ⟨e, k, funext fun p => by cases p <;> rfl⟩
  · exact ⟨e, g₃, funext fun p => by cases p; exacts [rfl, he.trans run.symm]⟩

theorem rest_plays (t : Dg → Z × Z) (v : Z) (x : Name) (rid : Dg) (salt) {priv : Fin 4 → Option Z} (p₁ : priv 1 = some v)
    (p₂ : priv 2 = some 0) (T) : Plays profile (fun _ => matching) (rest rid)
      (state t salt (put (G := U) (put (G := U) (fun _ _ => .idle) 1 1 (.joined rid)) 2 1 (.joined rid)) (fun _ _ => none)
        (fun _ _ => none) (update (fun _ => none) rid (some (record x priv 0 fun _ _ => none)))) T fun a _ _ => a ↔ v = 0 := by
  have joined (n g) : (record x priv n g).Joined := fun j hj hc => by fin_cases j <;> simp [p₁, p₂, record] at *
  refine plays_pure () (by simp only [code, adversary, state, put_ne (G := U) _ _ (by decide : ¬ ((1 : Fin 4) = 2 ∧ 1 = 1)), put_self,
    update_self, if_pos (joined _ _)]; rfl) ?_
  refine plays_pure () (by simp only [code, adversary, put_ne (G := U) _ _ (by decide : ¬ ((2 : Fin 4) = 1 ∧ 1 = 1)), put_self,
    update_self, if_pos (joined _ _)]; rfl) ?_
  obtain ⟨stand, went, s₁, s₂, w₁, e⟩ : ∃ (stand : Fin 4 → ℕ → U.Stand) (went : Fin 4 → ℕ → Option (U.Program × Dg)),
      stand 1 1 = .going rid 1 ∧ stand 2 1 = .going rid 1 ∧ went 1 1 = some (prog, rid) ∧
      stand = put (G := U) (put (G := U) (put (G := U) (put (G := U) (fun _ _ => .idle) 1 1 (.joined rid)) 2 1 (.joined rid)) 1 1
        (.going rid 1)) 2 1 (.going rid 1) ∧
      went = put (G := U) (put (G := U) (fun _ _ => none) 1 1 (some (prog, rid))) 2 1 (some (prog, rid)) :=
    ⟨_, _, by simp [put], by simp [put], by simp [put], rfl, rfl⟩
  refine plays_at (state t salt stand (fun _ _ => none) went
    (update (fun _ => none) rid (some (record x priv 0 fun _ _ => none)))) (by rw [e.1, e.2]; rfl) ?_
  clear e
  have name (n : ℕ) (hn : n < 2) : code profile (fun _ => matching) (.inr (.name rid 0)) (state t salt stand (fun _ _ => none) went
      (update (fun _ => none) rid (some (record x priv n fun _ _ => none)))) = pure ((), state t salt stand (fun _ _ => none) went
      (update (fun _ => none) rid (some (record x priv (n + 1) fun _ _ => none)))) := by
    simp only [code, adversary, state, update_self]
    rw [if_pos ⟨joined _ _, hn⟩]
    simp only [Func.note, record, update_idem]
    congr
    exact funext fun p => ite_self _
  refine plays_pure () (name 0 (by decide)) (plays_pure () (name 1 (by decide)) ?_)
  refine plays_pure (fun p => if p then v - (t rid).2 else 0) (congrArg (fun a => pure (a, _)) (funext fun p => ?_)) ?_
  · simp only [state, update_self]
    cases p
    · exact dif_neg fun k => by simpa using k.2.1
    · rw [dif_pos ⟨joined _ _, mem_singleton_self _, Nat.le_succ 2, .inr ⟨_, _, _, rfl⟩, 1, v, p₁⟩]
      refine (truth_run _ _ _ one_le_two).trans ?_
      rw [if_pos rfl, ← cover_streams t salt stand (fun _ _ => none) went _ rid]
      simp only [Record.privs, record, p₁, Option.getD_some]
      rfl
  refine .bind (enter_plays (r := 1) (by decide) s₁ p₁ (by decide) fun _ e₁ _ => ?_)
  refine .bind (enter_plays (r := 2) (by decide) (by simp [put]) p₁ (by decide) fun _ e₂ _ => ?_)
  refine .bind (enter_plays (r := 3) (by decide) (by simp [put]) p₁ (by decide) fun _ e₃ h₃ => ?_)
  refine .bind (enter_plays (r := 1) (by decide) (by simp [put, s₂]) p₂ (by decide) fun _ e₄ _ => ?_)
  refine .bind (enter_plays (r := 2) (by decide) (by simp [put]) p₂ (by decide) fun _ e₅ _ => ?_)
  refine .bind (enter_plays (r := 3) (by decide) (by simp [put]) p₂ (by decide) fun entry e₆ h₆ => ?_)
  refine plays_pure () (code_pass (rid := rid) (r := 4) (x := v) (by simp [state, put]) (records_self ..) p₁
    (allows p₁ (congrArg (v - ·) (cover_streams ..).symm) (by rintro _ (rfl | rfl) <;> simp [put, h₃, h₆])) rfl rfl) ?_
  refine plays_pure (some (t rid).2) (congrArg (fun a => pure (a, _)) ?_) ?_
  · simp only [Func.note, state, w₁, Option.bind_some, update_self, if_true]
    rw [if_pos ⟨_, rfl, rfl⟩]
    simp [Program.held, Func.streams, pick, first, plus_eq]
  · show (some _ = some _) ↔ _
    simp [eq_sub_iff_add_eq]

theorem reading_plays (b : Bool) (t : Dg → Z × Z) : Plays profile (fun _ => matching) (reading.via (picking profile b)) (first t)
    (fun _ => none) fun a _ _ => a ↔ (b.toNat : Z) = 0 := by
  simp only [reading, on', via_bind, via_call, via_via, picking, if_pos (fair _), via_self]
  refine plays_pure () rfl (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a
  refine plays_call ?_
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a'
  obtain ⟨x, hx, h₁, h₂⟩ : ∃ x, request (some a) (some a') = x ∧ x.salt 1 = a ∧ x.salt 2 = a' :=
    ⟨_, rfl, by simp [request], by simp [request]⟩
  have c₁ : (update (update 0 1 1) 2 1 : Fin 4 → ℕ) 1 = 1 := by simp
  have stood (u : Fin 4 → U.Store) : u = fun _ _ _ => none := funext fun _ => funext fun _ => funext fun l => l.elim
  refine ends_pure.2 ?_
  dsimp only [Function.comp]
  rw [hx]
  refine plays_at (state t (update (update (fun _ => none) 1 (some a)) 2 (some a')) (fun _ _ => .idle) (fun _ _ => none)
    (fun _ _ => none) fun _ => none) (by rw [stood (update _ _ _)]; rfl) (plays_call ?_)
  simp only [code, user, choice]
  rw [if_pos ⟨by simp, by simp [state, h₁], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid T₁ k₁ _
  refine ends_pure.2 ?_
  erw [if_pos (by exact ⟨rfl, rfl⟩)]
  refine plays_at (state t (update (update (update (fun _ => none) 1 (some a)) 2 (some a')) 1 none)
    (put (G := U) (fun _ _ => .idle) 1 1 (.joined rid)) (fun _ _ => none) (fun _ _ => none)
    (update (fun _ => none) rid (some (record x (update (fun _ => none) 1 (some (b.toNat : Z))) 0 fun _ _ => none))))
    (by simp only [state, c₁, Func.note, record]; congr) (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by simp, by simp [state, h₂], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid' T₂ k₂ g₂
  obtain rfl := g₂.eq k₁ k₂
  refine ends_pure.2 ?_
  simp only [state, update_self, Option.getD_some]
  rw [if_pos ⟨rfl, by simp [record]⟩]
  refine plays_at _ ?_ (rest_plays t b.toNat x rid' (update (update (update (update (fun _ => none) 1 (some a)) 2 (some a')) 1 none) 2 none)
    (priv := update (update (fun _ => none) 1 (some (b.toNat : Z))) 2 (some 0)) (by simp) (by simp) _)
  simp only [state, Func.note, update_idem]
  rfl

/-- The claim `HidesPrivate` for programs that read no result, with no premise on late reads and outputs with an address. -/
def HidesUnguarded : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : G.Choosing α),
    A.Calls (fun | .inl (.inl (.result ..)) => true | _ => false) 0 →
      (func X M).law (A.via (picking X false)) = (func X M).law (A.via (picking X true))

/-- **A late read shows the private value under a cover.** -/
theorem late_shows_private : ¬ HidesUnguarded := fun h => by
  refine law_ne (E := id) (fun t => (reading_plays false t).mono fun _ _ _ k => k.2 (by simp))
    (fun t => (reading_plays true t).mono fun _ _ _ k e => by simpa using k.1 e)
    (h U (Subset.refl _) profile (fun _ => matching) (fun x y k => by cases k; exact good) Prop reading
      (by simp [reading, rest, on', Prog.Calls, call, bind, Prog.bind, pure, Prog.via]))

end SeedEngine.Witness.Unguarded
