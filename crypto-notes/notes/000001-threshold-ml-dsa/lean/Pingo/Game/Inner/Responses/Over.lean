import Pingo.Game.Inner.Base

/-! # Pingo: what only responses, parts and guesses at a key read

All other calls of stages 9 and 10 neither read nor change the masks of honest pairs, the locks, the keys and the values. -/
noncomputable section
namespace Pingo.Game.Resp
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

/-- For each view, a mask for each pair of places. -/
abbrev Pairs (Γ : Family) := Dig → Place Γ → Place Γ → Vec 5 Fq
/-- The table with new masks for pairs. -/
def remask (H : Hid Γ) (M : Pairs Γ) : Hid Γ
  | .mask vw => Sum.elim (fun U => H (.mask vw) (.inl U)) fun p => M vw p.1 p.2
  | c => H c
/-- The masks for pairs in a table. -/
def masks (H : Hid Γ) : Pairs Γ := fun vw a b => H (.mask vw) (.inr (a, b))
theorem remask_masks (H : Hid Γ) : remask H (masks H) = H := by
  funext c i; cases c <;> first | rfl | (cases i <;> rfl)
theorem remask_remask (H : Hid Γ) (M M' : Pairs Γ) : remask (remask H M) M' = remask H M' := by
  funext c i; cases c <;> first | rfl | (cases i <;> rfl)
theorem masks_remask (H : Hid Γ) (M : Pairs Γ) : masks (remask H M) = M := rfl

/-- The fields that other calls leave alone. -/
structure Extra (Γ : Family) where
  (tapes : Tapes Γ) (M : Pairs Γ) (lock : Dig → Place Γ → Option (Vec 5 Fq)) (key : Dig → Party Γ → Option F)
  (locks : Dig → Option (Place Γ → Vec 5 Fq)) (value : Dig → Place Γ → Vec 5 Fq)
def lay (e : Extra Γ) (s : St Γ) : St Γ :=
  { s with tapes := e.tapes, hid := remask s.hid e.M, lock := e.lock, key := e.key, locks := e.locks, value := e.value }
def extra (s : St Γ) : Extra Γ := ⟨s.tapes, masks s.hid, s.lock, s.key, s.locks, s.value⟩
theorem lay_extra (s : St Γ) : lay (extra s) s = s := by simp only [lay, extra, remask_masks]

/-- The calls apart from responses, parts and guesses at a key. -/
def Other : Inner Γ → Prop
  | .respond .. | .part .. | .tryKey .. => False
  | _ => True

variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {e : Extra Γ} {s : St Γ}
section Tapes
variable (L L' : Layout Γ) (T : Tapes Γ) (H : Hid Γ) (M : Pairs Γ)
theorem cells_elem (x) : cellsAt (merge C L T (remask H M)) L' (.elem x) = cellsAt (merge C L T H) L' (.elem x) := rfl
theorem pieces_remask : piecesAt (merge C L T (remask H M)) L' = piecesAt (merge C L T H) L' := rfl
theorem bits_remask : bitsAt (merge C L T (remask H M)) L' = bitsAt (merge C L T H) L' := rfl
theorem masksAt_remask : masksAt (merge C L T (remask H M)) L' = masksAt (merge C L T H) L' := rfl
theorem fold_remask : foldMask (merge C L T (remask H M)) L' = foldMask (merge C L T H) L' := rfl
theorem known_remask : known C (merge C L T (remask H M)) L' = known C (merge C L T H) L' := rfl
theorem coins_remask (E a b) : Ideal.coins ⟨merge C L T (remask H M), E, a, b⟩ = Ideal.coins ⟨merge C L T H, E, a, b⟩ := rfl
end Tapes

theorem base_lay (h : e.tapes = s.tapes) (x : Inner Γ)
    (hx : match x with
      | .read .. | .pool .. | .coins .. | .kappa .. | .list .. | .point .. | .toss .. | .content .. | .bind .. | .weights ..
      | .coin .. | .view .. => True
      | _ => False) :
    base C key part l x (lay e s) = (fun r => (r.1, lay e r.2)) <$> base C key part l x s := by
  obtain ⟨T, M, a, b, c, d⟩ := e
  subst h
  cases x <;> try exact hx.elim
  all_goals simp only [base, truth, layoutFor, map_pure, Functor.map_map, Option.elim_none]
  case read => rfl
  case coins pid => cases l.layout pid <;> rfl
  case kappa pid n j => cases l.layout pid <;> rfl
  case point lst j =>
    cases (l.listed lst).bind l.layout
    · rfl
    · simp only [Option.elim_some, lay, St.at, cells_elem]
  case weights ct j w => 
    simp only [lay]
    cases l.place ct <;> cases l.proved ct j <;> cases s.vals ct j <;>
      simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.elim_none, Option.elim_some, Option.map_some,
        Option.map_none, Option.pure_def, St.at, fold_remask]
  case coin ct j x =>
    simp only [lay]
    cases l.place ct <;> cases l.proved ct j <;>
      simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.elim_none, Option.elim_some, Option.map_some,
        Option.map_none, Option.pure_def, St.at, fold_remask]

theorem commit_lay (n : ℕ) (hn : ¬ n < 7) (L pid b k j w) :
    (lay e s).commit key part n L pid b k j w = lay e <$> s.commit key part 10 L pid b k j w := by
  simp only [St.commit, if_neg hn, show ¬ 10 < 7 by decide, if_false, lay]
  cases s.late pid b k j
  · simp only [Option.elim_none, map_pure]; rfl
  · simp only [Option.elim_some, Functor.map_map]; rfl
theorem opens_lay (n : ℕ) (hn : ¬ n < 7) (hn' : n < 14) (ct j last) :
    opens key part n l ct j last (lay e s) = (fun r => (r.1, lay e r.2)) <$> opens key part 10 l ct j last s := by
  simp only [opens, St.nonce, if_neg hn, if_pos hn', show ¬ 10 < 7 by decide, show 10 < 14 by decide, if_false, if_true, pure_bind]
  cases l.place ct
  · rfl
  · simp only [Option.elim_some, map_bind, map_pure]
    cases last <;> rfl
theorem scores_lay (h : e.tapes = s.tapes) (n : ℕ) (hn' : n < 13) (pid b k j c) :
    scores C part n l pid b k j c (lay e s) = (fun r => (r.1, lay e r.2)) <$> scores C part 10 l pid b k j c s := by
  obtain ⟨T, M, a, b, c, d⟩ := e
  subst h
  simp only [scores, if_pos hn', show 10 < 13 by decide, if_true, lay]
  cases l.layout pid
  · rfl
  cases s.late pid _ k j
  · rfl
  · simp only [Option.bind_some, Option.map_some, Option.elim_some, map_bind, map_pure]; rfl
theorem ite_same {α : Type} {c : Prop} {i i' : Decidable c} {a b a' b' : α} (h : a = a') (h' : b = b') :
    @ite α c i a b = @ite α c i' a' b' := by rw [h, h', Subsingleton.elim i i']
theorem pair_ite {α : Type} (c : Prop) [Decidable c] (a b : α × St Γ) :
    ((ite c a b).1, lay e (ite c a b).2) = ite c (a.1, lay e a.2) (b.1, lay e b.2) := by split <;> rfl
theorem pair_elim {α β : Type} (o : Option β) (a : α × St Γ) (k : β → α × St Γ) :
    ((o.elim a k).1, lay e (o.elim a k).2) = o.elim (a.1, lay e a.2) fun v => ((k v).1, lay e (k v).2) := by cases o <;> rfl
theorem proves_lay (h : e.tapes = s.tapes) (n : ℕ) (hn : 8 ≤ n) (hn' : n < 12) (ct k j) :
    proves C key part n l ct k j (lay e s) = (fun r => (r.1, lay e r.2)) <$> proves C key part 10 l ct k j s := by
  obtain ⟨T, M, a, b, c, d⟩ := e
  subst h
  simp only [proves, if_neg (show ¬ n < 7 by omega), if_pos hn', hn, show ¬ 10 < 7 by decide, show 10 < 12 by decide,
    show 8 ≤ 10 by decide, if_true, if_false, true_and]
  simp only [show (lay ⟨s.tapes, M, a, b, c, d⟩ s).late = s.late from rfl]
  generalize Option.bind (l.place ct) _ = o
  cases o
  · rfl
  · simp only [Option.elim_some, map_bind, map_pure, pair_ite, pair_elim]
    simp only [lay, St.at, masksAt_remask, known_remask]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun y => congrArg _ ?_))
    exact ite_same rfl (congrArg _ (funext fun v => ite_same rfl rfl))

/-- Other calls commute with a change of these fields. -/
theorem stage_lay (h : e.tapes = s.tapes) {n : ℕ} (hn : n = 9 ∨ n = 10) {x : Inner Γ} (hx : Other x) {τ : Type}
    (g : (y : Bytes) → τ → PMF (Out × τ)) (t : τ) :
    lawWith g (stage C key part n l x (lay e s)) t = lawWith g ((fun r => (r.1, lay e r.2)) <$> stage C key part 10 l x s) t := by
  have h1 : 9 ≤ n := by omega
  have h2 : n < 11 := by omega
  have lt (m : ℕ) (hm : m ≤ 9) : (n < m) = False := eq_false (by omega)
  have gt (m : ℕ) (hm : 11 ≤ m) : (n < m) = True := eq_true (by omega)
  cases x <;> try exact hx.elim
  all_goals simp (disch := decide) only [stage, lt, gt, if_true, if_false, Nat.reduceLT, map_pure, Functor.map_map]
  all_goals first
    | rw [base_lay h _ trivial]
    | rw [opens_lay n (by omega) (by omega)]
    | rw [scores_lay h n (by omega)]
    | rw [proves_lay h n (by omega) (by omega)]
    | skip
  case leaf => rfl
  case cells pid b k j w =>
    cases l.layout pid
    · rfl
    · simp only [Option.elim_some, commit_lay n (by omega), map_bind, Functor.map_map, lawWith_sample_seq]
      exact PMF.bind_map ..
/-- They keep these fields. -/
theorem stage_keeps {x : Inner Γ} (hx : Other x) {τ : Type} {g : (y : Bytes) → τ → PMF (Out × τ)} {t : τ} :
    ∀ r ∈ (lawWith g (stage C key part 10 l x s) t).support, extra r.1.2 = extra s := fun r hr => by
  rw [← lay_extra s, stage_lay rfl (.inr rfl) hx, mem_lawWith_map] at hr
  obtain ⟨y, -, rfl⟩ := hr; rfl
end Pingo.Game.Resp
