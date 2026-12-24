import LargeTables.Witness.Honest.Game

/-! # Key generation at one point: the collections and the lists in the game -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val}
  {k : (z : F.Table) → z.Val} {C' : Finset p.Party} {N : ℕ} {E : Ports F Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {key : KeyOnly.Key}
  {ν : Shares → PMF Pair} {s : F.Home} {u : τ} {l : F.Label} {o₁ o₂ : p.Party → F.setting.Outs} {y : p.Party → F.Entries}

variable (k) in
/-- The message of a list. -/
def sent (l : F.Label) (y : p.Party → F.Entries) (j : p.Party) : Option F.Sent :=
  some (y j, fun i => if i ∈ (∅ : Finset p.Party)ᶜ.erase j then k (.mac l j i (y j)) else 0)
theorem points_sent : pointsOf (sent k l y) = y := rfl
theorem plain_tags (c : p.Party → Prop) [DecidablePred c] (z : p.Party → F.Table) (v : (i : p.Party) → (z i).Val → F.Mac) :
    plainOn H g k (each p.N fun i => if c i then v i <$> look (z i) else pure 0 : F.Code Q A _) = pure fun i => if c i then v i (k (z i)) else 0 := by
  rw [plainOn, via_each, ← each_pure]
  congr 1; funext i; split_ifs
  · exact (plain_map ..).trans (by rw [plain_look]; rfl)
  · rfl
theorem plain_list (j : p.Party) (a b : F.setting.Outs) : plainOn H g k (s.list ∅ j l a b (y j) : F.Code Q A _) = pure (sent k l y j, s.at j (.listed l a b (y j))) := by
  have := plain_tags (H := H) (g := g) (k := k) (Q := Q) (A := A) (fun i => i ∈ (∅ : Finset p.Party)ᶜ.erase j) (fun i => .mac l j i (y j)) fun _ => id
  simp only [id_map] at this
  rw [Home.list, plain_bind, this]; rfl
/-- A loop of moves that change the memory holder by holder. -/
theorem loop_pure {γ : Type} [Inhabited γ] (S : Finset p.Party → F.Home) {b : p.Party → γ} {f : p.Party → F.Player Z β B γ} {s' : F.Home} (h₀ : S ∅ = s) (h₁ : S univ = s')
    (step : ∀ D j, j ∉ D → (b j, S (insert j D), u) ∈ (lawWith (stepOn H g k C' N E h false key ν) (f j) (S D, u)).support) :
    (b, s', u) ∈ (lawWith (stepOn H g k C' N E h false key ν) (every f) (s, u)).support := by
  obtain ⟨r, hr, e₁, e₂⟩ := every_some (h := stepOn H g k C' N E h false key ν) (f := f) (b := b) (Inv := fun D t => t = (S D, u))
    (fun D j _ hj i => i ▸ ⟨_, step D j hj, rfl, congrArg (fun x => (S x, u)) (by ext; simp)⟩) rfl
  rw [← h₀, ← h₁, ← e₁, ← e₂]; exact hr
/-- The stages after the holders in D have moved. -/
def moved (s : F.Home) (next : p.Party → F.Stage) (D : Finset p.Party) : F.Home := { s with stage := fun j => if j ∈ D then next j else s.stage j }
theorem moved_at (next : p.Party → F.Stage) (D : Finset p.Party) (j : p.Party) : (moved s next D).at j (next j) = moved s next (insert j D) := by
  simp only [moved, Home.at]; congr 1; funext i; by_cases e : i = j <;> simp [e, update_apply]
theorem moved_empty (next : p.Party → F.Stage) : moved s next ∅ = s := by simp [moved]
theorem moved_univ (next : p.Party → F.Stage) : moved s next univ = { s with stage := next } := by simp [moved]

theorem moved_stage {next : p.Party → F.Stage} {D : Finset p.Party} {j} (hj : j ∉ D) : (moved s next D).stage j = s.stage j := if_neg hj

theorem collect_first {n g₁} (hs : ∀ j, s.stage j = .joined ∧ s.runs j n = some .first) (res : ∀ j, lawWith h (E.result j n) u = .pure (some (g₁, o₁ j), u)) :
    (sent k { number := 1, first := g₁ } fun j => firstList (o₁ j),
      { s with stage := fun j => .listed { number := 1, first := g₁ } (o₁ j) (fun _ _ => none) (firstList (o₁ j)) }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (every fun j => turned β B (.collect j n)) (s, u)).support := by
  refine loop_pure (moved s _) (moved_empty _) (moved_univ _) fun D j hj => mem_turned.2 ?_
  have r : (moved s (fun j => .listed { number := 1, first := g₁ } (o₁ j) (fun _ _ => none) (firstList (o₁ j))) D).runs j n = some .first := (hs j).2
  simp only [turn, r, Option.elim_some, plain_bind, plain_port, lawWith_seq, res, PMF.pure_bind, moved_stage hj, (hs j).1]
  rw [plain_list (y := fun j => firstList (o₁ j)), moved_at (fun j => .listed { number := 1, first := g₁ } (o₁ j) (fun _ _ => none) (firstList (o₁ j)))]
  exact mem_lawWith_pure.2 rfl
theorem collect_second {n g₁ o g₂} (hs : ∀ j, s.stage j = .second l (o₁ j) ∧ s.runs j n = some (.second g₁ o))
    (res : ∀ j, lawWith h (E.result j n) u = .pure (some (g₂, o₂ j), u)) :
    (sent k { l with number := 2, second := some g₂ } fun j => secondList (o₁ j) (o₂ j) (k (.weights g₂)), { s with
      stage := fun j => .listed { l with number := 2, second := some g₂ } (o₁ j) (o₂ j) (secondList (o₁ j) (o₂ j) (k (.weights g₂))) }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (every fun j => turned β B (.collect j n)) (s, u)).support := by
  refine loop_pure (moved s _) (moved_empty _) (moved_univ _) fun D j hj => mem_turned.2 ?_
  have r : (moved s (fun j => .listed { l with number := 2, second := some g₂ } (o₁ j) (o₂ j) (secondList (o₁ j) (o₂ j) (k (.weights g₂)))) D).runs j n =
    some (.second g₁ o) := (hs j).2
  have w {γ : Type} (f : Frame.Weights → F.Code Q A γ) : plainOn H g k (look (.weights g₂) >>= f) = plainOn H g k (f (k (.weights g₂))) :=
    (plain_bind ..).trans (by rw [plain_look]; rfl)
  simp only [turn, r, Option.elim_some]
  rw [plain_bind]
  simp only [plain_port, lawWith_seq, res, PMF.pure_bind, moved_stage hj, (hs j).1]
  rw [w, plain_list (y := fun j => secondList (o₁ j) (o₂ j) (k (.weights g₂))),
    moved_at (fun j => .listed { l with number := 2, second := some g₂ } (o₁ j) (o₂ j) (secondList (o₁ j) (o₂ j) (k (.weights g₂))))]
  exact mem_lawWith_pure.2 rfl
/-- The label after a list. -/
def after (l : F.Label) (y : p.Party → F.Entries) : F.Label := { l with number := l.number + 1, shown := l.shown ++ [fun a => Entries.at y (.inr a)] }
/-- A true reply passes the test of points and MACs. -/
theorem take_true {j} (hs : s.stage j = .listed l (o₁ j) (o₂ j) (y j)) (fit : ∀ i, Entries.at y (.inl i) = y i) :
    let v := fun a => Entries.at y (.inr a)
    plainOn H g k (turn ∅ C' N E none key.1.2 (fun _ => masks) (fourthList · key.1.2) ν
      (.take j (∑ i ∈ univ.erase j, ((sent k l y i).map (·.2 j)).getD 0) (pointsOf (sent k l y))) s) = plainOn H g k
      (if l.number = 1 then pure (none, s.at j (if ∃ i, (opened v).number i = 2 ^ 64 - 1 then .stopped else .opened (after l y) (o₁ j) (opened v)))
      else if l.number = 2 then (if Frame.Passes v (opened (l.shown.headD v)) then { s with seeded := True }.list ∅ j (after l y) (o₁ j) (o₂ j) (thirdList (o₁ j))
        else pure (none, s.at j .stopped))
      else if l.number = 3 then s.list ∅ j (after l y) (o₁ j) (o₂ j) (fourthList (o₂ j) key.1.2 j)
      else let c : Public := ((seedOf (l.shown.getLastD v), key.1.2), imageOf v); pure (none, { s.at j (.stored (some l.first)) with
        split := s.split ∨ ∃ k' ∈ s.desk.book.key, k' ≠ c
        desk := { s.desk with
          book := { s.desk.book with key := some (s.desk.book.key.getD c) }
          mine := update s.desk.mine j { s.desk.mine j with key := keyOf (o₁ j) (o₂ j) } } })) := by
  have := plain_tags (H := H) (g := g) (k := k) (Q := Q) (A := A) (fun i => i ∈ (∅ : Finset p.Party)ᶜ.erase j) (fun i => .mac l i j (Entries.at y (.inl i))) fun _ => id
  simp only [id_map] at this
  have sum : ∑ i ∈ univ.erase j, ((sent k l y i).map (·.2 j)).getD 0 = ∑ i, if i ∈ (∅ : Finset p.Party)ᶜ.erase j then id (k (.mac l i j (Entries.at y (.inl i)))) else 0 := by
    rw [← sum_filter, compl_empty, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi => (if_pos (by simpa using (ne_of_mem_erase hi).symm)).trans (congrArg (fun e => (k (.mac l i j e) : F.Mac)) (fit i).symm)
  simp only [turn, hs, points_sent, plain_bind, this, pure_bind, sum, fit j, ne_eq, not_true_eq_false, or_self, if_false]
  rfl
variable (hs : ∀ j, s.stage j = .listed l (o₁ j) (o₂ j) (y j)) (fit : ∀ i, Entries.at y (.inl i) = y i)
include hs fit
theorem take_first (n : l.number = 1) (top : ∀ i, (opened fun a => Entries.at y (.inr a)).number i ≠ 2 ^ 64 - 1) :
    ((fun _ => none), { s with stage := fun j => .opened (after l y) (o₁ j) (opened fun a => Entries.at y (.inr a)) }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (listOn β B (sent k l y)) (s, u)).support := by
  refine loop_pure (moved s _) (moved_empty _) (moved_univ _) fun D j hj => mem_turned.2 ?_
  rw [if_neg Bool.false_ne_true, take_true ((moved_stage hj).trans (hs j)) fit, if_pos n, if_neg (not_exists.2 top),
    moved_at (fun j => .opened (after l y) (o₁ j) (opened fun a => Entries.at y (.inr a)))]
  exact mem_lawWith_pure.2 rfl
theorem take_second [Nonempty p.Party] (n : l.number = 2) (pass : Frame.Passes (fun a => Entries.at y (.inr a)) (opened (l.shown.headD fun a => Entries.at y (.inr a)))) :
    (sent k (after l y) fun j => thirdList (o₁ j), { s with seeded := True, stage := fun j => .listed (after l y) (o₁ j) (o₂ j) (thirdList (o₁ j)) }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (listOn β B (sent k l y)) (s, u)).support := by
  refine loop_pure (fun D => moved (if D = ∅ then s else { s with seeded := True }) (fun j => .listed (after l y) (o₁ j) (o₂ j) (thirdList (o₁ j))) D)
    (by rw [if_pos rfl, moved_empty]) (by rw [if_neg univ_nonempty.ne_empty, moved_univ]) fun D j hj => mem_turned.2 ?_
  rw [if_neg Bool.false_ne_true, take_true ((moved_stage hj).trans (by split_ifs <;> exact hs j)) fit, if_neg (by omega), if_pos n, if_pos pass,
    plain_list (y := fun j => thirdList (o₁ j)), if_neg (insert_ne_empty _ _), ← moved_at]
  exact mem_lawWith_pure.2 (by split_ifs <;> rfl)
theorem take_third (n : l.number = 3) :
    (sent k (after l y) fun j => fourthList (o₂ j) key.1.2 j, { s with stage := fun j => .listed (after l y) (o₁ j) (o₂ j) (fourthList (o₂ j) key.1.2 j) }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (listOn β B (sent k l y)) (s, u)).support := by
  refine loop_pure (moved s _) (moved_empty _) (moved_univ _) fun D j hj => mem_turned.2 ?_
  rw [if_neg Bool.false_ne_true, take_true ((moved_stage hj).trans (hs j)) fit, if_neg (by omega), if_neg (by omega), if_pos n,
    plain_list (y := fun j => fourthList (o₂ j) key.1.2 j), moved_at (fun j => .listed (after l y) (o₁ j) (o₂ j) (fourthList (o₂ j) key.1.2 j))]
  exact mem_lawWith_pure.2 rfl
theorem take_fourth [Nonempty p.Party] (n : l.number = 4) (hk : s.desk.book.key = none) (sp : ¬ s.split) {c : Public}
    (hc : ((seedOf (l.shown.getLastD fun a => Entries.at y (.inr a)), key.1.2), imageOf fun a => Entries.at y (.inr a)) = c) :
    ((fun _ => none), { s with
      stage := fun _ => .stored (some l.first)
      desk := { s.desk with book := { s.desk.book with key := some c }, mine := fun j => { s.desk.mine j with key := keyOf (o₁ j) (o₂ j) } } }, u) ∈
      (lawWith (stepOn H g k C' N E h false key ν) (listOn β B (sent k l y)) (s, u)).support := by
  refine loop_pure (fun D => { s with
      stage := fun j => if j ∈ D then .stored (some l.first) else s.stage j
      desk := { s.desk with
        book := { s.desk.book with key := if D = ∅ then none else some c }
        mine := fun j => if j ∈ D then { s.desk.mine j with key := keyOf (o₁ j) (o₂ j) } else s.desk.mine j } })
    (by simp only [notMem_empty, if_false, if_true, ← hk]) (by simp only [mem_univ, if_true, if_neg univ_nonempty.ne_empty]) fun D j hj => mem_turned.2 ?_
  rw [if_neg Bool.false_ne_true, take_true ((if_neg hj).trans (hs j)) fit, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine mem_lawWith_pure.2 ?_
  simp only [hc, Home.at, if_neg hj, if_neg (insert_ne_empty j D), Prod.mk.injEq, and_true, true_and]
  congr 1
  · congr 1
    · congr 2; split_ifs <;> rfl
    · funext i; by_cases e : i = j <;> simp [e, update_apply]
  · funext i; by_cases e : i = j <;> simp [e, update_apply]
  · refine propext ⟨.inl, fun x => x.elim id fun ⟨_, a, b⟩ => ?_⟩
    split_ifs at a <;> cases a
    exact absurd rfl b

end LargeTables.Witness.Honest
