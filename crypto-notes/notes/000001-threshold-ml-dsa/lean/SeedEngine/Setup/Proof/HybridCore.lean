import SeedEngine.Setup.Proof.Goals
import Common.Channels.Proof.Joint
/-! The hybrid argument over keys in the order of first use, for answers whose type follows the label. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Many
open Classical Function Common
open Common.Channels (wins wins_ret wins_draw wins_ask wins_eq wins_le_one Joint)
open GyreHelped.Links (Nil)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
attribute [-instance] instDecidableEqProd

/-- The host with no call. -/
def shut : (x : Empty) → Unit → PMF (Nil x × Unit) := fun x _ => x.elim
theorem closed_pr (p : Prog Empty Nil Prop) : Env.closed.Pr p = (wins shut p ()).toReal := by
  have : Env.closed.answer = shut := funext fun x => x.elim
  rw [Env.pr_eq_mean, this]; exact congrArg _ (mean_pure _ _)

/-- The value that a table holds, or a draw. -/
def pick {A : Type} (o : Option A) (ν : PMF A) : PMF A := o.elim ν .pure
theorem mem_pick {A : Type} {o : Option A} {ν : PMF A} {v} (h : v ∈ (pick o ν).support) : ∀ w, o = some w → v = w := by
  rintro w rfl; simpa [pick] using h
theorem ro_pick {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (pick (T z) (ν z)).map fun v => (v, update T z (some v)) := by
  cases e : T z with
  | none => rw [ro_none ν e]; rfl
  | some v => rw [ro_some ν e, pick, Option.elim, PMF.pure_map, ← e, update_eq_self]

variable {H K X υ : Type} {Y : X → Type} [BEq H] [LawfulBEq H] [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)] (F : K → (x : X) → Y x)

/-- Programs that call a keyed function by the name of a key and a label. -/
abbrev Caller (H : Type) {X : Type} (Y : X → Type) := Prog (H × X) fun y => Y y.2
/-- The names in the order of first use, the keys, and the answers. -/
abbrev Mix (H K : Type) {X : Type} (Y : X → Type) := List H × (H → Option K) × ((y : H × X) → Option (Y y.2))
/-- The list with `h` at its end, if it is new. -/
def seen (L : List H) (h : H) : List H := if h ∈ L then L else L ++ [h]
/-- The host of the solver for key number `n`. -/
def one (n : ℕ) (y : H × X) (s : Mix H K Y) : Prog (Empty ⊕ X) (Two Nil Y) (Y y.2 × Mix H K Y) :=
  if (seen s.1 y.1).idxOf y.1 < n then (fun r => (r.1, seen s.1 y.1, s.2.1, r.2)) <$> fetch (fun y : H × X => unif (Y y.2)) y s.2.2
  else if (seen s.1 y.1).idxOf y.1 = n then .ask (.inr y.2) fun a => .ret (a, seen s.1 y.1, s.2)
  else (fun r => (F r.1 y.2, seen s.1 y.1, r.2, s.2.2)) <$> fetch (fun _ => unif K) y.1 s.2.1
/-- Names before number `m` get a random function, and the others get `F`. -/
def hyb (m : ℕ) (y : H × X) (u : Mix H K Y) : PMF (Y y.2 × Mix H K Y) :=
  if (seen u.1 y.1).idxOf y.1 < m then
    (pick (u.2.2 y) (unif (Y y.2))).map fun v => (v, seen u.1 y.1, u.2.1, update u.2.2 y (some v))
  else (pick (u.2.1 y.1) (unif K)).map fun k => (F k y.2, seen u.1 y.1, update u.2.1 y.1 (some k), u.2.2)
/-- On each path the names in `s` and those that the program calls are `n` at most. -/
def Handles {α : Type} (n : ℕ) : Caller H Y α → Finset H → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Handles n (k b) s
  | .ask y k, s => (insert y.1 s).card ≤ n ∧ ∀ r, Handles n (k r) (insert y.1 s)

variable {F} (G : (c : Empty ⊕ X) → υ → PMF (Two Nil Y c × υ)) (m : ℕ)
theorem one_eq (y : H × X) (s : Mix H K Y) (u : υ) : under G (one F m) y (s, u) =
    if (seen s.1 y.1).idxOf y.1 < m then
      (pick (s.2.2 y) (unif (Y y.2))).map fun v => (v, (seen s.1 y.1, s.2.1, update s.2.2 y (some v)), u)
    else if (seen s.1 y.1).idxOf y.1 = m then (G (.inr y.2) u).map fun r => (r.1, (seen s.1 y.1, s.2), r.2)
    else (pick (s.2.1 y.1) (unif K)).map fun k => (F k y.2, (seen s.1 y.1, update s.2.1 y.1 (some k), s.2.2), u) := by
  simp only [under, one]
  split_ifs
  · simp only [lawWith_map, lawWith_fetch, ro_pick, PMF.map_comp]; rfl
  · simp only [lawWith, PMF.map_bind, PMF.pure_map]; rfl
  · simp only [lawWith_map, lawWith_fetch, ro_pick, PMF.map_comp]; rfl
theorem idx_seen {L : List H} {h : H} (h' : H) (e : h ∈ L) : (seen L h').idxOf h = L.idxOf h := by
  unfold seen; split_ifs; exacts [rfl, List.idxOf_append_of_mem e]
theorem mem_seen {L : List H} {h h' : H} : h ∈ seen L h' ↔ h ∈ L ∨ h = h' := by
  unfold seen; split_ifs with c
  · exact ⟨.inl, fun x => x.elim id (· ▸ c)⟩
  · simp
theorem idx_new {L : List H} {h : H} (e : h ∉ L) : (seen L h).idxOf h = L.length := by
  rw [seen, if_neg e, List.idxOf_append_of_notMem e]; simp
/-- The name `h` has the number `m`. -/
def At (L : List H) (m : ℕ) (h : H) : Prop := h ∈ L ∧ L.idxOf h = m
theorem At.seen {L : List H} {h h' : H} (a : At L m h) : At (seen L h') m h := ⟨mem_seen.2 (.inl a.1), (idx_seen h' a.1).trans a.2⟩
theorem At.eq {L : List H} {h h' : H} (a : At L m h) (b : At L m h') : h = h' := (List.idxOf_inj a.1).1 (a.2.trans b.2.symm)
theorem at_seen {L : List H} {h h' : H} (a : At (seen L h') m h) : At L m h ∨ h = h' :=
  (mem_seen.1 a.1).elim (fun c => .inl ⟨c, (idx_seen h' c).symm.trans a.2⟩) .inr

/-- The challenge under the key `k`. -/
def withKey (k : K) : (c : Empty ⊕ X) → Unit → PMF (Two Nil Y c × Unit)
  | .inl y, _ => y.elim
  | .inr x, e => .pure (F k x, e)
variable {m} (D : Caller H Y Prop)
/-- Once name number `m` has its key. -/
theorem after_key (k : K) (h : H) {L : List H} (a : At L m h) (T R) :
    wins (hyb F m) D (L, update T h (some k), R) = wins (under (withKey (F := F) k) (one F m)) D ((L, T, R), ()) := by
  refine wins_eq (Inv := fun u u' => At u.1 m h ∧ u.1 = u'.1.1 ∧ u.2.1 = update u'.1.2.1 h (some k) ∧ u.2.2 = u'.1.2.2) ?_ D
    ⟨a, rfl, rfl, rfl⟩
  rintro y ⟨L, T₀, R⟩ ⟨⟨L', T, R'⟩, e'⟩ ⟨a, h1, h2, h3⟩
  dsimp only at a h1 h2 h3
  subst h1 h2 h3
  rw [one_eq, hyb]
  dsimp only
  split_ifs with c c'
  · exact .map _ fun _ _ => ⟨a.seen m, rfl, rfl, rfl⟩
  · obtain rfl : h = y.1 := (a.seen m).eq m ⟨mem_seen.2 (.inr rfl), c'⟩
    rw [update_self, pick, Option.elim, withKey, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨a.seen m, rfl, update_idem .., rfl⟩
  · have ne : y.1 ≠ h := fun x => c' (x ▸ (a.seen m).2)
    rw [update_of_ne ne]
    exact .map _ fun _ _ => ⟨a.seen m, rfl, update_comm ne.symm .., rfl⟩
/-- The key of name number `m` may be drawn at the start. -/
theorem real_eq {L : List H} (hL : L.length ≤ m) {T : H → Option K} (hT : ∀ h ∉ L, T h = none) (R) :
    wins (hyb F m) D (L, T, R) = mean (unif K) fun k => wins (under (withKey (F := F) k) (one F m)) D ((L, T, R), ()) := by
  induction D generalizing L T R with
  | ret a => simp only [wins_ret, mean_const]
  | draw p k ih => simp only [wins_draw]; rw [mean_comm]; exact mean_congr p fun b _ => ih b hL hT R
  | ask y k ih =>
    simp only [wins_ask, one_eq, hyb]
    by_cases new : y.1 ∉ L ∧ L.length = m
    · have i : (seen L y.1).idxOf y.1 = m := (idx_new new.1).trans new.2
      simp only [i, lt_irrefl, if_false, if_true, withKey, PMF.pure_map, mean_pure, hT _ new.1, pick, Option.elim, mean_map]
      exact mean_congr _ fun c _ => after_key _ c y.1 ⟨mem_seen.2 (.inr rfl), i⟩ T R
    · have len : (seen L y.1).length ≤ m := by
        unfold seen; split_ifs with c
        · exact hL
        · have : L.length ≠ m := fun x => new ⟨c, x⟩
          simp only [List.length_append, List.length_singleton]; omega
      have lt : (seen L y.1).idxOf y.1 < m := (List.idxOf_lt_length_of_mem (mem_seen.2 (.inr rfl))).trans_le len
      simp only [lt, if_true, mean_map]
      rw [mean_comm]
      exact mean_congr _ fun r _ => ih r len (fun h hh => hT h fun c => hh (mem_seen.2 (.inl c))) _
/-- A random function as the challenge gives the next hybrid. -/
theorem ideal_eq : wins (hyb F (m + 1)) D ([], fun _ => none, fun _ => none) =
    wins (under (under shut (keeps fun x : X => unif (Y x))) (one F m)) D
      (([], fun _ => none, fun _ => none), (fun _ => none), ()) := by
  refine wins_eq (Inv := fun u u' => u.1 = u'.1.1 ∧ u.2.1 = u'.1.2.1 ∧
    (∀ y, u.2.2 y = if At u.1 m y.1 then u'.2.1 y.2 else u'.1.2.2 y) ∧
    ((∀ h, ¬ At u.1 m h) → ∀ x, u'.2.1 x = none) ∧ ∀ y : H × X, y.1 ∉ u.1 → u'.1.2.2 y = none) ?_ D
    ⟨rfl, rfl, fun _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  rintro y ⟨L, T, R⟩ ⟨⟨_, _, R'⟩, U, e⟩ ⟨rfl, rfl, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have h3' (z : H × X) (hz : z.1 ∉ seen L y.1) : R' z = none := h3 z fun c => hz (mem_seen.2 (.inl c))
  have same (c : (seen L y.1).idxOf y.1 ≠ m) (h) : At (seen L y.1) m h ↔ At L m h :=
    ⟨fun a => (at_seen m a).resolve_right fun x => c (x ▸ a.2), (·.seen m)⟩
  rw [one_eq, hyb]
  dsimp only
  rcases lt_trichotomy ((seen L y.1).idxOf y.1) m with c | c | c
  · rw [if_pos c, if_pos (by omega)]
    have n : ¬ At L m y.1 := fun a => c.ne (a.seen m).2
    rw [(h1 y).trans (if_neg n)]
    refine .map _ fun v _ => ⟨rfl, rfl, fun z => ?_, ?_, fun z hz => ?_⟩ <;> dsimp only
    · rw [same c.ne]
      by_cases x : z = y
      · rw [x, update_self, update_self, if_neg n]
      · rw [update_of_ne x, update_of_ne x, h1]
    · simpa only [same c.ne] using h2
    · rw [update_of_ne fun x : z = y => hz (x ▸ mem_seen.2 (.inr rfl)), h3' z hz]
  · rw [if_pos (by omega), if_neg c.not_lt, if_pos c]
    have a : At (seen L y.1) m y.1 := ⟨mem_seen.2 (.inr rfl), c⟩
    have g : under shut (keeps (V := Nil) fun x : X => unif (Y x)) (.inr y.2) (U, e) =
        (pick (U y.2) (unif (Y y.2))).map fun v => (v, update U y.2 (some v), e) := by
      have := lawWith_fetch shut (fun x : X => unif (Y x)) y.2 U e
      rw [ro_pick, PMF.map_comp] at this
      exact (congrArg (PMF.map _) this).trans (PMF.map_comp ..)
    have now (x : X) : R (y.1, x) = U x := by
      rw [h1]
      split_ifs with b
      · rfl
      · have new : y.1 ∉ L := fun i => b ⟨i, (idx_seen y.1 i).symm.trans c⟩
        rw [h3 (y.1, x) new, h2 fun h b' => new ((b'.seen m).eq m a ▸ b'.1)]
    rw [g, PMF.map_comp, show R y = U y.2 from now y.2]
    refine .map _ fun v _ => ⟨rfl, rfl, fun z => ?_, fun n => absurd a (n _), h3'⟩
    dsimp only
    split_ifs with b
    · obtain ⟨h, x⟩ := z
      obtain ⟨h', x'⟩ := y
      obtain rfl : h = h' := b.eq m a
      by_cases q : x = x'
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne fun w => q (congrArg Prod.snd w), now]
    · rw [update_of_ne fun w : z = y => b (w ▸ a), h1, if_neg fun w => b (w.seen m)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg c.ne']
    exact .map _ fun _ _ => ⟨rfl, rfl, fun z => by dsimp only; rw [same c.ne', h1], by simpa only [same c.ne'] using h2, h3'⟩

variable (F) in
/-- A uniform key for each name, drawn at its first use. -/
def keyed : Env (H × X) fun y => Y y.2 := Env.closed.served
  (fun y T => (fun r => (F r.1 y.2, r.2)) <$> fetch (fun _ => unif K) y.1 T) fun _ : H => none
theorem hyb_zero : wins (hyb F 0) D ([], fun _ => none, fun _ => none) = wins (keyed F).answer D (fun _ => none, ()) := by
  refine wins_eq (Inv := fun u u' => u.2.1 = u'.1) ?_ D rfl
  rintro y ⟨L, T, R⟩ ⟨_, e⟩ rfl
  simp only [hyb, keyed, Env.served, under, lawWith_map, lawWith_fetch, ro_pick, PMF.map_comp, Nat.not_lt_zero, if_false]
  exact .map _ fun _ _ => rfl
theorem hyb_last {n : ℕ} {L : List H} (nd : L.Nodup) (hD : Handles n D L.toFinset) (T) (R) :
    wins (hyb F n) D (L, T, R) = wins (ro fun y : H × X => unif (Y y.2)) D R := by
  induction D generalizing L R with
  | ret a => rw [wins_ret, wins_ret]
  | draw p k ih => rw [wins_draw, wins_draw]; exact mean_congr p fun b _ => ih b nd (hD b) R
  | ask y k ih =>
    rw [wins_ask, wins_ask]
    have fs : (seen L y.1).toFinset = insert y.1 L.toFinset := by ext; simp [mem_seen, or_comm]
    have nd' : (seen L y.1).Nodup := by
      unfold seen; split_ifs with c
      exacts [nd, List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun a ha b hb x => c (by simp at hb; rwa [← hb, ← x])⟩]
    have lt : (seen L y.1).idxOf y.1 < n := (List.idxOf_lt_length_of_mem (mem_seen.2 (.inr rfl))).trans_le (by
      rw [← List.toFinset_card_of_nodup nd', fs]; exact hD.1)
    simp only [ro_pick, hyb, lt, if_true, mean_map]
    exact mean_congr _ fun r _ => ih r nd' (fs ▸ hD.2 r) _

/-- The advantage under many keys is the sum of the terms of the solvers for the first `n` keys. -/
theorem many {n : ℕ} (hD : Handles n D ∅) :
    (keyed F).Pr D = (wins (ro fun y : H × X => unif (Y y.2)) D fun _ => none).toReal +
      ∑ m ∈ Finset.range n, Keyed.prf Env.closed F (Prod.fst <$> D.serve (one F m) ([], fun _ => none, fun _ => none)) := by
  let P (m : ℕ) : ℝ := (wins (hyb F m) D ([], fun _ => none, fun _ => none)).toReal
  have start (φ : Env.closed.σ → ℝ≥0∞) : mean Env.closed.start φ = φ () := mean_pure _ _
  have step (m : ℕ) : Keyed.prf Env.closed F (Prod.fst <$> D.serve (one F m) ([], fun _ => none, fun _ => none)) = P m - P (m + 1) := by
    rw [Keyed.prf, closed_pr, closed_pr, wins, wins]
    congr 2
    · rw [real_eq D (Nat.zero_le m) fun _ _ => rfl, mean_lawWith_sample_seq]
      refine mean_congr _ fun k _ => ?_
      rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, wins]
      congr 3
      funext y e
      rcases y with y | y
      exacts [y.elim, rfl]
    · rw [ideal_eq, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, wins]
  rw [Finset.sum_congr rfl fun m _ => step m, Finset.sum_range_sub', Env.pr_eq_mean]
  have a : mean (keyed (H := H) F).start (fun s => mean (lawWith (keyed F).answer D s) fun r => ind r.1) =
      wins (keyed F).answer D (fun _ => none, ()) := (mean_map _ _ _).trans (start _)
  rw [a, ← hyb_zero, ← hyb_last (F := F) D List.nodup_nil (by simpa using hD) fun _ => none]
  simp only [P]; ring

end SeedEngine.Setup.Proof.Many
