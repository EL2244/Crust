import Rime.Estimates.Repair.Proof.MoveLidHost
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Twin twin_pure twin_ite)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β ι : Type}
theorem twin_below (x : Still.Call T) (h : loud (.inl x) = false) : Twin loud Eq (below x) (below x) :=
  Twin.ask (Sum.inl x) h fun _ => .ret rfl
theorem twin_side {z : Spot G} (h : boxy z = false) : Twin loud Eq (side z : Mid T _) (side z) :=
  Twin.ask (Sum.inr z) h fun _ => .ret rfl
theorem twin_route (h : Home G) (p : X T α) : Twin loud Eq (p.via (route h)) (p.via (route h)) := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b _ => ih b
  | ask z k ih =>
    refine Twin.then (p := route h z) ?_ ih
    unfold route; split
    exacts [twin_side (z := .mend _ _ _) rfl, twin_side (z := .fresh _ .host) rfl, twin_side (z := .fresh _ (.run _ _)) rfl,
      twin_below (.ora _) rfl]
theorem twin_text (h : Home G) (p : Y T α) : Twin loud Eq (text h p) (text h p) := twin_route h _
theorem twin_hash (x : Point G) : Twin loud Eq (hash x : Mid T _) (hash x) := twin_below (.ora (.h x)) rfl
theorem twin_plain (key gid j q ct) : Twin loud Eq (plain key gid j q ct : Mid T _) (plain key gid j q ct) :=
  (twin_text _ _).over fun _ => rfl
theorem stream_top (o : Sent G) (j) : streamOf (T := T) 7 o j = streamOf 6 o j := by simp only [streamOf, Nat.reduceLeDiff]
theorem twin_stream (o : Sent G) (j) : Twin loud Eq (streamOf (T := T) 6 o j) (streamOf 6 o j) := by
  simp only [streamOf, Nat.reduceLeDiff, true_and, if_true]
  exact twin_ite (fun _ => twin_side (z := .pad _) rfl) fun _ => (twin_side rfl).then fun a => twin_hash (.pad a)
theorem offers_top (s : Over G) (m k gid q dk) : offers (T := T) 7 (re s m) k gid q dk = offers 6 s k gid q dk := by
  funext b; simp only [offers, Nat.reduceLeDiff, stream_top]
theorem twin_offers (s : Over G) (k gid q dk b) : Twin loud Eq (offers (T := T) 6 s k gid q dk b) (offers 6 s k gid q dk b) := by
  simp only [offers]
  split
  · exact twin_ite (fun _ => (twin_side rfl).over fun _ => rfl) fun _ => (twin_stream _ _).over fun _ => rfl
  · exact (twin_plain _ _ _ _ _).over fun _ => rfl
theorem twin_mapM {f : ι → Mid T α} (h : ∀ i, Twin loud Eq (f i) (f i)) (l : List ι) : Twin loud Eq (l.mapM f) (l.mapM f) := by
  induction l with
  | nil => exact twin_pure rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).then fun _ => ih.then fun _ => twin_pure rfl
theorem twin_give (s : Over G) (m n h gid i q ek a k) :
    Twin loud (fun r r' => ∃ l, r.2 = { s with sent := l } ∧ r' = (r.1, re r.2 m))
      (give (T := T) 6 s n h gid i q ek a k) (give 7 (re s m) n h gid i q ek a k) := by
  have leaf (c : Prop) [Decidable c] (l) (y : Option (Parcel G)) : ∃ l', (if c then { s with sent := l } else s) = { s with sent := l' } ∧
      (y, if c then { re s m with sent := l } else re s m) = (y, re (if c then { s with sent := l } else s) m) := by
    split_ifs <;> exact ⟨_, rfl, rfl⟩
  simp only [give, Nat.reduceLeDiff, true_and]
  refine twin_ite (fun _ => (twin_side rfl).then fun _ => twin_ite (fun _ => (twin_side rfl).then fun _ => twin_ite (fun _ => ?_) fun _ => ?_)
    fun c => Twin.then (twin_below (.spare n none q) (by simpa [loud] using c)) fun _ => ?_) fun _ => twin_pure ⟨_, rfl, rfl⟩
  · exact Twin.then (Twin.over (twin_below (.spare n (some _) q) rfl) fun _ => rfl) fun _ => twin_pure (leaf _ _ _)
  · exact twin_pure (leaf _ _ _)
  · simp only [c, if_false]
    exact (twin_plain _ _ _ _ _).then fun _ => twin_pure (by simp only [false_and, if_false]; exact ⟨_, rfl, trivial⟩)

variable {g : Fix T} {t : Still.State T} {U U' : Tb G} {d : ℝ≥0∞} {s : Over G} {m : List Made} {sd : ℕ → PieceSet G → Key}
  {k j : ℕ} {gid : Dig} {x : Bytes} {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)}
def after (lv : ℕ) (s : Over G) (z : Made) : Over G :=
  { s with made := z :: s.made, lost := s.lost || decide (lv = 6 ∧ ∃ y ∈ s.made, y.1 = z.1 ∧ y.2.2.2.2 = z.2.2.2.2 ∧ y ≠ z) }
theorem after_free {lv z} (h : lv = 6 → ∀ y ∈ s.made, y.1 = z.1 → y.2.2.2.2 = z.2.2.2.2 → y = z) :
    after lv s z = { s with made := z :: s.made } := by
  rw [after, decide_eq_false, Bool.or_false]
  exact fun ⟨e, y, a, b, c, n⟩ => n (h e y a b c)
theorem val_shut (lv) (F : _ → Wd T → ℝ≥0∞) (w) : Hop.val (mix H Spot.law) F (shut lv s k gid j x) w = Hop.val (mix H Spot.law)
    (fun (v : Dig) u => Hop.val (mix H Spot.law) (fun y u => F ((v, y), after lv s (k, gid, j, x, v)) u) (side (boxAt k v)) u)
    (side (macAt k gid j x)) w := by
  simp only [shut, val_bind, val_pure, after]
theorem shut_old {lv} {F : _ → Wd T → ℝ≥0∞} {v : Dig} {y : B (32 * G.width)} (a : U (macAt k gid j x) = some v) (b : U (boxAt k v) = some y) :
    Hop.val (mix H Spot.law) F (shut lv s k gid j x) (t, U) = F ((v, y), after lv s (k, gid, j, x, v)) (t, U) := by
  rw [val_shut, side_old a, side_old b]
def Free (l : List Made) (k : ℕ) (v : Dig) : Prop := ∀ z ∈ l, z.1 = k → z.2.2.2.2 ≠ v
theorem box_new {F : _ → Wd T → ℝ≥0∞} {v : Dig} (b : U (boxAt k v) = none) :
    Hop.val (mix H Spot.law) F (side (boxAt k v)) (t, update U (macAt k gid j x) (some v)) =
      avg (unif (B (32 * G.width))) fun y => F y (t, grown U k gid j x v y) :=
  side_new ((update_of_ne (by simp) ..).trans b) _
theorem shut_new {far lids} (b : Boxes sd far lids s.made m U U') (new : U (macAt k gid j x) = none) {F : _ → Wd T → ℝ≥0∞}
    (dead : ∀ r u, r.2.lost → F r u = 0) : Hop.val (mix H Spot.law) F (shut 6 s k gid j x) (t, U) ≤ avg (unif Dig) fun v =>
      avg (unif (B (32 * G.width))) fun y => if Free s.made k v then
        F ((v, y), { s with made := (k, gid, j, x, v) :: s.made }) (t, grown U k gid j x v y) else 0 := by
  rw [val_shut, side_new new]
  refine avg_le_avg fun (v : Dig) _ => ?_
  by_cases f : Free s.made k v
  · rw [box_new (b.boxL k v f), after_free fun _ y a e e' => (f y a e e').elim]; simp only [f, if_true, le_refl]
  · refine (val_le (leaves_true _) (fun y u _ => (dead _ u ?_).le) _).trans zero_le
    obtain ⟨z, a, e, e'⟩ : ∃ z ∈ s.made, z.1 = k ∧ z.2.2.2.2 = v := by simpa only [Free, not_forall, ne_eq, not_not, exists_prop] using f
    refine Bool.or_eq_true_iff.2 (.inr (decide_eq_true ⟨rfl, z, a, e, e', ?_⟩))
    rintro rfl; cases new.symm.trans ((b.macL ..).2 a)
theorem Boxes.right {far lids made} (b : Boxes sd far lids made m U U') (home : ∀ o ∈ lids, ¬ Foreign G far o.gid (number o.q))
    (f : Foreign G far gid j) (v) : (k, gid, j, x, v) ∈ made ↔ (k, gid, j, x, v) ∈ m := by
  refine ⟨fun h => ((b.split _).1 h).resolve_right ?_, b.sub⟩
  rintro ⟨o, a, e⟩; cases e; exact home o a f
theorem shut_le (b : Boxes sd s.far s.lids s.made m U U') (home : ∀ o ∈ s.lids, ¬ Foreign G s.far o.gid (number o.q))
    (f : Foreign G s.far gid j) {F F' : _ → Wd T → ℝ≥0∞} (dead : ∀ r u, r.2.lost → F r u = 0)
    (le : ∀ r z X X', Boxes sd s.far s.lids (z :: s.made) (z :: m) X X' →
      F (r, { s with made := z :: s.made }) (t, X) ≤ F' (r, re s (z :: m)) (t, X') + d) :
    Hop.val (KL g) F (shut 6 s k gid j x) (t, U) ≤ Hop.val (KR g) F' (shut 7 (re s m) k gid j x) (t, U') + d := by
  rcases e : U (macAt k gid j x) with _ | v
  · refine (shut_new b e dead).trans ?_
    rw [val_shut, side_new (b.none_right e)]
    refine avg_slack fun (v : Dig) _ => ?_
    by_cases c : Free s.made k v
    · rw [box_new (b.boxR k v fun z a => c z (b.sub a)), after_free (by simp)]
      exact avg_slack fun y _ => by rw [if_pos c]; exact le _ _ _ _ (b.shut_new f e c)
    · simp only [c, if_false, avg_const, zero_le]
  · have l := (b.macL ..).1 e
    have r := (b.right home f v).1 l
    obtain ⟨y, a, a'⟩ := b.both _ r
    rw [shut_old e a, shut_old ((b.macR ..).2 r) a', after_free fun _ z h => b.apart z h _ l, after_free (by simp)]
    exact le _ _ _ _ (b.congr b.calm (fun _ _ => rfl) (fun _ a => a) (fun z => by simpa using fun a => a ▸ l)
      fun z => by simpa using fun a => a ▸ r)
theorem val_unshut {lv} (l : 6 ≤ lv) {F : _ → Wd T → ℝ≥0∞} {b : Box} {tail} {y : B (32 * G.width)} (c : (k, gid, j, x, b.2) ∈ s.made)
    (a : U (boxAt k b.2) = some y) : Hop.val (mix H Spot.law) F (unshut lv s k gid j b tail) (t, U) =
      F (if (k, gid, j, xorBytes b.1 y.bytes ++ tail, b.2) ∈ s.made then some (xorBytes b.1 y.bytes ++ tail) else none) (t, U) := by
  rw [unshut, if_neg fun h => h.2 x c, val_bind, side_old a]; simp only [l, if_true, val_pure]
theorem unshut_none {lv} (l : 6 ≤ lv) {b : Box} {tail} (c : ∀ x, (k, gid, j, x, b.2) ∉ s.made) :
    unshut (T := T) lv s k gid j b tail = pure none := if_pos ⟨l, c⟩
theorem unshut_le (b : Boxes sd s.far s.lids s.made m U U') (home : ∀ o ∈ s.lids, ¬ Foreign G s.far o.gid (number o.q))
    (f : Foreign G s.far gid j) {F F' : _ → Wd T → ℝ≥0∞} (le : ∀ r, F r (t, U) ≤ F' r (t, U') + d) (a tail) :
    Hop.val (KL g) F (unshut 6 s k gid j a tail) (t, U) ≤ Hop.val (KR g) F' (unshut 7 (re s m) k gid j a tail) (t, U') + d := by
  by_cases c : ∃ x, (k, gid, j, x, a.2) ∈ m
  · obtain ⟨x, c⟩ := c
    obtain ⟨y, e, e'⟩ := b.both _ c
    rw [val_unshut le_rfl (b.sub c) e, val_unshut (s := re s m) (by norm_num) c e']
    simp only [b.right home f]; exact le _
  · push Not at c
    rw [unshut_none le_rfl fun x h => c x ((b.right home f _).1 h), unshut_none (s := re s m) (by norm_num) c, val_pure, val_pure]
    exact le _
end Rime.Estimates.Repair.Moves.Lidded
