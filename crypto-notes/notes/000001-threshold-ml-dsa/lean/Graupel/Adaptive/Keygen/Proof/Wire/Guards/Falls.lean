import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Looks
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Keys
/-! # From the game over three parts to the game over the tables: a fall -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Seat Lines Coins Peer Hosting Exact)
open Graupel.Release (Entry)
open Plays (mem_honest pair_mem)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}

/-! ## The writes of the layer at a fall -/
/-- The value that the layer writes at the cell of the stored key of i with j. -/
def keyAt (e : Spare) (j : Party) (K : Party → Key) (i : Party) : Lines :=
  ((e.hidden (min i j, max i j)).1, (e.hidden (min i j, max i j)).2.1, K i)
/-- The layer writes the cell of the stored key of i with j. -/
def Written (N : ℕ) (k : Desk Λ) (j i : Party) : Prop := k.handle.isSome ∧ i ∈ honest N k.fallen ∧ i ≠ j
/-- The tables Y' differ from Y at such cells alone, where they hold the written values. -/
def Since (N : ℕ) (e : Spare) (k : Desk Λ) (j : Party) (K : Party → Key) (Y Y' : Tables Λ) : Prop := Y'.1 = Y.1 ∧
  ∀ z, Y'.2 z = Y.2 z ∨ ∃ i, Written N k j i ∧ z = .inr (.inl (k.vault.cell i j (k.seats i).hist.1)) ∧
    Y'.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some (keyAt e j K i)
/-- The cell of the coin key of j, for the share y and the keys K. -/
def coinCell (k : Desk Λ) (j : Party) (y : RQ) (K : Party → Key) : Λ.Drawn Λ.Hist :=
  .coinKey j (k.seats j).hist (Λ.record (y, update K j 0))
variable {k : Desk Λ} {j : Party} {y : RQ} {K : Party → Key}
theorem cell_inj {i i' : Party} (n : i ≠ j) {s s'} (c : k.vault.cell i j s = k.vault.cell i' j s') : i = i' := by
  have := congrArg (fun z => (z.2.1, z.2.2.1)) c
  simp only [cell_input] at this
  exact (pairs this).elim (·.1) fun q => (n q.1).elim
theorem Since.refl (Y : Tables Λ) : Since N e k j K Y Y := ⟨rfl, fun _ => .inl rfl⟩
theorem Since.trans {Y Y' Y'' : Tables Λ} (c : Since N e k j K Y Y') (c' : Since N e k j K Y' Y'') : Since N e k j K Y Y'' := by
  refine ⟨c'.1.trans c.1, fun z => ?_⟩
  rcases c'.2 z with m | m
  · exact (c.2 z).imp m.trans fun ⟨i, w, q, v⟩ => ⟨i, w, q, by subst q; exact m.trans v⟩
  · exact .inr m
theorem keys_written (hd : k.handle.isSome) (Y : Tables Λ) : ∀ r ∈ (lawWith tables (each 128 fun i =>
    if i ∈ honest N k.fallen ∧ i ≠ j then note (.write (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) (keyAt e j K i))
    else (pure () : Over Λ Ask.Ans Unit)) Y).support, Since N e k j K Y r.2 ∧ ∀ i, Written N k j i →
      r.2.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some (keyAt e j K i) := by
  refine Keygen.Links.each_post (Le := Since N e k j K) Since.refl Since.trans (Pre := fun _ _ => True)
    (Post := fun i _ u => Written N k j i → u.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some (keyAt e j K i))
    (fun i _ s t l p w => ?_) (fun i s _ v hv => ?_) fun _ => trivial
  · rcases l.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) with m | ⟨i', -, q, v⟩
    · exact m.trans (p w)
    · obtain rfl := cell_inj w.2.2 (Sum.inl.inj (Sum.inr.inj q)); exact v
  · split_ifs at hv with c
    · rw [note, lawWith_call, tables_write, PMF.mem_support_pure_iff] at hv
      subst hv
      refine ⟨⟨rfl, fun z => ?_⟩, fun _ => put_self s.2 .., fun _ _ => id⟩
      by_cases q : z = .inr (.inl (k.vault.cell i j (k.seats i).hist.1))
      exacts [.inr ⟨i, ⟨hd, c⟩, q, put_self s.2 ..⟩, .inl (put_ne (f := s.2) q)]
    · rw [mem_lawWith_pure.1 hv]
      exact ⟨.refl _, fun w => (c w.2).elim, fun _ _ => id⟩
theorem shows_eq : (k.shows T N h e j (k.vault.given j) y K : Over Λ Ask.Ans Unit) =
    (if k.dealt then note (.write (.inr (.inl (dealCell T N h k j))) (dealValue T N h e k j)) else pure ()) >>= fun _ =>
    (if k.handle.isSome then (fun _ => ()) <$> each 128 fun i => if i ∈ honest N k.fallen ∧ i ≠ j then
      note (.write (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) (keyAt e j K i)) else pure () else pure ()) >>= fun _ =>
    if (k.seats j).round = 32 then note (.write (.inr (.inr (coinCell k j y K))) ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j))
    else pure () := by
  let f (u : Keygen.Links.Use Λ.Name Λ.Hist) (x : Point) : Over Λ Ask.Ans Unit :=
    note (.write (.inr (.inl ((names k h j, min h j, max h j), h, j, u))) ((e.dealt j).1, x, (e.dealt j).2.2))
  have c : (note (.write (.inr (.inl (dealCell T N h k j))) (dealValue T N h e k j)) : Over Λ Ask.Ans Unit) = if j ∈ follows T N h then
      f (.point (k.seats h).dealt.1 (k.seats h).dealt) (k.vault.given j)
      else f (.encrypt (k.seats h).dealt.1 (k.seats h).dealt) (e.sealed j - k.vault.given j) := by
    show f (ite _ _ _) (ite _ _ _) = _
    split_ifs <;> rfl
  rw [c]
  unfold Desk.shows
  dsimp only
  split_ifs <;> simp only [bind_map_left, pure_bind] <;> rfl
variable (T N h e k j y K) in
/-- The tables Y' after the writes at the fall of j. -/
structure Shows (Y Y' : Tables Λ) : Prop where
  answers : Y'.1 = Y.1
  hashes : ∀ s, Y'.2 (.inl s) = Y.2 (.inl s)
  deal : k.dealt → Y'.2 (.inr (.inl (dealCell T N h k j))) = some (dealValue T N h e k j)
  keys : ∀ i, Written N k j i → Y'.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some (keyAt e j K i)
  coin : (k.seats j).round = 32 → Y'.2 (.inr (.inr (coinCell k j y K))) = some ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j)
  off : ∀ z, ¬ (k.dealt ∧ z = .inl (dealCell T N h k j)) → (∀ i, Written N k j i → z ≠ .inl (k.vault.cell i j (k.seats i).hist.1)) →
    ¬ ((k.seats j).round = 32 ∧ z = .inr (coinCell k j y K)) → Y'.2 (.inr z) = Y.2 (.inr z)
theorem deal_ne (i s) : dealCell T N h k j ≠ k.vault.cell i j s := fun c => by
  have := congrArg (·.2.2.2) c
  simp only [cell_input, dealCell] at this
  split_ifs at this
theorem shows {Y : Tables Λ} {r} (hr : r ∈ (lawWith tables (k.shows T N h e j (k.vault.given j) y K) Y).support) :
    Shows T N h e k j y K Y r.2 := by
  rw [shows_eq] at hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  have a₁ : u.2.1 = Y.1 ∧ (k.dealt → u.2.2 (.inr (.inl (dealCell T N h k j))) = some (dealValue T N h e k j)) ∧
      ∀ z, ¬ (k.dealt ∧ z = .inr (.inl (dealCell T N h k j))) → u.2.2 z = Y.2 z := by
    split_ifs at hu with c
    · rw [note, lawWith_call, tables_write, PMF.mem_support_pure_iff] at hu
      subst hu
      exact ⟨rfl, fun _ => put_self Y.2 .., fun z n => put_ne (f := Y.2) fun q => n ⟨c, q⟩⟩
    · rw [mem_lawWith_pure.1 hu]; exact ⟨rfl, fun d => (c d).elim, fun _ _ => rfl⟩
  have a₂ : Since N e k j K u.2 v.2 ∧ ∀ i, Written N k j i →
      v.2.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some (keyAt e j K i) := by
    split_ifs at hv with c
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
      exact keys_written c _ w hw
    · rw [mem_lawWith_pure.1 hv]; exact ⟨.refl _, fun i w => (c w.1).elim⟩
  have a₃ : r.2.1 = v.2.1 ∧ ((k.seats j).round = 32 → r.2.2 (.inr (.inr (coinCell k j y K))) =
      some ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j)) ∧
      ∀ z, ¬ ((k.seats j).round = 32 ∧ z = .inr (.inr (coinCell k j y K))) → r.2.2 z = v.2.2 z := by
    split_ifs at hr with c
    · rw [note, lawWith_call, tables_write, PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨rfl, fun _ => put_self v.2.2 .., fun z n => put_ne (f := v.2.2) fun q => n ⟨c, q⟩⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun d => (c d).elim, fun _ _ => rfl⟩
  have mid {z} (n : ∀ i, Written N k j i → z ≠ .inr (.inl (k.vault.cell i j (k.seats i).hist.1))) : v.2.2 z = u.2.2 z :=
    (a₂.1.2 z).resolve_right fun ⟨i, w, q, _⟩ => n i w q
  refine ⟨a₃.1.trans (a₂.1.1.trans a₁.1), fun s => ?_, fun d => ?_, fun i w => ?_, a₃.2.1, fun z n₁ n₂ n₃ => ?_⟩
  · exact (a₃.2.2 _ fun q => Sum.inl_ne_inr q.2).trans ((mid fun _ _ => Sum.inl_ne_inr).trans (a₁.2.2 _ fun q => Sum.inl_ne_inr q.2))
  · exact (a₃.2.2 _ fun q => Sum.inl_ne_inr (Sum.inr.inj q.2)).trans
      ((mid fun i _ q => deal_ne i _ (Sum.inl.inj (Sum.inr.inj q))).trans (a₁.2.1 d))
  · exact (a₃.2.2 _ fun q => Sum.inl_ne_inr (Sum.inr.inj q.2)).trans (a₂.2 i w)
  · exact (a₃.2.2 _ fun q => n₃ ⟨q.1, Sum.inr.inj q.2⟩).trans
      ((mid fun i w q => n₂ i w (Sum.inr.inj q)).trans (a₁.2.2 _ fun q => n₁ ⟨q.1, Sum.inr.inj q.2⟩))

/-! ## The relation after a fall -/
theorem Dealing.hidden {C : Finset Party} {z : Λ.Paired Λ.Name Λ.Hist} (d : Dealing h j z) (safe : h ∉ C) (m : j ∉ C) : ¬ Shown C (.inl z) := by
  obtain ⟨⟨n, x, x'⟩, i, i', u⟩ := z
  cases u <;> try exact d.elim
  all_goals
    obtain ⟨-, -, c⟩ := d
    cases c
    exact fun s => s.elim (minmax_le _ _) fun s => s.elim (minmax_not safe m).1 (minmax_not safe m).2
theorem dealing_dealt : Dealing h j (dealCell T N h k j) := by
  unfold dealCell; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem shown_mono {C C' : Finset Party} (l : C ⊆ C') {z : Secret Λ} (s : Shown C z) : Shown C' z := by
  rcases z with ⟨⟨n, x, x'⟩, u⟩ | z
  · exact s.imp_right (·.imp (l ·) (l ·))
  · cases z <;> exact l s
theorem keyValue_pair {D : Finset Party} {i : Party} (hi : i ∉ D) (hj : j ∉ D) (n : i ≠ j) (c : K i = P.keys (min i j, max i j)) :
    keyValue T N h e P a b D (min i j, max i j) = keyAt e j K i := by
  have (u : (n : Class) × (n.Value ≃ Lines)) (m : u = ⟨.hidden (min i j, max i j), .refl _⟩) :
      u.2 (values T N h e P a b u.1) = keyAt e j K i := by
    subst m
    exact congrArg (_, _, ·) ((if_neg (min_lt_max.2 n).ne).trans c.symm)
  exact this _ (if_neg fun q => ((pair_mem i j).1 q).elim hi hj)
/-- The state of the layer after the fall of j. -/
abbrev fell (k : Desk Λ) (j : Party) : Desk Λ := { k with fallen := insert j k.fallen }
theorem Core.fall {B g n} {x : Lower Λ} {Y Y' : Tables Λ} (c : Core T N h F e P a b k B g n x Y) (hj : j ∈ honest N k.fallen) (ne : j ≠ h)
    (s : Shows T N h e k j (secretsOf T N F g j).share
      (if (k.seats j).round = 32 then (secretsOf T N F g j).keys else fun i => P.keys (min j i, max j i)) Y Y') :
    Core T N h F e P a b (fell k j) B { g with log := g.log.add (.corrupt j) } n x Y' := by
  generalize hK : (if (k.seats j).round = 32 then (secretsOf T N F g j).keys else fun i => P.keys (min j i, max j i)) = K at s
  obtain ⟨lt, new⟩ := mem_honest.1 hj
  have o := c.order; have r := c.cells
  have sub : k.fallen ⊆ insert j k.fallen := subset_insert ..
  have less {i} (m : i ∉ insert j k.fallen) : i ∉ k.fallen := mt (sub ·) m
  have fewer {i} (m : i ∈ honest N (insert j k.fallen)) : i ∈ honest N k.fallen := mem_honest.2 ((mem_honest.1 m).imp_right less)
  have sealed {z} (m : Sealed (fell k j) z) : Sealed k z := by
    obtain ⟨n, i, i', u⟩ := z
    cases u <;> first | exact m.elim | exact ⟨m.1, m.2.1, less m.2.2.1, less m.2.2.2⟩
  have apart {z} (m : Apart N h (fell k j) B z) : Apart N h k B z := by
    rcases z with z | z
    · exact m.imp (fun ⟨i, u, d⟩ => ⟨i, less u, d⟩) (·.imp_left sealed)
    · cases z <;> first | exact m | exact less m
  have keyed {i} (w : Written N k j i) : Keyed N k B (k.vault.cell i j (k.seats i).hist.1) := by
    obtain ⟨B', q⟩ := Option.isSome_iff_exists.1 (o.base.2 w.1)
    exact ⟨B', q, i, mem_honest.2 ((mem_honest.1 w.2.1).imp_right (mt (o.within B' q ·))), j, ⟨lt, w.2.2.symm⟩, rfl⟩
  have hid {i} (w : Written N k j i) : ¬ Shown k.fallen (.inl (k.vault.cell i j (k.seats i).hist.1)) := fun q =>
    ((cell_shown (o.out i) w.2.2.symm _).1 q).elim (mem_honest.1 w.2.1).2 new
  have now {i s'} (n : j ≠ i) : Shown (insert j k.fallen) (.inl (k.vault.cell i j s')) :=
    (cell_shown (k := fell k j) ((o.out i).trans sub) n _).2 (.inr (mem_insert_self ..))
  have value {B'} (q : B' ∈ B) {i} (w : Written N k j i) : keyValue T N h e P a b B' (min i j, max i j) = keyAt e j K i := by
    refine keyValue_pair (mt (o.within B' q ·) (mem_honest.1 w.2.1).2) (mt (o.within B' q ·) new) w.2.2 ?_
    rw [← hK, min_comm, max_comm]
    split_ifs with u
    exacts [(r.secrets j new u).2 i w.2.1 w.2.2, rfl]
  -- A cell that was shown, or that is not shown now, is not written.
  have still {z} (m : Shown k.fallen z ∨ ¬ Shown (insert j k.fallen) z) : Y'.2 (.inr z) = Y.2 (.inr z) := by
    refine s.off z ?_ ?_ ?_
    · rintro ⟨-, rfl⟩
      exact m.elim (dealing_dealt.hidden o.safe new) (· (.inr ((pair_mem h j).2 (.inr (mem_insert_self ..)))))
    · rintro i w rfl; exact m.elim (hid w) (· (now w.2.2.symm))
    · rintro ⟨-, rfl⟩; exact m.elim new (· (mem_insert_self ..))
  refine ⟨s.answers.trans c.answers, fun z => (s.hashes z).trans (c.hashes z), c.size, ⟨?_, o.me, o.range, o.blank,
    fun i => (o.out i).trans sub, fun i ι d w m => ?_, o.now, o.dealt, o.base, fun B' q => (o.within B' q).trans sub, o.early, o.idle,
    fun i i' u v => o.pact i i' u ?_⟩, fun m i i' u d v w => c.tags m i i' u d (less v) (less w),
    ⟨c.prints.apart, c.prints.bound, c.prints.unvowed, c.prints.vowed, c.prints.stored⟩, fun z m => ?_,
    fun z m u => (still (.inr u)).trans (r.blind z (apart m) (mt (shown_mono sub) u)), r.masks, r.errors, fun i m => r.coins i (less m),
    fun i m => r.deals i (less m), fun B' q z m => ?_, fun z u => r.blank z (sealed u), r.fresh,
    fun i m u => ⟨(r.secrets i (less m) u).1, fun i' v => (r.secrets i (less m) u).2 i' (fewer v)⟩⟩
  · exact fun m => (mem_insert.1 m).elim ne.symm o.safe
  · have u := o.sent i ι d w m; exact ⟨u.range, u.name, u.view, u.back, u.dealt, u.vows⟩
  · cases B
    exacts [fewer v, v]
  · by_cases d : k.dealt ∧ z = .inl (dealCell T N h k j)
    · obtain ⟨d, rfl⟩ := d
      exact (((r.deals j new).2 _ dealing_dealt).trans (if_pos ⟨d, ⟨lt, ne⟩, rfl⟩)).trans (s.deal d).symm
    by_cases u : (k.seats j).round = 32 ∧ z = .inr (coinCell k j (secretsOf T N F g j).share K)
    · obtain ⟨u, rfl⟩ := u
      have q : K = (secretsOf T N F g j).keys := hK.symm.trans (if_pos u)
      refine (((r.coins j new).2 ..).trans (if_pos ⟨u, rfl, by rw [q]⟩)).trans (Eq.trans ?_ (s.coin u).symm)
      rw [q, (r.secrets j new u).1]; rfl
    rw [s.off z d (fun i w q => m (q ▸ .inr (.inr (keyed w)))) u]
    by_cases old : Apart N h k B z
    swap
    · exact r.same z old
    rcases z with z | z
    · have nk : ¬ Keyed N k B z := fun q => m (.inr (.inr q))
      rcases id old with ⟨i, v, w⟩ | w | w
      · obtain rfl : i = j := by_contra fun q => m (.inl ⟨i, fun t => (mem_insert.1 t).elim q v, w⟩)
        exact (((r.deals i new).2 z w).trans (if_neg fun q => d ⟨q.1, congrArg _ q.2.2⟩)).trans (r.blind _ old (w.hidden o.safe new)).symm
      · exact (r.blank z w nk).trans (r.blind _ old w.hidden).symm
      · exact (nk w).elim
    · cases z with
      | coinKey i d' z =>
        obtain rfl : i = j := by_contra fun q => m fun t => (mem_insert.1 t).elim q old
        refine (((r.coins i new).2 d' z).trans (if_neg fun q => u ⟨q.1, ?_⟩)).trans (r.blind _ old new).symm
        rw [q.2.1, q.2.2, ← hK, if_pos q.1]; rfl
      | _ => exact (m old).elim
  · obtain ⟨u, v⟩ := r.keys B' q z m
    have fresh (n : ¬ Shown k.fallen (.inl z)) (n' : Shown (insert j k.fallen) (.inl z)) :
        Y'.2 (.inr (.inl z)) = some (keyValue T N h e P a b B' (z.2.1, z.2.2.1)) := by
      have hd := o.base.1 (by rw [show B = some B' from q]; rfl)
      obtain ⟨i, w, rfl⟩ : ∃ i, Written N k j i ∧ z = k.vault.cell i j (k.seats i).hist.1 := by
        obtain ⟨_, -, i, hi, i', p, rfl⟩ := id m
        rw [cell_shown (o.out i) p.2, not_or] at n
        rcases (cell_shown (k := fell k j) ((o.out i).trans sub) p.2 _).1 n' with t | t
        · obtain rfl := (mem_insert.1 t).resolve_right n.1
          have w : Written N k i i' := ⟨hd, mem_honest.2 ⟨p.1, n.2⟩, p.2⟩
          exact ⟨i', w, keyed_unique c m (keyed w) (by simp only [cell_input, min_comm, max_comm])⟩
        · obtain rfl := (mem_insert.1 t).resolve_right n.2
          exact ⟨i, ⟨hd, mem_honest.2 ⟨(mem_honest.1 hi).1, n.1⟩, p.2.symm⟩, rfl⟩
      rw [s.keys i w, cell_input, value q w]
    refine ⟨fun t => ⟨(u t).1, fun n' => .inl ?_⟩, fun z' t => ?_⟩
    · by_cases n : Shown k.fallen (.inl z)
      exacts [(still (.inl n)).trans (((u t).2 n).resolve_right fun p => p.1), fresh n n']
    · have := v z' t
      by_cases n : Shown k.fallen (.inl z)
      · rw [if_pos n] at this; rw [if_pos (shown_mono sub n)]; exact (still (.inl n)).trans this
      · rw [if_neg n] at this
        split_ifs with n'
        exacts [this ▸ fresh n n', this]
theorem onPieces_pure {α : Type} (u : α) : (onPieces (pure u) : Pieces Λ α) = pure u := rfl
theorem onOver_pure {α : Type} (u : α) : onOver Λ (pure u) = pure u := rfl
theorem keeps_fall (whole : Bool) (i : Party) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.fall i)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨rfl, rfl, rfl, rfl, rfl, fl, c⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq, laid.eq_6, middle.eq_6, One.signing_corrupt, onPieces_pure, onOver_pure, map_pure, pure_bind]
  by_cases u : N ≤ i.val ∨ i = h
  · rw [if_pos u, if_pos u, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
  rw [if_neg u, if_neg u]
  by_cases v : #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g
  swap
  · rw [if_neg v, Option.elim_none, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
  rw [if_pos v, Option.elim_some]
  refine Coupled.map (Exact.of_support fun r hr r' hr' => ?_)
  rw [mem_lawWith_pure.1 hr]
  obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr'
  rw [mem_lawWith_pure.1 hr']
  rw [not_or, not_le] at u
  exact ⟨rfl, tie_iff.2 ⟨rfl, rfl, rfl, rfl, rfl, (congrArg (insert i) fl).trans (One.fallen_corrupt g i).symm,
    c.fall (mem_honest.2 ⟨u.1, fl ▸ v.2⟩) u.2 (shows hz)⟩⟩
end Graupel.Adaptive.Keygen.Wire.Guard
