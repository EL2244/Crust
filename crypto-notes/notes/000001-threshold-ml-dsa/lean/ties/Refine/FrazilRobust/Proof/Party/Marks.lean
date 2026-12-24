import Refine.FrazilRobust.Proof.Party.Shelf
/-! # What fades and what stays under the steps on memory -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.stock (Held Ready Mark)
open Refine.Frazil.Shelf (alter_val)
variable {m m' : Shelf}

/-- At y no coin returns, a masked kit is not freed, and no spent kit returns. -/
def Wanes (m m' : Shelf) (y : Ident) : Prop := (m'.FreeCoin y → m.FreeCoin y) ∧
  (m.kitMark y = some .Masked → m'.kitMark y = some .Masked ∨ m'.kitMark y = none) ∧ (m.kitMark y = none → m'.kitMark y = none)
/-- The same at all names, and no spent attempt returns. -/
def Fades (m m' : Shelf) : Prop := ∀ y : Ident, y.1.length = 64 → Wanes m m' y ∧ (m.attemptMark y = none → m'.attemptMark y = none)
/-- Listed attempts in A and all kits in K keep their marks. -/
def Stays (A K : Ident → Prop) (m m' : Shelf) : Prop := ∀ y : Ident, y.1.length = 64 →
  (A y → m.attemptMark y = some .Listed → m'.attemptMark y = some .Listed) ∧ (K y → ∀ k, m.kitMark y = some k → m'.kitMark y = some k)
theorem Wanes.refl (m : Shelf) (y) : Wanes m m y := ⟨id, .inl, id⟩
theorem Wanes.trans {a b c : Shelf} {y} (h : Wanes a b y) (h' : Wanes b c y) : Wanes a c y :=
  ⟨h.1 ∘ h'.1, fun e => (h.2.1 e).elim h'.2.1 fun e => .inr (h'.2.2 e), h'.2.2 ∘ h.2.2⟩
theorem Fades.refl (m : Shelf) : Fades m m := fun y _ => ⟨.refl m y, id⟩
theorem Fades.trans {a b c : Shelf} (h : Fades a b) (h' : Fades b c) : Fades a c :=
  fun y hy => ⟨(h y hy).1.trans (h' y hy).1, (h' y hy).2 ∘ (h y hy).2⟩
theorem Stays.refl {A K} (m : Shelf) : Stays A K m m := fun _ _ => ⟨fun _ => id, fun _ _ => id⟩
theorem Stays.trans {A K} {a b c : Shelf} (h : Stays A K a b) (h' : Stays A K b c) : Stays A K a c :=
  fun y hy => ⟨fun q => (h' y hy).1 q ∘ (h y hy).1 q, fun q k => (h' y hy).2 q k ∘ (h y hy).2 q k⟩
theorem Stays.mono {A K A' K'} (h : Stays A K m m') (a : ∀ y, A' y → A y) (k : ∀ y, K' y → K y) : Stays A' K' m m' :=
  fun y hy => ⟨(h y hy).1 ∘ a y, (h y hy).2 ∘ k y⟩
/-- Nothing that a list holds changes, and nothing returns. -/
def Still (m m' : Shelf) : Prop := Thins m m' ∧ Fades m m' ∧ Stays (fun _ => True) (fun _ => True) m m'
theorem Still.refl (m : Shelf) : Still m m := ⟨.refl m, .refl m, .refl m⟩
theorem Still.trans {a b c : Shelf} (h : Still a b) (h' : Still b c) : Still a c := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem of_same (e : ∀ y : Ident, y.1.length = 64 → m'.attemptMark y = m.attemptMark y ∧ m'.kitMark y = m.kitMark y ∧ (m'.FreeCoin y ↔ m.FreeCoin y)) :
    Fades m m' ∧ Stays (fun _ => True) (fun _ => True) m m' := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨a, b, c⟩ := e y hy
  · exact ⟨⟨c.1, fun q => .inl (b.trans q), b.trans⟩, a.trans⟩
  · exact ⟨fun _ => a.trans, fun _ _ => b.trans⟩
theorem still_sweep (u : (names m).Nodup) : Still m m.sweep := ⟨thins_sweep m, of_same fun _ hy => sweep_seen u (by omega)⟩
theorem Thins.nodup (t : Thins m m') (u : (names m).Nodup) : (names m').Nodup := u.sublist t.1

theorem fades_attempt {x : Ident} (hx : x.1.length = 64) (k) : Fades m (m.markAttempt x k) ∧ Stays (· ≠ x) (fun _ => True) m (m.markAttempt x k) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨a, b, c⟩ := markAttempt_seen (m := m) hx hy k
  · exact ⟨⟨c.1, fun q => .inl (b.trans q), b.trans⟩, fun q => by rw [a, q]; simp⟩
  · exact ⟨fun q => by rw [a, if_neg q]; exact id, fun _ _ => b.trans⟩
theorem fades_kit {x : Ident} (hx : x.1.length = 64) {k} (hk : m.kitMark x = some .Masked → k = none ∨ k = some .Masked) :
    Fades m (m.markKit x k) ∧ Stays (fun _ => True) (· ≠ x) m (m.markKit x k) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨a, b, c⟩ := markKit_seen (m := m) hx hy k
  · refine ⟨⟨c.1, fun q => ?_, fun q => by rw [b, q]; simp⟩, a.trans⟩
    rw [b, q]; split
    · subst ‹y = x›; exact (hk q).symm
    · exact .inl rfl
  · exact ⟨fun _ => a.trans, fun q _ => by rw [b, if_neg q]; exact id⟩
/-- A change of one batch that touches no kit and no coin, and of attempts those that wait alone. -/
theorem of_attempts {f : Held → Held} (e : ∀ y : Ident, y.1.length = 64 → m'.held y.1 = m.held y.1 ∨ m'.held y.1 = (m.held y.1).map f)
    (hf : ∀ h, (f h).kits = h.kits ∧ (f h).coins = h.coins ∧ ∀ i, aMark h i ≠ some .Sent → aMark (f h) i = aMark h i) :
    Fades m m' ∧ Stays (fun _ => True) (fun _ => True) m m' := by
  have key (y : Ident) (hy : y.1.length = 64) : (m.attemptMark y ≠ some .Sent → m'.attemptMark y = m.attemptMark y) ∧ m'.kitMark y = m.kitMark y ∧
      (m'.FreeCoin y ↔ m.FreeCoin y) := by
    simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin]
    rcases e y hy with q | q <;> rw [q]
    · simp
    · rcases m.held y.1 with _ | h
      · simp
      · simpa [kMark, (hf h).1, (hf h).2.1] using (hf h).2.2 y.2
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨a, b, c⟩ := key y hy
  · exact ⟨⟨c.1, fun q => .inl (b.trans q), b.trans⟩, fun q => (a (by simp [q])).trans q⟩
  · exact ⟨fun _ q => (a (by simp [q])).trans q, fun _ _ => b.trans⟩
theorem change_cases {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) (m : Shelf) (x y : Bytes) :
    (m.change x f).held y = m.held y ∨ (m.change x f).held y = (m.held y).map f := by
  unfold Shelf.change
  rcases m.batch x with _ | b
  · exact .inl rfl
  · rw [Option.elim_some, held_modify hf]; split <;> simp
theorem still_unsent (m : Shelf) : Still m (m.map unsentSpent) := ⟨thins_map like_unsent, of_attempts (fun _ _ => .inr (held_map (by intro; rfl) ..))
  fun h => ⟨rfl, rfl, fun i q => by
    simp only [aMark, unsent_val, List.getElem?_map] at q ⊢
    rcases e : h.attempts.val[i]? with _ | _ | a <;> simp_all [Option.filter]⟩⟩
theorem still_ended (b : Bench) (u : (names b.shelf).Nodup) : Still b.shelf b.ended.shelf := by
  have t : Thins b.shelf (b.shelf.change (bytes b.work.digest.val) ({ · with waits := false })) :=
    thins_change (fun _ => rfl) fun _ _ => ⟨rfl, rfl, fun _ f => ⟨f.source, f.attempts, f.kits, f.coins⟩, id⟩
  exact .trans ⟨t, of_attempts (fun _ _ => change_cases (by intro; rfl) ..) fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩ (still_sweep (t.nodup u))
theorem fades_taking (b : Bench) (body : Bytes) : names (b.taking body).shelf = names b.shelf ∧ Fades b.shelf (b.taking body).shelf ∧
    Stays (fun _ => True) (fun _ => True) b.shelf (b.taking body).shelf := by
  refine ⟨?_, of_attempts (fun _ _ => change_cases (by intro; rfl) ..) fun h => ⟨rfl, rfl, fun i q => ?_⟩⟩
  · simp only [Bench.taking, Shelf.change]
    rcases b.shelf.batch _ with _ | i
    exacts [rfl, names_congr (digests_modify (by intro; rfl) ..)]
  · simp only [aMark] at q ⊢
    rw [toVec_le (by simpa using h.attempts.property), List.getElem?_mapIdx]
    rcases e : h.attempts.val[i]? with _ | _ | a <;> simp only [e] at q <;> simp only [Option.map_some, Option.map_none] <;> try split
    all_goals first | rfl | simp_all [Bench.committed]

/-- Spend touches the item that the short name hits. -/
theorem fades_spend (u : (names m).Nodup) {short : Bytes} {b} (e : m.batch short = some b) (kind i : ℕ) :
    Fades m (m.spend b kind i) ∧ Stays (fun y => ¬ Hits (short, i) (kind = 3) (kind = 0) y ∧ kind < 4) (fun y => ¬ Hits (short, i) (kind = 3) (kind = 1) y ∧ kind < 4)
      m (m.spend b kind i) ∧ (kind = 2 → ∀ y : Ident, y = (short, i) → ¬ (m.spend b kind i).FreeCoin y) := by
  have pre (y : Ident) (hy : y.1.length = 64) (c : m.batch y.1 = some b) : short <+: y.1 := by
    obtain ⟨h, a, q⟩ := batch_some e
    obtain ⟨h', a', q'⟩ := batch_some c
    cases a.symm.trans a'
    exact whole hy (held_some q').2 ▸ (held_some q).2
  have key (y : Ident) (hy : y.1.length = 64) : let m' := m.spend b kind i
      (m'.attemptMark y = m.attemptMark y ∨ m'.attemptMark y = none ∧ (Hits (short, i) (kind = 3) (kind = 0) y ∨ 4 ≤ kind)) ∧
      (m'.kitMark y = m.kitMark y ∨ m'.kitMark y = none ∧ (Hits (short, i) (kind = 3) (kind = 1) y ∨ 4 ≤ kind)) ∧ (m'.FreeCoin y → m.FreeCoin y) := by
    simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin, Hits]
    by_cases c : m.batch y.1 = some b
    · have p := pre y hy c
      obtain ⟨h, a, q⟩ := batch_some c
      unfold Shelf.spend
      split
      · rw [held_modify (by intro; rfl), if_pos c, q]
        have k1 (j) : kMark (attemptTo none i h) j = kMark h j := rfl
        have k2 : (attemptTo none i h).coins = h.coins := rfl
        by_cases d : y.2 = i <;> simp [aMark_to, d, p, k1, k2]
      · rw [held_modify (by intro; rfl), if_pos c, q]
        have k1 (j) : aMark (kitTo none i h) j = aMark h j := rfl
        have k2 : (kitTo none i h).coins = h.coins := rfl
        by_cases d : y.2 = i <;> simp [kMark_to, d, p, k1, k2]
      · rw [held_modify (by intro; rfl), if_pos c, q]
        by_cases d : i = y.2 <;> simp [aMark, kMark, coinSpent, d, List.getElem?_modify]
      · have : Shelf.held (m.eraseIdx b) y.1 = none := by
          rw [held_sub u (List.eraseIdx_sublist ..) (by omega), q]
          have l := (List.getElem?_eq_some_iff.1 a).1
          have nd : m.Nodup := .of_map _ u
          have : h ∉ m.eraseIdx b := by
            rw [← (List.getElem?_eq_some_iff.1 a).2, ← nd.erase_getElem b l]; exact nd.not_mem_erase
          simp [Option.filter, this]
        rename_i n0 n1 n2
        have : kind = 3 ∨ 4 ≤ kind := by have : kind ≠ 0 := n0; have : kind ≠ 1 := n1; have : kind ≠ 2 := n2; omega
        simp_all
    · have : Shelf.held (m.spend b kind i) y.1 = m.held y.1 := by
        unfold Shelf.spend
        split
        iterate 3 rw [held_modify (by intro; rfl), if_neg c]
        rw [held_sub u (List.eraseIdx_sublist ..) (by omega)]
        rcases q : m.batch y.1 with _ | j
        · simp [Shelf.held, q]
        · obtain ⟨h, a, r⟩ := batch_some q
          have : h ∈ m.eraseIdx b := List.mem_eraseIdx_iff_getElem?.2 ⟨j, fun z => c (z ▸ q), a⟩
          simp [r, Option.filter, this]
      simp [this]
  refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨a, k, c⟩ := key y hy
    exact ⟨⟨c, fun q => k.imp (·.trans q) (·.1), fun q => k.elim (·.trans q) (·.1)⟩, fun q => a.elim (·.trans q) (·.1)⟩
  · obtain ⟨a, k, -⟩ := key y hy
    exact ⟨fun n q => (a.resolve_right fun z => z.2.elim n.1 (by omega)).trans q, fun n _ q => (k.resolve_right fun z => z.2.elim n.1 (by omega)).trans q⟩
  · rintro rfl _ rfl ⟨h, a, c⟩
    obtain ⟨z, -, q⟩ := batch_some e
    rw [Option.mem_def, Shelf.spend, held_modify (by intro; rfl), if_pos e, q] at a
    cases a
    simp [coinSpent] at c

/-! ## The items of a list -/
def Full (l : List (Ident × Ident)) : Prop := ∀ x ∈ l, x.1.1.length = 64 ∧ x.2.1.length = 64
theorem Owns.stays {A K} {o : Opened} (h : Owns m o) (f : Full o.positions) (s : Stays A K m m') (c : ∀ x ∈ o.positions, A x.1 ∧ K x.2) : Owns m' o :=
  ⟨h.1, h.2.1, fun x hx => have p := List.fst_mem_of_mem_zipIdx hx
    ⟨(s _ (f _ p).1).1 (c _ p).1 (h.2.2 x hx).1, (s _ (f _ p).2).2 (c _ p).2 _ (h.2.2 x hx).2⟩⟩
theorem Owns.listed {o : Opened} (h : Owns m o) {x} (hx : x ∈ o.positions) : m.attemptMark x.1 = some .Listed ∧
    (m.kitMark x.2 = some .Masked ∨ m.kitMark x.2 = some .Listed) := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem hx
  have := h.2.2 (x, i) (List.mk_mem_zipIdx_iff_getElem?.2 e)
  exact ⟨this.1, by rw [this.2]; split <;> simp⟩
/-- A fold of marks over the items of positions. -/
theorem marks_fold {ι : Type} (p : ι → Ident × Ident) (a : ι → Option Mark) (k : Shelf → ι → Option Mark) (ha : ∀ x, a x ≠ some .Sent) (L : List ι)
    (f : Full (L.map p))
    (m : Shelf) (s : ∀ x ∈ L, m.attemptMark (p x).1 ≠ some .Sent) : let m' := L.foldl (fun m x => (m.markAttempt (p x).1 (a x)).markKit (p x).2 (k m x)) m
    Thins m m' ∧ Stays (· ∉ (L.map p).map (·.1)) (· ∉ (L.map p).map (·.2)) m m' ∧ ∀ y : Ident, y.1.length = 64 → (m'.FreeCoin y ↔ m.FreeCoin y) ∧
      (m.kitMark y = none → m'.kitMark y = none) ∧ (m.attemptMark y = none → m'.attemptMark y = none) ∧
      ((∀ m x, m.kitMark (p x).2 = some .Masked → k m x = none) → m.kitMark y = some .Masked → m'.kitMark y = some .Masked ∨ m'.kitMark y = none) := by
  induction L generalizing m with
  | nil => exact ⟨.refl m, .refl m, fun _ _ => ⟨.rfl, id, id, fun _ => .inl⟩⟩
  | cons x L ih =>
    obtain ⟨f1, f2⟩ := f (p x) (by simp)
    have seen (y : Ident) (hy : y.1.length = 64) := And.intro (markAttempt_seen (m := m) f1 hy (a x))
      (markKit_seen (m := m.markAttempt (p x).1 (a x)) f2 hy (k m x))
    obtain ⟨i1, i2, i3⟩ := ih (fun y hy => f y (List.mem_cons_of_mem _ hy)) ((m.markAttempt (p x).1 (a x)).markKit (p x).2 (k m x)) fun y hy => by
      obtain ⟨⟨b1, -⟩, b2, -⟩ := seen _ (f (p y) (by simp; exact .inr ⟨y, hy, rfl⟩)).1
      have := s y (List.mem_cons_of_mem _ hy)
      rw [b2, b1]; split
      · cases m.attemptMark (p y).1 <;> simp [ha x]
      · exact this
    refine ⟨((thins_attempt (.inr ⟨ha x, s x (by simp)⟩)).trans (thins_kit ..)).trans i1, .trans (fun y hy => ?_)
      (i2.mono (fun y n q => n (List.mem_cons_of_mem _ q)) fun y n q => n (List.mem_cons_of_mem _ q)), fun y hy => ?_⟩
    · obtain ⟨⟨b1, b2, -⟩, b3, b4, -⟩ := seen y hy
      exact ⟨fun n => by rw [b3, b1, if_neg fun c => n (by simp [c])]; exact id, fun n _ => by rw [b4, if_neg fun c => n (by simp [c]), b2]; exact id⟩
    · obtain ⟨⟨b1, b2, b3⟩, b4, b5, b6⟩ := seen y hy
      refine ⟨(i3 y hy).1.trans (b6.trans b3), fun q => (i3 y hy).2.1 (by rw [b5, b2, q]; simp), fun q => (i3 y hy).2.2.1 (by rw [b4, b1, q]; simp),
        fun hk q => ?_⟩
      by_cases c : y = (p x).2
      · exact .inr ((i3 y hy).2.1 (by rw [b5, if_pos c, hk m x (c ▸ q)]; simp))
      · exact (i3 y hy).2.2.2 hk (by rw [b5, if_neg c, b2, q])

end Refine.FrazilRobust.Proof.Fits
