import Graupel.Proof.CommitKey
import Graupel.Proof.CommitVia
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (Caller)
open scoped ENNReal
variable {S : Setup}

def ownAt (h : Handle S) (st : S.Stem) : Prog _ (Wide S) (Value S) := call (R := Wide S) (.inr (.own h st))
def lateRead (l : List (Handle S × Seed)) (st : S.Stem) (n : Seed) : Prog _ (Wide S) (Value S) :=
  (l.find? fun p => p.2 = n ∧ S.kind st = p.1.1).elim (baseAt st n) fun p => ownAt p.1 st
def lateShow (h : Handle S) (l : List (Handle S × Seed)) : Prog _ (Wide S) (Seed × List (Handle S × Seed)) :=
  (l.find? (·.1 = h)).elim ((fun n => (n, l ++ [(h, n)])) <$> sample (unif Seed)) fun p => pure (p.2, l)
inductive Fit (own spare : S.Stem → Option (Value S)) (coin fix : Option S.Stream) (shown : Prop) : Mark → Stage S → Prop
  | new : (∀ st, own st = none) → (∀ st, spare st = none) → coin = none → ¬ shown → Fit own spare coin fix shown .new .new
  | sealed (st c x) : own st = some (c, x) → (∀ st', st' ≠ st → own st' = spare st') → fix.or coin = some x → ¬ shown →
      Fit own spare coin fix shown .sealed (.sealed st c)
  | opened (st y) : own st = some y → (∀ st', st' ≠ st → own st' = spare st') → Fit own spare coin fix shown .opened (.opened st y)
structure Same (t : (Handle S → Mark) × List (Handle S × Seed)) (T : Tab (Wide S)) (s : Late S) (T' : Tab (Coins S)) : Prop where
  other : ∀ z, T (.inl z) = T' (.inl (.inl z))
  base : ∀ st n, T (.inr (.base n st)) = T' (.inl (.inr (.inl (st, n))))
  shown : t.2 = s.1.shown
  fit : ∀ h, Fit (fun st => T (.inr (.own h st))) (fun st => T' (.inl (.inr (.inr (h, st))))) (T' (.inr h)) (s.2 h)
    (h ∈ t.2.map Prod.fst) (t.1 h) (s.1.stage h)
theorem Same.read {t T s T'} (r : Same (S := S) t T s T') (st n) {G G'} (le : ∀ y T T', Same t T s T' → G y T ≤ G' y T') :
    after (Wide.law S) (lateRead t.2 st n) T G ≤
      after (Coins.law S) (s.1.read (fun c => call (R := Coins S) (.inl (.inr c))) st n) T' G' := by
  rw [lateRead, State.read, State.place, ← r.shown]
  cases e : t.2.find? fun p => p.2 = n ∧ S.kind st = p.1.1 with
  | none =>
    simp only [Option.elim, Sum.elim_inr, baseAt, after_call]
    refine peek_le _ (r.base st n) (fun y => le _ _ _ r) fun _ y => le _ _ _ ⟨fun z => by simp [put_ne, r.other], fun st' n' => ?_,
      r.shown, fun h => by simpa [put_ne] using r.fit h⟩
    by_cases e : (st', n') = (st, n)
    · cases e; rw [put_same, put_same]
    · rw [put_ne _ (by simpa [and_comm] using e), put_ne _ (by simpa using e), r.base]
  | some p =>
    have a := r.fit p.1
    have m : p.1 ∈ t.2.map Prod.fst := List.mem_map_of_mem (List.mem_of_find?_eq_some e)
    generalize ht : t.1 p.1 = k, hs : s.1.stage p.1 = k' at a
    rcases a with ⟨-, -, -, u⟩ | ⟨_, _, _, -, -, -, u⟩ | ⟨st', y, a, b⟩
    · exact absurd m u
    · exact absurd m u
    simp only [Option.elim, ownAt, after_call, hs]
    split_ifs with c
    · subst c; rw [a]; exact (le _ _ _ r).trans (after_pure ..).ge
    · simp only [Sum.elim_inr, after_call]
      refine peek_le _ (b st (Ne.symm c)) (fun y => le _ _ _ r) fun _ y' => le _ _ _ ⟨fun z => by simp [put_ne, r.other],
        fun _ _ => by simp [put_ne, r.base], r.shown, fun h => ?_⟩
      by_cases d : h = p.1
      · subst d
        rw [ht, hs]
        refine .opened st' y ((put_ne _ (by simpa using c) _).trans a) fun st'' u => ?_
        by_cases d : st'' = st
        · subst d; rw [put_same, put_same]
        · rw [put_ne _ (by simpa using d), put_ne _ (by simpa using d)]; exact b _ u
      · simpa [put_ne, d] using r.fit h
theorem shift (v : S.Stream) (F : S.Stream → ℝ≥0∞) : avg (unif S.Stream) F = avg (unif S.Stream) fun x => F (x + v) :=
  (mean_unif_equiv (Equiv.addRight v) F).symm
theorem late_le (B : Caller (Call.Reply S)) :
    (Keyed.late (may S) fun _ => unif (Value S)).chance ((toKeyed S).run B) ≤ (late S).chance B := by
  rw [late, boxed, chance_wins, Keyed.late, chance_joined (rd := lateRead) (ev := ownAt) (sh := lateShow) [] _
    (fun n st l => ?_) (fun _ _ _ _ => rfl) fun h l => ?_]
  rotate_left
  · dsimp only
    split <;> next e => rw [lateRead, show (l.find? fun p => p.2 = n ∧ S.kind st = p.1.1) = _ by convert e, e]; rfl
  · dsimp only
    split <;> next e => rw [lateShow, show l.find? (·.1 = h) = _ by convert e, e]; rfl
  refine ENNReal.toReal_mono (wins_ne_top _ _ _) (le_trans ?_ (coin_le S _))
  refine wins_le Same (fun _ => False) (fun _ _ d => d.elim) (fun _ _ d => d.elim) (fun _ _ _ _ _ _ e => by exact e) ?_ _ _ _ _ _
    ⟨fun _ => rfl, fun _ _ => rfl, rfl, fun _ => .new (fun _ => rfl) (fun _ => rfl) rfl (by simp)⟩
  rintro x ⟨m, l⟩ T ⟨s, f⟩ T' F F' r le - fill
  rcases x with (z | ⟨st, n⟩) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩
  · simp only [joined, coinHost, coinRest, lateHost, after_map, after_call]
    exact peek_le _ (r.other z) (fun v => le _ _ _ _ _ r) fun _ v => le _ _ _ _ _ ⟨fun z' => by
      by_cases e : z' = z
      · subst e; rw [put_same, put_same]
      · rw [put_ne _ (by simpa using e), put_ne _ (by simpa using e), r.other], fun _ _ => by simp [put_ne, r.base],
      r.shown, fun h => by simpa [put_ne] using r.fit h⟩
  · simp only [joined, coinHost, coinRest, lateHost, after_map]
    exact r.read st n fun y T T' r => le _ _ _ _ _ r
  · have a : Fit _ _ _ _ _ (m h) (s.stage h) := r.fit h
    simp only [joined, coinHost, coinRest, lateHost]
    by_cases ok : s.stage h = .new ∧ S.kind st = h.1
    · rw [ok.1] at a
      generalize hm : m h = k at a
      cases a with | new a b u d =>
      have one (y : Value S) (T₂ : Tab (Coins S)) (o : Option S.Stream) (e : ∀ z, z ≠ .inr h → T₂ z = T' z)
          (e' : o.or (T₂ (.inr h)) = some y.2) : Same (update m h .sealed, l) (put T (.inr (.own h st)) y)
            (s.sealAt h st y.1, update f h o) T₂ :=
        ⟨fun z => by simp [put_ne, e, r.other], fun _ _ => by simp [put_ne, e, r.base], r.shown, fun h' => by
          by_cases u : h' = h
          · subst u
            simp only [update_self, State.sealAt]
            exact .sealed st y.1 y.2 (put_same ..) (fun st' w => by
              rw [put_ne _ (by simpa using w), e _ (by simp)]; exact (a st').trans (b st').symm) e' d
          · simpa [put_ne, u, e, State.sealAt] using r.fit h'⟩
      simp only [if_pos ok.2, lot_new ok.1 ok.2, after_map, after_bind, after_sample, after_pure, ownAt, after_call, a st, peek,
        Option.elim]
      refine (mean_unif_prod _).trans_le (avg_mono _ fun c => ?_)
      cases v with
      | none =>
        refine le_trans ?_ ((avg_pure (none : Option S.Stream) _).trans (fill _ T' (.inr h) u)).ge
        exact avg_mono _ fun x => le _ _ _ _ _ (one (c, x) _ none (fun z e => put_ne _ e _) (put_same ..))
      | some v =>
        refine le_trans ?_ ((avg_map ..).trans (shift v _)).ge
        exact avg_mono _ fun x => le _ _ _ _ _ (by simpa using one (c, x) T' (some x) (fun _ _ => rfl) rfl)
    · rw [lot_no ok]
      generalize hm : m h = k, hs : s.stage h = k' at a ok
      cases a
      · rw [if_neg fun e => ok ⟨rfl, e⟩]; exact pure_le (le _ _ _ _ _ r)
      all_goals exact pure_le (le _ _ _ _ _ r)
  · have a : Fit _ _ _ _ _ (m h) (s.stage h) := r.fit h
    simp only [joined, coinHost]
    generalize hm : m h = k, hs : s.stage h = k' at a
    rcases a with _ | ⟨st, c, x, a, b, o, d⟩ | _
    · exact pure_le (le _ _ _ _ _ r)
    · have e : l.find? (·.1 = h) = none := List.find?_eq_none.2 fun p hp e => d (List.mem_map.2 ⟨p, hp, by simpa using e⟩)
      have one (n : Seed) : Same (update m h .opened, l ++ [(h, n)]) T (s.openAt h st (c, x) n, f) T' :=
        ⟨r.other, r.base, congrArg (· ++ [(h, n)]) r.shown, fun h' => by
          by_cases u : h' = h
          · subst u; simp only [update_self, State.openAt]; exact .opened st _ a b
          · simpa [u, State.openAt] using r.fit h'⟩
      simp only [lateShow, e, Option.elim, after_map, after_sample, after_bind, opens_sealed hs]
      cases hf : f h with
      | some x' =>
        obtain rfl : x' = x := by simpa [hf] using o
        rw [after_pure]; exact avg_mono _ fun n => le _ _ _ _ _ (one n)
      | none =>
        rw [after_call, show T' (.inr h) = some x by simpa [hf] using o]
        exact avg_mono _ fun n => le _ _ _ _ _ (one n)
    · exact pure_le (le _ _ _ _ _ r)
  · simp only [joined, coinHost, coinRest, lateHost, State.test, Bool.false_eq_true, false_and, if_false, after_map]
    exact r.read st n fun y T T' r => le _ _ _ _ _ ⟨r.other, r.base, r.shown, r.fit⟩
end Graupel.Proof.Commit
