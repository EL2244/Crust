import Aggregate.Outer.Proof.Reader.Climb
import Aggregate.Outer.Proof.Reader.SoundWalk
import Aggregate.Outer.Proof.Reading.Count
import Aggregate.Outer.Proof.WordReading.Pins
open Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

noncomputable def wsOf (cols : ℕ) (T : Tx) (i x : ℕ) : ℕ → E2 :=
  rowAt cols i ((T.rows (treeOf i) (leaf x)).getD (cut [])).1
def placesOf (T : Tx) : Set (ℕ × ℕ) := {p | T.rows (treeOf p.1) (leaf p.2) ≠ none}

def Still (t t' : Tx) : Prop := t'.link = t.link ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes

variable {D : Log} {L : Link} {ws : ℕ → ℕ → ℕ → E2} {P : Set (ℕ × ℕ)} {t t' : Tx}

theorem rows_mapM {f : ℕ → Act (ℕ × List Word)} {R : ℕ × List Word → Prop}
    (hf : ∀ x t y t', Yields D (f x) t y t' → y.1 = x ∧ R y ∧ Still t t') :
    ∀ {xs : List ℕ} {t : Tx} {rows : List (ℕ × List Word)}, Yields D (xs.mapM f) t rows t' →
      rows.map Prod.fst = xs ∧ (∀ y ∈ rows, R y) ∧ Still t t'
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := yields_mapM_nil.1 h
    exact ⟨rfl, by simp, rfl, rfl, rfl⟩
  | x :: xs, t, _, h => by
    obtain ⟨b, s, z, h1, h2, rfl⟩ := yields_mapM_cons.1 h
    obtain ⟨a1, a2, a3⟩ := hf _ _ _ _ h1
    obtain ⟨b1, b2, b3⟩ := rows_mapM hf h2
    exact ⟨by simp [a1, b1], List.forall_mem_cons.2 ⟨a2, b2⟩, b3.1.trans a3.1, b3.2.1.trans a3.2.1,
      b3.2.2.trans a3.2.2⟩

theorem hint_still {n : ℕ} {w : List Word} (h : Yields D (hint n) t w t') : w.length = n ∧ Still t t' := by
  obtain ⟨h0, rfl, rfl⟩ := yields_hint.1 h
  exact ⟨by simp [h0], rfl, rfl, rfl⟩

theorem mem_distinct {m n : ℕ} (x : Fin m → Fin n) (h : Fin m) : (x h).val ∈ distinct x := by
  simp only [distinct, Finset.mem_sort, Finset.mem_image]
  exact ⟨h, Finset.mem_univ _, rfl⟩

theorem distinct_lt {m n : ℕ} (x : Fin m → Fin n) : ∀ y ∈ distinct x, y < n := by
  simp only [distinct, Finset.mem_sort, Finset.mem_image]
  rintro _ ⟨h, -, rfl⟩
  exact (x h).2

theorem distinct_rising {m n : ℕ} (x : Fin m → Fin n) : (distinct x).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

theorem lookup_mem {x : ℕ} : ∀ {rows : List (ℕ × List Word)}, x ∈ rows.map Prod.fst →
    (x, (rows.lookup x).getD []) ∈ rows
  | (y, w) :: rows, h => by
    by_cases e : x = y
    · subst e; simp
    · rw [List.lookup_cons, show (x == y) = false by simpa using e]
      exact List.mem_cons_of_mem _ (lookup_mem ((List.mem_cons.1 h).resolve_left e))

theorem cut_whole {l : List Word} (h : l.length ≤ Nw) : (cut l).1 = l := List.take_of_length_le h

theorem draws_sound {A C : Type} [Fintype C] [Nonempty C] {gv : ℕ} {d : Decode C} {c : C}
    (h : Yields D (draws gv d) t c t') :
    (∀ {f : C → Prot A} {k : A → Iop (ℕ → E2) Unit} {rest : List Step},
      Ok D L ws P (readQ 1280 102 (.after (f c) k) rest) t'.link →
      Ok D L ws P (readQ 1280 102 (.after (draw C f) k) (.draw d :: rest)) t.link) ∧
    Grows D t.link t'.link 1 ∧ t'.link.msg = [] ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes ∧
      (gv = 0 → ∃ y, hist D t'.link = hist D t.link ++ [(cut t.link.msg, y)]) := by
  obtain ⟨w, u, hd, hw, hu, rfl, e1, e2, e3⟩ := yields_draws h
  rw [e1]
  refine ⟨fun ho => ?_, (grows_msg t.link _).trans (grows_closed hu _), rfl, e2, e3, fun e => ?_⟩
  · rw [draw, Iop.after, readQ_chal _ _ _ _ hd]
    exact ok_chal hu ho
  · refine ⟨stream u, ?_⟩
    rw [hist_closed hu, hw e, List.append_nil]

theorem recv_sound {M : Type} {d : Decode M} {m : M} (h : Yields D (recv d) t m t') (hl : t.link.msg = [])
    (hd : d.w ≤ 1280) :
    (∀ {k : M → Iop (ℕ → E2) Unit} {rest : List Step}, Ok D L ws P (readQ 1280 102 (k m) rest) t'.link →
      Ok D L ws P (readQ 1280 102 (.send M k) (.msg d :: rest)) t.link) ∧
    (∀ {M' : Type} {f : M → M'} {i : ℕ} {k : M' → Iop (ℕ → E2) Unit} {rest : List Step},
      Ok D L ws P (readQ 1280 102 (k (f m)) rest) t'.link →
      Ok D L ws P (readQ 1280 102 (.commit i M' k) (.msg (WordReading.map d f) :: rest)) t.link) ∧
    Grows D t.link t'.link 0 ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes ∧
      m = d.run fun i => t'.link.msg.getD i 0 := by
  obtain ⟨w, hw, rfl, e1, e2, e3⟩ := yields_recv h
  rw [e1]
  refine ⟨fun ho => ?_, fun {M' f i k rest} ho => ?_, grows_msg _ _, e2, e3, by simp [hl]⟩
  · rw [readQ_send _ _ _ hd]
    exact ok_send hd hw hl ho
  · rw [readQ_commit _ _ (WordReading.map d f) _ hd]
    exact ok_commit (d := WordReading.map d f) hd hw hl ho

theorem folds_sound {c : ℕ} {st st' : St E2 5} (h : Yields D (walk (folds c st) (foldSteps e2 5 c) (foldGrinds c)) t st' t')
    (hl : t.link.msg = []) :
    (∀ {k : St E2 5 → Iop (ℕ → E2) Unit} {rest : List Step}, Ok D L ws P (readQ 1280 102 (k st') rest) t'.link →
      Ok D L ws P (readQ 1280 102 (.after (folds c st) k) (foldSteps e2 5 c ++ rest)) t.link) ∧
    Grows D t.link t'.link (2 * c + 1) ∧ t'.link.msg = [] ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes := by
  have a := fun (k : St E2 5 → Iop (ℕ → E2) Unit) (rest : List Step) =>
    walk_sound (L := L) (ws := ws) (P := P) (k := k) (rest := rest) (r' := [.msg Decode.word]) (follows_folds e2 c st)
      (fit_folds e2 c) (whole_folds e2 5 c _ trivial) (.inr hl) h
  have b := a (fun _ => .done none) []
  exact ⟨fun ho => (a _ _).1 ho, WordReading.rounds_folds e2 c ▸ b.2.1, b.2.2.1.resolve_left id, b.2.2.2⟩

theorem Same.of_eq (h1 : t'.rows = t.rows) (h2 : t'.nodes = t.nodes) (i : Compile.Tree) : Same t t' i :=
  ⟨by rw [h1], fun _ _ => by rw [h2]⟩
theorem Same.trans {a b c : Tx} {i : Compile.Tree} (h : Same a b i) (h' : Same b c i) : Same a c i :=
  ⟨h'.1.trans h.1, fun p e => (h'.2 p e).trans (h.2 p e)⟩
theorem Bare.same {i : Compile.Tree} (h : Bare t i) (e : Same t t' i) : Bare t' i :=
  ⟨fun j => by rw [e.1]; exact h.1 j, fun p hp => (e.2 p hp).trans (h.2 p hp)⟩

theorem rowAt_last (cols : ℕ) {i j : ℕ} (hi : i ≠ 0) (hj : 1 ≤ j) (a b : Word) (w : List Word) :
    rowAt cols i (a :: b :: w) j = rowAt cols 1 (0 :: 0 :: w) j := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp [rowAt, hi, Nat.mul_add]

theorem last_sound {cols : ℕ} {om0 : (ℕ → E2) → E2} {T : Tx} {lv : Lv} {i before : ℕ} {root : Dig} {st : St E2 5}
    (h : Yields D (levels cols om0 i before [lv] root st) t () T) (hl : t.link.msg = [])
    (hs : Shallow before [lv]) (hf : AllFit 1280 102 (levelSteps e2 5 before [lv])) (hk : lv.k ≤ 10) (hi : i ≠ 0)
    (hb : Bare t (treeOf i)) :
    Ok D T.link (wsOf cols T) (placesOf T)
      (readQ 1280 102 (levelsQ cm om0 i before [lv] st) (levelSteps e2 5 before [lv])) t.link ∧
    Grows D t.link T.link (levelRounds before [lv]) ∧ T.link.msg = [] ∧ (∀ tree, tree ≠ treeOf i → Same t T tree) ∧
      Planted D T (treeOf i) (before - lv.k + lv.rate) (2 * 2 ^ lv.k) root := by
  rw [levels] at h
  simp only [yields_bind] at h
  obtain ⟨st1, t1, h1, Go, t2, h2, d, t3, h3, _, t4, h4, rows, t5, h5, _, t6, h6, h7⟩ := h
  obtain ⟨k4, rfl⟩ := yields_need.1 h4
  rw [levelSteps] at hf ⊢
  simp only [List.append_assoc, allFit_append, allFit_cons] at hf ⊢
  obtain ⟨-, ⟨f2, -⟩, f4⟩ := hf
  obtain ⟨a1, g1, m1, r1, n1⟩ := folds_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h1 hl
  obtain ⟨a2, -, g2, r2, n2, -⟩ := recv_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h2 m1 f2
  obtain ⟨a3, g3, m3, r3, n3, -⟩ := draws_sound (A := (Fin lv.t → Fin (2 ^ (before - lv.k + lv.rate))) × (Fin 5 → E2))
    (L := T.link) (ws := wsOf cols T) (P := placesOf T) h3
  have hpow : 1 ≤ 2 ^ lv.k ∧ 2 ^ lv.k ≤ 2 ^ 10 := ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) hk⟩
  obtain ⟨x1, x2, l5, r5, n5⟩ := rows_mapM (R := fun y => y.2.length = 2 * 2 ^ lv.k ∧ rowAt cols i y.2 0 =
      (enc (before - lv.k) Go.1 (cm y.1) + above (before - lv.k) lv.k Go.2 (cm y.1) + ∑ j ∈ Ico 1 (2 ^ lv.k),
        cj lv.k st1.cf (cm y.1) j * rowAt cols i y.2 j) / cj lv.k st1.cf (cm y.1) 0) (fun x s y s' hy => by
    obtain ⟨w, s1, b1, b2⟩ := yields_bind.1 hy
    obtain ⟨rfl, rfl⟩ := yields_pure.1 b2
    obtain ⟨b3, b4⟩ := hint_still b1
    refine ⟨rfl, ⟨by simp only [List.length_cons, b3]; omega, ?_⟩, b4⟩
    have hs : ∀ (a b : Word) (c : ℕ → E2), ∑ j ∈ Ico 1 (2 ^ lv.k), c j * rowAt cols i (a :: b :: w) j =
        ∑ j ∈ Ico 1 (2 ^ lv.k), c j * rowAt cols 1 (0 :: 0 :: w) j := fun a b c =>
      Finset.sum_congr rfl fun j hj => by rw [rowAt_last cols hi (Finset.mem_Ico.1 hj).1]
    rw [hs, rowAt, if_neg hi]
    exact e2.apply_symm_apply _) h5
  have s5 : ∀ tree, Same t t5 tree := Same.of_eq (by rw [r5, r3, r2, r1]) (by rw [n5, n3, n2, n1])
  obtain ⟨c1, c2, l6, c4⟩ := climb_sound (len := 2 * 2 ^ lv.k) h6 hs.1 (by unfold Nw; omega)
    (x1 ▸ distinct_rising _) (fun x hx => ⟨distinct_lt _ _ (x1 ▸ List.mem_map_of_mem hx), (x2 x hx).1⟩)
    (hb.same (s5 _))
  obtain ⟨a7, g7, m7, r7, n7⟩ := walk_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T)
    (k := fun u => .done (some u)) (rest := []) (r' := [.msg Decode.word]) (follows_final e2 _ _ _ _ _) f4
    (whole_flatMap (fun _ => whole_round e2 _) _ _ trivial) (.inr (by rw [l6, l5, m3])) h7
  rw [l6, l5, List.append_nil] at a7
  rw [l6, l5] at g7
  have hrow : ∀ q, ∃ y ∈ rows, y.1 = d.2.1 q ∧ T.rows (treeOf i) (leaf (d.2.1 q)) = some (cut y.2) := fun q => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (x1 ▸ mem_distinct d.2.1 q)
    exact ⟨y, hy, e, by rw [r7, ← e]; exact c2 y hy⟩
  refine ⟨?_, ?_, m7.resolve_left id, fun tree e => ((s5 tree).trans (c4 tree e)).trans (Same.of_eq r7 n7 _),
    c1.same (Same.of_eq r7 n7 _)⟩
  · rw [levelsQ]
    refine a1 (a2 (a3 ?_))
    rw [check, if_pos k4, ret, Iop.after, readQ_read]
    refine ok_read (fun q => ?_) ?_
    · obtain ⟨y, -, -, e⟩ := hrow q
      show _ ≠ none
      rw [e]; simp
    · rw [check, if_pos]
      · exact a7 (by rw [readQ_done]; exact ok_done)
      · intro q
        obtain ⟨y, hy, e1, e2⟩ := hrow q
        simp only [wsOf, e2, Option.getD_some, cut_whole (show y.2.length ≤ Nw by rw [(x2 y hy).1]; unfold Nw; omega)]
        rw [← e1]
        exact (x2 y hy).2
  · have := ((g1.trans g2).trans g3).trans g7
    rw [rounds_flatMap (c := 1) fun _ => rfl] at this
    rwa [levelRounds, show 2 * (lv.k - 1) + 2 + (before - lv.k) = 2 * (lv.k - 1) + 1 + 0 + 1 + (before - lv.k) * 1 by
      omega]

theorem levels_sound {cols : ℕ} {om0 : (ℕ → E2) → E2} {T : Tx} (hc : cols ≤ Nw) :
    ∀ {ls : List Lv} {i before : ℕ} {root : Dig} {st : St E2 5} {t : Tx},
    Yields D (levels cols om0 i before ls root st) t () T → t.link.msg = [] → Shallow before ls →
    AllFit 1280 102 (levelSteps e2 5 before ls) → (∀ l ∈ ls, 1 ≤ l.k ∧ l.k ≤ 10) → i + ls.length ≤ 241 →
    (i = 0 → 2 ≤ ls.length) → (∀ j < ls.length, Bare t (treeOf (i + j))) →
    Ok D T.link (wsOf cols T) (placesOf T)
      (readQ 1280 102 (levelsQ cm om0 i before ls st) (levelSteps e2 5 before ls)) t.link ∧
    Grows D t.link T.link (levelRounds before ls) ∧ T.link.msg = [] ∧
      (∀ tree, (∀ j < ls.length, tree ≠ treeOf (i + j)) → Same t T tree) ∧
      ∀ j lv, ls[j]? = some lv → ∃ rt, Planted D T (treeOf (i + j)) (lastVars before (ls.take (j + 1)) + lv.rate)
        (if i + j = 0 then cols else 2 * 2 ^ lv.k) rt ∧ (j = 0 → rt = root) ∧
        (0 < j → ∃ a ∈ (hist D T.link)[(hist D t.link).length + CompileOuter.inner ls j - 2]?, ∀ k : Fin 4, a.1.at k = rt k)
  | [], _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    rw [levels] at h
    exact (yields_refuse h).elim
  | [lv], i, before, root, st, t, h, hl, hs, hf, hk, _, hi, hb => by
    have hi' : i ≠ 0 := fun e => by simpa using hi e
    obtain ⟨a1, a2, a3, a4, a5⟩ := last_sound h hl hs hf (hk lv (by simp)).2 hi' (hb 0 (by simp))
    refine ⟨a1, a2, a3, fun tree e => a4 tree (e 0 (by simp)), fun j l e => ?_⟩
    rcases j with _ | j
    · obtain rfl : lv = l := by simpa using e
      exact ⟨root, by rw [if_neg (by omega)]; exact a5, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
    · simp at e
  | lv :: lv' :: more, i, before, root, st, t, h, hl, hs, hf, hk, hn, _, hb => by
    rw [levels] at h
    simp only [yields_bind] at h
    obtain ⟨st1, t1, h1, ro, t2, h2, pt, t3, h3, _, t3', h3', hv, t4, h4, d, t5, h5, _, t5', h5', rows, t6, h6, _, t7,
      h7, h8⟩ := h
    obtain ⟨k3, rfl⟩ := yields_need.1 h3'
    obtain ⟨k5, rfl⟩ := yields_need.1 h5'
    rw [levelSteps] at hf ⊢
    simp only [List.append_assoc, allFit_append, allFit_cons] at hf ⊢
    obtain ⟨-, ⟨f2, -, f4, -⟩, f6⟩ := hf
    simp only [List.length_cons] at hn hb
    obtain ⟨a1, g1, m1, r1, n1⟩ := folds_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h1 hl
    obtain ⟨-, a2, g2, r2, n2, v2⟩ := recv_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h2 m1 f2
    obtain ⟨a3, g3, m3, r3, n3, v3⟩ := draws_sound (A := Fin 5 → E2 × E2)
      (L := T.link) (ws := wsOf cols T) (P := placesOf T) h3
    obtain ⟨a4, -, g4, r4, n4, -⟩ := recv_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h4 m3 f4
    obtain ⟨a5, g5, m5, r5, n5, -⟩ := draws_sound
      (A := (Fin lv.t → Fin (2 ^ (before - lv.k + lv.rate))) × (Fin 5 → E2) × (Fin lv.t → E2))
      (L := T.link) (ws := wsOf cols T) (P := placesOf T) h5
    have hk1 := hk lv (by simp)
    have hlen : (if i = 0 then cols else 2 * 2 ^ lv.k) ≤ Nw := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk1.2
      split
      · exact hc
      · unfold Nw; omega
    obtain ⟨x1, x2, l6, r6, n6⟩ := rows_mapM (R := fun y => y.2.length = if i = 0 then cols else 2 * 2 ^ lv.k)
      (fun x s y s' hy => by
        obtain ⟨w, s1, b1, b2⟩ := yields_bind.1 hy
        obtain ⟨rfl, rfl⟩ := yields_pure.1 b2
        exact ⟨rfl, hint_still b1⟩) h6
    have s6 : ∀ tree, Same t t6 tree :=
      Same.of_eq (by rw [r6, r5, r4, r3, r2, r1]) (by rw [n6, n5, n4, n3, n2, n1])
    obtain ⟨c1, c2, l7, c4⟩ := climb_sound h7 hs.1 hlen (x1 ▸ distinct_rising _)
      (fun x hx => ⟨distinct_lt _ _ (x1 ▸ List.mem_map_of_mem hx), x2 x hx⟩) ((hb 0 (by omega)).same (s6 _))
    have hne : ∀ j < more.length + 1, treeOf i ≠ treeOf (i + 1 + j) := fun j hj e => by
      have := treeOf_inj (by omega) (by omega) e
      omega
    obtain ⟨a8, g8, m8, s8, p8⟩ := levels_sound hc h8 (by rw [l7, l6, m5]) hs.2 f6
      (fun l hl => hk l (List.mem_cons_of_mem _ hl)) (by simp only [List.length_cons]; omega) (by omega)
      (fun j hj => (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hb (j + 1) (by simpa using hj) :
        Bare t (treeOf (i + 1 + j))).same ((s6 _).trans (c4 _ (hne j hj).symm)))
    rw [l7, l6] at a8 g8 p8
    have s9 : Same t7 T (treeOf i) := s8 _ hne
    have hrow : ∀ q, T.rows (treeOf i) (leaf (d.2.1 q)) = some (cut ((rows.lookup (d.2.1 q).val).getD [])) ∧
        ((rows.lookup (d.2.1 q).val).getD []).length ≤ Nw := fun q => by
      have hy := lookup_mem (x1 ▸ mem_distinct d.2.1 q)
      exact ⟨by rw [s9.1]; exact c2 _ hy, (x2 _ hy).trans_le hlen⟩
    have o5 : Ok D T.link (wsOf cols T) (placesOf T) (readQ 1280 102 (.read i lv.t (fun h => d.2.1 h) fun rows =>
        let s := (st1.merge d.2.2.1).close (before - lv.k) lv.k (pt0 ro.2)
        levelsQ cm om0 (i + 1) (before - lv.k) (lv' :: more) { s with
          claim := s.claim + ∑ h, d.2.2.2 h * (above (before - lv.k) lv.k (pt0 ro.2) (cm (d.2.1 h)) +
            ∑ j ∈ range (2 ^ lv.k), cj lv.k st1.cf (cm (d.2.1 h)) j * rows h j)
          out := s.out ++ List.ofFn fun h => (before - lv.k, d.2.2.2 h, cm (d.2.1 h))
          pt := pt
          hv := hv }) (levelSteps e2 5 (before - lv.k) (lv' :: more))) t5'.link := by
      rw [readQ_read]
      refine ok_read (fun q => ?_) ?_
      · show _ ≠ none
        rw [(hrow q).1]; simp
      · simp only [wsOf, fun q => (hrow q).1, Option.getD_some, fun q => cut_whole (hrow q).2]
        exact a8
    have g15 := (((g1.trans g2).trans g3).trans g4).trans g5
    refine ⟨?_, ?_, m8, fun tree e => ?_, fun j l e => ?_⟩
    · rw [levelsQ]
      refine a1 (a2 (f := fun x => pt0 x.2) (a3 ?_))
      rw [check, if_pos k3, ret, Iop.after]
      refine a4 (a5 ?_)
      rw [check, if_pos k5, ret, Iop.after]
      exact o5
    · exact g15.trans g8
    · refine ((s6 tree).trans (c4 tree (e 0 (by simp)))).trans (s8 tree fun j hj => ?_)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using e (j + 1) (by simpa using hj)
    · rcases j with _ | j
      · obtain rfl : lv = l := by simpa using e
        exact ⟨root, c1.same s9, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
      obtain ⟨rt, p1, p2, p3⟩ := p8 j l (by simpa using e)
      refine ⟨rt, by rw [show i + (j + 1) = i + 1 + j by omega]; exact p1, by omega, fun _ => ?_⟩
      have hin : CompileOuter.inner (lv :: lv' :: more) (j + 1) = 2 * lv.k + 1 + CompileOuter.inner (lv' :: more) j := by
        simp [CompileOuter.inner]
      rcases j with _ | j
      · obtain rfl := p2 rfl
        obtain ⟨y, v3⟩ := v3 rfl
        obtain ⟨w, u, _, -, hu, -, e5, -⟩ := yields_draws h5
        obtain ⟨w4, -, -, e4, -⟩ := yields_recv h4
        obtain ⟨new, e8, -⟩ := a8
        have e9 : hist D t5'.link = hist D t2.link ++ (cut t2.link.msg, y) :: [(cut (t4.link.msg ++ w), stream u)] := by
          have e : hist D t4.link = hist D t3'.link := by rw [e4]; rfl
          rw [e5, hist_closed hu]
          show hist D t4.link ++ _ = _
          rw [e, v3, List.append_assoc]
          rfl
        refine ⟨(cut t2.link.msg, y), ?_, fun k => ?_⟩
        · have := (g1.trans g2).2.2
          rw [e8, e9, List.append_assoc, show (hist D t.link).length + CompileOuter.inner (lv :: lv' :: more) (0 + 1) - 2 =
            (hist D t2.link).length by rw [hin, this]; simp [CompileOuter.inner]; omega]
          simp
        · rw [cut_at _ (by have := k.2; unfold Nw; omega), v2]
          simp [Decode.pair, quad, Decode.pi, Decode.word]
      · obtain ⟨a, b1, b2⟩ := p3 (by omega)
        refine ⟨a, ?_, b2⟩
        rwa [g15.2.2, show (hist D t.link).length + (2 * (lv.k - 1) + 1 + 0 + 1 + 0 + 1) +
          CompileOuter.inner (lv' :: more) (j + 1) - 2 = (hist D t.link).length +
            CompileOuter.inner (lv :: lv' :: more) (j + 1 + 1) - 2 by rw [hin]; omega] at b1

end Aggregate.Reader
