import Rime.Counted.Proof.KeyBox.Rep
open Cost Rime.Counted.Library.Programs Rime.Counted.Library.Tables
noncomputable section
set_option synthInstance.maxSize 2000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Since Tab)
variable {x : Caps} {E : Library} {v w a : Val} {α : Type} {b i j j' m m' m'' n : ℕ} {c c' c'' d : Code} {s s' : Box' x.T}

abbrev setCode (i : ℕ) (c c' : Code) : Code :=
  .comp (.pair (.comp .fst .fst) (ap .put (.comp .snd .fst) (.pair (.num i) .snd))) (.pair c c')
theorem boxAt.put {u : Val} (i : ℕ) (g : boxAt a j s w) (g' : field x j i s' u) {t : Val} (e : dataIn a j s'.data t)
    (e' : ∀ i' ≠ i, field x j i' s' = field x j i' s) : boxAt a j s' (pair t (w.snd.put (num i).path u)) := by
  refine ⟨e, fun i' => ?_⟩
  change field x j i' s' ((w.snd.put _ u).get _)
  rw [get_put]; split_ifs with q
  · cases q; exact g'
  · rw [e' i' fun q' => q (congrArg num q')]; exact g.2 i'
theorem ev_set (i : ℕ) {y : α} {r : _root_.Cost.Rep α} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v y r c' m')
    (H : ∀ t u, boxAt a j s t → r y u → field x j i s' u := by exact fun _ _ _ => id) (l : i < 2 ^ 5 := by decide)
    (e : s'.data = s.data := by rfl) (e' : ∀ i' ≠ i, field x j i' s' = field x j i' s := by
      intro _ n; unfold field; split <;> first | rfl | exact absurd rfl n) :
    Ev E v s' (boxAt a j) (setCode i c c') (m + m' + 40) :=
  ((h.two h').comp (m' := 38) fun _ ⟨t, u, q, g, g'⟩ => q ▸ ⟨_, _, rfl, g.put i (H t u g g') (e ▸ g.1) e', by
    have := Nat.size_le.2 l; simp only [Val.size, Val.fst, Val.snd]; omega⟩).le (by omega)
section
variable [h : Ev E v s (boxAt a j) c m]
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with roots := y } (boxAt a j) (setCode 0 c c') (m + m' + 40) := ev_set 0 h h'
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with watched := y } (boxAt a j) (setCode 2 c c') (m + m' + 40) := ev_set 2 h h'
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe cnt)] : Ev E v { s with mine := y } (boxAt a j) (setCode 3 c c') (m + m' + 40) := ev_set 3 h h' fun _ _ _ => u.out _ _
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with past := y } (boxAt a j) (setCode 4 c c') (m + m' + 40) := ev_set 4 h h'
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe (table cnt))] : Ev E v { s with star := y } (boxAt a j) (setCode 5 c c') (m + m' + 40) :=
  ev_set 5 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (table (maybe dig))] : Ev E v { s with kem := y } (boxAt a j) (setCode 6 c c') (m + m' + 40) :=
  ev_set 6 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe seenRep)] : Ev E v { s with seen := y } (boxAt a j) (setCode 7 c c') (m + m' + 40) :=
  ev_set 7 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r sentRep] : Ev E v { s with sent := y } (boxAt a j) (setCode 8 c c') (m + m' + 40) := ev_set 8 h h' fun _ _ _ => u.out _ _
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with taken := y } (boxAt a j) (setCode 9 c c') (m + m' + 40) := ev_set 9 h h'
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with kidded := y } (boxAt a j) (setCode 10 c c') (m + m' + 40) := ev_set 10 h h'
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe (maybe (both (sized 7) (pairs 9))))] :
    Ev E v { s with piece := y } (boxAt a j) (setCode 12 c c') (m + m' + 40) := ev_set 12 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe (sized (2 ^ 21)))] :
    Ev E v { s with listed := y } (boxAt a j) (setCode 13 c c') (m + m' + 40) := ev_set 13 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe (sized 384021))] :
    Ev E v { s with img := y } (boxAt a j) (setCode 14 c c') (m + m' + 40) := ev_set 14 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (table (maybe (both pieces (sized 1296))))] :
    Ev E v { s with shares := y } (boxAt a j) (setCode 15 c c') (m + m' + 40) := ev_set 15 h h' fun _ _ _ => u.out _ _
instance {y} [h' : Ev E v y asSet c' m'] : Ev E v { s with macs := y } (boxAt a j) (setCode 16 c c') (m + m' + 40) := ev_set 16 h h'
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r (maybe group)] : Ev E v { s with group := y } (boxAt a j) (setCode 18 c c') (m + m' + 40) :=
  ev_set 18 h h' fun _ _ _ => u.out _ _
instance {y r} [h' : Ev E v y r c' m'] [u : _root_.Cost.Sub r linksRep] : Ev E v { s with links := y } (boxAt a j) (setCode 19 c c') (m + m' + 40) := ev_set 19 h h' fun _ _ _ => u.out _ _
instance {y} [h' : Ev E v y (sized b) c' m'] : Ev E v { s with lost := y } (boxAt a j) (setCode 21 c c') (m + m' + 40) :=
  ev_set 21 h h' fun _ _ _ g => tight g.1
instance {y} [h' : Ev E v y (sized b) c' m'] : Ev E v { s with won := y } (boxAt a j) (setCode 22 c c') (m + m' + 40) :=
  ev_set 22 h h' fun _ _ _ g => tight g.1
instance {y} : Ev E v { s with pads := y } (boxAt a j) c m := h.as fun _ g => ⟨g.1, fun i => by
  have := g.2 i; revert this; unfold field; split <;> exact id⟩
end
theorem set_log {y} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v y (recordAt (2 * j + 2)) c' m') :
    Ev E v { s with log := y } (boxAt a (j + 1)) (setCode 20 c c') (m + m' + 40) :=
  ev_set 20 (h.mono (fun _ g => g.mono j.le_succ) le_rfl) h' fun _ _ _ => id
theorem set_made {k : ℕ} {y r} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v (update s.made k (some y)) r c' m') [u : _root_.Cost.Sub r madeRep] (l : k < x.W.qRun) :
    Ev E v { s with made := update s.made k (some y) } (boxAt a j) (setCode 1 c c') (m + m' + 40) :=
  ev_set 1 h h' fun _ _ g g' => ⟨u.out _ _ g', fun i z e => by
    by_cases q : i = k
    · exact q ▸ l
    · exact g.made ((update_of_ne q _ _).symm.trans e)⟩
theorem set_closed [Kem.Fair x] {y r} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v (y :: s.closed) (many r 6) c' m') [u : _root_.Cost.Sub r (both party (both dig dig))]
    (l : ∀ z ∈ s.closed, z.1 ≠ y.1) : Ev E v { s with closed := y :: s.closed } (boxAt a j) (setCode 17 c c') (m + m' + 40) :=
  ev_set 17 h h' fun _ _ g g' =>
    have N : ((y :: s.closed).map (·.1)).Nodup := List.nodup_cons.2 ⟨fun e => let ⟨z, p, q⟩ := List.mem_map.1 e; l z p q, (g.2 17).2⟩
    ⟨many_mono u.out g' (by simpa using N.length_le_card.trans ((Fintype.card_fin _).trans_le (Kem.parties_le (x := x)))), N⟩

def swap : ℕ → Code | 0 => .pair .snd (.comp .snd .fst) | i + 1 => .pair (.comp .fst .fst) (.comp (swap i) (.pair (.comp .snd .fst) .snd))
instance : Sized (swap i) (10 * i + 5) := ⟨by induction i <;> simp only [swap, Code.size] <;> omega⟩
abbrev headCode (d c c' : Code) : Code := .comp (.pair (.comp d (.pair (.comp .fst .fst) .snd)) (.comp .snd .fst)) (.pair c c')
theorem tab_tuple (a b c d e f g : Val) : tab (tuple [a, b, c, d, e, f, g]) = d := rfl
abbrev head (s : Box' x.T) (t : Val) : Val :=
  tuple [code (s.rho₀, s.sid₀, s.A₀), code s.pid, code s.toss, t, code s.image, code s.si, code (s.image.map (imageBytes x))]
theorem ev_head {y : α} [_root_.Cost.Data α] (h : Ev E v s (boxAt a j) c m) (h' : Ev E v y exact c' m') (f : s.data.Fits x.dl → s'.data.Fits x.dl)
    (H : ∀ t, ∃ k ≤ 160, run E d (pair (head s t) (code y)) = pure (head s' t, k))
    (e : s'.data.shown = s.data.shown := by rfl) (e' : ∀ i, field x j i s' = field x j i s := by intro _; unfold field; split <;> rfl) :
    Ev E v s' (boxAt a j) (headCode d c c') (m + m' + 180) := by
  refine ((h.two h').comp (m' := 178) ?_).le (by omega)
  rintro _ ⟨t, _, rfl, ⟨⟨⟨T, p, q, r⟩, g⟩, g'⟩, rfl⟩
  obtain ⟨k, l, H⟩ := H T
  refine ⟨pair (head s' T) t.snd, 5 + k + 1 + 3 + 1, ?_, ⟨⟨⟨T, rfl, e ▸ q, f r⟩, ?_⟩, fun i => e' i ▸ g' i⟩, by omega⟩
  · change (Prog.bind (run E d (pair t.fst (code y))) _).bind _ = _
    rw [p]; erw [H]; rfl
  · rw [p, tab_tuple] at g; rw [e]; exact g
section
variable [h : Ev E v s (boxAt a j) c m]
instance {y r} [h' : Ev E v y r c' m'] [Encodes r b d n] : Ev E v { s with pid := y } (boxAt a j) (headCode (swap 1) c (.comp d c')) (m + (m' + n + 1) + 180) :=
  ev_head h h'.encoded.into id fun _ => ⟨_, by decide, rfl⟩
instance {y r} [h' : Ev E v y r c' m'] [Encodes r b d n] : Ev E v { s with toss := y } (boxAt a j) (headCode (swap 2) c (.comp d c')) (m + (m' + n + 1) + 180) :=
  ev_head h h'.encoded.into id fun _ => ⟨_, by decide, rfl⟩
instance {y r} [h' : Ev E v y r c' m'] [Encodes r b d n] : Ev E v { s with si := y } (boxAt a j) (headCode (swap 5) c (.comp d c')) (m + (m' + n + 1) + 180) :=
  ev_head h h'.encoded.into id fun _ => ⟨_, by decide, rfl⟩
end
abbrev swapTwo : Code := .comp (swap 6) (.pair (.comp (swap 4) (.pair .fst (.comp .fst .snd))) (.comp .snd .snd))
theorem run_swap (E : Library) (u : Val) : ∀ (i : ℕ) (l : List Val), i < l.length →
    run E (swap i) (pair (tuple l) u) = pure (tuple (l.set i u), 10 * i + 5)
  | 0, _ :: _, _ => rfl
  | i + 1, a :: l, h => by
    change (Prog.bind (run E (swap i) (pair (tuple l) u)) _).bind _ = _
    rw [run_swap E u i l (by simpa using h)]
    exact congrArg (fun k => pure (_, k)) (by omega)
theorem run_two (E : Library) (l : List Val) (u u' : Val) (h : l.length = 7) :
    ∃ k ≤ 160, run E swapTwo (pair (tuple l) (pair u u')) = pure (tuple ((l.set 4 u).set 6 u'), k) := by
  have A : Ev E (pair (tuple l) (pair u u')) () (fun _ w => w = pair (tuple l) u) (.pair .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  have B : Ev E (pair (tuple l) (pair u u')) () (fun _ w => w = u') (.comp .snd .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
  have C := A.comp (e' := ()) (r' := fun _ w => w = tuple (l.set 4 u)) (by rintro _ rfl; exact ⟨_, _, run_swap E u 4 l (by omega), rfl, le_rfl⟩)
  obtain ⟨_, k, e, rfl, n⟩ := ((C.two B).comp (e' := ()) (r' := fun _ w => w = tuple ((l.set 4 u).set 6 u')) (by
    rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨_, _, run_swap E _ 6 _ (by simp [h]), rfl, le_rfl⟩)).out
  exact ⟨k, by omega, e⟩
theorem set_image {y} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v (some y, some (imageBytes x y)) exact c' m')
    (l : y.2.1.length = (dealtBy (G := x.G) x.dl).length ∧ y.2.2.2.length = (dealtBy (G := x.G) x.dl).length) :
    Ev E v { s with image := some y } (boxAt a j) (headCode swapTwo c c') (m + m' + 180) :=
  ev_head h h' (fun f => ⟨f.1, fun _ e => Option.some.inj e ▸ l⟩) fun _ => run_two E _ _ _ rfl

theorem run_peek (E : Library) (w k u : Val) : run E (ap .get (.comp .snd .fst) (.comp .fst .snd)) (pair w (pair k u)) =
    pure (w.snd.get k.path, 3 + 3 + 1 + 2 * k.size + 1) := rfl
open Rime.Counted.Library.Tables.Grow in
theorem show_tab {l : List (ℕ × Key)} {k : ℕ} {y : Key} (h : shownAt j l w) (g : Since 258 a w) (g' : w.fst.nat ≤ l.length) (e : l.length < 2 ^ 256)
    (e' : k < 2 ^ 256) : Ev E (pair w (pair (code y) (num (k + 1)))) (l ++ [(k, y)])
      (fun l u => shownAt (j + 1) l u ∧ Since 258 a u ∧ u.fst.nat ≤ l.length) (.ite (ap .get (.comp .snd .fst) (.comp .fst .snd)) .fst write) 1400 := by
  have z : (code y).size = 258 := Witness.b_size y
  have := Nat.size_le.2 (g'.trans_lt e)
  have G := run_peek E w (code y) (num (k + 1))
  have H := h.2
  rw [H y] at G
  cases o : l.find? (·.2 = y) with
  | none =>
    rw [o] at G
    refine ⟨_, _, run_else G (run_write ..), ⟨⟨h.1.wrote z.le k.succ_pos ((Nat.size_le (n := 257)).2 (by omega)), fun y' => ?_⟩,
      g.wrote _ z.le, by rw [List.length_append]; exact Nat.succ_le_succ g'⟩, by omega⟩
    rw [get_wrote, List.find?_append]
    by_cases q : y' = y
    · rw [q, if_pos rfl, o, List.find?_cons_of_pos (by simp)]; rfl
    · rw [if_neg fun e => q (Inj.out e), H y', List.find?_cons_of_neg (by simpa using Ne.symm q), List.find?_nil, Option.or_none]
  | some p =>
    rw [o] at G
    refine ⟨w, _, run_then G nofun rfl, ⟨⟨h.1.mono le_rfl le_rfl j.le_succ, fun y' => ?_⟩, g, by rw [List.length_append]; omega⟩, by omega⟩
    rw [H y', List.find?_append]
    by_cases q : y' = y
    · rw [q, o]; rfl
    · rw [List.find?_cons_of_neg (by simpa using Ne.symm q), List.find?_nil, Option.or_none]
abbrev showData (c c' c'' : Code) : Code := .comp (swap 3) (.pair c (.comp (.ite (ap .get (.comp .snd .fst) (.comp .fst .snd)) .fst Grow.write)
  (.pair (.comp (part 3) c) (.pair c'' (ap .add c' (.num 1))))))
theorem show_data {z : Keygen.Data x.G} {k : ℕ} {y : Key} (h : Ev E v z (dataIn a j) c m) (h' : Ev E v k cnt c' m') (h'' : Ev E v y key c'' m'')
    (l : k < 2 ^ 256) (f : x.W.qRun < 2 ^ 256) (L : (z.shown ++ [(k, y)]).length ≤ x.W.qRun) :
    Ev E v { z with shown := z.shown ++ [(k, y)] } (dataIn a (j + 1)) (showData c c' c'') (2 * m + m' + m'' + 1800) := by
  obtain ⟨_, _, e, ⟨⟨T, rfl, q, r⟩, g⟩, n⟩ := h.out
  rw [tab_tuple] at g
  generalize o₁ : code (z.rho₀, z.sid₀, z.A₀) = t₁, o₂ : code z.pid = t₂, o₃ : code z.toss = t₃, o₄ : code z.image = t₄, o₅ : code z.si = t₅,
    o₆ : code (z.image.map (imageBytes x)) = t₆ at e
  have D : Ev E v () (fun _ u => u = tuple [t₁, t₂, t₃, T, t₄, t₅, t₆]) c m := ⟨_, _, e, rfl, n⟩
  have A : Ev E v () (fun _ u => u = T) (.comp (part 3) c) (m + 7 + 1) := D.comp (by rintro _ rfl; exact ⟨_, _, rfl, rfl, le_rfl⟩)
  have K : Ev E v (k + 1) _ _ _ := inferInstance
  have B := (A.two (h''.two K)).comp (e' := z.shown ++ [(k, y)]) (r' := fun l u => shownAt (j + 1) l u ∧ Since 258 a u ∧ u.fst.nat ≤ l.length) (m' := 1400)
    (c' := .ite (ap .get (.comp .snd .fst) (.comp .fst .snd)) .fst Grow.write) (by
      rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, rfl, -⟩
      exact show_tab q g.1 g.2 (r.1.trans_lt f) l)
  refine ((D.two B).comp (m' := 35) ?_).le (by omega)
  rintro _ ⟨_, u, rfl, rfl, e₂⟩
  refine ⟨_, _, run_swap E u 3 _ (by simp), ⟨⟨u, ?_, e₂.1, L, r.2⟩, e₂.2⟩, le_rfl⟩
  rw [← o₁, ← o₂, ← o₃, ← o₄, ← o₅, ← o₆]; rfl
abbrev showCode (c c' c'' : Code) : Code :=
  .pair (showData (.comp .fst c) c' c'') (ap .put (.comp .snd c) (.pair (.num 11) (ap .put (getCode 11 c) (.pair c' (.num 1)))))
theorem set_shown [F : Kem.Fair x] {k : ℕ} {y : Key} (h : Ev E v s (boxAt a j) c m) (h' : Ev E v k cnt c' m') (h'' : Ev E v y key c'' m'') (l : k < x.W.qRun)
    (l' : k ∉ s.shown.map (·.1)) : Ev E v { s with shown := s.shown ++ [(k, y)] } (boxAt a (j + 1)) (showCode c c' c'') (4 * m + 2 * m' + m'' + 2600) := by
  obtain ⟨t, _, z, g, n⟩ := h.out
  have H : Ev E v () (fun _ u => u = t) c m := ⟨t, _, z, rfl, n⟩
  have G := g.2 11
  have N : ((s.shown ++ [(k, y)]).map (·.1)).Nodup := by
    rw [List.map_append]; exact List.nodup_append.2 ⟨G.2.1, List.nodup_singleton _, fun _ e _ e' => by cases List.mem_singleton.1 e'; rintro rfl; exact l' e⟩
  have M : ∀ p ∈ s.shown ++ [(k, y)], p.1 < x.W.qRun := fun p e => (List.mem_append.1 e).elim (G.2.2 p) fun e => List.mem_singleton.1 e ▸ l
  have L : (s.shown ++ [(k, y)]).length ≤ x.W.qRun := by
    have := List.Nodup.length_le_of_subset N (l₂ := List.range x.W.qRun) fun i e => by
      obtain ⟨p, e', rfl⟩ := List.mem_map.1 e; exact List.mem_range.2 (M p e')
    simpa using this
  have C := show_data (z := s.data) inferInstance h' h'' (l.trans F.few) F.few L
  have S : Ev E v ((s.shown ++ [(k, y)]).map (·.1)) asSet _ _ := Ev.insert (s := s.shown.map (·.1)) inferInstance h' fun _ => by simp [or_comm]
  have R := (H.comp (e' := ()) (r' := fun _ u => u = t.snd) (c' := .snd) (by rintro _ rfl; exact ⟨_, _, rfl, rfl, le_rfl⟩)).op (z := ())
    (r'' := fun _ u => ∃ z, asSet ((s.shown ++ [(k, y)]).map (·.1)) z ∧ u = t.snd.put (num 11).path z) (k := 10) .put
    (S.tag 11 (y := ()) (r' := fun _ u => ∃ z, asSet ((s.shown ++ [(k, y)]).map (·.1)) z ∧ u = pair (num 11) z) fun u e => ⟨u, e, rfl⟩) (by
      rintro _ _ rfl ⟨z, e, rfl⟩; exact ⟨⟨z, e, rfl⟩, show 2 * (Nat.size 11 + 1) ≤ 10 by decide +kernel⟩)
  have : Nat.size 11 = 4 := by decide +kernel
  refine ((C.two R).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, e₁, z, e₂, rfl⟩
  refine (g.mono j.le_succ).put 11 ⟨e₂, N, M⟩ e₁ ?_
  intro _ n; unfold field; split <;> first | rfl | exact absurd rfl n
end Rime.Counted.KeyBox
