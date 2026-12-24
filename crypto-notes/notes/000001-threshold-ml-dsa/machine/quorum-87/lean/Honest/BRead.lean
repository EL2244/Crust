import Honest.BCut
import Model.PP.Lay
import Model.PE.KeygenWhere
/-! Readers return what was written. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical

theorem vec_pre {v w : Vec} {n : Nat × Nat} {r r' : Bytes} (hv : v.Len n) (hw : w.Len n) (h : body v ++ r = body w ++ r') : v = w ∧ r = r' :=
  body_pre (hv.1.trans hw.1.symm) (hv.2.trans hw.2.symm) h
theorem pieces_pre {p k p' k' : Place → Vec} {a b : Place → Nat × Nat} (h : ∀ j, (p j).Len (a j) ∧ (k j).Len (b j))
    (h' : ∀ j, (p' j).Len (a j) ∧ (k' j).Len (b j)) : ∀ (l : List Place) {r r' : Bytes},
    l.flatMap (fun j => body (p j) ++ body (k j)) ++ r = l.flatMap (fun j => body (p' j) ++ body (k' j)) ++ r' →
    (∀ j ∈ l, p j = p' j ∧ k j = k' j) ∧ r = r'
  | [], _, _, e => ⟨fun _ m => (nomatch m), e⟩
  | j :: l, _, _, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    have x := vec_pre (h j).1 (h' j).1 e
    have y := vec_pre (h j).2 (h' j).2 x.2
    have z := pieces_pre h h' l y.2
    exact ⟨fun i m => (List.mem_cons.1 m).elim (fun c => c ▸ ⟨x.1, y.1⟩) (z.1 i), z.2⟩
theorem mod_octs {n : Nat} {b : Bytes} (h : Octs n b) : b.map (· % 256) = b := by
  conv => rhs; rw [← List.map_id b]
  exact List.map_congr_left fun x m => Nat.mod_eq_of_lt (h.2 x m)
theorem tags_pre : ∀ {l l' : List (Place × Bytes)} {r r' : Bytes}, l.map (·.1) = l'.map (·.1) → (∀ x ∈ l, Octs 32 x.2) → (∀ x ∈ l', Octs 32 x.2) →
    l.flatMap (fun x => x.2.map (· % 256)) ++ r = l'.flatMap (fun x => x.2.map (· % 256)) ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, _, _, e => ⟨rfl, e⟩
  | (a, x) :: l, (b, y) :: l', _, _, m, o, o', e => by
    have ox : Octs 32 x := o _ List.mem_cons_self
    have oy : Octs 32 y := o' _ List.mem_cons_self
    simp only [List.flatMap_cons, List.append_assoc, mod_octs ox, mod_octs oy] at e
    simp only [List.map_cons, List.cons.injEq] at m
    have u := octs_pre ox oy e
    have z := tags_pre m.2 (fun x c => o x (List.mem_cons_of_mem _ c)) (fun x c => o' x (List.mem_cons_of_mem _ c)) u.2
    exact ⟨by rw [m.1, u.1, z.1], z.2⟩
  | [], _ :: _, _, _, m, _, _, _ | _ :: _, [], _, _, m, _, _, _ => by simp at m
theorem text_pre {F : Form} {t t' : Text} {r r' : Bytes} (h : F.Fits t) (h' : F.Fits t') (e : t.enc ++ r = t'.enc ++ r') : t = t' := by
  obtain ⟨ks, ⟨s, en, pl, kp, te, sd, gv, lk⟩, tg⟩ := t
  obtain ⟨ks', ⟨s', en', pl', kp', te', sd', gv', lk'⟩, tg'⟩ := t'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h'
  simp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Text.enc, encM, List.append_assoc] at e
  rw [← List.flatMap_id, ← List.flatMap_id (L := ks')] at e
  have k := Pre.flat (enc := id) (Ok := Octs 64) (fun _ _ _ _ x y z => octs_pre x y z) (a1.trans b1.symm) a2 b2 e
  have e1 := vec_pre a3 b3 k.2
  have e2 := vec_pre a4 b4 e1.2
  have e3 := vec_pre a5 b5 e2.2
  have e4 := vec_pre a6 b6 e3.2
  have e5 := pieces_pre a7 b7 ids e4.2
  have e6 := tags_pre (a10.trans b10.symm) a11 b11 e5.2
  have p1 : pl = pl' := funext fun j => (e5.1 j (List.mem_finRange j)).1
  have p2 : kp = kp' := funext fun j => (e5.1 j (List.mem_finRange j)).2
  rw [k.1, e1.1, e2.1, e3.1, e4.1, p1, p2, e6.1, a8, a9, b8, b9]
theorem Form.read_enc {F : Form} {t : Text} (h : F.Fits t) (rest : Bytes) : F.read (t.enc ++ rest) = t := by
  have ex : ∃ t', F.Fits t' ∧ t'.enc <+: t.enc ++ rest := ⟨t, h, List.prefix_append _ _⟩
  unfold Form.read
  rw [dif_pos ex]
  obtain ⟨f, r, e⟩ := choose_spec ex
  exact text_pre f h e
theorem Form.read_enc' {F : Form} {t : Text} (h : F.Fits t) : F.read t.enc = t := by
  have := Form.read_enc h []; rwa [List.append_nil] at this
/-- What a form reads fits it, or is empty. -/
theorem Form.read_fits (F : Form) (b : Bytes) : F.Fits (F.read b) ∨ F.read b = {} := by
  unfold Form.read
  split
  · next ex => exact .inl (choose_spec ex).1
  · exact .inr rfl
/-- All lengths of the plan are below 2^32. -/
def Small (pl : Plan) : Prop := pl.sum.1 < 2 ^ 32 ∧ pl.sum.2 < 2 ^ 32 ∧ pl.word.2 < 2 ^ 32 ∧ pl.gS < 2 ^ 32 ∧ pl.gW.1 < 2 ^ 32 ∧ pl.gW.2 < 2 ^ 32 ∧
  ∀ j, ((pl.ent j).1 < 2 ^ 32 ∧ (pl.ent j).2 < 2 ^ 32) ∧ ((pl.plain j).1 < 2 ^ 32 ∧ (pl.plain j).2 < 2 ^ 32) ∧
    ((pl.kept j).1 < 2 ^ 32 ∧ (pl.kept j).2 < 2 ^ 32) ∧ ((pl.sym j).1 < 2 ^ 32 ∧ (pl.sym j).2 < 2 ^ 32)
theorem vec_ok {v : Vec} {n : Nat × Nat} (h : v.Len n) (s : n.1 < 2 ^ 32 ∧ n.2 < 2 ^ 32) : VecOk v :=
  ⟨by rw [h.1]; exact s.1, by rw [h.2]; exact s.2⟩
theorem roots_inj : ∀ {a b : List FP}, (∀ z ∈ a, LK.NzSquare z) → (∀ z ∈ b, LK.NzSquare z) → a.map LK.lowRoot = b.map LK.lowRoot → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, h, h', e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have u := (LK.lowRoot_spec (h x List.mem_cons_self)).1
    have v := (LK.lowRoot_spec (h' y List.mem_cons_self)).1
    have w : x = y := by rw [← u, e.1]; exact v
    rw [w, roots_inj (fun z m => h z (List.mem_cons_of_mem _ m)) (fun z m => h' z (List.mem_cons_of_mem _ m)) e.2]
  | [], _ :: _, _, _, e | _ :: _, [], _, _, e => by simp at e
theorem fits_ok {pl : Plan} {y : Got} (hs : Small pl) (h : pl.Fits y) :
    (VecOk y.1.x.com.sum ∧ (∀ j, VecOk (y.1.x.com.ents j)) ∧ WordOk y.1.x.com.word) ∧ PrivOk y.1.x.prv y.1.tags := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
  obtain ⟨f1, _, f3, _, f5, f6, f7, _⟩ := h
  refine ⟨⟨vec_ok f1 ⟨s1, s2⟩, fun j => vec_ok (f5 j).1 (s7 j).1, ?_⟩, fun j => ⟨vec_ok (f5 j).2.1 (s7 j).2.1, vec_ok (f5 j).2.2.1 (s7 j).2.2.1,
    vec_ok (f5 j).2.2.2.1 (s7 j).2.2.2, (f5 j).2.2.2.2.1, ?_⟩, by rw [f6]; exact s4, vec_ok f7 ⟨s5, s6⟩⟩
  · generalize y.1.x.com.word = w at f3
    cases w with
    | none => trivial
    | salt s => exact f3.2
    | wrnd w => have e : pl.word = (2, w.length) := f3; rw [e] at s3; exact s3
    | vals w => have e : pl.word = (3, w.length) := f3; rw [e] at s3; exact s3
    | draw => exact f3.elim
    | tie => exact f3.elim
  · have := (f5 j).2.2.2.2.2
    split at this
    · exact .inr this
    · exact .inl this
theorem wire_inj {pl : Plan} {y y' : Got} (hs : Small pl) (h : pl.Fits y) (h' : pl.Fits y') (e : pl.wire y = pl.wire y') : y = y' := by
  have o := fits_ok hs h; have o' := fits_ok hs h'
  obtain ⟨⟨⟨⟨s, en, w, ax⟩, v⟩, tg⟩, sm, rc⟩ := y
  obtain ⟨⟨⟨⟨s', en', w', ax'⟩, v'⟩, tg'⟩, sm', rc'⟩ := y'
  obtain ⟨f1, f2, -, f4, -, -, -, f8, -⟩ := h
  obtain ⟨g1, g2, -, g4, -, -, -, g8, -⟩ := h'
  simp only at f1 f2 f4 f8 g1 g2 g4 g8 o o'
  simp only [Plan.wire, List.append_assoc] at e
  have fin : encR v tg ++ (sm ++ flatY rc) = encR v' tg' ++ (sm' ++ flatY rc') → v = v' ∧ tg = tg' ∧ sm = sm' ∧ rc = rc' := fun c => by
    have x := encR_pre o.2 o'.2 c
    have z := octs_pre f8 g8 x.2.2
    exact ⟨x.1, x.2.1, z.1, flatY_inj z.2⟩
  subst f4 g4
  by_cases c : pl.roots = true
  · rw [if_pos c, if_pos c] at e
    have x := encC_pre (c := ⟨⟨s.p.map LK.lowRoot, s.q⟩, en, w, []⟩) (c' := ⟨⟨s'.p.map LK.lowRoot, s'.q⟩, en', w', []⟩)
      ⟨⟨by simpa using o.1.1.1, o.1.1.2⟩, o.1.2⟩ ⟨⟨by simpa using o'.1.1.1, o'.1.1.2⟩, o'.1.2⟩ e
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨y1, y2, y3, y4⟩ := fin x4
    simp only [Vec.mk.injEq] at x1 x2 x3
    have := roots_inj (f2 c) (g2 c) x1.1
    obtain ⟨sp, sq⟩ := s; obtain ⟨sp', sq'⟩ := s'
    simp only at this x1
    rw [this, x1.2, x2, x3, y1, y2, y3, y4]
  · rw [if_neg c, if_neg c] at e
    obtain ⟨x1, x2, x3, x4⟩ := encC_pre (c := ⟨s, en, w, []⟩) (c' := ⟨s', en', w', []⟩) o.1 o'.1 e
    obtain ⟨y1, y2, y3, y4⟩ := fin x4
    simp only at x1 x2 x3
    rw [x1, x2, x3, y1, y2, y3, y4]
theorem read_wire {pl : Plan} {y : Got} (hs : Small pl) (h : pl.Fits y) : pl.read (pl.wire y) = some y := by
  have ex : ∃ y', pl.Fits y' ∧ pl.wire y' = pl.wire y := ⟨y, h, rfl⟩
  unfold Plan.read
  rw [dif_pos ex, wire_inj hs (choose_spec ex).1 h (choose_spec ex).2]
/-- The wire reads only the flag roots of its plan. -/
theorem wire_roots {pl pl' : Plan} (h : pl.roots = pl'.roots) (y : Got) : pl.wire y = pl'.wire y := by
  unfold Plan.wire; rw [h]
theorem on_lt {G : List Place} {n : Nat × Nat} (h : n.1 < 2 ^ 32 ∧ n.2 < 2 ^ 32) (j : Place) : (on G n j).1 < 2 ^ 32 ∧ (on G n j).2 < 2 ^ 32 := by
  unfold on; split
  · exact h
  · exact ⟨by decide, by decide⟩
theorem pk_of_batch {R : Par} (ok : R.Ok) (hb : R.kind = .batch) : R.pk := ⟨hb, (ok.K_ok hb).2⟩
theorem sumLen_lt {R : Par} (ok : R.Ok) (r : Nat) : (R.sumLen r).1 < 2 ^ 32 ∧ (R.sumLen r).2 < 2 ^ 32 := by
  unfold Par.sumLen
  split
  · split <;> exact ⟨by decide, by decide⟩
  split
  · next k =>
    have a := PP.bounds ok k; have b := PP.M_facts ok k
    refine ⟨?_, Nat.two_pow_pos _⟩
    dsimp only
    repeat' split
    all_goals omega
  next h1 h2 =>
  have hk : R.kind = .keygen := by
    cases e : R.kind
    · rfl
    · exact absurd (pk_of_batch ok e) h2
    · exact absurd e h1
  split
  · refine ⟨?_, Nat.two_pow_pos _⟩
    show R.lens.getD _ 0 < _
    rw [PE.lens_kg hk]
    have : ∀ x ∈ PE.kgLens, x < 2 ^ 32 := by decide
    rw [List.getD_eq_getElem?_getD]
    cases e : PE.kgLens[r - 1]? with
    | none => decide
    | some x => exact this x (List.mem_of_getElem? e)
  · repeat' split
    all_goals (simp only [Par.M2]; omega)
theorem ndeal_lt {c : Nat} (h : c < 2 ^ 32) (wd : Nat) : ndeal c wd < 2 ^ 32 := by
  unfold ndeal
  cases wd with
  | zero => rw [Nat.div_zero]; decide
  | succ n =>
    cases c with
    | zero => rw [Nat.div_eq_of_lt (by omega)]; decide
    | succ c =>
      refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) h
      rw [Nat.succ_mul, Nat.mul_succ]; have := Nat.zero_le (n * c); omega
theorem piece_lt (R : Par) (i : Place) (r : Nat) (b : Bool) (j : Place) :
    (piecePlan R i r b j).1 < 2 ^ 32 ∧ (piecePlan R i r b j).2 < 2 ^ 32 := by
  unfold piecePlan
  split
  · refine ⟨ndeal_lt ?_ _, ndeal_lt ?_ _⟩
    · unfold Par.cntP Par.c1 Par.nsm Par.nP Par.M2; repeat' split
      all_goals omega
    · unfold Par.cntQ Par.nq; repeat' split
      all_goals omega
  · exact ⟨by decide, by decide⟩
theorem filt_le (n : Nat) (p : Nat → Bool) : ((List.range n).filter p).length ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
theorem lst_lt {R : Par} {r : Nat} {L : Lst} (h : R.lst r = some L) (j : Place) : (L.len j).1 < 2 ^ 32 ∧ (L.len j).2 < 2 ^ 32 := by
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; dsimp only; exact ⟨by decide, by decide⟩)
    | (cases h; dsimp only; split <;> exact ⟨by decide, by decide⟩)
theorem gLen_lt {R : Par} (ok : R.Ok) (k : R.pk) (i : Place) (n : Nat) :
    (R.gLen i n).1 < 2 ^ 32 ∧ (R.gLen i n).2.1 < 2 ^ 32 ∧ (R.gLen i n).2.2 < 2 ^ 32 := by
  have a := PP.bounds ok k; have z := R.task.sizes (PP.m_le ok k); have fb := PP.fb_eq ok k
  unfold Par.gLen
  dsimp only
  split
  · unfold summed
    exact ⟨Nat.lt_of_le_of_lt (filt_le _ _) (by omega), Nat.lt_of_le_of_lt (filt_le _ _) (by omega), Nat.lt_of_le_of_lt (filt_le _ _) (by omega)⟩
  · have c : ∀ m, R.task.cnt m < 2 ^ 30 := fun m => by
      unfold Index.Task.cnt; split <;> (try simp only [Index.Task.R, Index.Task.zr]) <;> omega
    have s : R.toS n < 2 ^ 32 := by
      have := c 6; have := c n; have : R.task.R < 2 ^ 30 := c 3
      unfold Par.toS; repeat' split
      all_goals omega
    have w : R.toW n < 2 ^ 32 := by
      have : R.kap * R.task.b ≤ 63 * 122880 := Nat.mul_le_mul (by omega) (by omega)
      unfold Par.toW; split <;> omega
    unfold E2E.given
    refine ⟨Nat.lt_of_le_of_lt (filt_le _ _) s, ?_, Nat.two_pow_pos _⟩
    split
    · exact Nat.lt_of_le_of_lt (filt_le _ _) w
    · exact Nat.two_pow_pos _
theorem small_run {R : Par} (ok : R.Ok) (i : Place) (r rc : Nat) : Small (runPlan R i r rc) := by
  have s := sumLen_lt ok r
  refine ⟨s.1, s.2, ?_, ?_, ?_, ?_, fun j => ⟨?_, piece_lt R i r false j, piece_lt R i r true j, Nat.two_pow_pos _, Nat.two_pow_pos _⟩⟩
  · show (wordPlan R r).2 < _
    unfold wordPlan
    split
    · decide
    next hb =>
    have hb : R.kind = .batch := Classical.not_not.1 hb
    have k := pk_of_batch ok hb
    have z := R.task.sizes (PP.m_le ok k); have fb := PP.fb_eq ok k; have K := (ok.K_ok hb).1
    have : 248 * R.task.G * R.kap ≤ 248 * 80 * 63 := Nat.mul_le_mul (by omega) (by omega)
    repeat' split
    all_goals (dsimp only; omega)
  · show (if R.pk then (R.gLen i (r + 2)).1 else 0) < _
    split
    · next k => exact (gLen_lt ok k i _).1
    · decide
  · show (if R.pk then (R.gLen i (r + 2)).2 else (0, 0)).1 < _
    split
    · next k => exact (gLen_lt ok k i _).2.1
    · decide
  · show (if R.pk then (R.gLen i (r + 2)).2 else (0, 0)).2 < _
    split
    · next k => exact (gLen_lt ok k i _).2.2
    · decide
  · show (match R.lst r with | some L => on L.snd (L.len j) j | none => (0, 0)).1 < _ ∧
      (match R.lst r with | some L => on L.snd (L.len j) j | none => (0, 0)).2 < _
    cases e : R.lst r with
    | none => exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
    | some L => exact on_lt (lst_lt e j) j
theorem small_echo (U : Setup) (P : SP) {n : Nat × Nat} (h : n.1 < 2 ^ 32 ∧ n.2 < 2 ^ 32) (key rc : Nat) : Small (echoPlan U P n key rc) := 
  have z : 0 < 2 ^ 32 := Nat.two_pow_pos _
  ⟨z, z, z, z, z, z, fun j => ⟨on_lt h j, ⟨z, z⟩, ⟨z, z⟩, z, z⟩⟩
theorem small_spread (U : Setup) (P : SP) {n : Nat × Nat} (h : n.1 < 2 ^ 32 ∧ n.2 < 2 ^ 32) (key rc : Nat) : Small (spreadPlan U P n key rc) := 
  have z : 0 < 2 ^ 32 := Nat.two_pow_pos _
  ⟨z, z, z, z, z, z, fun j => ⟨⟨z, z⟩, ⟨z, z⟩, ⟨z, z⟩, on_lt h j⟩⟩
theorem valsRead_enc {n : Nat} {x : List FP} (h : x.length = n) : valsRead n (encP x) = some x := by
  have ex : ∃ y : List FP, y.length = n ∧ encP y = encP x := ⟨x, h, rfl⟩
  unfold valsRead
  rw [dif_pos ex, encP_inj' ((choose_spec ex).1.trans h.symm) (choose_spec ex).2]
theorem codesOf_enc {I : List Nat} (h : ∀ c ∈ I, c < 2 ^ 16) : codesOf (I.flatMap (le 2)) = I ∧ (I.flatMap (le 2)).length % 2 = 0 := by
  have len : (I.flatMap (le 2)).length = 2 * I.length := length_flat fun a _ => length_le 2 a
  refine ⟨?_, by omega⟩
  have at' : ∀ (I : List Nat), (∀ c ∈ I, c < 2 ^ 16) → ∀ k, k < I.length →
      (I.flatMap (le 2)).getD (2 * k) 0 + 256 * (I.flatMap (le 2)).getD (2 * k + 1) 0 = I.getD k 0 := fun I => by
    induction I with
    | nil => intro _ k hk; simp at hk
    | cons a I ih =>
      intro h k hk
      have ha := h a List.mem_cons_self
      have e : (a :: I).flatMap (le 2) = (a % 256) :: (a / 256 % 256) :: I.flatMap (le 2) := by
        rw [List.flatMap_cons, le_succ, le_succ]; rfl
      rw [e]
      cases k with
      | zero => simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]; omega
      | succ k =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        simp only [List.getD_cons_succ]
        exact ih (fun c m => h c (List.mem_cons_of_mem _ m)) k (by simpa using hk)
  unfold codesOf tab
  rw [len, Nat.mul_div_cancel_left _ (by decide)]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, at' I h k h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
end Threshold.Moulin.Hon
