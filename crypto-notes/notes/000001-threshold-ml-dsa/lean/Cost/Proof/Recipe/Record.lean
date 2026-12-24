import Cost.Proof.Recipe.Self
import Cost.Proof.Stock.Top
/-! # Writing the simulator's values into the table, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Common.KeyOnly Val Cost.Mldsa Circuit
open Data (code)
variable {E : Library} {O : Oracles} {tbl tbl₀ : Val} {n j j' : ℕ} {T : Written}

theorem apart_parts (v t : Val) : apart v.fst t.fst + apart v.snd t.snd ≤ apart v t + 1 := by
  cases t with
  | num k =>
    simp only [Val.fst, Val.snd, apart]
    by_cases e : v = num k
    · subst e; simp
    · rw [if_neg e]; split_ifs <;> omega
  | pair x y =>
    simp only [Val.fst, Val.snd, apart]
    by_cases e : v = pair x y
    · subst e; simp [apart_self]
    · rw [if_neg e]; omega
theorem apart_from (x : Val) : ∀ (p : List Bool) (v t : Val), apart v (t.put p x) ≤ apart v t + 2 * p.length + apart (v.get p) x
  | [], v, t => by simp [Val.put, Val.get]
  | false :: p, v, t => by
    have := apart_from x p v.fst t.fst; have := apart_parts v t
    simp only [Val.put, Val.get, Bool.false_eq_true, if_false, apart, List.length_cons] at *; split_ifs <;> omega
  | true :: p, v, t => by
    have := apart_from x p v.snd t.snd; have := apart_parts v t
    simp only [Val.put, Val.get, if_true, apart, List.length_cons] at *; split_ifs <;> omega
/-- The table has grown from tbl₀, which held n cells, by at most j writes. -/
def Grown (tbl₀ : Val) (n j : ℕ) : Rep Written := fun T tbl => Tbl T.length T tbl ∧ T.length ≤ n + j ∧
  (Shape.table (num 0) slot).Writes keyBits tbl₀ tbl (j * (2 * cellBits))
theorem Grown.start (h : Tbl T.length T tbl) : Grown tbl T.length 0 T tbl := ⟨h, le_rfl, ∅, fun _ _ _ => rfl, by simp [apart_self]⟩
theorem Grown.mono (h : Grown tbl₀ n j T tbl) (e : j ≤ j') : Grown tbl₀ n j' T tbl :=
  let ⟨a, b, K, c, d⟩ := h; ⟨a, by omega, K, c, d.trans (Nat.mul_le_mul_right _ e)⟩
theorem Grown.put (h : Grown tbl₀ n j T tbl) {x : Bytes} (hx : x.length = 832) (o : Out) (s : Sig) :
    Grown tbl₀ n (j + 1) ((x, o, s) :: T) (written tbl x o) := by
  obtain ⟨h1, h2, K, h4, h5⟩ := h
  refine ⟨h1.put hx o s, by simp only [List.length_cons]; omega, insert (code x) K, fun k hk e => ?_, ?_⟩
  · rw [get_written, if_neg fun u : k = code x => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 k (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k ∈ insert (code x) K, (2 * k.size + slot.whole) ≤ 2 * (code x).size + slot.whole + ∑ k ∈ K, (2 * k.size + slot.whole) := by
      by_cases e : code x ∈ K
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have f := apart_from (pair (num 1) (code o)) (code x).path tbl₀ tbl
    have c : apart (tbl₀.get (code x).path) (pair (num 1) (code o)) ≤ 3 := apart_cell _ _
    have := point_size hx; have := slot_whole
    unfold written; rw [Nat.succ_mul, show cellBits = 32768 from rfl] at *; omega

/-- The table as a list, with no signatures. -/
def blankSig : Sig := ⟨[], 0, fun _ => false⟩
def putList (T : Written) (mu : Bytes) (o : Opened) : Written := o.foldl (fun T e => (mu ++ w1Encode e.1, e.2, blankSig) :: T) T
def tableOf (T : Written) : Table := fun x => (T.lookup x).map (·.1)
theorem put_table (mu : Bytes) : ∀ (o : Opened) (T : Written), KeyOnly.put (tableOf T) mu o = tableOf (putList T mu o)
  | [], _ => rfl
  | e :: o, T => by
    refine .trans (congrArg (KeyOnly.put · mu o) ?_) (put_table mu o ((mu ++ w1Encode e.1, e.2, blankSig) :: T))
    funext x
    unfold tableOf
    rw [lookup_cons]
    by_cases h : x = mu ++ w1Encode e.1
    · subst h; simp
    · beta_reduce; rw [Function.update_of_ne h, if_neg h]
def recordStep (O : Oracles) (pk : PK) (s : List Bytes × Written) (e : Bytes × Opened) : Prog O.Q O.R (List Bytes × Written) :=
  (fun mu => (e.1 :: s.1, putList s.2 mu e.2)) <$> digest (layered O s.2) pk e.1
theorem read_hash (T : Written) (x : Bytes) : (KeyOnly.read (tableOf T) x).via O.hash = layered O T x := by
  unfold KeyOnly.read layered tableOf
  cases T.lookup x
  · exact Common.via_call _ _
  · rfl
theorem record_hash (pk : PK) : ∀ (l : Writes) (s : List Bytes × Written), (record pk l (s.1, tableOf s.2)).via O.hash =
    (fun r => (r.1, tableOf r.2)) <$> l.foldlM (recordStep O pk) s
  | [], _ => rfl
  | e :: l, s => by
    simp only [record, List.foldlM_cons, recordStep, digest, Common.via_bind, read_hash, put_table, map_bind,
      bind_assoc, pure_bind, map_pure]
    exact bind_congr fun a => bind_congr fun b => record_hash pk l (e.1 :: s.1, putList s.2 _ e.2)

theorem loadHigh : Made 150 fun c => ∀ E (h : High), Ev E (code h) h w1vec c 160000 :=
  ⟨_, fun E h => Ev.le ((ev_id (listed_code (r := sized (wd 16)) (fun y => ⟨rfl, Small.out y⟩) h)).load fun _ => inferInstance)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem point_made : Made 4500 fun c => ∀ E (mu : Bytes) (h : High) u, sized 514 mu u →
    Ev E (pair u (code h)) (mu ++ w1Encode h) (sized 6660) c 3200000 :=
  ⟨_, fun E mu h u p => by
    have h1 : Ev E (pair u (code h)) mu (sized 514) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have h2 := evAfter (v := pair u (code h)) (c' := .snd) (loadHigh.spec E h) rfl
    exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev asCode {α : Type} [Data α] : Rep α := fun a w => w = code a
/-- On (μ, the candidates, the table). -/
def putCode : Code := walk (.comp .fst .snd) (.comp .snd .snd) (ap .put (.comp .snd .fst)
  (.pair (.comp point_made.code (.pair (.comp .fst (.comp .fst .fst)) (.comp .fst .snd))) (.pair (.num 1) (.comp .snd .snd))))
instance : Sized putCode 4600 := ⟨by unfold putCode; exact Sized.out.trans (by decide +kernel)⟩
theorem put_ev {mu : Bytes} {o : Opened} {u : Val} {m : ℕ} (hu : sized 514 mu u) (hm : mu.length = 64) (ho : o.length ≤ m)
    (h : Grown tbl₀ n j T tbl) : Ev E (pair u (pair (code o) tbl)) (putList T mu o) (Grown tbl₀ n (j + m)) putCode
      (m * (3213400 + m.size + 23) + 22) := by
  have l : Ev E (pair u (pair (code o) tbl)) o (many asCode m) (.comp .fst .snd) 3 :=
    ⟨_, _, rfl, (many_code (r := asCode) fun _ _ => rfl).le ho, le_rfl⟩
  refine (Ev.walk (x := ()) (s₀ := fun _ s => s = tbl) (m' := 3) (m'' := 3213400)
    (fun d s => Grown tbl₀ n (j + d.length) (putList T mu d) s) l ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ h)
    (fun d y t e w s p g => ?_) fun s g => g.mono (by omega)).le (by omega)
  obtain rfl : w = code y := p
  have a : Ev E (pair (pair (pair u (pair (code o) tbl)) s) (code y)) () (fun _ w => w = s) (.comp .snd .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
  have b := evAfter (v := pair (pair (pair u (pair (code o) tbl)) s) (code y)) (k := 9)
    (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .fst .snd)) (point_made.spec E mu y.1 u hu) rfl
  have c : Ev E (pair (pair (pair u (pair (code o) tbl)) s) (code y)) y.2 out256 (.comp .snd .snd) 3 :=
    ⟨_, _, rfl, ⟨rfl, (out_size y.2).le⟩, le_rfl⟩
  refine ((ev_written a b c).as fun _ q => ?_).le (by omega)
  rw [q, List.length_append, putList, List.foldl_append]
  exact g.put (by simp [hm, w1Encode_form, length_pack]) y.2 blankSig
theorem digestOver_made : Made 5000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) T w,
    both pkey (both (sized B) values) (k, msg, T) w → Ex O.library 0 O.port w (digest (layered O T) k msg) (sized 514) c
      (5300000 + 2 * O.fix + 16200 * O.slope + 12 * B + O.slope * B) := by
  apply Exists.intro
  refine ⟨fun O B k msg T w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg, T)) (fun z => digest (layered O z.2.2) z.1 z.2.1) (ev_id p) fun z => by
      unfold digest take; infer_instance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((key, table), (message, candidates)). -/
def stepCode : Code := .comp (.comp putCode (.pair .snd (.pair (.comp .snd (.comp .snd .fst)) (.comp .snd (.comp .fst .fst)))))
  (.pair .id (.comp digestOver_made.code (.pair (.comp .fst .fst) (.pair (.comp .fst .snd) (.comp .snd .fst)))))
/-- On (key, writes, table). -/
def recordCode : Code := foldCode (.comp .fst .snd) (.comp .snd .snd) (.comp stepCode (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd))
instance : Sized recordCode 9800 := ⟨by unfold recordCode stepCode; exact Sized.out.trans (by decide +kernel)⟩
/-- The steps for one attempt. -/
def Oracles.perAttempt (O : Oracles) (B m : ℕ) : ℕ :=
  5300100 + 2 * O.fix + 16200 * O.slope + 12 * B + O.slope * B + m * (3213400 + m.size + 23)
theorem step_ex {pk : PK} {u : Val} {B m : ℕ} (hu : pkey pk u) {s : List Bytes × Written} (h : Grown tbl₀ n j s.2 tbl) (e : Bytes × Opened)
    (h1 : (code e.1).size ≤ B) (h2 : e.2.length ≤ m) : Ex O.library 0 O.port (pair (pair u tbl) (code e)) (recordStep O pk s e)
      (fun r => Grown tbl₀ n (j + m) r.2) stepCode (O.perAttempt B m - 12) := by
  have d := (digestOver_made.spec O B pk e.1 s.2 (pair u (pair (code e.1) tbl)) ⟨hu, ⟨rfl, h1⟩, h.1.1⟩).after
    (v := pair (pair u tbl) (code e)) (c' := .pair (.comp .fst .fst) (.pair (.comp .fst .snd) (.comp .snd .fst))) (k := 11) rfl
  have d' : Ex O.library 0 O.port (pair (pair u tbl) (code e)) (digest (layered O s.2) pk e.1) (fun mu w => sized 514 mu w ∧ mu.length = 64) _ _ :=
    ⟨(d.out.leaves (F := fun mu => mu.length = 64) (leaves_bind (fun _ _ => leaves_bind (fun o _ => by
      change (take 64 o).length = 64; simp [take]) (leaves_all _)) (leaves_all _))).mono fun _ _ _ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩⟩
  have := Ex.mapBy (f := fun mu => (e.1 :: s.1, putList s.2 mu e.2)) (r' := fun r => Grown tbl₀ n (j + m) r.2) d' fun z =>
    (evAfter (k := 13) (c' := .pair .snd (.pair (.comp .snd (.comp .snd .fst)) (.comp .snd (.comp .fst .fst))))
      (put_ev z.ok.1 z.ok.2 h2 h) rfl).as fun _ => id
  exact this.mono (fun _ _ => id) (by unfold Oracles.perAttempt; omega)
theorem record_ex {pk : PK} {u : Val} {B a m : ℕ} (hu : pkey pk u) {s : List Bytes × Written} (h : Tbl s.2.length s.2 tbl) (l : Writes)
    (hl : l.length ≤ a) (he : ∀ e ∈ l, (code e.1).size ≤ B ∧ e.2.length ≤ m) :
    Ex O.library 0 O.port (pair u (pair (code l) tbl)) (l.foldlM (recordStep O pk) s) (fun r => Grown tbl s.2.length (a * m) r.2)
      recordCode (a * (O.perAttempt B m + a.size + 23) + 22) := by
  have hl' : Ev O.library (pair u (pair (code l) tbl)) l (many (fun e w => w = code e ∧ (code e.1).size ≤ B ∧ e.2.length ≤ m) a)
    (.comp .fst .snd) 3 := ⟨_, _, rfl, (many_code fun e g => ⟨rfl, he e g⟩).le hl, le_rfl⟩
  have := Ex.fold (J := O.port) (δ := 0) (f := recordStep O pk) (b := s) (c' := .comp .snd .snd) (n' := 3) (n'' := O.perAttempt B m)
    (c'' := .comp stepCode (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd))
    (fun i r => Grown tbl s.2.length ((l.length - i) * m) r.2) hl' ⟨_, _, rfl, (Grown.start h).mono (Nat.zero_le _), le_rfl⟩
    fun i hi y z => by
      obtain ⟨e, w, rfl, p, p'⟩ := z
      refine ((step_ex hu y.ok e p p').after (k := 11) rfl).mono (fun _ _ g => g.mono (le_of_eq ?_)) (by unfold Oracles.perAttempt; omega)
      rw [← Nat.succ_mul]; congr 1; omega
  exact this.mono (fun _ _ g => g.mono (Nat.mul_le_mul_right _ (by omega))) (by omega)
end Cost.Ladder
