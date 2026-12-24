import Cost.Proof.Range.Own
/-! # Showing a lot, answering G, and values of polynomials -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure pad loadPad loadPair storePair dig_size vec_size pad_size code_pair code_some code_of_sized wd_pad)
open Cost.Nilas.Core (table_put ev_put code_fst code_snd code_maybe ev_in sized_pair loadMod)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type} {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}
open Cost.Nilas (apart_le entries_holds whole_entries bits_holds Entries entries_pad)
variable [Roomy F]

/-! ## Covers as tables -/
abbrev cov (F : Form) : Rep (Vec 6 Fq × Pad F.r.b) := both (vec 6) (pad F.r.b)
theorem wide_pad : wd (2 ^ F.r.b) ≤ 25 := (wd_pad (small (F := F)).2.1).trans (by decide)
theorem loadCover : Made 400 fun c => ∀ E (F : Form) (x : Vec 6 Fq × Pad F.r.b), Ev E (code x) x (cov F) c 330000 :=
  ⟨_, fun E F x => (ev_both (evAfter (c' := .fst) (k := 1) (loadMod.spec E q x.1) rfl) (evAfter (c' := .snd) (k := 1) (loadPad.spec E _ x.2) rfl)).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem storeCover : Made 400 fun c => ∀ E (F : Form) (x : Vec 6 Fq × Pad F.r.b) w, cov F x w → Ev E w x asCode c 400000 :=
  ⟨_, fun E F x w p => (code_pair ((ev_in .fst 1 rfl p.1).store (N := 6 * 256)) ((ev_in .snd 1 rfl p.2).store (N := 6 * 256))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem subCover : Made 600 fun c => ∀ E (x y : Vec 6 Fq × Pad F.r.b) u w, cov F x u → cov F y w → Ev E (pair u w) (x - y) (cov F) c 5100000 :=
  ⟨_, fun E x y u w p p' => (ev_both ((ev_in (.comp .fst .fst) 3 rfl p.1).via (ev_in (.comp .fst .snd) 3 rfl p'.1) ((subMod q wd_q).spec E _ _))
    ((ev_in (.comp .snd .fst) 3 rfl p.2).via (ev_in (.comp .snd .snd) 3 rfl p'.2) ((subMod _ wide_pad).spec E _ _))).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem addCover : Made 600 fun c => ∀ E (x y : Vec 6 Fq × Pad F.r.b) u w, cov F x u → cov F y w → Ev E (pair u w) (x + y) (cov F) c 2900000 :=
  ⟨_, fun E x y u w p p' => (ev_both ((ev_in (.comp .fst .fst) 3 rfl p.1).via (ev_in (.comp .fst .snd) 3 rfl p'.1) ((addMod q wd_q).spec E _ _))
    ((ev_in (.comp .snd .fst) 3 rfl p.2).via (ev_in (.comp .snd .snd) 3 rfl p'.2) ((addMod _ wide_pad).spec E _ _))).le (by decide), Sized.out.trans (by decide +kernel)⟩
omit [Roomy F] in
theorem cov_zero : cov F 0 (num 0) := ⟨fun _ => by rw [show (num 0).fst = num 0 from rfl, get_zero]; exact ⟨rfl, by rw [wd_eq]; exact Nat.le_add_left _ _⟩,
  fun _ => by rw [show (num 0).snd = num 0 from rfl, get_zero]; exact ⟨(congrArg num ZMod.val_zero).symm, by rw [wd_eq]; exact Nat.le_add_left _ _⟩⟩

/-! ## Writing a cell -/
theorem cell_holds (x : Dig × Vec 6 Fq × Pad F.r.b) : (padded F.r.b).Holds (code (some x)) :=
  ⟨rfl, Nat.le_of_succ_le_succ (dig_size x.1), Entries.holds (k := 23) x.2.1, (entries_pad (small (F := F)).2.1).holds x.2.2⟩
theorem padded_whole : (padded F.r.b).whole ≤ 90000 := by
  have hb := (small (F := F)).2.1
  have a := whole_entries (bits F.r.b) 1536; have a' := whole_entries (bits 23) 1536
  have b : (bits F.r.b).whole ≤ 22 := by
    generalize F.r.b = k at *
    cases k <;> simp only [bits, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero] <;> omega
  have c : (bits 513).whole = 518 := by decide +kernel
  have c' : (bits 23).whole = 28 := by decide +kernel
  simp only [padded, cover, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_one] at *
  omega
theorem grew_put {t₀ t : Val} {m : ℕ} (hg : (cellTable F.r.b).Writes keyBits t₀ t m) (y : Val) (hy : y.size ≤ 1000) (x : Dig × Vec 6 Fq × Pad F.r.b) :
    (cellTable F.r.b).Writes keyBits t₀ (t.put y.path (code (some x))) (m + 2 ^ 18) := by
  obtain ⟨K, h4, h5⟩ := hg
  refine ⟨insert y K, fun key hk e => ?_, ?_⟩
  · rw [get_put, if_neg fun u : key = y => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 key (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k' ∈ insert y K, (2 * k'.size + (padded F.r.b).whole) ≤
        2 * y.size + (padded F.r.b).whole + ∑ k' ∈ K, (2 * k'.size + (padded F.r.b).whole) := by
      by_cases e : y ∈ K
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have a := apart_from (code (some x)) y.path t₀ t
    have b := apart_le (code (some x)) (t₀.get y.path)
    have c : (code (some x)).size ≤ 68200 := by
      have := dig_size x.1; have := cover_size' x.2
      change (Nat.size 1 + 1) + ((code x.1).size + (code x.2).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    have := length_path y; have := padded_whole (F := F)
    omega
theorem cells_show {L : Shown V.G} {T : DrawnAt V.G} {t : Val} (h : cellsBy K (L, T) t) {e : Label V.G} (he : L e = none) {o} (ho : T (.sealed e) = some o) (op) (x : Cover V.G) :
    cellsBy K (update L e (some (op, x)), T) (t.put (K.key (e, op)).path (code (some (o.1, x)))) := by
  refine ⟨fun y => ?_, fun key => ?_, fun e' u => ?_, ?_⟩
  · rw [get_put]
    by_cases u : y = (e, op)
    · subst u; rw [if_pos rfl]; simp [cellOf, ho, Option.filter]
    · rw [if_neg fun z => u (K.inj z)]
      refine (h.1 y).trans (congrArg code ?_)
      by_cases u' : y.1 = e
      · have : op ≠ y.2 := fun z => u (Prod.ext u' z.symm)
        simp [cellOf, u', he, this, Option.filter]
      · simp only [cellOf, update_of_ne u']
  · rw [get_put]; split_ifs; exacts [cell_holds _, h.2.1 key]
  · by_cases z : e' = e
    · subst z; change T _ ≠ none; rw [ho]; nofun
    · exact h.2.2.1 e' (by simpa [update_of_ne z] using u)
  · have : #{e' | update L e (some (op, x)) e' ≠ none} = #{e' | L e' ≠ none} + 1 := by
      rw [← card_insert_of_notMem (a := e) (by simp [he])]
      exact congrArg _ (Finset.ext fun z => by by_cases u : z = e <;> simp [u, update_of_ne])
    obtain ⟨K', a, b⟩ := grew_put h.2.2.2 _ (K.small (e, op)) (o.1, x)
    exact ⟨K', a, b.trans (by change _ ≤ #{e' | update L e (some (op, x)) e' ≠ none} * _; rw [this]; change #{e' | L e' ≠ none} * _ + _ ≤ _; omega)⟩
theorem kept_after {z : Own V.G} {s : Both V} (hz : ∀ T, held (.inr z) T = (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Own.law z)) fun v => pure (v, T)) :
    Leaves (fun y => y.2.2 z = some y.1) (lift' (own z) s) := by
  rw [own, lift_low, hz]
  cases h : s.2 z with
  | some x => exact h
  | none => exact fun x => (update_self z _ s.2 : update s.2 z (some x) z = some x)
/-- The end of display, on ((the label, the content), the desk'). -/
def finish (e : Label V.G) (x : Cover V.G) : RangeKeys.Sim V.G Unit := do
  let o : Dig × Cover V.G ← own (.sealed e); let op ← StateT.lift (sample (unif RangeKeys.Op)); modify (update · e (some (op, o.2 - x)))
/-- On ((((the label, -), the desk' before), (digest and body, the desk')), the opening, the pad and the key: the desk' with the lot shown. -/
abbrev writeCode : Code := .comp (.pair (.num 0) (.pair
  (ap .put (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.pair (.comp .snd .snd) (.pair (.num 1) (.pair (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) (.comp .fst .snd)))))
  (.pair (ap .put (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
    (.pair (.num 1) (.pair (.comp .snd .fst) (.comp .fst .snd))))) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))))))
  (.pair .fst (.pair .snd (.comp K.c (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp .snd .fst)))))
theorem write_ev {e : Label V.G} {u w t : Val} {s : Both V} {i} {o : Dig × Cover V.G} {op : RangeKeys.Op} (x : Cover V.G) (p₀ : t.fst = code o) (h : At X i s t.snd) (he : s.1 e = none)
    (ho : s.2 (.sealed e) = some o) : Ev lib (pair (pair (pair (pair (pair (code e) u) w) t) (code op)) (code x)) ((), update s.1 e (some (op, x)), s.2)
      (fun y z => At X (i + 1) y.2 z.snd) (writeCode (K := K)) 70000 := by
  obtain ⟨⟨e₀, p₁, p₂, p₃, p₄⟩, p₅⟩ := h
  have l := label_size' e; have sk := K.small (e, op)
  obtain ⟨_, j, r, rfl, hj⟩ := (K.ev (e, op)).out
  let v := pair (pair (pair (pair (code e) u) w) t) (code op)
  refine (evAfter (v := pair v (code x)) (u := pair v (pair (code x) (K.key (e, op)))) (k := 1 + (1 + (13 + j + 1) + 1) + 1) (n := 3300)
    ⟨pair (num 0) (pair (t.snd.fst.put (K.key (e, op)).path (pair (num 1) (pair t.fst.fst (code x))))
      (pair (t.snd.snd.fst.put (code e).path (pair (num 1) (pair (code op) (code x)))) t.snd.snd.snd)),
    1 + (9 + (3 + (2 + (9 + 3 + 1) + 1) + 1) + 1 + 2 * (K.key (e, op)).size + 1 +
      (11 + (9 + (2 + (3 + 3 + 1) + 1) + 1) + 1 + 2 * (code e).size + 1 + 11 + 1) + 1) + 1, rfl, ?_, by omega⟩ ?_).le (by omega)
  · rw [p₀]
    exact ⟨⟨rfl, cells_show p₁ he ho _ _, table_put (x := e) p₂ rfl, p₃, p₄⟩, let ⟨L, a, b⟩ := grew_put p₅ _ sk (o.1, x); ⟨L, a, b.trans (by omega)⟩⟩
  · change Prog.bind (Prog.bind (Prog.bind (run lib K.c (code (e, op))) _) _) _ = _
    rw [r]; rfl
theorem finish_made : Made 5100 fun c => ∀ (X : Fixed K) e x u s w i, cov F x u → At X i s w → s.1 e = none →
    Ex lib 0 (J X) (pair (pair (code e) u) w) (lift' (finish e x) s) (fun y z => At X (i + 1) y.2 z.snd) c 8000000 := by
  apply Exists.intro
  refine ⟨fun X e x u s w i p h he => ?_, ?_⟩
  · rw [finish, lift_bind]
    have one := (acts_sealed (X := X) e s w i h).after (v := pair (pair (code e) u) w) (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl
    have two : Ex lib 0 (J X) _ _ (fun (y : (Dig × Cover V.G) × Both V) z => (z.fst = code y.1 ∧ At X (i + 0) y.2 z.snd ∧ (0 = 0 → y.2.1 = s.1)) ∧ y.2.2 (.sealed e) = some y.1) _ _ :=
      ⟨(one.out.leaves (kept_after (z := .sealed e) fun _ => rfl)).mono fun a y g z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩⟩
    exact (ex_then two fun o => Ex.mapBy (f := fun op => ((), update o.a.2.1 e (some (op, o.a.1.2 - x)), o.a.2.2)) ((field_made 17 (by decide)).spec _ _ _ _) fun op =>
      (((((code_snd (ev_in (E := lib) (v := pair (pair (pair (pair (code e) u) w) o.w) op.w) (r := asCode) (x := o.a.1) (.comp .fst (.comp .snd .fst)) 5 rfl o.ok.1.1)).comp
        fun _ z => z ▸ loadCover.spec lib F _).via (ev_in (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl p) (subCover.spec lib _ _)).comp
        fun _ z => storeCover.spec lib F _ _ z).keep fun t ht => by
          rw [ht, op.ok]; exact write_ev _ o.ok.1.1 o.ok.1.2.1 ((o.ok.1.2.2 rfl).symm ▸ he) o.ok.2)).mono (fun _ _ => id) (by decide)
  · exact Sized.out.trans (by decide +kernel)
/-- The cell of a label in the table of lots shown. -/
theorem ev_shown {e : Label V.G} {s w} (h : Ev lib v e asCode c n) (hd : desk' X s w) :
    Ev lib (pair v w) (s.1 e) asCode (ap .get (.comp .fst (.comp .snd .snd)) (.comp c .fst)) (n + 1100) :=
  (ev_at (ev_in (.comp .fst (.comp .snd .snd)) 5 rfl hd.2.2.1) ((ev_up h).as fun _ p => ⟨p, p ▸ label_size' e⟩)).le (by omega)
abbrev displayCode (K : Keying V.G) (ce c : Code) : Code := .ite (ap .get (.comp .fst (.comp .snd .snd)) (.comp ce .fst)) (.pair (.num 0) .snd)
  (.comp (.comp (finish_made (K := K)).code (.pair (.pair (.comp ce (.comp .fst .fst)) (.comp .fst .snd)) (.comp .snd .snd))) (.pair .id c))
theorem acts_display {e : Label V.G} {m : RangeKeys.Sim V.G (Cover V.G)} {ce : Code} (h : Ev lib v e asCode ce n') (h' : Acts X v m (cov F) c n 0) :
    Acts X v (display e m) any (displayCode K ce c) (n + 2 * n' + 8002000) 1 := fun s w i u => by
  obtain ⟨t, k, e₁, e₂, e₃⟩ := (ev_shown h u.1).out
  obtain ⟨t', k', e₄, e₅, e₆⟩ := h.out
  change Ex _ _ _ _ (lift' (if s.1 e = none then m >>= finish e else pure ()) s) _ _ _
  by_cases z : s.1 e = none
  · rw [if_pos z, lift_bind]
    rw [e₂, z] at e₁
    refine (ex_zero e₁ (ex_then (h' s w i u) fun y => (((finish_made.spec X e y.a.1 _ _ _ _ y.ok.1 y.ok.2.1 ((y.ok.2.2 rfl).symm ▸ z)).after
      (k := 3 + k' + 1 + 3 + 1 + 3 + 1) (by simp only [run]; change Prog.bind (Prog.bind (Prog.bind (run lib ce v) _) _) _ = _; rw [e₄, e₅]; rfl)).mono
      (fun _ _ p => ⟨trivial, p, nofun⟩) le_rfl))).mono (fun _ _ => id) (by omega)
  · rw [if_neg z]
    exact (ex_pos e₁ (by rw [e₂]; cases h : s.1 e; exacts [absurd h z, nofun]) (Nilas.ex_pure (x := ((), s))
      ⟨pair (num 0) w, 3, rfl, ⟨trivial, u.mono (Nat.le_succ _), nofun⟩, le_rfl⟩)).mono (fun _ _ => id) (by omega)
end Cost.Range
