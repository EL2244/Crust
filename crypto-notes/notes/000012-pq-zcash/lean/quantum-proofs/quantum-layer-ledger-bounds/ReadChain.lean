/- A device that checks each re-read of host data against a hash chain runs a prefix of one atomic call: a combinatorial model
   of the reads in the review rule of device-authority-quantum. Lists are newest first.
   "Outside the collision event" = H, cm injective on the recorded points Rec, RecS; every call a run makes must be recorded. -/
namespace ReadChain
inductive Kind | inp | page | shown deriving DecidableEq
variable {D N V S C E : Type} [DecidableEq N]
abbrev Key (N : Type) := Kind × N
structure Sys (D N V S C : Type) where
  h0 : D
  H : D → Key N × C → D
  cm : S → C                       -- (bit, len, val)
  enc : D → Key N → V → S          -- clear, or SIV under ad (h, kind, name)
  dec : S → V
  dec_enc : ∀ h k v, dec (enc h k v) = v
  Rec : D → Key N × C → Prop
  RecS : S → Prop
  injH : ∀ a x b y, Rec a x → Rec b y → H a x = H b y → a = b ∧ x = y
  injS : ∀ s t, RecS s → RecS t → cm s = cm t → s = t
inductive Prog (D N V E : Type)
  | halt
  | inp (n : N) (k : V → Prog D N V E)
  | put (n : N) (v : V) (k : Prog D N V E)
  | note (n : N) (v : V) (k : Prog D N V E)          -- shown item
  | getI (n : N) (k : Option V → Prog D N V E)
  | getP (n : N) (k : Option V → Prog D N V E)
  | act (e : E) (k : V → Prog D N V E)               -- show, button, out, verdict, secret call; with its answer
  | head (k : Nat → D → Prog D N V E)
inductive Ev (N V E : Type) | rd (n : N) (v : V) | act (e : E) (v : V)
variable (y : Sys D N V S C)
def wire (h : D) (e : Key N × V) : Key N × C := (e.1, y.cm (y.enc h e.1 e.2))
def ch : List (Key N × V) → D
  | [] => y.h0
  | e :: L => y.H (ch L) (wire y (ch L) e)
def fold (ha : D) : List (Key N × C) → D
  | [] => ha
  | w :: W => y.H (fold ha W) w
def RecW (ha : D) : List (Key N × C) → Prop
  | [] => True
  | w :: W => y.Rec (fold y ha W) w ∧ RecW ha W
def RecE (h : D) (e : Key N × V) : Prop := y.Rec h (wire y h e) ∧ y.RecS (y.enc h e.1 e.2)
def RecL : List (Key N × V) → Prop
  | [] => True
  | e :: L => RecE y (ch y L) e ∧ RecL L
def tab (k : Key N) : List (Key N × V) → Option V
  | [] => none
  | e :: L => if e.1 = k then some e.2 else tab k L
/-- atomic call; prefix closed -/
inductive AtomicRun : Prog D N V E → List (Key N × V) → List (Ev N V E) → Prop
  | stop {p L} : AtomicRun p L []
  | inp {n k L v t} : AtomicRun (k v) (((.inp, n), v) :: L) t → AtomicRun (.inp n k) L (.rd n v :: t)
  | put {n k L v t} : AtomicRun k (((.page, n), v) :: L) t → AtomicRun (.put n v k) L t
  | note {n k L v t} : AtomicRun k (((.shown, n), v) :: L) t → AtomicRun (.note n v k) L t
  | getI {n k L t} : AtomicRun (k (tab (.inp, n) L)) L t → AtomicRun (.getI n k) L t
  | getP {n k L t} : AtomicRun (k (tab (.page, n) L)) L t → AtomicRun (.getP n k) L t
  | act {e k L v t} : AtomicRun (k v) L t → AtomicRun (.act e k) L (.act e v :: t)
  | head {k L t} : AtomicRun (k L.length (ch y L)) L t → AtomicRun (.head k) L t
/-- each input name once, on atomic runs only -/
def WF : Prog D N V E → List (Key N × V) → Prop
  | .halt, _ => True
  | .inp n k, L => (Kind.inp, n) ∉ L.map (·.1) ∧ ∀ v, WF (k v) (((.inp, n), v) :: L)
  | .put n v k, L => WF k (((.page, n), v) :: L)
  | .note n v k, L => WF k (((.shown, n), v) :: L)
  | .getI n k, L => WF (k (tab (.inp, n) L)) L
  | .getP n k, L => WF (k (tab (.page, n) L)) L
  | .act _ k, L => ∀ v, WF (k v) L
  | .head k, L => WF (k L.length (ch y L)) L
structure St (D N : Type) where
  i : Nat
  h : D
  held : Nat → D → Prop
  idx : N → Nat → Prop
def St.add (s : St D N) (h' : D) (ix : N → Nat → Prop) : St D N :=
  ⟨s.i + 1, h', fun b x => s.held b x ∨ (b = s.i ∧ x = s.h), ix⟩
/-- a matched sweep of host data W from host value ha to a held pair or the head -/
def Match (s : St D N) (b : Nat) (ha : D) (W : List (Key N × C)) : Prop :=
  (s.held b (fold y ha W) ∨ (b = s.i ∧ fold y ha W = s.h)) ∧ W.length ≤ b ∧ RecW y ha W
/-- real device, any host, any choice of sweeps. A sweep that fails or stays open emits nothing: stop.
    Several gets in one sweep: the rule is used again with the same W (the head stands still). -/
inductive DeviceRun : Prog D N V E → St D N → List (Ev N V E) → Prop
  | stop {p s} : DeviceRun p s []
  | inp {n k s v t} : RecE y s.h ((.inp, n), v) →
      DeviceRun (k v) (s.add (y.H s.h (wire y s.h ((.inp, n), v))) s.idx) t → DeviceRun (.inp n k) s (.rd n v :: t)
  | put {n k s v t} : RecE y s.h ((.page, n), v) →
      DeviceRun k (s.add (y.H s.h (wire y s.h ((.page, n), v))) (fun m j => if m = n then j = s.i + 1 else s.idx m j)) t →
      DeviceRun (.put n v k) s t
  | note {n k s v t} : RecE y s.h ((.shown, n), v) →
      DeviceRun k (s.add (y.H s.h (wire y s.h ((.shown, n), v))) s.idx) t → DeviceRun (.note n v k) s t
  | act {e k s v t} : DeviceRun (k v) s t → DeviceRun (.act e k) s (.act e v :: t)
  | head {k s t} : DeviceRun (k s.i s.h) s t → DeviceRun (.head k) s t
  | learn {p s t b ha U W} : Match y s b ha (U ++ W) →
      DeviceRun p ⟨s.i, s.h, fun c x => s.held c x ∨ (c + U.length = b ∧ x = fold y ha W), s.idx⟩ t → DeviceRun p s t
  | getI {n k s t b ha U W str} : Match y s b ha (U ++ ((.inp, n), y.cm str) :: W) → y.RecS str →
      DeviceRun (k (some (y.dec str))) s t → DeviceRun (.getI n k) s t
  | getIdx {n k s t b ha U W str j key} : Match y s b ha (U ++ (key, y.cm str) :: W) → y.RecS str →
      s.idx n j → j + U.length = b → DeviceRun (k (some (y.dec str))) s t → DeviceRun (.getP n k) s t
  | getLast {n k s t ha U W str} : Match y s s.i ha (U ++ ((.page, n), y.cm str) :: W) → y.RecS str →
      (Kind.page, n) ∉ U.map (·.1) → DeviceRun (k (some (y.dec str))) s t → DeviceRun (.getP n k) s t
  | noI {n k s t ha W} : Match y s s.i ha W → W.length = s.i → (Kind.inp, n) ∉ W.map (·.1) →
      DeviceRun (k none) s t → DeviceRun (.getI n k) s t
  | noP {n k s t ha W} : Match y s s.i ha W → W.length = s.i → (Kind.page, n) ∉ W.map (·.1) →
      DeviceRun (k none) s t → DeviceRun (.getP n k) s t

omit [DecidableEq N] in
theorem recL_app (A R : List (Key N × V)) (h : RecL y (A ++ R)) : RecL y R := by
  induction A with
  | nil => exact h
  | cons a A ih => exact ih h.2
omit [DecidableEq N] in
theorem unwind (ha : D) (U W : List (Key N × C)) (L : List (Key N × V)) (hl : RecL y L)
    (hw : RecW y ha (U ++ W)) (hn : U.length ≤ L.length) (he : fold y ha (U ++ W) = ch y L) :
    ∃ A R, L = A ++ R ∧ A.map (·.1) = U.map (·.1) ∧ fold y ha W = ch y R ∧ RecW y ha W := by
  induction U generalizing L with
  | nil => exact ⟨[], L, rfl, rfl, he, hw⟩
  | cons u U ih =>
    cases L with
    | nil => simp at hn
    | cons e L =>
      have := y.injH _ _ _ _ hw.1 hl.1.1 he
      obtain ⟨A, R, h1, h2, h3⟩ := ih L hl.2 hw.2 (by simpa using hn) this.1
      refine ⟨e :: A, R, by simp [h1], ?_, h3⟩
      simp [h2, this.2, wire]
theorem tab_skip (k : Key N) (A R : List (Key N × V)) (h : k ∉ A.map (·.1)) : tab k (A ++ R) = tab k R := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : ¬ a.1 = k := fun x => h.1 x.symm
    simp [tab, this, ih h.2]
def Once : List (Key N × V) → Prop
  | [] => True
  | e :: L => (e.1.1 = .inp → e.1 ∉ L.map (·.1)) ∧ Once L
omit [DecidableEq N] in
theorem once_not (n : N) (v : V) (A R : List (Key N × V)) (h : Once (A ++ ((.inp, n), v) :: R)) :
    (Kind.inp, n) ∉ A.map (·.1) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.mem_cons, not_or]
    refine ⟨fun x => ?_, ih h.2⟩
    have := h.1 (by rw [← x])
    apply this; rw [← x]; simp
structure Inv (s : St D N) (L : List (Key N × V)) : Prop where
  i : s.i = L.length
  h : s.h = ch y L
  r : RecL y L
  o : Once L
  held : ∀ b x, s.held b x → ∃ P R, L = P ++ R ∧ R.length = b ∧ x = ch y R
  idx : ∀ n j, s.idx n j → ∃ P v R, L = P ++ ((.page, n), v) :: R ∧ j = R.length + 1 ∧ (Kind.page, n) ∉ P.map (·.1)
omit [DecidableEq N] in
theorem m_split {s L b ha U W} (I : Inv y s L) (m : Match y s b ha (U ++ W)) :
    ∃ P A R, L = P ++ (A ++ R) ∧ (A ++ R).length = b ∧ A.map (·.1) = U.map (·.1) ∧ fold y ha W = ch y R ∧ RecW y ha W := by
  obtain ⟨h1, h2, h3⟩ := m
  have : ∃ P R, L = P ++ R ∧ R.length = b ∧ fold y ha (U ++ W) = ch y R := by
    rcases h1 with h | ⟨h, h'⟩
    · exact I.held _ _ h
    · exact ⟨[], L, rfl, by rw [h, I.i], by rw [h', I.h]⟩
  obtain ⟨P, R, e1, e2, e3⟩ := this
  have r := I.r; rw [e1] at r
  obtain ⟨A, R', f1, f2, f3⟩ := unwind y ha U W R (recL_app y _ _ r) h3 (by simp at h2; omega) e3
  exact ⟨P, A, R', by rw [e1, f1], by rw [← f1, e2], f2, f3⟩
omit [DecidableEq N] in
theorem m_item {s L b ha U W key str} (I : Inv y s L) (m : Match y s b ha (U ++ (key, y.cm str) :: W)) (rs : y.RecS str) :
    ∃ P A R, L = P ++ (A ++ (key, y.dec str) :: R) ∧ A.length + (R.length + 1) = b ∧ A.map (·.1) = U.map (·.1) := by
  obtain ⟨P, A, R, e1, e2, e3, e4, e5⟩ := m_split y I m
  have hl : A.length = U.length := by simpa using congrArg List.length e3
  have h2 := m.2.1
  cases R with
  | nil => simp at e2 h2; omega
  | cons e R =>
    have r := I.r; rw [e1] at r
    have r := recL_app y _ _ (recL_app y _ _ r)
    have := (y.injH _ _ _ _ e5.1 r.1.1 e4).2
    simp only [wire, Prod.mk.injEq] at this
    have h3 := y.injS _ _ rs r.1.2 this.2
    refine ⟨P, A, R, ?_, by simpa using e2, e3⟩
    rw [e1, h3, y.dec_enc, this.1]
omit [DecidableEq N] in
theorem inv_add {s L e ix} (I : Inv y s L) (r : RecE y s.h e) (o : e.1.1 = .inp → e.1 ∉ L.map (·.1))
    (hx : ∀ n j, ix n j → ∃ P v R, e :: L = P ++ ((.page, n), v) :: R ∧ j = R.length + 1 ∧ (Kind.page, n) ∉ P.map (·.1)) :
    Inv y (s.add (y.H s.h (wire y s.h e)) ix) (e :: L) where
  i := by simp [St.add, I.i]
  h := by simp [St.add, I.h, ch]
  r := ⟨I.h ▸ r, I.r⟩
  o := ⟨o, I.o⟩
  held := by
    intro b x h
    rcases h with h | ⟨h, h'⟩
    · obtain ⟨P, R, a, b', c⟩ := I.held _ _ h
      exact ⟨e :: P, R, by simp [a], b', c⟩
    · exact ⟨[e], L, rfl, by rw [h, I.i], by rw [h', I.h]⟩
  idx := hx
omit [DecidableEq N] in
theorem idx_keep {s L} {e : Key N × V} {n j} (I : Inv y s L) (h : s.idx n j) (ne : (Kind.page, n) ≠ e.1) :
    ∃ P v R, e :: L = P ++ ((.page, n), v) :: R ∧ j = R.length + 1 ∧ (Kind.page, n) ∉ P.map (·.1) := by
  obtain ⟨P, v, R, a, b, c⟩ := I.idx _ _ h
  exact ⟨e :: P, v, R, by simp [a], b, by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨ne, c⟩⟩
theorem absent {s L ha W} {k : Key N} (I : Inv y s L) (m : Match y s s.i ha W) (l : W.length = s.i)
    (h : k ∉ W.map (·.1)) : tab k L = none := by
  have m' : Match y s s.i ha (W ++ []) := by simpa using m
  obtain ⟨P, A, R, e1, e2, e3, -⟩ := m_split y I m'
  have hl : A.length = W.length := by simpa using congrArg List.length e3
  have h1 := congrArg List.length e1
  have h2 := I.i
  simp at h1 e2
  have p : P = [] := List.eq_nil_of_length_eq_zero (by omega)
  have q : R = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [e1, p, q, List.nil_append, tab_skip k A [] (e3 ▸ h)]; rfl
theorem device_run_atomic {p : Prog D N V E} {s t} (rt : DeviceRun y p s t) : ∀ L, Inv y s L → WF y p L → AtomicRun y p L t := by
  induction rt with
  | stop => intro _ _ _; exact .stop
  | inp r _ ih => intro L I w; exact .inp (ih _ (inv_add y I r (fun _ => w.1) (fun _ _ h => idx_keep y I h (by simp))) (w.2 _))
  | @put n k s v t r _ ih =>
    intro L I w
    refine .put (ih _ (inv_add y I r (by simp) ?_) w)
    intro m j h
    by_cases c : m = n
    · simp [c] at h; exact ⟨[], v, L, by simp [c], by rw [h, I.i], by simp⟩
    · simp [c] at h; exact idx_keep y I h (by simp [c])
  | note r _ ih => intro L I w; exact .note (ih _ (inv_add y I r (by simp) (fun _ _ h => idx_keep y I h (by simp))) w)
  | act _ ih => intro L I w; exact .act (ih _ I (w _))
  | head _ ih => intro L I w; rw [I.i, I.h] at ih; exact .head (ih _ I w)
  | learn m _ ih =>
    intro L I w
    refine ih L ⟨I.i, I.h, I.r, I.o, ?_, I.idx⟩ w
    intro c x h
    rcases h with h | ⟨h, h'⟩
    · exact I.held _ _ h
    · obtain ⟨P, A, R, e1, e2, e3, e4, -⟩ := m_split y I m
      have hl := congrArg List.length e3
      simp at hl e2
      exact ⟨P ++ A, R, by simp [e1], by omega, by rw [h', e4]⟩
  | @getI n k s t b ha U W str m rs _ ih =>
    intro L I w
    obtain ⟨P, A, R, e1, -, -⟩ := m_item y I m rs
    have e : tab (.inp, n) L = some (y.dec str) := by
      have o := I.o
      rw [e1, ← List.append_assoc] at o ⊢
      rw [tab_skip _ _ _ (once_not _ _ _ _ o)]; simp [tab]
    exact .getI (e ▸ ih L I (e ▸ w))
  | @getIdx n k s t b ha U W str j key m rs ix hj _ ih =>
    intro L I w
    obtain ⟨P, A, R, e1, e2, e3⟩ := m_item y I m rs
    obtain ⟨P', v, R', f1, f2, f3⟩ := I.idx _ _ ix
    have hl := congrArg List.length e3
    simp at hl
    have e : tab (.page, n) L = some (y.dec str) := by
      have q : (P ++ A) ++ (key, y.dec str) :: R = P' ++ ((.page, n), v) :: R' := by rw [← f1, e1]; simp
      have := (List.append_inj' q (by simp; omega)).2
      simp at this
      rw [f1, tab_skip _ _ _ f3]; simp [tab, this.1.2]
    exact .getP (e ▸ ih L I (e ▸ w))
  | @getLast n k s t ha U W str m rs nu _ ih =>
    intro L I w
    obtain ⟨P, A, R, e1, e2, e3⟩ := m_item y I m rs
    have e : tab (.page, n) L = some (y.dec str) := by
      have h1 := congrArg List.length e1
      have h2 := I.i
      simp at h1
      have p : P = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [e1, p, List.nil_append, tab_skip _ _ _ (e3 ▸ nu)]; simp [tab]
    exact .getP (e ▸ ih L I (e ▸ w))
  | noI m l h _ ih => intro L I w; have e := absent y I m l h; exact .getI (e ▸ ih L I (e ▸ w))
  | noP m l h _ ih => intro L I w; have e := absent y I m l h; exact .getP (e ▸ ih L I (e ▸ w))
/-- For a well formed program (each input name once), whatever the host sends, the events of a session are those of an atomic run, up to where it stops. -/
theorem session {p : Prog D N V E} {t} (w : WF y p [])
    (rt : DeviceRun y p ⟨0, y.h0, fun _ _ => False, fun _ _ => False⟩ t) : AtomicRun y p [] t :=
  device_run_atomic y rt [] ⟨rfl, rfl, trivial, trivial, fun _ _ h => h.elim, fun _ _ h => h.elim⟩ w

/-! A session with a hash of 251 values. The program reads input 0, pages out name 1 twice, reads both back, looks for the absent
name 2, and shows the three answers. -/
end ReadChain
namespace ReadChain.Ex
def kn : Kind → Nat | .inp => 0 | .page => 1 | .shown => 2
def hh (d : Nat) (w : Key Nat × Nat) : Nat := (31 * d + 7 * kn w.1.1 + 5 * w.1.2 + 3 * w.2 + 1) % 251
def a : Key Nat × Nat := ((.inp, 0), 5)
def b : Key Nat × Nat := ((.page, 1), 6)
def c : Key Nat × Nat := ((.page, 1), 7)
def calls : List (Nat × Key Nat × Nat) := [(0, a), (hh 0 a, b), (hh (hh 0 a) b, c)]
def y : Sys Nat Nat Nat Nat Nat where
  h0 := 0
  H := hh
  cm s := s % 251
  enc _ _ v := v
  dec s := s
  dec_enc _ _ _ := rfl
  Rec d w := (d, w) ∈ calls
  RecS s := s ∈ [5, 6, 7]
  injH p x q z h h' e := Prod.mk.inj ((by decide : ∀ u ∈ calls, ∀ v ∈ calls, hh u.1 u.2 = hh v.1 v.2 → u = v) _ h _ h' e)
  injS s t h h' := (by decide : ∀ s ∈ [5, 6, 7], ∀ t ∈ [5, 6, 7], s % 251 = t % 251 → s = t) s h t h'
abbrev Ans := Option Nat × Option Nat × Option Nat
def prog (D : Type) : Prog D Nat Nat Ans :=
  .inp 0 fun v => .put 1 (v + 1) (.put 1 (v + 2) (.getI 0 fun x => .getP 1 fun z => .getP 2 fun w => .act (x, z, w) fun _ => .halt))
def start : St Nat Nat := ⟨0, y.h0, fun _ _ => False, fun _ _ => False⟩
instance (d w) : Decidable (y.Rec d w) := inferInstanceAs (Decidable ((d, w) ∈ calls))
instance (s) : Decidable (y.RecS s) := inferInstanceAs (Decidable (s ∈ [5, 6, 7]))

/-- The device runs the program to its end, and each read is matched by a sweep. -/
theorem runs : WF y (prog _) [] ∧ DeviceRun y (prog _) start [.rd 0 5, .act (some 5, some 7, none) 0] := by
  have m : ∀ s : St Nat Nat, s.i = 3 → s.h = fold y 0 [c, b, a] → Match y s s.i 0 [c, b, a] := fun s h h' =>
    ⟨.inr ⟨rfl, h'.symm⟩, by simp [h], by decide, by decide, by decide, trivial⟩
  refine ⟨by simp [prog, WF], .inp ⟨by decide, by decide⟩ (.put ⟨by decide, by decide⟩ (.put ⟨by decide, by decide⟩
    (.getI (U := [c, b]) (W := []) (str := 5) (m _ rfl rfl) (by decide)
      (.getLast (U := []) (W := [b, a]) (str := 7) (m _ rfl rfl) (by decide) (by simp)
        (.noP (m _ rfl rfl) rfl (by decide) (.act .stop))))))⟩

/-- The other rules: a sweep that learns an earlier chain value and a read matched against it, a read by index, an absent input. -/
theorem runs' : DeviceRun y (prog _) start [.rd 0 5, .act (some 5, some 7, none) 0] ∧
    DeviceRun y (.getI 0 fun x => .act x fun _ => .halt) start [.act none 0] := by
  have m : ∀ s : St Nat Nat, s.i = 3 → s.h = fold y 0 [c, b, a] → Match y s s.i 0 [c, b, a] := fun s h h' =>
    ⟨.inr ⟨rfl, h'.symm⟩, by simp [h], by decide, by decide, by decide, trivial⟩
  exact ⟨.inp ⟨by decide, by decide⟩ (.put ⟨by decide, by decide⟩ (.put ⟨by decide, by decide⟩
    (.learn (U := [c, b]) (W := [a]) (m _ rfl rfl)
      (.getI (b := 1) (ha := 0) (U := []) (W := []) (str := 5) ⟨.inl (.inr ⟨rfl, rfl⟩), by decide, by decide, trivial⟩ (by decide)
        (.getIdx (U := []) (W := [b, a]) (str := 7) (j := 3) (m _ rfl rfl) (by decide) (by simp [St.add, start]) rfl
          (.noP (m _ rfl rfl) rfl (by decide) (.act .stop))))))),
    .noI (ha := 0) (W := []) ⟨.inr ⟨rfl, rfl⟩, Nat.le_refl _, trivial⟩ rfl (by simp) (.act .stop)⟩

/-- After input 5, an atomic run can show only the input, the last page and the absence. -/
theorem atomic_shows {D S C} {y : Sys D Nat Nat S C} {e v t}
    (h : AtomicRun y (prog D) [] (.rd 0 5 :: .act e v :: t)) : e = (some 5, some 7, none) := by
  cases h with | inp h => cases h with | put h => cases h with | put h => cases h with | getI h =>
  cases h with | getP h => cases h with | getP h => cases h; rfl

/-- So with any hashes, a host whose calls do not collide cannot make the device show another input, the older page, or a page
that was never written. -/
theorem no_swap {D S C} (y : Sys D Nat Nat S C) {e v t}
    (h : DeviceRun y (prog D) ⟨0, y.h0, fun _ _ => False, fun _ _ => False⟩ (.rd 0 5 :: .act e v :: t)) :
    e = (some 5, some 7, none) := atomic_shows (session y (by simp [prog, WF]) h)

/-- A program that reads one name twice is not well formed, and the host can choose the older value. -/
def twice : Prog Nat Nat Nat (Option Nat) := .inp 0 fun _ => .inp 0 fun _ => .getI 0 fun x => .act x fun _ => .halt
def y' : Sys Nat Nat Nat Nat Nat :=
  { y with
    Rec := fun d w => (d, w) ∈ [(0, a), (hh 0 a, ((.inp, 0), 6))]
    injH := fun p x q z h h' e => Prod.mk.inj ((by decide : ∀ u ∈ [(0, a), (hh 0 a, ((Kind.inp, 0), 6))],
      ∀ v ∈ [(0, a), (hh 0 a, ((Kind.inp, 0), 6))], hh u.1 u.2 = hh v.1 v.2 → u = v) _ h _ h' e) }
theorem once_needed : DeviceRun y' twice start [.rd 0 5, .rd 0 6, .act (some 5) 0] ∧
    ¬ AtomicRun y' twice [] [.rd 0 5, .rd 0 6, .act (some 5) 0] := by
  refine ⟨.inp ⟨.head _, .head _⟩ (.inp ⟨.tail _ (.head _), .tail _ (.head _)⟩
    (.getI (b := 2) (ha := 0) (U := [((.inp, 0), 6)]) (W := []) (str := 5)
      ⟨.inr ⟨rfl, rfl⟩, by decide, .tail _ (.head _), .head _, trivial⟩ (.head _) (.act .stop))), fun h => ?_⟩
  cases h with | inp h => cases h with | inp h => cases h with | getI h => cases h
end ReadChain.Ex
#print axioms ReadChain.session
#print axioms ReadChain.Ex.runs
#print axioms ReadChain.Ex.runs'
#print axioms ReadChain.Ex.no_swap
#print axioms ReadChain.Ex.once_needed
