import MoulinHelped.Counted.Proof.Programs.AlgAll
import MoulinHelped.Counted.Proof.Programs.AlgFit
import MoulinHelped.Counted.Proof.Programs.AlgMaj
import MoulinHelped.Counted.Proof.Programs.WireCommon
open Cost Shared.Gauss MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

theorem wElim {δ φ} {S S' : _root_.Cost.Rep (Wires G)} {r : _root_.Cost.Rep X} {r' : _root_.Cost.Rep Y} {o : Option Y} {p : W G X} {q : Y → W G X} (h : Ev E v o (maybe r') c m)
    (h' : o = none → Wt E δ β φ v S p r S' c' m') (h'' : ∀ z : _root_.Cost.Held r', o = some z.a → Wt E δ β φ (pair v z.w) S (q z.a) r S' c'' m'') :
    Wt E δ β φ v S (o.elim p q) r S' (orElse' c c'' c') (m + max m' m'' + 19) := wOption (fun o => o.elim p q) h h' h''
theorem evElim' {r : _root_.Cost.Rep X} {r' : _root_.Cost.Rep Y} {o : Option Y} {p : X} {q : Y → X} (h : Ev E v o (maybe r') c m) (h' : Ev E v p r c' m')
    (h'' : ∀ z : _root_.Cost.Held r', Ev E (pair v z.w) (q z.a) r c'' m'') : Ev E v (o.elim p q) r (onSome c c' c'') (m + max m' m'' + 11) :=
  Ev.caseOption (fun o => o.elim p q) h h' h''

def ready (k : Kit G) (β j i : ℕ) (l : Link G) : _root_.Cost.Rep (Wires G) := fun s w => wires k β j s w ∧ s.links[i]?.map core = some (core l)
instance : _root_.Cost.Sub (ready k β j i l) (wires k β j) := ⟨fun _ _ h => h.1⟩
instance : _root_.Cost.Sub (wires k β j) (wires k β (j + 1)) := ⟨fun _ _ h => h.mono (Nat.le_succ _)⟩
instance : _root_.Cost.Sub (ready k β j i l) (wires k β (j + 1)) := ⟨fun _ _ h => h.1.mono (Nat.le_succ _)⟩
instance (priority := 440) [h : Var v s (ready k β j i l) c m] : Ev E v s (held k β) c m := (h.out E).as fun _ u => u.1.1
instance (priority := 440) {x} [h : Var v s (pin (ready k β j i l) x) c m] : Ev E v s (held k β) c m := (h.out E).as fun _ u => u.1.1.1
theorem evMated (h : Ev E v s (held k β) c m) (g : Grown j s) : Ev E v s (mated β) (.comp (placeCode 4) c) (m + 10) :=
  (inferInstance : Ev E v (mates s.links) _ _ _).as fun _ u => ⟨u, fun l e => (g.2.1 l e).2.1⟩
variable [Lends E G k β π]
theorem evSet {l₀ : Link G} (g : ready k β j i l₀ s w) (e : core l₀ = core l) (n : l.n ≤ j + 17) (wv : Waved l)
    [h : Want E v s (held k β) c m] [h' : Want E v i (sized β) c' m'] (h'' : Ev E v l (wl β) c'' m'') :
    Ev E v { s with links := s.links.set i l } (ready k β j i l₀) (.comp (set_makes k).code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + Poly.pure ⟨500, 2, 0, 0, 0, 0, 0, 0⟩ β π + 1) := by
  obtain ⟨x, hx, e'⟩ := Option.map_eq_some_iff.1 g.2
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  refine ((set_makes k).call (x := (s, i, l)) (evSuch (e ▸ g.2) (evBoth h.out (evBoth h'.out h'')))).as fun _ u => ⟨⟨u, by simpa using g.1.2.1, fun y m => ?_, g.1.2.2.2⟩, by simp [lt, e]⟩
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  exacts [g.1.2.2.1 y m, ⟨n, show (core y).2.1 ≠ [] from e ▸ e' ▸ (g.1.2.2.1 x (List.mem_of_getElem? hx)).2.1, wv⟩]
omit [Lends E G k β π]

def sentOf : Response G → Option (Message G) | .sent b => some b | _ => none
def blameOf : Response G → Option (Party G) | .complaint j => some j | _ => none
abbrev tagIs (n : ℕ) : Code := .ite (ap .eq .fst (.num n)) (.pair (.num 1) .snd) (.num 0)
theorem evTagIs {r : _root_.Cost.Rep X} {o : Option X} (n : ℕ) (t : ℕ) (h : w.fst = Val.num t) (ht : t < 8) (hn : n < 8) (yes : t = n → ∃ x, o = some x ∧ r x w.snd)
    (no : t ≠ n → o = none) : Ev E w o (maybe r) (tagIs n) 30 := by
  have A : Ev E w t (sized 4) .fst 1 := ⟨_, _, rfl, ⟨h, h ▸ size_le_of_lt (d := 3) ht⟩, le_rfl⟩
  have B : Ev E w n (sized 4) (.num n) 4 := ev_num n 4 (size_le_of_lt (d := 3) hn)
  refine ((inferInstance : Ev E w (t = n) _ _ _).branch (m' := 4) (m'' := 1) (fun _ => test_zero) (fun e => ?_) fun e => no e ▸ evNone).le (by decide)
  obtain ⟨x, rfl, u⟩ := yes e
  exact ⟨_, _, rfl, ⟨rfl, u⟩, le_rfl⟩
theorem evSent {x : Response G} (h : Ev E v x said c m) : Ev E v (sentOf x) (maybe body) (.comp (tagIs 1) c) (m + 30 + 1) := h.comp fun w u => by
  cases x
  exacts [evTagIs 1 0 (by rw [u]; rfl) (by decide) (by decide) nofun fun _ => rfl, evTagIs 1 1 u.1 (by decide) (by decide) (fun _ => ⟨_, rfl, u.2⟩) nofun,
    evTagIs 1 2 u.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 1 3 u.1 (by decide) (by decide) nofun fun _ => rfl]
theorem evBlame [Fair G] {x : Response G} (h : Ev E v x said c m) : Ev E v (blameOf x) (maybe seat) (.comp (tagIs 2) c) (m + 30 + 1) := h.comp fun w u => by
  cases x
  exacts [evTagIs 2 0 (by rw [u]; rfl) (by decide) (by decide) nofun fun _ => rfl, evTagIs 2 1 u.1 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 2 2 u.1 (by decide) (by decide) (fun _ => ⟨_, rfl, u.2, u.2 ▸ seat_size _⟩) nofun, evTagIs 2 3 u.1 (by decide) (by decide) nofun fun _ => rfl]
def locks (f : Field G) : Prop := text (fieldParts f).2.2.2.2.2.1 = text "locked"
theorem locks_made : Made 200 fun g => ∀ (G : Setup) E (z : _root_.Cost.Held (field (G := G))), Ev E z.w (locks z.a) (sized 2) g 400 :=
  ⟨_, fun G E z => by unfold locks; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {f : Field G} [h : Ev E v f field c m] : Ev E v (locks f) (sized 2) (.comp locks_made.code c) (m + 400 + 1) :=
  call1 (locks_made.spec G E) h
def ends (l : Link G) : Prop := (l.fast = true ∧ l.n = l.start + 3) ∨
  (¬ l.fast = true ∧ ((l.task.receivers = ∅ ∧ l.n = 19 ∧ ¬ l.task.attempts = 0) ∨ (¬ l.task.receivers = ∅ ∧ l.party ∈ l.task.parties)))
instance [h : Ev E v ((l.fast = true ∧ l.n = l.start + 3) ∨ (¬ l.fast = true ∧ ((l.task.receivers = ∅ ∧ l.n = 19 ∧ ¬ l.task.attempts = 0) ∨
    (¬ l.task.receivers = ∅ ∧ l.party ∈ l.task.parties)))) (sized a) c m] : Ev E v (ends l) (sized a) c m := h
def closes (l : Link G) : Prop := ∃ f ∈ l.fields, ((fieldParts f).1 = 5 ∧ ¬ l.party ∈ (fieldParts f).2.2.1 ∧
  (l.task.slots = 0 ∨ locks f)) ∨ ((fieldParts f).1 = 7 ∧ ¬ l.attempts = 0) ∨ ((fieldParts f).1 = 3 ∧ ends l)
def lastOf (l : Link G) : Bool := decide (closes l)
variable (k) in
theorem last_makes : Makes k (2 ^ 18 + 2 ^ 16) (fun β => wl (G := G) β) (fun l => !lastOf l) (fun _ _ => sized 2) ⟨17 * 2 ^ 26, 0, 0, 542, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · have A : Ev E w (closes x) (sized _) _ _ := Ev.wantCode (e := ∃ f ∈ x.fields, ((fieldParts f).1 = 5 ∧ ¬ x.party ∈ (fieldParts f).2.2.1 ∧
        (x.task.slots = 0 ∨ locks f)) ∨ ((fieldParts f).1 = 7 ∧ ¬ x.attempts = 0) ∨ ((fieldParts f).1 = 3 ∧ ends x))
      exact (Ev.wantCode (e := ¬ closes x)).bool (by simp [lastOf])
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) [h : Ev E v l (wl β) c m] : Ev E v (!lastOf l) (sized 2) (.comp (last_makes k).code c)
    (m + Poly.pure ⟨17 * 2 ^ 26, 0, 0, 542, 0, 0, 0, 0⟩ β π + 1) := (last_makes k).call h
theorem put_eq (x : Response G) : l.put i x = (sentOf x).elim (modify (fun s => { s with links := s.links.set i { l with isOpen := false } }) >>= fun _ =>
    pure ((blameOf x).elim [] fun j => le 1 (l.task.number j))) fun b =>
      modify (fun s => { s with links := s.links.set i { l with last := b, isOpen := !lastOf l } }) >>= fun _ => l.message b := by
  cases x <;> try rfl
  have : lastOf l = l.fields.any fun
      | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0
      | .sum .. => if l.fast then l.n = l.start + 3 else if l.task.receivers = ∅ then l.n = 19 ∧ l.task.attempts ≠ 0 else l.party ∈ l.task.parties
      | _ => false := by
    rw [lastOf, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    refine exists_congr fun f => and_congr_right fun m => ?_
    have := told_fields f m
    cases f <;> simp [fieldParts, locks]
    · unfold ends; split_ifs <;> simp [*]
    exact fun _ => or_congr_right ⟨names_apart _ this, fun e => e ▸ rfl⟩
  rw [this]; rfl
abbrev putCost : Poly := ⟨51 * 2 ^ 41, 41 * 2 ^ 8, 0, 59 * 2 ^ 8, 0, 0, 1280, 0⟩
variable (k)
theorem put_made : Made (2 ^ 21) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Response G) w, _root_.Cost.both (wl β) (_root_.Cost.both (sized β) said) x w →
    x.1.n ≤ j + 17 → Waved x.1 → ∀ l₀, core l₀ = core x.1 → Wt E δ β φ w (ready k β j x.2.1 l₀) (x.1.put x.2.1 x.2.2) out (wires k β j) g (putCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h n wv l₀ e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; rw [put_eq]; apply wElim (evSent Ev.want)
      · intro _; apply wBind (ready k β j x.2.1 l₀)
        · apply wModify; intro z
          exact evSet z.ok e n wv (mkLink h.1.2)
        · intro z; have := evBlame (E := E) (v := pair w z.w) (x := x.2.2) Ev.want
          exact wPure (Ev.within Ev.wantCode (by decide +kernel))
      · intro b _; apply wBind (ready k β j x.2.1 l₀)
        · apply wModify; intro z
          exact evSet z.ok e n wv (mkLink h.1.2)
        · exact fun z => wMono ((message_does k).call (x := (x.1, b.a)) Ev.want) (fun _ _ => id) fun _ _ u => u.1
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

section
variable {y : List Step × List (Party G × KeyInfo)} [h : Ev E v y looked c m]
instance : Ev E v y.1.length cnt (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.1
instance : Ev E v y.2.length cnt (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
instance : Ev E v y.2.head? (maybe (_root_.Cost.both cnt record)) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
instance [h' : Ev E v i cnt c' m'] : Ev E v y.1[i]? (maybe step) (.ite (.ite (ap .sub (.comp (placeCode 0) c) c') (.num 1) (.num 0))
    (.pair (.num 1) (ap .get (.comp (placeCode 1) c) c')) (.num 0)) (2 * m + 2 * m' + 1300) := by
  refine ((inferInstance : Ev E v (i < y.1.length) _ _ _).branch (m' := m + m' + 620) (m'' := 1) (fun _ => test_zero) (fun e => ?_)
    fun e => List.getElem?_eq_none (not_lt.1 e) ▸ evNone).le (by omega)
  have A := h.place 1 (y := y.1) (r' := fun l b => ∀ i : ℕ, ∀ s ∈ l[i]?, step s (b.get (code i).path)) fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.1
  have B := A.op .get (z := y.1[i]) (r'' := step) (k := 602) h' fun u u' g g' =>
    ⟨g'.1 ▸ g i _ (List.getElem?_eq_getElem e), by have := g'.2; simp only [Op.run]; omega⟩
  rw [List.getElem?_eq_getElem e]; exact Ev.le inferInstance (by omega)
end
def gvOf : Step → Option (ℕ → Option Chal) | .testValue y => some y | _ => none
instance {x : Step} [h : Ev E v x step c m] : Ev E v (gvOf x) (maybe (table (maybe chal))) (.comp (tagIs 3) c) (m + 30 + 1) := h.comp fun w u => by
  cases x
  exacts [evTagIs 3 0 u.2 (by decide) (by decide) nofun fun _ => rfl, evTagIs 3 1 u.2 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 3 2 u.2.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 3 3 u.2.1 (by decide) (by decide) (fun _ => ⟨_, rfl, u.2.2⟩) nofun,
    evTagIs 3 4 u.2.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 3 5 u.2.1 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 3 6 (let ⟨_, _, _, _, _, e, _⟩ := u.2; e ▸ rfl) (by decide) (by decide) nofun fun _ => rfl]
def liveOf (l : Link G) (at' : ℕ ⊕ ℕ) (now : List Step × List (Party G × KeyInfo)) : ℕ :=
  ((at'.getRight?.bind fun i => now.1[i]?).bind fun x => gvOf x).elim l.live fun y => (List.range 32).countP fun i => ¬ y i = none
theorem live_makes : Makes k (2 ^ 11) (fun β => _root_.Cost.both (wl (G := G) β) (_root_.Cost.both spot (looked (G := G)))) (fun x => liveOf x.1 x.2.1 x.2.2)
    (fun _ _ => upto 32) ⟨2 ^ 13, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · beta_reduce; unfold liveOf; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def pickBytes (x : Chal) : Bytes := List.ofFn fun e => .ofNat 256 (x e % 3).toNat
theorem pick_length (x : Chal) : (pickBytes x).length = 256 := by rw [pickBytes, List.length_ofFn]
theorem pick_eq (x : Chal) : pickBytes x = ((List.ofFn x).map fun z : ℤ =>
    [Fin.ofNat 256 (if z < 0 then (3 - z.natAbs % 3) % 3 else z.natAbs % 3)]).flatten := by
  have (z : ℤ) : (if z < 0 then (3 - z.natAbs % 3) % 3 else z.natAbs % 3) = (z % 3).toNat := by split_ifs <;> omega
  simp only [this]; rw [← List.flatMap_def, ← List.map_eq_flatMap, List.map_ofFn]; rfl
theorem pick_made : Made (2 ^ 15) fun g => ∀ E (z : _root_.Cost.Held chal), Ev E z.w (pickBytes z.a) (sized 2050) g (2 ^ 18) := ⟨_, fun E z => by
  have A : Ev E z.w (List.ofFn z.a) (many (sized 5) 256) _ _ := have : Ev E z.w z.a (table (sized 5)) .id 1 := ev_id z.ok.1; inferInstance
  have B := Ev.wantCode (E := E) (v := z.w) (e := ((List.ofFn z.a).map fun z : ℤ =>
    [Fin.ofNat 256 (if z < 0 then (3 - z.natAbs % 3) % 3 else z.natAbs % 3)]).flatten)
  rw [← pick_eq] at B
  exact (evShort B (by rw [pick_length])).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Chal} [h : Ev E v x chal c m] : Ev E v (pickBytes x) (sized 2050) (.comp pick_made.code c) (m + 2 ^ 18 + 1) :=
  call1 (pick_made.spec E) h
def picksOf (at' : ℕ ⊕ ℕ) (now : List Step × List (Party G × KeyInfo)) : Bytes :=
  ((at'.getRight?.bind fun i => now.1[i]?).bind fun x => gvOf x).elim [] fun y => (List.range 32).flatMap fun i => (y i).elim [] fun x => pickBytes x
theorem picks_makes : Makes k (2 ^ 16) (fun β => _root_.Cost.both spot (looked (G := G))) (fun x => picksOf x.1 x.2) (fun _ _ => picking)
    ⟨57 * 2 ^ 19, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · beta_reduce; unfold picksOf; apply evElim' inferInstance (Ev.within inferInstance (by decide)); intro y
      refine evShort Ev.wantCode (le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.mul_le_mul_left 8 (Linking.Count.flat_le (n := 256) fun i _ => ?_)))) (by simp))
      cases y.a i with
      | none => exact Nat.zero_le _
      | some x => rw [Option.elim, pick_length]
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def takenOf (t : Task G) (f : Party G → Vals) (live : ℕ) : ℕ :=
  (fit G.point t.parties t.f f).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
theorem taken_makes : Makes k (2 ^ 15) (fun β => such (_root_.Cost.both (task (G := G)) (_root_.Cost.both (sparse (G := G) 0 vals) (upto 32))) fun x => Brief x.2.1)
    (fun x => takenOf x.1 x.2.1 x.2.2) (fun _ _ => upto 32) ⟨9 * 2 ^ 38, 0, 0, 258, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have ok := h.1.1.2.1
    have T : ∀ u, Ev E (pair w u) x.2.1 (table (short 91181)) (.comp .snd (.comp .fst (.comp .snd .fst))) 7 := fun u =>
      let ⟨_, _, _, p, _⟩ := h.1.2.1; ⟨_, _, rfl, fun j => ⟨(p j).1, h.2 j⟩, le_rfl⟩
    have := fun z : _root_.Cost.Held (seat (G := G)) => evRead (x := z.a) (T z.w) (ev_snd z.ok)
    have F := (ev_fitShort (E := E) (v := w) (k := 256) (N := 91181) (f := x.1.f) (y := x.2.1) (.sort x.1.parties) (((Fair.ok (G := G)).2 _).1.injOn.mono (coe_subset.2 ok.1))
      (fun a _ => point_le a) (by have := task_f ok; omega) (by decide) ev_into).as (r' := maybe (lower (x.1.f + 1) vals))
      (e' := fit G.point x.1.parties x.1.f x.2.1) fun u g => by
        revert g; cases fit G.point x.1.parties x.1.f x.2.1 <;> intro g
        exacts [g, ⟨g.1, fun i l => (g.2 i l).le (by decide)⟩]
    apply Ev.le
    · beta_reduce; unfold takenOf; apply evElim' F
      · exact Ev.blank
      · intro z; apply (inferInstance : Ev E (pair w z.w) (z.a 0) _ _ _).keep
        intro u hu; have : Has _ _ u := ⟨hu⟩
        exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
