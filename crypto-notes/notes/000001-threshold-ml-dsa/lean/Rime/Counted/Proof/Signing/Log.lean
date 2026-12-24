import Rime.Counted.Proof.Signing.Rep
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {v w : Val} {c c' c'' d : Code} {b j m m' m'' : ℕ}

theorem dig_sized {g : Dig} (h : sized b g w) : sized 514 g w := ⟨h.1, by rw [h.1]; exact Small.out g⟩
theorem at_dig {β : Type} {r : _root_.Cost.Rep β} {f : Dig → β} {g : Dig} {s t} (p : table r f s) (q : sized b g t) : r (f g) (s.get t.path) := by
  obtain ⟨rfl, -⟩ := q; exact p g

def tagOf : Note x.G → ℕ | .offer => 0 | .commit => 1 | .bind .. => 2 | .answer .. => 3
def bindOf : Note x.G → Option (SignerSet x.G × Dig × Bytes) | .bind S ct y => some (S, ct, y) | _ => none
def giveOf : Note x.G → Option (Dig × List (ℕ × Bytes)) | .answer ct l => some (ct, l) | _ => none
theorem ev_tag {n : Note x.G} (h : exact n w) : Ev E (pair v w) (tagOf n) (upto 3) (.comp .fst .snd) 3 :=
  ⟨_, _, rfl, by subst h; cases n <;> exact ⟨rfl, by simp [tagOf]⟩, le_rfl⟩
abbrev underTag (k : ℕ) : Code := .ite (ap .eq (.comp .fst .snd) (.num k)) (.pair (.num 1) (.comp .snd .snd)) (.num 0)
theorem ev_underTag {α : Type} {r : _root_.Cost.Rep α} {n : Note x.G} {o : Option α} (k : ℕ) (hk : k ≤ 3) (h : exact n w)
    (e : tagOf n ≠ k → o = none) (e' : tagOf n = k → ∃ a, o = some a ∧ r a w.snd) : Ev E (pair v w) o (maybe r) (underTag k) 24 := by
  have s := Nat.size_le_size hk; have s' : Nat.size 3 = 2 := by decide
  have h1 : Ev E (pair v w) (tagOf n) (sized 3) _ _ := (ev_tag h).as fun _ u => sized_num.2 ⟨u.1, by have := Nat.size_le_size u.2; omega⟩
  have h2 : Ev E (pair v w) k (sized 3) (.num k) 3 := ⟨_, _, rfl, sized_num.2 ⟨rfl, by omega⟩, by omega⟩
  have h3 : Ev E (pair v w) (tagOf n = k) _ _ _ := inferInstance
  refine (h3.branch (m' := 6) (m'' := 1) (fun _ => test_zero) (fun p => ?_) fun p => ⟨_, _, rfl, e p ▸ rfl, le_rfl⟩).le (by omega)
  obtain ⟨a, rfl, g⟩ := e' p
  exact ⟨_, _, rfl, ⟨rfl, g⟩, by simp⟩

abbrev bump (k : ℕ) (o : Option (SignerSet x.G × Dig × Bytes)) (t : ℕ × ℕ × ℕ × Finset Dig) : ℕ × ℕ × ℕ × Finset Dig :=
  (if k = 0 then t.1 + 1 else t.1, if k = 1 then t.2.1 + 1 else t.2.1,
    o.elim t.2.2 fun y => if y.2.1 ∈ t.2.2.2 then t.2.2 else (t.2.2.1 + 1, insert y.2.1 t.2.2.2))
theorem tally_cons (i : Party x.G) (n : Note x.G) (l : Records x) : tally ((i, n) :: l) = bump (tagOf n) (bindOf n) (tally l) := by
  cases n with
  | bind S ct y =>
    have : sessionIds ((i, Note.bind S ct y) :: l) = insert ct (sessionIds l) := by simp [sessionIds]
    by_cases e : ct ∈ sessionIds l <;> simp [tally, bump, bindOf, tagOf, this, isOffer, isCommit, e]
  | _ => simp [tally, bump, tagOf, bindOf, isOffer, isCommit, sessionIds]
theorem bump_made : Made 200 fun c => ∀ (x : Caps) E j (n : Note x.G) t s u, exact n u → tallied j t s →
    Ev E (pair s u) (bump (tagOf n) (bindOf n) t) (tallied (j + 1)) c (2200 + 3 * wd j) :=
  ⟨_, fun x E j n t s u h g => by
    have : Has _ t s := ⟨g⟩
    have h1 : Ev E (pair s u) (bindOf n) (maybe (both any (both (sized 514) any))) _ _ := ev_underTag 2 (by omega) h
      (by cases n <;> simp [tagOf, bindOf]) (by
        subst h; cases n <;> simp only [tagOf, bindOf, Nat.reduceEqDiff, false_imp_iff]
        exact fun _ => ⟨_, rfl, trivial, ⟨rfl, Small.out (α := Dig) _⟩, trivial⟩)
    have h2 := ev_tag (E := E) (v := s) h
    have h3 : Ev E (pair s u) (bump (tagOf n) (bindOf n) t) (both (upto (max (j + 1) j)) (both (upto (max (j + 1) j))
      (both (upto (max j (max j (j + 1)))) asSet))) _ _ := Ev.want
    exact h3.mono (fun _ p => ⟨⟨p.1.1, p.1.2.trans (by simp)⟩, ⟨p.2.1.1, p.2.1.2.trans (by simp)⟩,
      ⟨p.2.2.1.1, p.2.2.1.2.trans (by simp)⟩, p.2.2.2⟩) (by simp only [wd_eq, Nat.size_one, show Nat.size 3 = 2 by decide]; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_tally {i} {n : Note x.G} {l : Records x} {s u} (h : exact n u) (g : tallyAt j l s) :
    Ev E (pair s u) ((i, n) :: l) (tallyAt (j + 1)) bump_made.code (2200 + 3 * wd j) :=
  (bump_made.spec x E j n _ s u h g.2).as fun _ p => ⟨Nat.succ_le_succ g.1, tally_cons i n l ▸ p⟩

abbrev joinCode (cn cl c : Code) : Code := walk (walk cn (.num 0) (.pair .snd (.comp .snd .fst))) cl c
theorem wd_succ (j k : ℕ) (h : k ≤ j + 1) : wd k ≤ wd j + 1 := by
  have := Nat.lt_size_self j
  simp only [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by rw [pow_succ]; omega))
theorem Ev.joined {β : Type} {R : ℕ → _root_.Cost.Rep (List β)} {P : Note x.G → Prop} {f : Note x.G → β} {ns l} (h : Ev E v ns brief c m)
    (hP : ∀ n ∈ ns, P n) (h' : Ev E v l (R j) c' m') (mono : ∀ k l w, k ≤ j + 2 → R k l w → R (j + 2) l w)
    (one : ∀ k ≤ j + 1, ∀ n l s u, P n → exact n u → R k l s → Ev E (pair (pair v s) u) (f n :: l) (R (k + 1)) c'' m'') :
    Ev E v (ns.map f ++ l) (R (j + 2)) (joinCode c c' c'') (m + m' + 2 * m'' + 150) := by
  have h1 : Ev E v ns (many (coded P) 2) c m := h.as fun _ p => p.1 ▸ (many_code fun n e => ⟨rfl, hP n e⟩).le p.2
  have h2 : Ev E v ns.reverse _ _ _ := inferInstance
  refine (h2.walk (m'' := m'') (fun d => R (j + d.length) (d.reverse.map f ++ l)) h' (fun _ => id) (fun d y t e u s p g => ?_)
    fun _ p => mono (j + ns.reverse.length) _ _ (by have := h2.long; omega) (by simpa using p)).le
    (by simp only [show Nat.size 2 = 2 by decide]; omega)
  have := done_lt e h2.long
  exact (one _ (by omega) y _ s u p.2 p.1 g).as fun _ p => by simpa [Nat.add_assoc] using p
instance joinTally {i : Party x.G} {ns r} {l : Records x} [h : Ev E v ns r c m] [s : _root_.Cost.Sub r brief] [h' : Ev E v l (tallyAt j) c' m'] :
    Ev E v (ns.map (fun n => (i, n)) ++ l) (tallyAt (j + 2)) (joinCode c c' (.comp bump_made.code (.pair (.comp .snd .fst) .snd)))
      (m + m' + 2 * (2210 + 3 * wd j) + 150) :=
  Ev.joined (R := tallyAt) (P := fun _ => True) (h.as (s.out _)) (fun _ _ => trivial) h' (fun _ _ _ e p => p.mono e) fun k e n l s u _ p g =>
    (evAfter (k := 5) (ev_tally p g) rfl).le (by have := wd_succ j k e; omega)

theorem under_cons (g : Dig) (p : Party x.G × Note x.G) (l : Log x) :
    Rime.under ((g, p) :: l) = Function.update (Rime.under l) g (p :: Rime.under l g) := funext fun y => by
  by_cases e : y = g
  · simp [Rime.under, e]
  · simp [Rime.under, e, Ne.symm e]
theorem logged_made : Made 300 fun c => ∀ (x : Caps) E j (g : Dig) i (n : Note x.G) (l : Log x) t s u, exact g t → exact n u → logAt j l s →
    Ev E (pair (pair t s) u) ((g, i, n) :: l) (logAt (j + 1)) c (4400 + 4 * wd j) :=
  ⟨_, fun x E j g i n l t s u e h p => by
    have : Has (sized 514) g t := ⟨e, e ▸ Small.out g⟩
    generalize e' : (l.countP (isOffer ·.2.2), Rime.under l) = z
    have : Has (both (upto j) (table (tallyAt j))) z s := ⟨e' ▸ p.2⟩
    have h2 := ev_tag (E := E) (v := pair t s) h
    have h3 : Ev E (pair (pair t s) u) (if tagOf n = 0 then z.1 + 1 else z.1) (upto (max (j + 1) j)) _ _ := Ev.want
    have h4 : Ev E (pair (pair t s) u) (z.2 g) _ _ _ := inferInstance
    have h5 := (h4.two (ev_snd h)).comp (e' := (i, n) :: z.2 g) fun _ ⟨_, _, e, p, p'⟩ => e ▸ ev_tally p' p
    have h6 : Ev E (pair (pair t s) u) z.2 (table (tallyAt (j + 1))) _ _ :=
      (inferInstance : Ev E _ z.2 (table (tallyAt j)) _ _).as fun _ p y => (p y).mono (by omega)
    have h7 : Ev E (pair (pair t s) u) (Function.update z.2 g ((i, n) :: z.2 g)) (table (tallyAt (j + 1))) _ _ := Ev.want
    subst e'
    refine ((h3.two h7).as fun _ ⟨_, _, e, q, q'⟩ => e ▸
      ⟨Nat.succ_le_succ p.1, ⟨q.1.trans (congrArg num ?_), List.countP_le_length.trans (Nat.succ_le_succ p.1)⟩, under_cons g _ l ▸ q'⟩).le ?_
    · simp only [wd_eq, Nat.size_one, show Nat.size 3 = 2 by decide]; omega
    · cases n <;> simp [tagOf, isOffer],
    Sized.out.trans (by decide +kernel)⟩
instance joinLog {g : Dig} {i : Party x.G} {ns r} {l : Log x} {cg : Code} {mg : ℕ} [h : Ev E v ns r c m] [s : _root_.Cost.Sub r brief]
    [h' : Ev E v l (logAt j) c' m'] [hg : Ev E v g (sized b) cg mg] :
    Ev E v (ns.map (fun n => (g, i, n)) ++ l) (logAt (j + 2)) (joinCode c c' (.comp logged_made.code
      (.pair (.pair (.comp cg (.comp .fst .fst)) (.comp .snd .fst)) .snd))) (m + m' + 2 * (mg + 4415 + 4 * wd j) + 150) :=
  Ev.joined (R := logAt) (P := fun _ => True) (h.as (s.out _)) (fun _ _ => trivial) h' (fun _ _ _ e p => p.mono e) fun k e n l s u _ p q =>
    ((((evAfter (k := 3) hg rfl).two (Ev.soFar q)).two (ev_snd p)).comp fun _ ⟨_, _, e₁, ⟨_, _, e₂, p₁, p₂⟩, p₃⟩ =>
      e₁ ▸ e₂ ▸ logged_made.spec x E k g i n l _ _ _ p₁.1 p₃ p₂).le (by have := wd_succ j k e; omega)

def roomBy (x : Caps) (z : ℕ × ℕ × ℕ × ℕ × Finset Dig) : Room :=
  ⟨z.1 < lit x.W.qOff, z.2.2.1 < lit x.W.qC, fun ct => ct ∈ z.2.2.2.2 ∨ z.2.2.2.1 < lit x.W.qS⟩
theorem wd_cap {n : ℕ} (h : n < 2 ^ 256) : wd n ≤ 257 := wd_eq n ▸ Nat.succ_le_succ (Nat.size_le.2 h)
theorem roomBy_made (x : Caps) : Made 900 fun c => ∀ E φ [Lends E x φ], ∀ j z w, both (upto j) (tallied j) z w →
    Ev E w (roomBy x z) roomAt c (1650 + 3 * wd j) := Made.lent (by omega) fun _ _ L => by
  have := L.caps
  have a := wd_cap (n := x.W.qOff) (by omega); have b := wd_cap (n := x.W.qC) (by omega); have c := wd_cap (n := x.W.qS) (by omega)
  apply Exists.intro; refine ⟨fun E φ _ j z w p => ?_, ?_⟩
  · have : Has _ z w := ⟨p⟩
    have h1 : Ev E w (decide (z.1 < lit x.W.qOff), decide (z.2.2.1 < lit x.W.qC), z.2.2.2.1 < lit x.W.qS, z.2.2.2.2)
      (both (sized 2) (both (sized 2) (both (sized 2) asSet))) _ _ := Ev.want
    exact (h1.as fun _ q => ⟨q.1, q.2.1, _, _, q.2.2, by simp [roomBy, roomParts]⟩).le (by omega)
  · exact Sized.out.trans (by simp only [wd_eq, Nat.size_one, Nat.size_zero] at *; omega)
theorem room_eq (l : Log x) (g : Dig) : Rime.room l g = roomBy x (l.countP (isOffer ·.2.2), tally (Rime.under l g)) := by
  simp only [Rime.room, roomBy, tally, lit]
  congr 3
  · exact List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> rfl
  · exact List.countP_congr fun ⟨_, n⟩ _ => by cases n <;> rfl
theorem room_one (l : Records x) (g : Dig) : Rime.room (l.map fun p => (g, p)) g = roomBy x ((tally l).1, tally l) := by
  rw [room_eq, show Rime.under (l.map fun p => (g, p)) g = l by simp [Rime.under, List.filter_map, Function.comp_def], List.countP_map]; rfl
instance roomLog [Lends E x φ] {l : Log x} {g : Dig} [h : Ev E v l (logAt j) c m] [h' : Ev E v g (sized b) c' m'] :
    Ev E v (Rime.room l g) roomAt (.comp (.comp (roomBy_made x).code (.pair (.comp .fst .fst) (ap .get (.comp .snd .fst) .snd))) (.pair c c'))
      (m + m' + 2700 + 3 * wd j) :=
  ((h.two h').comp (m' := 2698 + 3 * wd j) fun _ ⟨s, t, e, p, q⟩ => by
    have a := (roomBy_made x).spec E φ j (l.countP (isOffer ·.2.2), tally (Rime.under l g)) (pair s.fst (s.snd.get t.path))
      ⟨p.2.1, (at_dig (r := tallyAt j) (f := Rime.under l) p.2.2 q).2⟩
    have : t.size ≤ 514 := (dig_sized q).2
    subst e; rw [room_eq]
    exact (evAfter (v := pair s t) (k := 3 + (3 + 1 + 1 + 2 * t.size + 1) + 1) a rfl).le (by omega)).le (by omega)
instance (priority := 1100) roomOne [Lends E x φ] {l : Records x} {g : Dig} {r} [h : Ev E v l r c m] [s : Counts r j d] :
    Ev E v (Rime.room (l.map fun p => (g, p)) g) roomAt (.comp (.comp (roomBy_made x).code (.pair .fst .id)) (.comp d c)) (m + 1660 + 3 * wd j) :=
  ((h.comp (s.out E l)).comp (m' := 1654 + 3 * wd j) fun s p => (evAfter (k := 3)
    (room_one l g ▸ (roomBy_made x).spec E φ j _ (pair s.fst s) ⟨p.2.1, p.2⟩) rfl).le (by omega)).le (by omega)
instance evCommits {l : Records x} {r} [h : Ev E v l r c m] [s : Counts r j d] :
    Ev E v (Share.commits (ρ := x.ρ) (W := x.W) l) (upto j) (.comp (.comp .fst .snd) (.comp d c)) (m + 6) :=
  ((h.comp (s.out E l)).comp (m' := 3) fun s p => ⟨_, _, rfl, (show Share.commits (ρ := x.ρ) (W := x.W) l = (tally l).2.1 from
    List.countP_congr fun ⟨_, n⟩ _ => by cases n <;> rfl) ▸ p.2.2.1, le_rfl⟩).le (by omega)
end Rime.Counted
