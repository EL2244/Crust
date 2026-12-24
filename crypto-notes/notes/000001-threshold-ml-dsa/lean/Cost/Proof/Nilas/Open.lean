import Cost.Proof.Nilas.Fields
/-! # Nilas on the machine: Open and Reveal -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {J : Port Q' R'} {E : Library} {v w : Val} {c c' c'' : Code} {b k m m' m'' n g L : ℕ}
  {r : Rep α} {r' : Rep β} {f : (x : Q) → Prog Q' R' (R x)}

/-! ## Programs under a change of calls -/
theorem via_if {p : Prop} {_ : Decidable p} {x y : Prog Q R β} (h : Ev E v p (sized b) c m) (h' : p → Ex E 0 J v (x.via f) r' c' m')
    (h'' : ¬ p → Ex E 0 J v (y.via f) r' c'' m'') : Ex E 0 J v ((if p then x else y).via f) r' (.ite c c' c'') (m + m' + m'' + 1) := by
  rw [apply_ite (Prog.via f)]; exact (ex_if h h' h'').mono (fun _ _ => id) (by omega)
theorem via_opt {o : Option α} {x : Prog Q R β} {k : α → Prog Q R β} (h : Ev E v o (maybe r) c m) (h' : o = none → Ex E 0 J v (x.via f) r' c' m')
    (h'' : ∀ z : Held r, o = some z.a → Ex E 0 J (pair v z.w) ((k z.a).via f) r' c'' m'') :
    Ex E 0 J v ((o.elim x k).via f) r' (orElse c c'' c') (m + m' + m'' + 11) :=
  (ex_opt (fun o => (o.elim x k).via f) h h' h'').mono (fun _ _ => id) (by omega)
theorem via_pure {x : α} (h : Ev E v x r c m) : Ex E 0 J v ((pure x : Prog Q R α).via f) r c m := ex_pure h
theorem via_then {x : Prog Q R α} {k : α → Prog Q R β} (h : Ex E 0 J v (x.via f) r c m)
    (h' : ∀ z : Held r, Ex E 0 J (pair v z.w) ((k z.a).via f) r' c' m') : Ex E 0 J v ((x >>= k).via f) r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  rw [Common.via_bind]; exact ex_then h h'
theorem ex_G {hb : b ≤ 16} [Data α] {x : Point (stock L).PK b} {y : α} {a : ℕ} (t : ℕ) (h : Ev lib v y (sized a) c m) (hk : a + 9 ≤ k)
    (e : code x = code (t, y) := by rfl) (ht : t < 8 := by decide) (e' : onO x = call (R := Plain L b) (.inr x) := by rfl) :
    Ex lib 0 (points L hb g).port v ((G x).via onO) asCode (.comp .ask (.pair (.num 1) (.pair (.num t) c))) (m + a + toll g k + 20) :=
  via_G x ▸ ex_point t h e ht e' hk
theorem points_g {hb : b ≤ 16} : (points L hb g).g = g := rfl
theorem as_many [Data α] {l : List α} (h : Ev E v l asCode c m) : Ev E v l (many (sized (code l).size) (code l).size) c m :=
  h.as fun _ e => by subst e; exact (many_of_code l le_rfl).1
theorem as_bound [Data α] {l : List α} (h : Ev E v l asCode c m) (e : l.length ≤ k) (e' : ∀ x ∈ l, (code x).size ≤ b) : Ev E v l (many (sized b) k) c m :=
  h.as fun _ u => by subst u; exact many_bound e e'
theorem place_made : Made 200 fun c => ∀ E (S : List ℕ) (i : ℕ) u w, many (sized 9) 128 S u → sized 9 i w →
    Ev E (pair u w) (S.idxOf i) (sized 9) c 20000 :=
  ⟨_, fun E S i u w p p' => by
    have : Has _ S u := ⟨p⟩; have : Has _ i w := ⟨p'⟩
    exact ((inferInstance : Ev E _ (S.findIdx fun x => x == i) (upto 128) _ _).as fun _ t => sized_le (by decide +kernel) (upto_sized t)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The test that a digest stands at the party's place. On ((places, place), (digests, digest)). -/
theorem stands_made : Made 300 fun c => ∀ E (S : List ℕ) (i : ℕ) (ds : List Dig) (d : Dig) w,
    both (both (many (sized 9) 128) (sized 9)) (both (many (sized 514) 128) (sized 514)) ((S, i), ds, d) w →
    Ev E w (ds[S.idxOf i]? = some d) (sized 2) c 24000 :=
  ⟨_, fun E S i ds d w p => by
    have a : Ev E w (S.idxOf i) (sized 9) (.comp place_made.code (.pair (.comp .fst .fst) (.comp .snd .fst))) _ :=
      evAfter (place_made.spec E S i _ _ p.1.1 p.1.2) rfl
    exact (a.keep fun u t => by
      have : Has _ (S.idxOf i) u := ⟨t⟩
      have : Var w ds _ (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p.2.1, le_rfl⟩⟩
      have : Var w d _ (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p.2.2, le_rfl⟩⟩
      exact (inferInstance : Ev E (pair w u) (ds[S.idxOf i]? = some d) (sized 2) _ _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable (P : Params) [Ok P]
theorem ev_T : Ev E v P.T (sized 9) (.num P.T) 9 := ev_num _ 9 (Nat.succ_le_succ (Nat.size_le.2 (by have := Ok.T (P := P); omega)))
instance : Sized (.num P.T) 9 := ⟨Nat.succ_le_succ (Nat.size_le.2 (by have := Ok.T (P := P); omega))⟩
theorem ev_cap : Ev E v P.cap (sized 15) (.num P.cap) 15 := ev_num _ 15 (Nat.succ_le_succ (Nat.size_le.2 (by have := Ok.cap (P := P); omega)))
instance : Sized (.num P.cap) 15 := ⟨Nat.succ_le_succ (Nat.size_le.2 (by have := Ok.cap (P := P); omega))⟩
/-- The test of the signer set. On (places, run). -/
theorem set_made : Made 600 fun c => ∀ E L (S : List ℕ) (r : Party P L) w, party r w →
    Ev E (pair (code S) w) (SignerSet P.T r.L S r.i) (sized 2) c (2000000 + 300 * (code S).size) := by
  apply Exists.intro
  refine ⟨fun E L S r w p => ?_, ?_⟩
  · have : Has _ r w := ⟨p⟩
    have hT := Ok.T (P := P); have hn := p.2.2.list.1.2.2.1
    have a : Ev E (pair (code S) w) S (many (sized (code S).size) (code S).size) .fst 1 := ⟨_, _, rfl, (many_of_code S le_rfl).1, le_rfl⟩
    refine (((ev_length a (ev_T P) hT).andThen fun e => Ev.andThen (a := 2) (p := ∀ j ∈ S, 1 ≤ j ∧ j ≤ r.L.n)
      (by have : Ev E (pair (code S) w) S (many (sized (code S).size) 128) .fst 1 := a.as fun _ u => u.le (e.le.trans hT)
          exact Ev.want) fun e' => (by
        have : Ev E (pair (code S) w) S (many (sized 9) 128) .fst 1 :=
          ⟨_, _, rfl, many_bound (e.le.trans hT) fun j hj => size_nat (k := 8) (by have := e' j hj; omega), le_rfl⟩
        exact Ev.want : Ev E _ (S.Pairwise (· < ·) ∧ r.i ∈ S) (sized 2) _ _)).test (p' := SignerSet P.T r.L S r.i)
      ⟨fun u => ⟨u.1, u.2.2.1, u.2.1, u.2.2.2⟩, fun u => ⟨u.1, u.2.2.1, u.2.1, u.2.2.2⟩⟩).le ?_
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem open_made : Made 10000 fun c => ∀ L g (r : Party P L) S ds salt sum terms w, party r w → let x := code (S, ds, salt, sum, terms)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x w) ((«open» P S ds salt sum terms r).via onO) (both (sized 400) party) c (stepFee g x.size) := by
  apply Exists.intro
  refine ⟨fun L g r S ds salt sum terms w p => ?_, ?_⟩
  · intro x
    have : Has _ r w := ⟨p⟩
    have hT := Ok.T (P := P); have hn := p.2.2.list.1.2.2.1
    have ex : x.size = (code S).size + ((code ds).size + ((code salt).size + ((code sum).size + ((code terms.notBefore).size +
      ((code terms.notAfter).size + (code terms.free).size + 1) + 1) + 1) + 1) + 1) + 1 := rfl
    have R : Ev lib (pair x w) r party .snd 1 := ev_snd p
    have aS : Var (pair x w) S asCode (.comp .fst .fst) 3 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aD : Var (pair x w) ds asCode (.comp .fst (.comp .snd .fst)) 5 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aL : Var (pair x w) salt asCode (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aU : Var (pair x w) sum asCode (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aT : Var (pair x w) terms asCode (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have t1 : Ev lib (pair x w) (r.opened.isSome = true) (sized 2) _ _ := Ev.want
    have s1 : Ev lib (pair x w) (SignerSet P.T r.L S r.i) (sized 2) (.comp (set_made P).code (.pair (.comp .fst .fst) .snd)) _ :=
      evAfter ((set_made P).spec lib L S r w p) rfl
    have s2 := ev_length (as_many (aD.out lib)) (ev_T P) hT
    have t2 : Ev lib (pair x w) (¬ (SignerSet P.T r.L S r.i ∧ ds.length = P.T)) (sized 2) _ _ := Ev.want
    have n1 : Ev lib (pair x w) terms.notBefore (sized x.size) _ _ := (aT.out lib).comp (c' := .fst) fun _ e =>
      ⟨code terms.notBefore, 1, e ▸ rfl, ⟨rfl, by omega⟩, le_rfl⟩
    have n2 : Ev lib (pair x w) terms.notAfter (sized x.size) _ _ := (aT.out lib).comp (c' := .comp .fst .snd) fun _ e =>
      ⟨code terms.notAfter, 3, e ▸ rfl, ⟨rfl, by omega⟩, le_rfl⟩
    have n3 : Ev lib (pair x w) terms.free (sized x.size) _ _ := (aT.out lib).comp (c' := .comp .snd .snd) fun _ e =>
      ⟨code terms.free, 3, e ▸ rfl, ⟨rfl, by omega⟩, le_rfl⟩
    have t4 : Ev lib (pair x w) (¬ (terms.notBefore ≤ terms.notAfter ∧ terms.notAfter ≤ r.L.last ∧ terms.free.length ≤ 255)) (sized 2) _ _ := Ev.want
    have t2 := t2.le (n := 2100000 + 320 * x.size) (by omega)
    have t4 := t4.le (n := 1000 + 20 * x.size) (by have := wd_le x.size; generalize wd x.size = y at *; norm_num [wd_eq, size_log]; omega)
    unfold «open»
    refine Ex.mono (via_if t1 (fun _ => via_pure (refuse inferInstance R)) fun h1 => via_if t2 (fun _ => via_pure (refuse inferInstance R)) fun h2 => by
      have h2 := not_not.1 h2
      have hS (j) (hj : j ∈ S) : j ≤ 128 := (h2.1.2.2.1 j hj).2.trans hn
      have s3 := (Short.ev_both (Short.ev_both (as_bound (aS.out lib) (h2.1.1.le.trans hT)
        fun j hj => size_nat (k := 8) (by have := hS j hj; omega)) (inferInstance : Ev lib _ r.i _ _ _))
        (Short.ev_both (as_bound (aD.out lib) (h2.2.le.trans hT) fun d _ => dig_size d)
          (inferInstance : Ev lib _ r.cm _ _ _))).comp (stands_made.spec lib S r.i ds r.cm)
      have t3 : Ev lib (pair x w) (¬ ds[S.idxOf r.i]? = some r.cm) (sized 2) _ _ := Ev.want
      exact via_if t3 (fun _ => via_pure (refuse inferInstance R)) fun _ => via_if t4 (fun _ => via_pure (refuse inferInstance R)) fun h4 =>
        via_then (ex_G (k := x.size + 2 ^ 19) 3 (sized_of_code (b := x.size + 520) (code_pair (code_h R) (code_pair (aS.out _) (code_pair (aD.out _)
          (code_pair (aL.out _) (aT.out _))))) (by
            have := dig_size r.h
            change (code r.h).size + ((code S).size + ((code ds).size + ((code salt).size + ((code terms.notBefore).size +
              ((code terms.notAfter).size + (code terms.free).size + 1) + 1) + 1) + 1) + 1) + 1 ≤ _; omega)) (by omega)) fun kid =>
        via_then (ex_G (k := 2 ^ 11) 4 (sized_of_code (ev_snd kid.ok) (dig_size kid.a)) (by decide)) fun t => by
          have R' : Ev lib (pair (pair (pair x w) kid.w) t.w) r party _ _ := Short.ev_up (Short.ev_up R)
          have o : Ev lib (pair (pair (pair x w) kid.w) t.w) (S, ds, salt, sum, terms, kid.a, t.a) asCode _ _ :=
            code_pair (Short.ev_up (Short.ev_up (aS.out _))) (code_pair (Short.ev_up (Short.ev_up (aD.out _)))
              (code_pair (Short.ev_up (Short.ev_up (aL.out _))) (code_pair (Short.ev_up (Short.ev_up (aU.out _)))
                (code_pair (Short.ev_up (Short.ev_up (aT.out _))) (code_pair (Short.ev_sf kid.ok) (ev_snd t.ok))))))
          exact via_pure (accept (inferInstance : Ev lib _ r.op _ _ _) (ev_set R' (code_op R')
            (code_some (o.as (e' := (⟨S, ds, salt, sum, terms, kid.a, t.a⟩ : Opened)) fun _ => id)) (code_key R') (code_made R') (code_count R')
            (code_answered R') (code_ledger R') (code_spent R') (code_nonces R') { p.2.2 with
              opened := fun o ho => by cases ho; exact ⟨h2.1, h2.2, not_not.1 h4⟩ }))) (fun _ _ => id) ?_
    unfold stepFee
    generalize toll g (2 ^ 11) = a; generalize toll g (x.size + 2 ^ 19) = a'; generalize x.size = y
    norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
