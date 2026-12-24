import Cost.Proof.Flurry.Mems
/-! # Flurry on the machine: the parties' calls of the hashes, pads, rotations and sums -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size vec_size code_pair code_some code_of_sized sized_of_code ex_pure ex_if ex_bind' rot_eq rotMod zeroMod)
open Cost.Range (rd sized_num' up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update size_some loaded stored)
variable {G : Setting} {F : Form} {Q σ α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n B W φ φ' : ℕ}
  {d : _root_.Flurry.Code G σ R} {T : ℕ → Mem G → Rep σ} {k : Codes} {η : ℕ → ℕ} {s : Mem G}

/-! ## Calls -/
abbrev plainG (k : Codes) (c : Code) : Code := .pair (.pair (.num 1) (.comp k.g (.pair (.comp c .fst) .snd))) .snd
/-- A call of `G` whose answer is not noted. -/
theorem ac_plainG (P : Parts d J T k W η φ φ') {x : GIn G} (e : ∀ y, mark x y = none) (p : Ev lib v x (sized B) c m) :
    Ac J v (T n s) (d.callG x) (both (opt (sized (2 ^ 17))) (T n s)) (plainG k c) (m + η B + 10) := fun t w ht => ⟨by
  obtain ⟨_, j, r, ⟨rfl, l⟩, l'⟩ := (ev_left p w).out
  have := P.up l
  have a := (P.g n s x t w ht).after (v := pair v w) (c' := .pair (.comp c .fst) .snd) (k := j + 1 + 1) (by simp only [run] at r ⊢; rw [r]; rfl)
  change Sim _ _ _ (_ <$> d.g x t) (Prog.bind (Prog.bind (run lib (.comp k.g _) _) _) _)
  refine ((a.out.right' _).right' _).left _ ?_
  rintro y _ g ⟨_, ⟨z, ⟨u, u'⟩, rfl⟩, rfl⟩
  exact ⟨⟨⟨rfl, u⟩, by rw [e]; exact ht⟩, by simp only [Nat.size_one]; omega⟩⟩
abbrev notedBy (ask note c sel : Code) (t : ℕ) : Code := .comp (.pair (.pair (.num 1) .snd) (.comp note (.pair (.pair (.pair (.num t) (.comp c (.comp .fst .fst))) (.comp sel .snd))
  (.comp .snd .fst)))) (.pair .id (.comp ask (.pair (.comp c .fst) .snd)))
theorem noted {X : Type} [Data X] {x : X} {y : GIn G ⊕ Bytes} {p : Prog Q R α} {r : Rep α} {ask sel : Code} {t j n₁ : ℕ} {dg : α → Dig} {st : σ} {w : Val} (ht : t ≤ 1)
    (P : Parts d J T k W η φ φ') (hs : T n s st w) (e : code y = pair (num t) (code x)) (h : Ev lib v x (sized B) c m) (hp : Ex lib 0 J (pair (code x) w) p r ask n₁)
    (hd : ∀ z u, r z u → Ev lib u (dg z) asCode sel j) :
    Ex lib 0 J (pair v w) ((fun z => (some z, d.note y (dg z) st)) <$> p) (both (opt r) (T n s)) (notedBy ask k.note c sel t) (2 * m + n₁ + η (B + 520) + j + 40) := by
  have h' := ev_left h w
  have one : Ex lib 0 J (pair v w) p r (.comp ask (.pair (.comp c .fst) .snd)) (m + 2 + 1 + 1 + n₁ + 1) :=
    Ex.from (h'.two (ev_snd (r := fun _ u => u = w) (x := ()) rfl)) fun _ ⟨_, _, e, a, b⟩ => by subst e b; rw [a.1]; exact hp
  refine (Ex.mapBy one fun z => ?_).mono (fun _ _ => id) (by omega : _ + (m + η (B + 520) + j + 25) + 3 ≤ _)
  have a : Ev lib (pair (pair v w) z.w) (y, dg z.a) (sized (B + 520)) (.pair (.pair (.num t) (.comp c (.comp .fst .fst))) (.comp sel .snd)) _ :=
    (((evAfter (c' := .comp .fst .fst) (k := 3) h rfl).tag (r' := sized (B + 3)) (y := y) t fun u q => ⟨by rw [e, q.1], size_tag ht q.2⟩).two
      (evAfter (c' := .snd) (k := 1) (hd z.a z.w z.ok) rfl)).as (e' := (y, dg z.a)) (r' := sized (B + 520)) fun _ ⟨u, u', e, q, q'⟩ => by
        subst e q'; exact ⟨by rw [q.1]; rfl, by have := q.2; have := dig_size (dg z.a); change u.size + (code (dg z.a)).size + 1 ≤ _; omega⟩
  have b := a.via (rd (r := fun _ u => u = w) (x := ()) (.comp .snd .fst) 3 rfl) (r'' := T n s) (e := d.note y (dg z.a) st) (k := η (B + 520)) fun u u' q q' => by
    subst q'; rw [q.1]; exact (P.note n s y _ st _ hs).le (P.up (q.1 ▸ q.2))
  have := Nat.size_le_size ht
  exact (Short.ev_both (r := opt r) (x := some z.a) ((ev_snd z.ok).tag 1 fun u q => ⟨rfl, q⟩) b).le (by simp only [Nat.size_one] at *; omega)
/-- A call of `G` whose digest, which `sel` reads off the answer, is noted. -/
theorem ac_markedG (P : Parts d J T k W η φ φ') {x : GIn G} {dg : x.Ans → Dig} {sel : Code} (e : ∀ y, mark x y = some (dg y)) (p : Ev lib v x (sized B) c m)
    (hd : ∀ z, run lib sel (code z) = pure (code (dg z), 1)) :
    Ac J v (T n s) (d.callG x) (both (opt (sized (2 ^ 17))) (T n s)) (notedBy k.g k.note c sel 0) (2 * m + 2 * η (B + 520) + 41) := fun t w ht => by
  have := P.up (show (code x).size ≤ B + 520 from p.bound.trans (by omega))
  have a := noted (y := .inl x) (dg := dg) (sel := sel) (j := 1) (Nat.zero_le _) P ht rfl p (P.g n s x t w ht) fun z u q => q.1 ▸ ⟨_, _, hd z, rfl, le_rfl⟩
  have e' : (d.callG x).run t = (fun z => (some z, d.note (.inl x) (dg z) t)) <$> d.g x t := congrArg (· <$> d.g x t) (funext fun z => by rw [e]; rfl)
  rw [e']; exact a.mono (fun _ _ => id) (by omega)
theorem commit_code (st : Label G) (sd : Seed) (z : (GIn.commit st sd).Ans) : code z = pair (code z.1) (code z.2) := (rfl : _ = code (α := Dig × Cover) z)
theorem ac_commitG (P : Parts d J T k W η φ φ') {st : Label G} {sd : Seed} (p : Ev lib v (.commit st sd : GIn G) (sized B) c m) : Ac J v (T n s) (d.callG (.commit st sd))
    (both (opt fun (o : Dig × Cover) w => w = pair (code o.1) (code o.2)) (T n s)) (notedBy k.g k.note c .fst 0) (2 * m + 2 * η (B + 520) + 41) := by
  refine (ac_markedG (dg := Prod.fst) (sel := .fst) P (fun _ => rfl) p fun z => by rw [commit_code]; rfl).mono (fun y z q => ⟨?_, q.2⟩) le_rfl
  obtain ⟨_ | o, t⟩ := y
  exacts [q.1, ⟨q.1.1, q.1.2.1.trans (commit_code st sd o)⟩]
theorem head_made : Made 100 fun c => ∀ E (o : Out) w, sized 2050 o w → Ev E w (head o) asCode c 20000 :=
  ⟨_, fun E o w p => by
    have : Has out256 o w := ⟨p⟩
    have e : code (take 64 o) = code (head o) := congrArg (code (α := Bytes)) (List.ext_getElem (by simp [take]) fun i _ _ => by simp [take, head])
    exact ((inferInstance : Ev E w (take 64 o) (sized _) _ _).as (e' := head o) (r' := asCode) fun _ u => u.1.trans e).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- A party's call of `H`. -/
theorem ac_callH (P : Parts d J T k W η φ φ') {y : Bytes} (p : Ev lib v y (sized B) c m) :
    Ac J v (T n s) (liftM (d.callH y)) (both (opt (sized 2050)) (T n s)) (notedBy k.h k.note c head_made.code 1) (2 * m + 2 * η (B + 520) + 20040) := fun t w ht => by
  have := P.up (show (code y).size ≤ B + 520 from p.bound.trans (by omega))
  have a := noted (y := .inr y) (dg := head) le_rfl P ht rfl p (P.h n s y t w ht) (head_made.spec lib)
  rw [lift_run, _root_.Flurry.Code.callH, Functor.map_map]
  exact a.mono (fun _ _ => id) (by omega)

/-! ## Covers and shares -/
theorem loadMod (j : ℕ) (q : ℕ) [NeZero q] (hj : j ≤ 1536) : Made 150 fun c => ∀ E (x : Fin j → ZMod q), Ev E (code x) x (table (sized (wd q))) c 160000 :=
  have : Sized (.num j) 12 := sized_num' (hj.trans_lt (by decide))
  ⟨_, fun E x => ((ev_id (listed_code (r := sized (wd q)) (fun y => ⟨rfl, Small.out y⟩) x)).load (hn := up_num hj) fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem plain_load {x : Cover} (p : Ev E v x asCode c m) : Ev E v (plain x) (vec 6) (.comp (loadMod 1536 q le_rfl).code (.comp .fst c)) (m + 160003) :=
  ((p.comp (c' := .fst) (m' := 1) (e' := plain x) (r' := asCode) fun _ u => u ▸ ⟨_, _, rfl, rfl, le_rfl⟩).comp fun _ u => u ▸ (loadMod 1536 q le_rfl).spec E _).le (by omega)
theorem upper_load {x : Cover} (p : Ev E v x asCode c m) :
    Ev E v (upper x) (table (sized (wd (2 ^ 23)))) (.comp (loadMod 1536 (2 ^ 23) le_rfl).code (.comp .snd c)) (m + 160003) :=
  ((p.comp (c' := .snd) (m' := 1) (e' := upper x) (r' := asCode) fun _ u => u ▸ ⟨_, _, rfl, rfl, le_rfl⟩).comp fun _ u => u ▸ (loadMod 1536 (2 ^ 23) le_rfl).spec E _).le (by omega)
theorem share_load {x : Share} (p : Ev E v x asCode c m) : Ev E v x (vec 5) (.comp (loadMod 1280 q (by decide)).code c) (m + 160001) :=
  p.comp fun _ u => u ▸ (loadMod 1280 q (by decide)).spec E _
theorem cover_store {x : Cover} (p : Ev E v (plain x) (vec 6) c m) (p' : Ev E v (upper x) (table (sized b)) c' m') :
    Ev E v x asCode (.pair (stored 1536 c) (stored 1536 c')) (m + m' + 400000) :=
  ((code_pair (ev_store (N := 1536) le_rfl (p.as fun _ u i => (u i).1)) (ev_store (N := 1536) le_rfl (p'.as fun _ u i => (u i).1))).as (e' := x) (r' := asCode)
    fun _ u => u).le (by norm_num [size_log]; omega)
theorem zero_cover : Made 200 fun c => ∀ E v, Ev E v (0 : Cover) asCode c 410000 :=
  ⟨_, fun E v => (cover_store (x := 0) (zeroMod q) (zeroMod (2 ^ 23))).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem part_turned {S : Type} [CommRing S] (f : Fq × ZMod (2 ^ 23) →+* S) (D : Finset (Party G)) (g : Party G → ZMod 512) (x : Cover) (y : Party G → Cover) :
    (fun i => f ((x - ∑ j ∈ D, rot (g j) (y j)) i) : Vec 6 S) = (fun i => f (x i)) - ∑ j ∈ D, rot (n := 6) (g j) fun i => f (y j i) := funext fun i => by
  simp only [Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, rot_eq, Nilas.moved, apply_ite f, map_neg]
theorem plain_turned (D : Finset (Party G)) (g : Party G → ZMod 512) (x : Cover) (y : Party G → Cover) :
    plain (x - ∑ j ∈ D, rot (g j) (y j)) = plain x - ∑ j ∈ D, rot (g j) (plain (y j)) := part_turned (RingHom.fst _ _) D g x y
theorem upper_turned (D : Finset (Party G)) (g : Party G → ZMod 512) (x : Cover) (y : Party G → Cover) :
    upper (x - ∑ j ∈ D, rot (g j) (y j)) = upper x - ∑ j ∈ D, rot (g j) (upper (y j)) := part_turned (RingHom.snd _ _) D g x y
variable [h : Fine F]
include h
variable (F) in
/-- On (the code of the set, the code of the rotations, a table): the sum over the set of the turned vectors that `ld` reads off the cells of the table. -/
theorem turned_made (z : ℕ) [NeZero z] (hz : wd z ≤ 25) (ld : Code) : Made (ld.size + 1500) fun c => ∀ E (D : Finset (Party F.G)) (g : Party F.G → ZMod 512)
    (x : Party F.G → Vec 6 (ZMod z)) t j, (∀ i ∈ D, Ev E (t.get (code i).path) (x i) (table (sized (wd z))) ld j) →
    Ev E (pair (code D) (pair (code g) t)) (∑ i ∈ D, rot (g i) (x i)) (table (sized (wd z))) c (128 * j + 2 ^ 30) := by
  have n := (ranges (F := F)).2.2.1
  have : Sized ld ld.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun E D g x t j hx => ?_, ?_⟩
  · let u := pair (code D) (pair (code g) t)
    have one (i : Party F.G) (y : Vec 6 (ZMod z)) (w : Val) (hw : table (sized (wd z)) y w) := Ev.branch (E := E) (v := pair (pair u (code i)) w) (p := i ∈ D)
      (e := y + if i ∈ D then rot (g i) (x i) else 0) (r := table (sized (wd z)))
      (ev_mem (rd (.comp .fst (.comp .fst .fst)) 5 rfl) (rd (.comp .snd .fst) 3 rfl)) (fun _ => test_zero)
      (fun e => by
        rw [if_pos e]
        have a := sized_of_code (b := wd 512) (ev_entry (E := E) (v := pair (pair u (code i)) w) (f := g) (i := i) (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl)
          (rd (.comp .snd .fst) 3 rfl)) (Small.out _)
        have b := evAfter (v := pair (pair u (code i)) w) (c' := ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))
          (k := 7 + 3 + 1 + 2 * (code i).size + 1) (hx i e) rfl
        exact ((ev_snd hw).via (a.via b ((rotMod z hz).spec E _ _)) ((addMod z hz).spec E _ _)).le
          (by have := size_party i; omega : _ ≤ j + 5500000))
      fun e => by rw [if_neg e, add_zero]; exact ev_snd hw
    let f (i : ℕ) : Vec 6 (ZMod z) := if e : i < F.N then (if (⟨i, e⟩ : Party F.G) ∈ D then rot (g ⟨i, e⟩) (x ⟨i, e⟩) else 0) else 0
    refine (Ev.upToBy (x := (0 : Vec 6 (ZMod z))) (e := ∑ i ∈ D, rot (g i) (x i)) (fun i w => table (sized (wd z)) (∑ l ∈ range i, f l) w) (up_num n).ev (zeroMod z)
      (fun _ p => by simpa using p) (fun i e w p => (one ⟨i, e⟩ _ w p).as fun _ q => by rw [sum_range_succ]; simpa only [f, dif_pos e] using q) fun _ p => ?_).le (by norm_num [size_log]; omega)
    rw [← Fin.sum_univ_eq_sum_range f F.N] at p
    have e : ∑ i : Fin F.N, f i = ∑ i ∈ D, rot (g i) (x i) := (sum_congr rfl fun i _ => dif_pos i.isLt).trans (Finset.sum_ite_mem_eq (s := D) _)
    exact e ▸ p
  · exact Sized.out.trans (by norm_num [size_log]; omega)
variable (F) in
/-- On (the code of the set, the code of the words). -/
theorem byPlace_made : Made 600 fun c => ∀ E (D : Finset (Party F.G)) (w : Fin F.G.N → ZMod 512), Ev E (pair (code D) (code w)) (byPlace D w) asCode c (2 ^ 26) := by
  have n := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun E D w => ?_, ?_⟩
  · let u := pair (code D) (code w)
    have t := evTable (E := E) (v := u) (N := 128) (hn := up_num n) (s := fun _ => asCode) (f := byPlace D w) (h := fun ⟨j, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      have cnt := evCount (E := E) (v := pair u (code j)) (g := fun i => i ∈ D ∧ i < j) (d := fun _ => ⟨inferInstance⟩) (hn := up_num n) (h := fun ⟨i, _, ok⟩ => by
        obtain ⟨rfl, -⟩ := ok
        exact ev_and (ev_mem (rd (.comp .fst (.comp .fst .fst)) 5 rfl) (rd .snd 1 rfl)) ((ev_not (ev_le (x := j.val) (y := i.val)
          (rd (r := sized 8) (.comp .snd .fst) 3 ⟨rfl, size_party j⟩) (rd (r := sized 8) .snd 1 ⟨rfl, size_party i⟩))).test not_le))
      exact ev_entry (f := w) (rd (.comp .snd .fst) 3 rfl) (cnt.as fun _ q => q.1.trans (congrArg num (congrArg card (by ext i; simp)))))
    exact (ev_store n t).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {d : _root_.Flurry.Code F.G σ R} {T : ℕ → Mem F.G → Rep σ} {s : Mem F.G}
abbrev placedCode (F : Form) [Fine F] (k : Codes) (cx cD : Code) : Code := bindCode (plainG k cx)
  (.pair (.pair (.num 1) (.comp (.comp (byPlace_made F).code (.pair (.comp cD .fst) .snd)) .fst)) .snd) (.pair (.num 0) .snd)
theorem ac_turns (P : Parts d J T k W η φ φ') {y : Key F.G} (p : Ev lib v y asCode c m) : Ac J v (T n s) (d.turns y) (both (opt asCode) (T n s))
    (placedCode F k (.pair (.num 2) (.comp (nth 2) c)) (.comp (nth 1) (.comp (nth 0) c))) (2 * m + η 600 + 2 ^ 26 + 100) :=
  (ac_map (ac_plainG (B := 600) (x := .turn y.kid) P (fun _ => rfl) ((key_kid p).tag 2 fun u e => by
      subst e; exact ⟨rfl, by have := dig_size y.kid; change Nat.size 2 + 1 + (code y.kid).size + 1 ≤ _; rw [show Nat.size 2 = 2 by decide]; omega⟩))
    fun a u e => (ev_left (key_set p) u).via (ev_snd e) fun _ _ q q' => by rw [q, q'.1]; exact (byPlace_made F).spec lib _ _).le
      (by rw [show Nat.size 2 = 2 by decide]; omega)
theorem ac_spins (P : Parts d J T k W η φ φ') {ct : Request F.G} (p : Ev lib v (.spin ct.kid ct.mu ct.salt ct.S ct.L : GIn F.G) (sized B) c m) (p' : Ev lib v ct.S asCode c' m') :
    Ac J v (T n s) (d.spins ct) (both (opt asCode) (T n s)) (placedCode F k c c') (m + m' + η B + 2 ^ 26 + 100) :=
  (ac_map (ac_plainG P (fun _ => rfl) p) fun a u e => (ev_left p' u).via (ev_snd e) fun _ _ q q' => by rw [q, q'.1]; exact (byPlace_made F).spec lib _ _).le (by omega)
variable (F) in
/-- On (the code of the set, the tag and the name of the contexts, the openings, the digests). -/
theorem pads_made (k : Codes) : Made (k.light + 1000) fun c => ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) T W η φ φ', Parts d J T k W η φ φ' →
    ∀ n s (D : Finset (Party F.G)) st sd ds t x, (∀ j, code (st j : Label F.G) = pair t (pair x (code j))) → t.size + x.size ≤ 520 →
    Ac J (pair (code D) (pair (pair t x) (pair (code sd) (code ds)))) (T n s) (d.pads D st sd ds) (both (opt (table zeroOr)) (T n s)) c (F.N * (2 * η 1500) + 2 ^ 21) := by
  have n := (ranges (F := F)).2.2.1
  have : Sized k.g k.g.size := ⟨le_rfl⟩; have : Sized k.note k.note.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n' s D st sd ds t x e l => ?_, ?_⟩
  · let u := pair (code D) (pair (pair t x) (pair (code sd) (code ds)))
    have lab (j : Party F.G) : Ev lib (pair u (code j)) (st j) asCode
      (.pair (.comp .fst (.comp .fst (.comp .snd .fst))) (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) .snd)) 17 := rd _ _ (e j).symm
    have sd' (j : Party F.G) := ev_entry (E := lib) (v := pair u (code j)) (f := sd) (i := j) (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl) (rd .snd 1 rfl)
    have x' (j : Party F.G) : Ev lib (pair u (code j)) (.commit (st j) (sd j) : GIn F.G) (sized 980) _ _ := (code_pair (lab j) (sd' j)).tag 0 fun w q => by
      subst q; exact ⟨rfl, by
        have := size_party j; have := seed_size (sd j)
        change 1 + ((code (st j)).size + (code (sd j)).size + 1) + 1 ≤ _; rw [e j]; simp only [Val.size]; omega⟩
    have two (j : Party F.G) (x : Dig) (y : Cover) := (ac_test (J := J) (S := T n' s) (ev_same (v := pair (pair u (code j)) (pair (code x) (code y))) (x := x) (y := ds j)
      (rd (r := sized 514) (.comp .fst .snd) 3 ⟨rfl, dig_size _⟩)
      (sized_of_code (ev_entry (rd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) (rd (.comp .snd .fst) 3 rfl)) (dig_size _))
      ⟨code_inj, congrArg _⟩)).bind (f := fun _ => pure y) (fun _ _ _ => ac_pure (r := zeroOr) (rd (w := code y) (.comp .snd (.comp .snd .fst)) 5 (.inr rfl))) refuse
    refine (ac_each (N := F.N) le_rfl fun j => (ac_ite (ev_mem (v := pair u (code j)) (rd (.comp .fst .fst) 3 rfl) (rd .snd 1 rfl))
      (fun _ => (ac_commitG P (x' j)).bind (fun o w q => q ▸ two j o.1 o.2) refuse)
      fun _ => ac_pure (r := zeroOr) (rd (.num 0) 1 (.inl ⟨rfl, rfl⟩))).le (n' := 2 * η 1500 + 12000) (by simp; omega)).le ?_
    · have := Nat.size_le_size n; rw [show Nat.size 128 = 8 by decide +kernel] at this
      have := Nat.mul_le_mul n (show 12000 + 4 * F.N.size + 65 ≤ 12100 by omega)
      rw [show 2 * η 1500 + 12000 + 4 * F.N.size + 65 = 2 * η 1500 + (12000 + 4 * F.N.size + 65) by omega, Nat.mul_add F.N]; omega
  · exact Sized.out.trans (by unfold Codes.light; norm_num [size_log]; omega)
omit h in
/-- A part of a pad that may be held as 0. -/
theorem part_zero {z : ℕ} [NeZero z] {x : Cover} {y : Vec 6 (ZMod z)} {w : Val} (p : zeroOr x w) (e : x = 0 → y = 0) (q : Ev E (code x) y (table (sized (wd z))) c m) :
    Ev E w y (table (sized (wd z))) (.ite .id c (.num 0)) (m + 3) :=
  (Ev.branch (p := w ≠ num 0) (ev_id (r := fun _ u => u = w) (x := ()) rfl) (fun _ u => by rw [u]; simp)
    (fun l => by obtain rfl := p.resolve_left fun u => l u.1; exact q) fun l => by
      rcases p with ⟨-, u⟩ | u
      exacts [e u ▸ zeroMod z, absurd (u.symm.trans (not_not.1 l)) Val.noConfusion]).le (by omega)
end Cost.Flurry
