import NistP.GoSmall.Trace.Main
/-! # The statements on the exported functions follow from the checks -/
namespace NistP.GoSmall.Trace
open Classical Ssa SmallBase
variable {C : Curve} {R : ℕ} {plain files : Source} {F : Forms} {U once : Use} {h : ℕ}

section
variable {Q : C.Point} {s : Sums} {ι : ℕ → List ℕ} {ls : List ℕ} {at' : ℕ} {hs' : List ℕ}
local notation "S" => real C.p (ideal C R Q s) ι
local notation "D" => ideal C R Q s

theorem lookup_range (a n k : ℕ) (f : ℕ → List ℕ) : ((List.range n).map fun m => (a + m, f m)).lookup k = if a ≤ k ∧ k < a + n then some (f (k - a)) else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.lookup_append, ih]
    by_cases c : k = a + n
    · subst c; simp
    · have : (k == a + n) = false := by simpa using c
      simp only [List.map, List.lookup, this, Option.or_none]; congr 1; apply propext; omega
theorem lookup_tables (a c v k) : ((S).tables (U.consts C.toParams R ls at' hs') a c v).lookup k =
    (if a ≤ k ∧ k < a + U.shape.count then some (v.getD (3 + (k - a)) [0]) else none).or (if k = c then some (v.getD 1 [0]) else none) := by
  rw [Sig.tables, List.lookup_append, lookup_range]; congr 1; by_cases e : k = c <;> simp [List.lookup, e, real, beq_false_of_ne]

theorem IsComb.tables {v : List (List ℕ)} {secret E P a κ} (t : IsComb C U secret E P v) (e : ∀ m < U.shape.count, κ (a + m) = v.getD (3 + m) [0]) : HasTables C U κ a secret E P :=
  t.2.2.2.2.imp fun _ x => ⟨x.1, fun m hm => by
    rw [e m hm, ← x.2 m hm]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 + m < v.length by have := t.2.2.1; omega)]⟩
theorem IsComb.head {v : List (List ℕ)} {secret E P c κ} (t : IsComb C U secret E P v) (e : κ c = v.getD 1 [0]) : HasHead C U κ c E P :=
  t.2.2.2.1.imp fun _ x => ⟨x.1, by rw [e, ← x.2]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < v.length by have := t.2.2.1; omega)]⟩

/-- A comb that was made, as the inputs at the places of G's. -/
theorem IsComb.given (k : U.Ok C R) {v secret E P} (t : IsComb C U secret E P v) (before after : List (ℕ × List ℕ)) (hb : ∀ x ∈ before, x.1 < 10) :
    let κ := ((S).given (before ++ (S).tables (U.consts C.toParams R [] U.head []) U.first U.head v ++ after)).inp
    HasTables C U κ U.first secret E P ∧ HasHead C U κ U.head E P := by
  have o := k.places
  have n (i) (hi : 10 ≤ i) : before.lookup i = none := List.lookup_eq_none_iff.2 fun x hx => by have := hb x hx; simp; omega
  exact ⟨t.tables fun m hm => by simp [Sig.given, List.lookup_append, lookup_tables, n _ (show 10 ≤ U.first + m by omega), hm],
    t.head (by simp [Sig.given, List.lookup_append, lookup_tables, n _ (show 10 ≤ U.head by omega), show ¬ U.head < U.first + U.shape.count by omega])⟩

theorem flagged_real {refused : Bool} (e5 : ι 5 = [refused.toNat]) {a b r} (ha : refused → a.Holds D r) (hb : ¬ refused → b.Holds D r) : ((S).flagged a b).Holds D r := by
  refine ⟨by simp, refused.toNat, by cases refused <;> simp [Sig.f, real, ideal, gives_eq, e5], ?_⟩
  cases refused; exacts [hb (by simp), ha rfl]

theorem drawn_real {a} {x : Bytes} (l : x.length = C.bytes) (e : Holding ι a x) : (S).drawn (U.consts C.toParams R ls at' hs') a = each' x :=
  List.ext_getElem (by simp [each', Sig.drawn, Use.consts, l]) fun i _ b => by simpa [each', real, Sig.drawn] using e i (by simpa [each'] using b)

theorem single_real {d} (hd : d < 256 ^ C.bytes) :
    (S).f "words.setBytes" ((S).num C.bytes :: each' (beBytes C.bytes d)) = [d] ∧ asks C Q s "words.setBytes" ((S).num C.bytes :: each' (beBytes C.bytes d)) := by
  have sz : 0 < C.bytes := by have := C.bits_le; have := C.bits_large; omega
  obtain ⟨a, u, e⟩ : ∃ a u, beBytes C.bytes d = a :: u := List.exists_cons_of_length_pos (by simpa using sz)
  have l := congrArg List.length e
  have v := beNat_beBytes hd
  rw [e] at v ⊢
  exact ⟨by simp [Sig.f, real, ideal, gives_eq, each', Function.comp_def, v], by simpa [real, each'] using l, by simp at l; simp [← l], small (a :: u)⟩

theorem each_digits : ∀ n x : ℕ, ((List.range n).map fun i => [x / 256 ^ (n - 1 - i) % 256]) = each' (beBytes n x)
  | 0, _ => rfl
  | n + 1, x => by
    have := each_digits n (x / 256)
    simp only [each'] at this
    simp only [List.range_succ, List.map_append, beBytes, each', ← this]
    congr 1
    · exact List.map_congr_left fun i hi => by rw [Nat.div_div_eq_div_mul, ← pow_succ', show n - 1 - i + 1 = n + 1 - 1 - i by simp at hi; omega]
    · simp

theorem base_real (k : U.Ok C R) (secret) : ∃ g, ((S).base (U.consts C.toParams R [] U.head []) secret).Holds D g ∧ IsComb C U secret 1 C.G g := by
  have := kept_comb (Q := Q) (s := s) (ι := ι) (l := []) (b := U.head) (hs' := []) k secret (z := none) nofun C.G_isAff
  rw [ZMod.val_cast_of_lt C.gx_lt, ZMod.val_cast_of_lt C.gy_lt, Option.getD_none, Nat.cast_one] at this
  have e (x) : (S).digits256 (U.consts C.toParams R [] U.head []) x = (S).num C.bytes :: each' (beBytes C.bytes x) := congrArg _ (each_digits ..)
  refine this.imp fun g r => ⟨?_, r.2⟩
  rw [Sig.base, e, e]
  exact onCurve_real k.of (single_real (C.gx_lt.trans C.p_lt_bytes)) (single_real (C.gy_lt.trans C.p_lt_bytes)) (fun _ _ _ _ => r.1) fun n => absurd ⟨C.gx_lt, C.gy_lt, _, C.G_isAff⟩ n

theorem parsed_real (k : U.Ok C R) (_ : Hashed C h) {d} (hd : d < 256 ^ C.bytes) {no yes r} (hn : ¬ (0 < d ∧ d < C.n) → no.Holds D r)
    (hy : 0 < d ∧ d < C.n → (yes [((d : C.S) * R).val]).Holds D r) : ((S).parsed (U.consts C.toParams R ls at' hs') h (each' (beBytes C.bytes d)) no yes).Holds D r := by
  obtain ⟨a, b⟩ := single_real (R := R) (Q := Q) (s := s) (ι := ι) hd
  have rr : (((U.consts C.toParams R ls at' hs').rr : ℕ) : C.S) = R * R := by show ((R * R % C.n : ℕ) : C.S) = _; rw [ZMod.natCast_mod, Nat.cast_mul]
  have m : (S).f "modulus.mul" [(S).num C.n, [d], (S).num (U.consts C.toParams R ls at' hs').rr] = [((d : C.S) * R).val] := by
    simp only [Sig.f, real, ideal, gives_eq, List.getD_cons_zero, rr]; congr 2; field_simp [k.ne]
  simp only [Sig.parsed, show (U.consts C.toParams R ls at' hs').size = C.bytes from rfl, show (U.consts C.toParams R ls at' hs').n = C.n from rfl, a, m]
  refine ⟨List.forall_mem_singleton.2 b, if 0 < d ∧ d < C.n then 0 else 1, by by_cases c : 0 < d ∧ d < C.n <;> simp [Sig.f, real, ideal, gives_eq, c], ?_⟩
  by_cases c : 0 < d ∧ d < C.n
  · rw [if_neg (by simp [c])]
    exact RTree.Holds.needing (List.forall_mem_singleton.2 (show asks C Q s "modulus.mul" [[C.n], [d], [_]] from ⟨rfl, c.2, Nat.mod_lt _ C.n_prime.pos⟩)) (hy c)
  · rw [if_pos (by simp [c])]; exact hn c

theorem lookup_zipIdx (a k : ℕ) (x : List (List ℕ)) : (x.zipIdx.map fun y => (a + y.2, y.1)).lookup k = if a ≤ k then x[k - a]? else none := by
  induction x generalizing a with
  | nil => simp
  | cons y x ih =>
    have : ((x.zipIdx 1).map fun y => (a + y.2, y.1)) = x.zipIdx.map fun y => (a + 1 + y.2, y.1) := by
      rw [show 1 = 0 + 1 from rfl, List.zipIdx_succ]; simp [Function.comp_def, add_assoc, add_comm 1]
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons, zero_add, add_zero, this, ih]
    by_cases e : k = a
    · simp [e]
    rw [show (k == a) = false by simpa using e]
    by_cases l : a ≤ k
    · rw [if_pos l, if_pos (by omega), show k - a = k - (a + 1) + 1 by omega]; rfl
    · rw [if_neg l, if_neg (by omega)]

theorem shown_real (k : U.Ok C R) (hc : Hashed C h) {digest further d} (lt : d < 256 ^ C.bytes) (n : ForNonce C ι digest further) :
    ((S).shown (U.consts C.toParams R ls at' hs') h (each' (beBytes C.bytes d)) [((d : C.S) * R).val]).Holds D (stored C R h digest further d) := by
  obtain ⟨lf, e0, -, ef⟩ := n
  have sz := k.2.1
  let κ := ((S).given (((each' (beBytes C.bytes d)).zipIdx.map fun y => (400 + y.2, y.1)) ++ ((List.range 32).map fun i => (S).inp (800 + i)).zipIdx.map fun y => (500 + y.2, y.1))).inp
  have := candidate_real (R := R) (K₁ := U.consts C.toParams R ls at' hs') (Q := Q) (s := s) (ι := κ) hc rfl (d := d) (digest := digest) lf
    (by simp [κ, Sig.given, List.lookup_append, lookup_zipIdx, real, e0])
    (fun i hi => by simp [κ, Sig.given, List.lookup_append, lookup_zipIdx, each', hi, List.getElem?_eq_getElem hi])
    fun i hi => by
      have : (each' (beBytes C.bytes d))[500 + i - 400]? = none := by simp [each']; omega
      have hi' : i < 32 := lf ▸ hi
      simpa [κ, Sig.given, List.lookup_append, lookup_zipIdx, this, hi', real, show 400 ≤ 500 + i by omega] using ef i hi
  refine RTree.Holds.bind ?_ this
  have b := (single_real (R := R) (Q := Q) (s := s) (ι := ι) lt).1
  have k1 := kept_real (R := R) (Q := Q) (s := s) (ι := ι) (lt.trans_le (room sz))
  have k2 := kept_real (R := R) (Q := Q) (s := s) (ι := ι) (a := ((d : C.S) * R).val) (((ZMod.val_lt _).trans C.n_lt_bytes).trans_le (room sz))
  refine ⟨List.forall_mem_singleton.2 k2.2, ?_⟩
  rw [show (U.consts C.toParams R ls at' hs').size = C.bytes from rfl, b, k1.1, k2.1, bytes_real k.of]
  simp only [List.getD_cons_zero]; simp [stored, real, each', Use.consts]

end

theorem checks (k : U.Ok C R ∧ U.style = 0) (c : checked files F "wholeVerify" U.both U.both [0, 1, 5, 6, 999] (·.wholeVerify (U.consts C.toParams R [] U.head []))) : Checks C R files F U "wholeVerify" true := fun Q hQ refused digest sig ι short e0 e1 e5 e6 _ => by
  obtain ⟨g, a, t⟩ := base_real (Q := Q) (s := ⟨U.shape, none⟩) (ι := ι) k.1 0
  refine reads (D := ideal C R Q ⟨U.shape, none⟩) basic free_asks (wholeVerify_natural _) c ⟨_, RTree.Holds.bind ?_ a, rfl⟩
  refine flagged_real e5 (fun c => ⟨by simp, by simp [c, real]⟩) fun r => ?_
  obtain ⟨v, a', t'⟩ := key_comb (Q := Q) (s := ⟨U.shape, none⟩) (l := []) (b := U.head) (hs' := []) k.1 0 (z := none) nofun hQ (e6 r)
  refine RTree.Holds.bind ?_ a'
  have o := k.1.places
  let κ := ((real C.p (ideal C R Q ⟨U.shape, none⟩) ι).given ((real C.p (ideal C R Q ⟨U.shape, none⟩) ι).tables (U.consts C.toParams R [] U.head []) U.first U.head g ++ (real C.p (ideal C R Q ⟨U.shape, none⟩) ι).tables (U.consts C.toParams R [] U.head []) 200 310 v)).inp
  have same (i) (hi : i < 10) : κ i = ι i := by
    simp [κ, Sig.given, List.lookup_append, lookup_tables, show ¬ U.first ≤ i by omega, show ¬ i = U.head by omega, show ¬ 200 ≤ i by omega, show ¬ i = 310 by omega]; rfl
  have key : HasTables C U κ 200 0 1 Q := Nat.cast_one (R := C.F) ▸ t'.tables fun m hm => by
    simp [κ, Sig.given, List.lookup_append, lookup_tables, hm, show ¬ 200 + m < U.first + U.shape.count by omega, show ¬ 200 + m = U.head by omega]
  have := verifyKept_real (ι := κ) (l := []) (hs' := []) k rfl rfl (t.given k.1 [] _ nofun) key nofun
    ((same 0 (by decide)).trans e0) ((same 1 (by decide)).trans e1) ((same 6 (by decide)).trans (e6 r)) short
  simp only [Bool.eq_false_iff.2 r, Bool.false_eq_true, not_false_eq_true, true_and, if_true]
  exact this.then (· ++ [[0]])
theorem checksOnce (k : U.Pair once C R) (c : checked files F "wholeVerifyOnce" once.both once.both [0, 1, 5, 6, 999] (·.wholeVerifyOnce (U.consts C.toParams R [] U.head []) (once.consts C.toParams R [] 0 []))) :
    Checks C R files F U "wholeVerifyOnce" false once := fun Q hQ refused digest sig ι short e0 e1 e5 e6 _ => by
  obtain ⟨g, a, t⟩ := base_real (Q := Q) (s := ⟨U.shape, once.shape⟩) (ι := ι) k.1 0
  refine reads (D := ideal C R Q ⟨U.shape, once.shape⟩) basic free_asks (wholeVerifyOnce_natural _ _) c ⟨_, RTree.Holds.bind ?_ a, rfl⟩
  refine ⟨by simp [real, ideal, asks_eq, e1], if sig.length = 2 * C.bytes then 0 else 1, by simp [Sig.f, real, ideal, gives_eq, e1, Use.consts], ?_⟩
  by_cases l : sig.length = 2 * C.bytes
  swap; · rw [if_pos (by simp [l])]; exact ⟨by simp, by simp [l, real]⟩
  rw [if_neg (by simp [l])]
  refine flagged_real e5 (fun c => ⟨by simp, by simp [c, real]⟩) fun r => ?_
  have o := k.1.places
  let κ := ((real C.p (ideal C R Q ⟨U.shape, once.shape⟩) ι).given ((real C.p (ideal C R Q ⟨U.shape, once.shape⟩) ι).tables (U.consts C.toParams R [] U.head []) U.first U.head g)).inp
  have same (i) (hi : i < 10) : κ i = ι i := by simp [κ, Sig.given, lookup_tables, show ¬ U.first ≤ i by omega, show ¬ i = U.head by omega]; rfl
  have base : HasTables C U κ U.first 0 1 C.G := by simpa using (t.given (Q := Q) (s := ⟨U.shape, once.shape⟩) (ι := ι) k.1 [] [] nofun).1
  have := verifyOnce_real (ι := κ) (l := []) (hs' := []) k rfl rfl base nofun (pointOf_eq hQ).symm
    ((same 0 (by decide)).trans e0) ((same 1 (by decide)).trans e1) ((same 6 (by decide)).trans (e6 r)) short
  simp only [eq_true hQ, true_and] at this
  simp only [r, not_false_eq_true, true_and, Bool.false_eq_true, if_false]
  exact this
theorem signsDigests (k : U.Ok C R) (hc : Hashed C h)
    (t : ∃ t, plain.Tree F "wholeSign" t ∧ t.steady ["modulus.inRange", "len", "modulus.inRange", "|"])
    (c : checked files F "wholeSign" U.both U.both ([0, 999] ++ span 400 C.bytes ++ span 500 32) (·.wholeSign (U.consts C.toParams R [] U.head []) h))
    (c' : checked files F "wholeSignClears" U.both U.clean ([0, 999] ++ span 400 C.bytes ++ span 500 32) (·.wholeSign (U.consts C.toParams R [] U.head []) h)) : SignsDigests C R files F U plain h := by
  refine ⟨t, ?_⟩
  intro d lt digest random ι short lr e0 _ ex er good
  suffices h : _ from List.forall_mem_cons.2 ⟨reads basic free_asks (wholeSign_natural _ _) c h, List.forall_mem_singleton.2 (reads basic free_asks (wholeSign_natural _ _) c' h)⟩
  obtain ⟨g, a, tg⟩ := base_real (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) k 1
  have sz := k.2.1
  have left : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "modulus.reduce" [[C.n], (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "curve.leftmost" [ι 0]] = [Exec.bits2int C.toParams digest % C.n] := by
    simp [Sig.f, real, ideal, gives_eq, e0]
  set e := Exec.bits2int C.toParams digest % C.n with he
  have nonce := candidate_real (R := R) (K₁ := U.consts C.toParams R [] U.head []) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).given [(0, [e])]).inp) hc rfl (d := d) (digest := digest) lr rfl
    (fun i hi => by simpa [Sig.given, List.lookup, real, show (400 + i == 0) = false by simp] using ex i hi)
    fun i hi => by simpa [Sig.given, List.lookup, real, show (500 + i == 0) = false by simp] using er i hi
  set ν := candidate C h d digest random
  have base := tg.given (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) k [(0, [ν]), (1, [e]), (2, [((d : C.S) * R).val])] [] (by simp)
  rw [List.append_nil] at base
  obtain ⟨_, H⟩ := k.held (l := []) (hs' := []) (Q := 0) (s := ⟨U.shape, none⟩) one_ne_zero base.1 (by simp) base.2
  obtain ⟨out, s1, s2⟩ := sign_real (key := d) H rfl rfl rfl (Nat.mod_lt _ C.n_prime.pos) ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  rw [he, ZMod.natCast_mod] at s2
  refine ⟨if (0 < d ∧ d < C.n) ∧ digest ≠ [] then out else [[0], [1]], RTree.Holds.bind ?_ a, ?_⟩
  · rw [drawn_real (by simp) ex]
    refine parsed_real k hc lt (fun n => ⟨by simp, by simp [n, real]⟩) fun y => RTree.Holds.bind ?_ (show RTree.Holds _ (Sig.nonce (Sig.given _ [(0, _)]) _ _) _ from left ▸ nonce)
    refine ⟨by simp [real, ideal, asks_eq, e0], if digest = [] then 1 else 0, by simp [Sig.f, real, ideal, gives_eq, e0], ?_⟩
    by_cases z : digest = []
    · rw [if_pos (by simp [z])]; exact ⟨by simp, by simp [z, real]⟩
    rw [if_neg (by simp [z]), if_pos ⟨y, z⟩]
    refine RTree.Holds.needing ?_ (show RTree.Holds _ (Sig.sign (Sig.given _ (_ :: (1, _) :: _)) _) _ from left ▸ s1)
    have e2 : Exec.bits2int C.toParams digest < 2 * C.n := by
      have := (Exec.bits2int_spec C.toParams digest).1; have := C.n_lower; have := C.bits_large
      have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    simp [Sig.f, real, ideal, asks_eq, gives_eq, e0, short, e2, Use.consts, List.length_pos_iff.2 z, Nat.succ_le_iff]
  · split <;> rename_i y
    · exact s2.imp (fun ⟨r, σ, a, b, c, d, e, f⟩ => ⟨r, a, σ, b, ⟨y.1, y.2, ⟨c, d⟩, e⟩, f⟩) fun n => ⟨n.1, fun ⟨r, σ, g⟩ => n.2 ⟨g.2.2.1.1, g.2.2.1.2, r, σ, g.2.2.2⟩⟩
    · exact .inr ⟨rfl, fun ⟨_, _, g⟩ => y ⟨g.1, g.2.1⟩⟩
theorem exchanges (k : U.Ok C R) (hc : Hashed C h) {main out}
    (c : checked files F main U.both out ([6, 999] ++ span 400 C.bytes ++ span 500 32) (·.wholeEcdh (U.consts C.toParams R [] U.head []) h)
      fun t => t.discreet F.layout (span 400 C.bytes ++ span 500 32) ("modulus.inRange" :: decoding ++ ["words.isZero"]) && t.blinded F.layout ⟨.of (span 500 32), 0⟩) : Exchanges C R files F U main out := by
  refine ⟨(steady c).imp fun _ t => ⟨t.1, Bool.and_eq_true _ _ ▸ t.2⟩, fun d lt P hP random ι lr e6 _ ex er => reads basic free_asks (wholeEcdh_natural _ _) c ?_⟩
  simp only [Sig.wholeEcdh]
  rw [drawn_real (by simp) ex]
  by_cases y : 0 < d ∧ d < C.n
  swap; · exact ⟨[[0], [1]], parsed_real k hc lt (fun _ => ⟨by simp, rfl⟩) fun c => absurd c y, by simp [y]⟩
  obtain ⟨b1, b2⟩ := single_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) lt
  obtain ⟨f, f1, f2, f3⟩ := seed_real (Q := 0) (s := ⟨U.shape, none⟩) k lr er
  obtain ⟨v, a, t⟩ := key_comb (Q := 0) (s := ⟨U.shape, none⟩) (l := []) (b := U.head) (hs' := []) k 1 (z := some f) (by simpa using f1) hP e6
  have peer := t.given (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) k [] [] nofun
  rw [List.append_nil] at peer
  obtain ⟨_, H⟩ := k.held (l := []) (hs' := []) (Q := 0) (s := ⟨U.shape, none⟩) (cast_ne f1.1 f1.2) peer.1 (by simp) peer.2
  obtain ⟨z, hz, r⟩ := ecdh_real H hP b1 b2 y.1 y.2
  rw [f2]
  refine ⟨_, parsed_real k hc lt (fun c => absurd y c) fun _ => RTree.Holds.bind ?_ (RTree.Holds.needing (List.forall_mem_singleton.2 f3) a), (if_pos y).mpr ⟨z, hz, rfl⟩⟩
  exact r
theorem exchangesOnce (k : U.Ok C R ∧ U.shape.count = 1) (hc : Hashed C h) {main out}
    (c : checked files F main U.both out ([6, 999] ++ span 400 C.bytes ++ span 500 32) (·.wholeEcdhOnce (U.consts C.toParams R [] U.head []) h false)
      fun t => t.discreet F.layout (span 400 C.bytes ++ span 500 32) ("modulus.inRange" :: decoding ++ ["words.isZero"]) && t.blinded F.layout ⟨.of (span 500 32), 0⟩) : Exchanges C R files F U main out := by
  refine ⟨(steady c).imp fun _ t => ⟨t.1, Bool.and_eq_true _ _ ▸ t.2⟩, fun d lt P hP random ι lr e6 _ ex er => reads basic free_asks (wholeEcdhOnce_natural _ _ _) c ?_⟩
  simp only [Sig.wholeEcdhOnce]
  rw [drawn_real (by simp) ex]
  by_cases y : 0 < d ∧ d < C.n
  swap; · exact ⟨[[0], [1]], parsed_real k.1 hc lt (fun _ => ⟨by simp, rfl⟩) fun c => absurd c y, by simp [y]⟩
  obtain ⟨b1, b2⟩ := single_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) lt
  obtain ⟨z, hz, r⟩ := ecdhOnce_real k hP lr er e6 b1 b2 y.1 y.2
  exact ⟨_, parsed_real k.1 hc lt (fun c => absurd y c) fun _ => r, (if_pos y).mpr ⟨z, hz, rfl⟩⟩
theorem exchangesBytes (k : U.Ok C R ∧ U.shape.count = 1) (hc : Hashed C h)
    (c : checked files F "wholeEcdhBytes" U.both U.both ([6, 999] ++ span 400 C.bytes ++ span 500 32) (·.wholeEcdhOnce (U.consts C.toParams R [] U.head []) h true)
      fun t => t.discreet F.layout (span 400 C.bytes ++ span 500 32) ("modulus.inRange" :: decoding ++ ["words.isZero"]) && t.blinded F.layout ⟨.of (span 500 32), 0⟩) : ExchangesBytes C R files F U := by
  refine ⟨(steady c).imp fun _ t => ⟨t.1, Bool.and_eq_true _ _ ▸ t.2⟩, fun d lt q random ι lr e6 _ ex er => reads basic free_asks (wholeEcdhOnce_natural _ _ _) c ?_⟩
  simp only [Sig.wholeEcdhOnce]
  rw [drawn_real (by simp) ex]
  by_cases y : 0 < d ∧ d < C.n
  swap; · exact ⟨[[0], [1]], parsed_real k.1 hc lt (fun _ => ⟨by simp, rfl⟩) fun c => absurd c y, by simp [y]⟩
  obtain ⟨b1, b2⟩ := single_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) lt
  by_cases hP : pointOf C q ≠ 0
  · obtain ⟨z, hz, r⟩ := ecdhOnce_real k hP lr er (pointOf_spec hP ▸ e6) b1 b2 y.1 y.2
    exact ⟨_, parsed_real k.1 hc lt (fun c => absurd y c) fun _ => r, (if_pos ⟨y, hP⟩).mpr ⟨z, hz, rfl⟩⟩
  obtain ⟨-, -, -, a⟩ := seed_real (Q := 0) (s := ⟨U.shape, none⟩) k.1 lr er
  refine ⟨[[0], [1]], parsed_real k.1 hc lt (fun c => absurd y c) fun _ => RTree.Holds.needing (List.forall_mem_cons.2 ⟨b2, List.forall_mem_singleton.2 a⟩) ?_, (if_neg fun c => hP c.2).mpr rfl⟩
  rw [show Sig.inp _ 6 = _ from e6]
  exact decoded_real k.1.of q (fun _ _ _ i e => absurd (by rw [e, pointOf_eq i.ne_zero]; exact i.ne_zero) hP) fun _ => ⟨by simp, rfl⟩
theorem publishes (k : U.Ok C R) (hc : Hashed C h) {main out}
    (c : checked files F main U.both out (999 :: span 400 C.bytes) (·.wholePublic (U.consts C.toParams R [] U.head []) h) (Tree.discreet F.layout (span 400 C.bytes) (checking ++ ["modulus.inRange", "uint8"]))) : Publishes C R files F U main out := by
  refine ⟨steady c, fun d lt ι _ ex => reads basic free_asks (wholePublic_natural _ _) c ⟨_, ?_, rfl⟩⟩
  obtain ⟨g, a, tg⟩ := base_real (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) k 1
  refine RTree.Holds.bind ?_ a
  rw [drawn_real (by simp) ex]
  refine parsed_real k hc lt (fun n => ⟨by simp, by simp [n, real]⟩) fun y => ?_
  have base := tg.given (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) k [] [] nofun
  rw [List.append_nil] at base
  obtain ⟨_, H⟩ := k.held (l := []) (hs' := []) (Q := 0) (s := ⟨U.shape, none⟩) one_ne_zero base.1 (by simp) base.2
  obtain ⟨b1, b2⟩ := single_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) lt
  rw [if_pos y]
  refine RTree.Holds.bind ?_ (point_real H k.2.2.2.2.1.2 b1 b2 y.1 y.2)
  refine ⟨by simp, 0, ?_, (if_neg (by decide)).mpr ⟨by simp, rfl⟩⟩
  obtain ⟨_, _, i⟩ := exists_isAff (P := (d : C.S) • C.G) (smul_ne_zero ((Curve.natCast_S_ne_zero_iff y.2).2 y.1) C.G_ne_zero)
  simp [Curve.encodeU_of_isAff i, Sig.f, real, ideal, gives_eq]
theorem copies (k : U.Ok C R) (hc : Hashed C h) {main} (c : checked files F main [] [] ([0, 5, 999] ++ span 400 C.bytes ++ span 800 32) (·.copied (U.consts C.toParams R [] U.head []) h)
    (Tree.discreet F.layout (span 400 C.bytes ++ span 800 32) ["", "modulus.inRange"])) : Copies C R files F U h main := by
  refine ⟨steady c, fun d lt refused ι digest further fn e5 ex => reads basic free_asks (copied_natural _ _) c ⟨_, flagged_real e5 (fun r => ⟨by simp, by simp [r, real]⟩) fun r => ?_, rfl⟩⟩
  rw [drawn_real (by simp) (ex r)]
  exact parsed_real k hc lt (fun n => ⟨by simp, by simp [n, real]⟩) fun y => by rw [if_pos ⟨r, y⟩]; exact shown_real k hc lt fn
theorem refusesKey (k : U.Ok C R) (hc : Hashed C h) {main} (c : checked files F main [] [] [5, 6] (·.outside (U.consts C.toParams R [] U.head []) h)) : RefusesKey C R files F U main := by
  refine fun refused ι e5 => reads basic free_asks (outside_natural _ _) c ⟨_, flagged_real e5 (fun _ => ⟨by simp, rfl⟩) fun _ => ?_, rfl⟩
  have z : List.replicate (U.consts C.toParams R [] U.head []).size ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).num 0) = each' (beBytes C.bytes 0) :=
    List.ext_getElem (by simp [each', Use.consts]) fun i _ _ => by simp [each', real, beBytes_zero, zeros]
  rw [z]
  refine parsed_real k hc (by positivity) (fun _ => ?_) fun y => absurd y.1 (lt_irrefl 0)
  exact ⟨by simp, rfl⟩
theorem generates (k : U.Ok C R) (hc : Hashed C h) {mask main} (hm : mask = (0xff >>> UInt8.ofNat (8 * C.bytes - C.bits) : UInt8).toNat)
    (c : checked files F main U.keep U.wiped ([0, 999] ++ U.base ++ span 500 C.bytes ++ span 600 C.bytes ++ span 700 C.bytes ++ span 800 32) (·.generate (U.consts C.toParams R [U.first] U.head [U.head]) h mask 3 500) (Tree.draws 3)) :
    Generates C R files F U h main := by
  refine ⟨steady c, ?_⟩
  intro draw ι digest further fn g e d j hj good bad
  refine reads basic free_asks (generate_natural _ _ _ _ _) c ⟨_, ?_, rfl⟩
  have sz : 0 < C.bytes := by rcases hc with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [show C.bytes = C.toParams.bytes from rfl, c] <;> decide
  have lt (i) : d i < 256 ^ C.bytes := (Nat.mod_lt _ (by positivity)).trans_le (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos C.bits_le)
  have x (i) (hi : i < 3) : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "&" [ι (500 + 100 * i), [mask]] :: ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).drawn (U.consts C.toParams R [U.first] U.head [U.head]) (500 + 100 * i)).drop 1 =
      each' (beBytes C.bytes (d i)) := by
    obtain ⟨l, g⟩ := e i hi
    rw [drawn_real l g]
    simp only [d]
    obtain ⟨b, u, w⟩ := List.exists_cons_of_length_pos (show 0 < (draw i).length by omega)
    rw [w] at l g ⊢
    have g0 := g 0 (by simp)
    have back (b' : UInt8) : beBytes C.bytes (beNat (b' :: u)) = b' :: u := l ▸ beBytes_beNat (b' :: u)
    rw [← masked (hc.imp And.left And.left) b (by simpa using l), back]
    simp [Sig.f, real, ideal, gives_eq, each', hm, show ι (500 + 100 * i) = _ from g0]
  obtain ⟨_, H⟩ := k.held (l := [U.first]) (hs' := [U.head]) (Q := 0) (s := ⟨U.shape, none⟩) one_ne_zero g.1 (by simp) g.2
  have turn (i) (hi : i < 3) {n r} (hn : ¬ (0 < d i ∧ d i < C.n) → ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).generate (U.consts C.toParams R [U.first] U.head [U.head]) h mask n (500 + 100 * (i + 1))).Holds (ideal C R 0 ⟨U.shape, none⟩) r)
      (hy : 0 < d i ∧ d i < C.n → r = stored C R h digest further (d i) ++ [1 + 2 * C.bytes] :: (C.encodeU ((d i : C.S) • C.G)).map ([·.toNat])) : ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).generate (U.consts C.toParams R [U.first] U.head [U.head]) h mask (n + 1) (500 + 100 * i)).Holds (ideal C R 0 ⟨U.shape, none⟩) r := by
    simp only [Sig.generate]
    rw [show (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "&" [Sig.inp _ _, Sig.num _ _] :: _ = _ from x i hi]
    obtain ⟨b1, b2⟩ := single_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) (lt i)
    refine RTree.Holds.needing (lengths_real H.lengths) <| parsed_real k hc (lt i) hn fun y => RTree.Holds.bind ?_ (point_real H k.2.2.2.2.1.2 b1 b2 y.1 y.2)
    refine ⟨by simp, 0, ?_, (if_neg (by decide)).mpr (hy y ▸ (shown_real k hc (lt i) fn).then (· ++ _))⟩
    obtain ⟨_, _, a⟩ := exists_isAff (P := (d i : C.S) • C.G) (smul_ne_zero ((Curve.natCast_S_ne_zero_iff y.2).2 y.1) C.G_ne_zero)
    simp [Curve.encodeU_of_isAff a, Sig.f, real, ideal, gives_eq]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact turn 0 hj (absurd good) fun _ => rfl
  · exact turn 0 (by decide) (fun _ => turn 1 hj (absurd good) fun _ => rfl) fun y => absurd y (bad 0 (by decide))
  · exact turn 0 (by decide) (fun _ => turn 1 (by decide) (fun _ => turn 2 hj (absurd good) fun _ => rfl) fun y => absurd y (bad 1 (by decide))) fun y => absurd y (bad 0 (by decide))
theorem refuses (c : checked files F "others" [] [] [0, 1, 5, 6] (·.others)) : Refuses C R files F U :=
  fun _ => reads basic free_asks others_natural c ⟨_, ⟨by simp, rfl⟩, rfl⟩

theorem stays (a : ∃ t, files.Tree F "signClears" t ∧ t.keeps F.layout (outside 0 U.size U.wiped)) (b : ∃ t, files.Tree F "ecdhKept" t ∧ t.keeps F.layout (outside 0 U.size U.wiped))
    (c : ∃ t, files.Tree F "ecdhOnce" t ∧ t.keeps F.layout (outside 0 once.size once.wiped)) (d : ∃ t, files.Tree F "point" t ∧ t.keeps F.layout (outside 0 U.size U.wiped))
    (j : ∃ t, files.Tree F "generate" t ∧ t.keeps F.layout (outside 0 U.size U.wiped)) (j' : ∃ t, files.Tree F "generateReplaced" t ∧ t.keeps F.layout (outside 0 U.size U.wiped))
    (l : ∃ t, files.Tree F "signFixedClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean)) (l' : ∃ t, files.Tree F "signerClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean))
    (e : ∃ t, { files with whole := true }.Tree F "wholeSignClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean))
    (f : ∃ t, { files with whole := true }.Tree F "wholeEcdhClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean))
    (g : ∃ t, { files with whole := true }.Tree F "wholeEcdhOnceClears" t ∧ t.keeps F.layout (outside once.room once.size once.clean))
    (i : ∃ t, { files with whole := true }.Tree F "wholePublicClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean))
    (o : ∃ t, { files with whole := true }.Tree F "wholePointClears" t ∧ t.keeps F.layout (outside U.room U.size U.clean)) : Stays files F U once := by
  simp only [Stays, List.forall_mem_cons]; exact ⟨⟨a, b, c, d, j, j', nofun⟩, ⟨l, l', nofun⟩, e, f, g, i, o, nofun⟩

theorem spares (a : ∃ t, files.Tree F "wholeSign" t ∧ t.spares U.room (.of (span 400 200))) (b : ∃ t, files.Tree F "wholePublic" t ∧ t.spares U.room (.of (span 400 100)))
    (e : ∃ t, files.Tree F "wholePoint" t ∧ t.spares U.room (.of (span 400 100)))
    (c : ∃ t, files.Tree F "wholeEcdh" t ∧ t.spares U.room (.of (span 400 100))) (d : ∃ t, files.Tree F "wholeEcdhOnce" t ∧ t.spares once.room (.of (span 400 100)))
    (f : ∃ t, files.Tree F "wholeEcdhBytes" t ∧ t.spares once.room (.of (span 400 100))) :
    Spares files F U once := by
  simp only [Spares, List.forall_mem_cons]; exact ⟨a, b, e, c, d, f, nofun⟩

end NistP.GoSmall.Trace
