import NistP.Small.Extra.PlainCalls
import NistP.Small.Extra.Claims
import NistP.Small.Check.ExtraPlainClaims
/-! # verify_multiples, verify_even and check_claim over the portable machine (statements, and soundness of the check) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect
open NistP.SmallBase.Trace (Atoms Sig Poly DT)
open NistP.SmallBase.Words.Modulus (Gives)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- With c multiples and a digest of n bytes, the status is 0 exactly for valid signatures. -/
def VerifiesPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (c n : ℕ) : Prop :=
  ∀ ι m h r s, m.length = c → Given C D.consts ι 11 n m h r s → AnswersPlain C X P (multiplesForm D c n) (plainGiven D (multiplesGiven D c n)) ι (· = [[if Accepts C 11 m h r s then 0 else 1]])

/-- verify_even (12) and check_claim (13): if shorten ends, the status is 0 exactly for valid signatures and true claims. -/
def DecidesPlain (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι m h r s, Given C D.consts ι a n m h r s → ∀ Y g, Shortens C R X P Y (3 * D.consts.across) g → ∀ mem args w, P.Loaded mem → Sym.Ins mem (claimForm D a n).entry.objs (claimForm D a n).entry.params args w →
    ((claimForm D a n).entry.params.zip args).Pairwise (PairOk (claimForm D a n).entry) → (∀ e ∈ plainGiven D (claimGiven D a n), e.Holds X ι w) →
    ∃ o, Edge.Call P Y (claimForm D a n).entry.name args mem ((claimForm D a n).entry.Gives mem args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant 0) [[if Accepts C a m h r s then 0 else 1]]

/-- The checks pass on the paths l, with unknowns of their own. -/
def Share (P : Program) (sums : List Sum) (u : Sum) (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (given : List Small.Given) (D : Dump) (E : Trees) (l : List (List Bool)) : Prop :=
  ∃ A : Atoms, A.ordered = true ∧ ∃ late, E.bt A false = late ∧ Covered inl P rules sums u l (context A le means (numbered []) .nil (numbered [])) given (plainAims 0 D.form.size (D.constant 4) [] late late)

theorem in_groups {R : C.S} {P Y F T lanes le means inl sums} {E : Trees} {u : Sum} {given ι Q} {groups : List (List (List Bool))} (same : ∀ A, E.bt A true = E.bt A false) (M : Sym.Means F T)
    (L : Lawful T lanes means inl (numbered [])) (hl : le = X.le) (hb : ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (hs : ∀ v ∈ sums, v.Holds P Y F) (all : (paths (E.tree false unit)).all groups.flatten.contains = true) (v : ∀ l ∈ groups, Share P sums u le means inl given D E l) (H : Decided E C D R ι 0 [] Q)
    {mem args w} (ld : P.Loaded mem) (In : Sym.Ins mem u.objs u.params args w) (pw : (u.params.zip args).Pairwise (PairOk u)) (giv : ∀ e ∈ given, e.Holds X ι w) :
    ∃ o out, Edge.Call P Y u.name args mem (u.Gives mem args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant 0) out ∧ Q out := by
  simp only [List.all_eq_true, List.contains_iff_mem, List.mem_flatten] at all
  choose! l hl' hπ using all
  haveI : Nonempty Atoms := ⟨{}⟩
  haveI : Nonempty BT := ⟨E.bt {} false⟩
  choose! A S late e more mo k using v
  simp only [Reached] at k
  choose! outs b e1 e2 using fun π q => k (l π) (hl' π q) π (hπ π q)
  obtain ⟨π, hπ, lt, ks, o', oc, s1, s2, ans⟩ := plain_paths H (by simp) (A := fun π => A (l π))
    (fun π q => (L.valid (D := D) (R := R) (runs := .nil) (⟨S _ (hl' π q), [], rfl, nofun⟩ : Stocked D.consts _ _) rfl hl M.2 hb (by simp)).also (L.inlines M.2) (mo _ (hl' π q))) giv
    (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn w) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) w, by rw [same, e _ (hl' π hπ)]; exact e2 π hπ⟩
  obtain ⟨res, z, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows M.1 rules_ok hs mem args w ld In pw) oc s1 s2
  exact ⟨res, o', call, z, ans⟩

omit rt in
theorem _root_.NistP.Small.Text.Units.both {P T more a b} (h : Units P T a) (k : Units P (T ++ more) b) : Units P (T ++ more) (a ++ b) :=
  ⟨k.1, fun F M Y j hj => (List.mem_append.1 hj).elim (h.2 F ⟨M.1, fun i g e => M.2 i g (by
    have lt : i < T.length := by by_contra c; simp [fnAt, List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [fnAt, List.getElem?_append_left lt])⟩ Y j) (k.2 F M Y j)⟩

omit rt in
theorem Given.apart {K : Consts} {ι a n m h r s} (b) (I : Given C K ι a n m h r s) : Given C { K with apart := b } ι a n m h r s := ⟨I.1, I.2, I.3, I.4, I.5, I.6⟩

section
variable {R : ℕ} (ok : D.Ok C R) (far : (D.consts true).Far C) (bits : C.bits = 384 ∨ C.bits = 521) (root : Rooted C) {P T jobs le} {lanes : List (ℕ × ℕ × List Lane)} {K : Key} {means inl} {groups : List (List (List Bool))} (hl : le = X.le)
  (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs)
include ok far bits root hl hb U

/-- STATUS: if the checks pass on groups of paths that cover all, verify_multiples over the portable machine answers as the specification says. -/
theorem verifies_plain {c n} (L : Lawful T lanes means inl (numbered []))
    (h : (decide (D.key = K) && (D.comb 0).shape.count < 50 && (paths ((multiplesTrees (K.consts true) c n).tree false unit)).all groups.flatten.contains) = true)
    (v : ∀ l ∈ groups, Share P (jobs.map (·.sum)) (multiplesForm D c n).entry le means inl (plainGiven D (multiplesGiven D c n)) D (multiplesTrees (K.consts true) c n) l) : VerifiesPlain C D X P c n := by
  intro ι m h' r s l I Y mem args w ld In pw giv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, few⟩, all⟩ := h
  rw [← D.consts_key] at all v
  subst l
  obtain ⟨F, t, G, hs⟩ := U.world
  obtain ⟨o, out, call, z, rfl⟩ := in_groups (fun _ => rfl) ⟨t, G⟩ L hl (hb F G) (hs Y) all v
    (fun ι' q => .inl ⟨_, verifying_real (ok.of true) far bits root (ok.writable 2 (by decide)) (a := 11) (by decide) ((I.congr few q).apart true), rfl⟩) ld In pw giv
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨_, e ▸ z, rfl⟩, r⟩

/-- The same for verify_even and check_claim, if shorten ends (SettledPlain.lean: it does). -/
theorem decides_plain {a n r} (hr : T.length = r) (L : Lawful T (lanes ++ [(shortAt r, 36, [shortLane C.n])]) means inl (numbered []))
    (h : (decide (D.key = K) && (D.comb 0).shape.count < 50 && a ∈ [12, 13] && (paths ((claimTrees (K.consts true) (C.gx, C.gy) a n).tree false unit)).all groups.flatten.contains) = true)
    (v : ∀ l ∈ groups, Share P (shortSum (3 * D.consts.across) (shortAt r) :: jobs.map (·.sum)) (claimForm D a n).entry le means inl (plainGiven D (claimGiven D a n)) D (claimTrees (K.consts true) (C.gx, C.gy) a n) l) :
    DecidesPlain C D R X P a n := by
  intro ι m h' r' s I Y g sh mem args w ld In pw giv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, few⟩, ha⟩, all⟩ := h
  rw [← D.consts_key] at all v
  subst hr
  have M := Sym.Means.of (close_implements ⟨fun _ => g, fun _ _ => True⟩ _ U.1)
  have short : (total (close ⟨fun _ => g, fun _ _ => True⟩ 0 T)).fn (shortAt T.length) = g := funext fun x => by
    show (close _ 0 _).fn _ x = _
    rw [(close_open _ _ _ fun g' k => ?_).1]
    rw [List.getElem?_eq_none (by unfold shortAt; omega)] at k; cases k
  generalize total _ = F at M short
  obtain ⟨o, out, call, z, rfl⟩ := in_groups (Q := (· = [[if Accepts C a m h' r' s then 0 else 1]])) (fun _ => rfl) M L hl (List.forall_mem_append.2 ⟨hb F M.2, List.forall_mem_singleton.2 (by rw [short]; exact sh.2)⟩)
    (List.forall_mem_cons.2 ⟨fun m args x a b c _ => short ▸ sh.1 m args x a b c nofun, fun u hu => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu; exact U.2 F M Y j hj⟩) all v
    (fun ι' q => .inl ⟨_, by
      have := verifying_real (ok.of true) far bits root (ok.writable 2 (by decide)) (a := a) (by simp at ha ⊢; omega) ((I.congr few q).apart true)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact this, rfl⟩) ld In pw giv
  exact ⟨o, call, z⟩
end

section
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts)

omit rt in
theorem spelling_map (H : SmallBase.Trace.SigHom S T φ g) (n) : ∀ l out, (spelling S K n l out).map g = spelling T K n l (out.map g)
  | [], _ => by simp [spelling, SmallBase.Trace.RTree.map, H.num]
  | j :: l, out => point_map K H (zeros_map H _) fun t => by
    have w := with_hom H ((0, power S K (place K.bits n j)) :: t) H.inp
    have p : g (power S K (place K.bits n j)) = power T K (place K.bits n j) := by simp [power, f_map H, H.num, Function.comp_def]
    have a (d : δ) := natural K 20 (S := { with' S ((0, power S K (place K.bits n j)) :: t) with call := fun g i a => if g = "load" then d else S.call g i a })
      (T := { with' T (pairs g ((0, power S K (place K.bits n j)) :: t)) with call := fun e i a => if e = "load" then g d else T.call e i a }) ⟨w.toHom, w.cast, w.get, fun e i a => by dsimp only; split; exacts [rfl, H.call ..], w.num, w.inp⟩
    simp only [program, pairs, List.map_cons, p] at a
    have b := a (S.num (2 ^ place K.bits n j))
    rw [H.num] at b
    simp only [pairs, ← b, SmallBase.Trace.RTree.map, needs_map, vals_map, nth_map H, zeros_map H, spelling_map H n l, List.map_append, List.map_tail]

omit rt in
theorem times_loading (S : Sig α δ) {d} (e : load S K 0 = d) : times { S with call := fun g i a => if g = "load" then d else S.call g i a } K 2 true = times S K 2 true := e ▸ rfl

theorem spelling_real {R : C.S} {ι n} : ∀ l out, (∀ j ∈ l, 2 ^ place K.bits n j < 256 ^ K.size) → spelling (SmallBase.Trace.real C.p (ideal C R) ι) K n l out = multiples (SmallBase.Trace.real C.p (ideal C R) ι) K n l out
  | [], _, _ => rfl
  | j :: l, out, lt => by
    simp only [spelling, multiples]
    congr 1; funext t
    rw [spelling_real l _ fun i hi => lt i (.tail _ hi)]
    have pw : power (SmallBase.Trace.real C.p (ideal C R) ι) K (place K.bits n j) = values (beBytes K.size (2 ^ place K.bits n j)) := by
      show List.flatten _ = _
      simp only [num_real, beBytes_values, shown, values]
      generalize beBytes _ _ = L; induction L <;> simp [*]
    have e := load_real (C := C) (R := R) (K := K) (ι := laid ((0, power (SmallBase.Trace.real C.p (ideal C R) ι) K (place K.bits n j)) :: t) ι) (h := 0) pw (by simp)
    rw [beNat_beBytes (lt j (.head _))] at e
    exact congrArg (fun z => SmallBase.Trace.RTree.fork (needs z) (nth (SmallBase.Trace.real C.p (ideal C R) ι) (vals z) 0) (zeros (SmallBase.Trace.real C.p (ideal C R) ι) (2 * K.size * n)) (multiples (SmallBase.Trace.real C.p (ideal C R) ι) K n l (out ++ (vals z).tail))) (times_loading K (with' (SmallBase.Trace.real C.p (ideal C R) ι) _) e)
end

def spelt (K : Consts) (n : ℕ) : Trees := ⟨fun _ => fun S => spelling S K n (List.range' 1 (n - 1)) ([3, 4].flatMap fun h => (List.range K.size).map (S.call "items" · [S.inp h])),
  fun _ => fun H => by rw [spelling_map K H]; simp [H.call, H.inp, Function.comp_def], rfl, fun _ _ => rfl⟩

/-- STATUS: if the checks on paths pass, multiples over the portable machine answers as the specification says. -/
theorem multiples_plain {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le} {A : Atoms} {K : Key} {means inl laws late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    {n} {G : Form} (e : (spelt (K.consts true) n).bt A false = late) (h : (decide (D.key = K) && fits C 10 n && G.bytes == outBytes C.bytes 10 n) = true)
    (c : Covered inl P rules (taken false (jobs.map (·.sum))) G.entry late.paths (context A le means laws .nil (numbered [])) (given D 10 n) (plainAims G.bytes D.form.size (D.constant 4) [] late late)) :
    CalledPlain C D X P G 10 n := fun ι d k h' x y r I => by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, f⟩, b⟩ := h
  rw [← D.consts_key] at e
  have small : ∀ j ∈ List.range' 1 (n - 1), 2 ^ place (D.consts true).bits n j < 256 ^ (D.consts true).size := by
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at f
    have := f.2.resolve_left (not_not.2 rfl)
    rw [(ok.of true).bits, (ok.of true).size]; exact fun j hj => (this.2 j hj).trans this.1.2
  exact plain_covered hl hb U L S ⟨e, e⟩ rfl c (b ▸ fun ι' q => ((decided ok true f I ι' q).imp_left fun ⟨o, t, a⟩ => ⟨o, (congrArg (SmallBase.Trace.RTree.Holds _ · o) (spelling_real _ _ _ small)).mpr t, a⟩).imp_right fun ⟨_, _, _, m, _⟩ => nomatch m)

/-- The state after ON_CURVE on constants (a search); a: the first of our units -/
def hidingsPlain (mul get a L n : ℕ) (_ : ℕ → Option ℕ) (body : Array (ℕ × Isa.Stmt)) : Array Plot.Claim := Id.run do
  let mut fixed : Std.HashSet ℕ := {}
  let mut muls : Array ℕ := #[]
  for (i, s) in body do
    if s.atoms.all (fun | .n j => fixed.contains j | _ => true) then
      for j in [0:s.width] do fixed := fixed.insert (i + j)
      if let .app f .. := s then
        if f == mul then muls := muls.push i
        if f == get && muls.size ≥ n then return #[4, 5].map fun j => let e := Plot.nodes' muls[muls.size + j - 8]! L; ⟨.call (a + j) none, e, e⟩
    else muls := #[]
  return #[]
/-- Part j of k -/
def portion {α} (l : List α) (k j : ℕ) : List α := (l.drop (j * l.length / k)).take ((j + 1) * l.length / k - j * l.length / k)
/-- What the checks are given, found on a sample (a search) -/
def verifySurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (sums : List Sum) (D : Dump) (P : Program) (G : Form) (E : Trees) (given : List Small.Given) (l : List (List Bool)) : Stocks :=
  Text.survey [.mk hunt (context {} le means .nil .nil .nil) (·.ok inl 4 means) given (pathEnv P rules sums G.entry) G.entry
    fun look S => let t := BT.of look (E.tree false (lift (cap S))); (l, plainAims 0 D.form.size (D.constant 4) [] t t)]

end NistP.Small.Extra
