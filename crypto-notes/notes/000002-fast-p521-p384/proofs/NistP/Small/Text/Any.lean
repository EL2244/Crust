import NistP.Small.Text.Kernel
import NistP.Small.Check.Any
/-! # The functions of fastp.h over the assembly, for all values of cpu and all lengths (statement and soundness of the check) -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open Isa.Sym (Trie SV)
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p} {F : Calls}

/-- The digest with z zeros before it -/
def padded (ι : ℕ → List ℕ) (z : ℕ) (i : ℕ) : List ℕ := if i = 2 then .replicate z 0 ++ ι 2 else ι i

/-- As AnswersWith, for the driver `anyCaller`: whatever the word for cpu is, and for all lengths n that are short (below a scalar and not shifted), or for all others.
A short digest lies at the start of its array, and with zeros before it in the words for the shim. -/
def AnyWith (Y : Outside) (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a : ℕ) (short : Bool) : Prop :=
  ∀ n, (a ∈ [2, 3, 4] → if short then n < D.form.size ∧ n ≤ unshifted D else D.form.size ≤ n) →
  ∀ ι d k h x y r s valid, Strings C D.consts ι (min n D.form.size) d k h x y r s valid a →
    let u := anyEntry D a (stated D a short)
    ∀ m args w, P.Loaded m → Sym.Ins m u.objs u.params args w → (u.params.zip args).Pairwise (PairOk u) → (w.getD (moreAt D a + 1) 0).toNat = n →
      (∀ g ∈ givenOver D a (stated D a short), g.Holds (Seam.flat X D.form.limbs) (padded ι (stated D a short - min n D.form.size)) w) →
      (short → ∀ g ∈ Dump.bytesGiven (moreAt D a + 2) 2 n, g.Holds X ι w) →
      ∃ o out, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s valid a out

/-- The same, where the functions outside the text do what the assembly does. -/
def AnswersAny (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (a : ℕ) (short : Bool) : Prop :=
  ∀ Y f J control, Obeys Y C D R X f → Leaves Y D J control → AnyWith Y C D X P a short

omit rt in
theorem strip_map {α β} (f : α → β) : ∀ m l, strip m (l.map f) = (strip m l).map f
  | true :: m, _ :: l => strip_map f m l
  | false :: m, a :: l => congrArg (f a :: ·) (strip_map f m l)
  | [], _ | true :: _, [] | false :: _, [] => by simp [strip]

omit rt in
theorem strip_all {ok} {v : SV → W} (k : ∀ t b, ok t b = true → (v t ≠ 0 ↔ b = true)) : ∀ {m ts π} {E : List W}, marked ok m ts π = true → E.take π.length = ts.map v →
    (strip m E).drop (strip m π).length = E.drop π.length ∧ ((∀ y ∈ (strip m E).zip (strip m π), (y.1 ≠ 0 ↔ y.2 = true)) → ∀ y ∈ E.zip π, (y.1 ≠ 0 ↔ y.2 = true))
  | [], [], [], _, _, _ => by simp [strip]
  | c :: m, t :: ts, b :: π, e :: E, h, q => by
    simp only [marked, Bool.and_eq_true] at h
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at q
    obtain ⟨r1, r2⟩ := strip_all k h.2 q.2
    cases c
    · exact ⟨r1, fun z => List.forall_mem_cons.2 ⟨z _ (.head _), r2 fun y hy => z y (.tail _ hy)⟩⟩
    · exact ⟨r1, fun z => List.forall_mem_cons.2 ⟨q.1 ▸ k t b (by simpa using h.1), r2 z⟩⟩

omit rt in
theorem marked_none {ok ok'} : ∀ {m ts π}, m.any id = false → marked ok m ts π = true → marked ok' m ts π = true
  | [], [], [], _, _ => rfl
  | false :: m, _ :: _, _ :: _, z, h => by simp only [marked, Bool.not_false, Bool.true_or, Bool.true_and] at h ⊢; exact marked_none (by simpa using z) h

omit rt in
theorem lengthTest_sound {σ : ℕ → W} {i size bits short t b} (s : size ≤ 72) (e : bits < 2 ^ 64) (h : if short = true then (σ i).toNat < size ∧ (σ i).toNat ≤ bits / 8 else size ≤ (σ i).toNat)
    (c : lengthTest i size bits short t b = true) : den σ t ≠ 0 ↔ b = true := by
  have lt := (σ i).isLt
  have m1 : size % 2 ^ 64 = size := Nat.mod_eq_of_lt (by omega)
  have m2 : bits % 2 ^ 64 = bits := Nat.mod_eq_of_lt e
  cases short <;> simp only [lengthTest, Bool.false_eq_true, if_false, if_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c h
  · obtain ⟨rfl, rfl⟩ := c
    simp [den, Isa.Op.eval, W.ofBool, catEval, catNat, Atom.eval, m1, Nat.mod_eq_of_lt lt]; omega
  · have m3 : (σ i).toNat % 128 = (σ i).toNat := Nat.mod_eq_of_lt (by omega)
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [den, Isa.Op.eval, W.ofBool, catEval, catNat, Atom.eval, m1, m3, Nat.mod_eq_of_lt lt]; omega
    · simp [den, Isa.Op.eval, W.ofBool, catEval, catNat, Atom.eval, m3]; omega

omit rt in
theorem bits2int_zeros {h : Bytes} {z} (l : 8 * (z + h.length) ≤ C.bits ∨ z = 0) : Exec.bits2int C.toParams (.replicate z 0 ++ h) = Exec.bits2int C.toParams h := by
  rcases l with l | rfl; swap; · rfl
  have e : ∀ z, beNat (.replicate z 0) = 0 := fun z => by
    induction z with
    | zero => rfl
    | succ z ih => rw [List.replicate_succ', beNat_append, ih]; rfl
  rw [(Exec.bits2int_spec _ _).2, (Exec.bits2int_spec _ _).2, beNat_append, e, List.length_append, List.length_replicate,
    show 8 * (z + h.length) - C.bits = 0 by omega, show 8 * h.length - C.bits = 0 by omega]
  simp

omit rt in
theorem Answer.zeros {d k h x y r s : Bytes} {valid a out z} (l : 8 * (z + h.length) ≤ C.bits ∨ z = 0) : Answer C d k (.replicate z 0 ++ h) x y r s valid a out ↔ Answer C d k h x y r s valid a out := by
  have e := bits2int_zeros l
  generalize (.replicate z 0 ++ h : Bytes) = h' at e ⊢
  have v (P) : Small.Valid C P h' r s = Small.Valid C P h r s := by rw [Small.Valid, Small.Valid, e]
  have w : (∃ P, Names C x y P ∧ Small.Valid C P h' r s) = ∃ P, Names C x y P ∧ Small.Valid C P h r s := congrArg Exists (funext fun P => congrArg (_ ∧ ·) (v P))
  unfold Answer; rw [e, w]

omit rt in
theorem Strings.padded {K ι n d k h x y r s valid a z N} (I : Strings C K ι n d k h x y r s valid a) (e : a ∈ [2, 3, 4] → z + n = N) : Strings C K (padded ι z) N d k (.replicate z 0 ++ h) x y r s valid a := by
  have o (i) (hi : i ≠ 2) : Text.padded ι z i = ι i := if_neg hi
  have pub {b P} (hb : 3 ≤ b) : HasPublic C K ι b P → HasPublic C K (Text.padded ι z) b P := fun ⟨t, a, c⟩ => ⟨t, a, fun m hm => by
    simp only; rw [o _ (by omega), o _ (by omega)]; exact c m hm⟩
  have comb {ι ι' : ℕ → List ℕ} (o : ∀ i, 12 ≤ i → ι' i = ι i) {j} {P : C.Point} : HasComb K j ι P → HasComb K j ι' P := fun ⟨F, t, a, b, c⟩ => ⟨F, t, a, b, by
    have d (n) : Describes n ι' t ↔ Describes n ι t := forall₂_congr fun m _ => by rw [o _ (by omega), o _ (by omega)]
    simpa only [d, Paired, o 12 (by decide), o 24 (by decide), o 25 (by decide), o 26 (by decide), o 27 (by decide), Nat.reduceAdd] using c⟩
  refine ⟨?_, ?_, fun c => ⟨?_, ?_⟩, ?_, ?_, ?_, fun c => comb (fun i _ => o i (by omega)) (I.secret c), fun c => pub (by decide) (I.public' c), fun c z => (I.key c z).imp fun _ q => ⟨q.1, pub (by decide) q.2⟩, 
    fun c z => (I.peer c z).imp fun _ q => ⟨q.1, comb (fun i _ => by simp only [laid, o i (by omega)]) q.2⟩, ?_⟩
  · simpa only [o 0 (by decide)] using I.scalar
  · simpa only [o 1 (by decide)] using I.nonce
  · simp [Text.padded, (I.digest c).1, values]
  · simp [(I.digest c).2, e c]
  · simpa only [o 3 (by decide), o 4 (by decide)] using I.point
  · simpa only [o 5 (by decide), o 6 (by decide)] using I.signature
  · simpa only [o 7 (by decide)] using I.bound
  · simpa only [o 5 (by decide)] using I.seed

def anyReady (D : Dump) (P : Program) (K : Key) (r a n : ℕ) (short : Bool) : Bool := overReady D P K r a n n && stated D a short = n && D.form.size ≤ 72 && D.form.bits < 2 ^ 64

/-- STATUS: if the checks on paths pass, a function of fastp.h over the assembly answers as the specification says, for all values of cpu and lengths that its driver admits. -/
theorem any_covered {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le a short n r A} {K : Key} {means inl laws known fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (E : Trees (K.consts false) A a n fine early late) (h : anyReady D P K r a n short = true)
    (c : Together inl P rules (taken a (jobs.map (·.sum) ++ outsides D n r)) (anyEntry D a n) (context A le means laws (keyed (infos D n r)) known) (givenOver D a n)
      (anyAims a short late.paths (overAims a (outBytes D.form.size a) fine early late)) (anyWays D a short late.paths)) : AnswersAny C D R X P a short := by
  simp only [anyReady, overReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, k⟩, -⟩, size⟩, low⟩, out⟩, hn⟩, s72⟩, b64⟩ := h
  subst k
  rw [← D.consts_key] at S E
  obtain ⟨more, mo, ws, _, c, q⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro Y f J control O Lv l hlen ι d k h x y r s valid St u m args v ld I pw len giv _
  simp only [u, hn] at I pw giv ⊢
  have bits : D.form.bits = C.bits := (ok.of false).bits
  have z : 8 * (n - min l D.form.size + h.length) ≤ C.bits ∨ n - min l D.form.size = 0 := by
    by_cases g : a ∈ [2, 3, 4]
    · have := hlen g
      rw [(St.digest g).2, ← hn, ← bits]
      cases short <;> simp only [stated, g, if_true, unshifted, Bool.false_eq_true, if_false] at this ⊢ <;> omega
    · simp [← hn, stated, g]
  replace St := Strings.padded St (z := n - min l D.form.size) (N := n) fun g => by
    have := hlen g
    rw [← hn]
    cases short <;> simp only [stated, g, if_true, Bool.false_eq_true, if_false] at this ⊢ <;> omega
  obtain ⟨F, t, G, GT, GA, hs, op⟩ := world' size hr.symm U wf (List.all_eq_true.1 out) O Lv
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D n _)) S rfl hl G (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, hm, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O _ hm).2 x).1, ((O _ hm).2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G) mo
  simp only [anyWays, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at q
  choose! W m1 m2 using q
  rw [treeFor_paths] at m1 m2 c
  have g (π) (hπ) := ((c _ (m1 π hπ)).1.good (F := F) (Y := Y) t rules_ok fun u hu => hs u (List.mem_filter.1 hu).1)
  let mask (π) := (lengthTests a short π).map (·.2)
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := over_paths ok ha St V giv (σ := fun π => (W π).at F v) (rev := fun π => (W π).rev) (outs := fun π => strip (mask π) (W π).outs) (base := fun π => (W π).base)
    fun π hπ => ⟨(g π hπ).sats v, Fn.nodes_in F (W π).fn v, by have := (c _ (m1 π hπ)).2; rwa [anyAims, (m2 π hπ).1.1.1.1] at this⟩
  obtain ⟨⟨⟨⟨-, e1⟩, e2⟩, e3⟩, e4⟩ := m2 π hπ
  have known : ∃ ok, marked ok (mask π) (W π).tests (W π).π = true ∧ ∀ t b, ok t b = true → (den ((W π).at F v) t ≠ 0 ↔ b = true) := by
    by_cases p : a ∈ [2, 3, 4]
    · exact ⟨_, e4, fun t b => lengthTest_sound s72 b64 (by rw [show (W π).at F v _ = _ from Fn.nodes_in F (W π).fn v _ e2, len]; exact hlen p)⟩
    · exact ⟨fun _ _ => false, marked_none (by simpa only [p, decide_false, Bool.false_or, Bool.false_eq_true, false_or, Bool.or_eq_true, Bool.not_eq_true'] using e3) e4, nofun⟩
  obtain ⟨ok', k1, k2⟩ := known
  obtain ⟨r1, r2⟩ := strip_all k2 k1 ((g π hπ).tests.2 v)
  have ev : Fn.eval F { (W π).fn with outs := strip (mask π) (W π).outs } v = strip (mask π) ((W π).fn.eval F v) := (strip_map _ _ _).symm
  rw [e1] at r1 r2
  obtain ⟨res, s, call⟩ := conclude' (g := { (W π).fn with outs := strip (mask π) (W π).outs }) lt (fun z => by rw [ev] at z ⊢; exact r1 ▸ (g π hπ).follows m args v ld I pw (r2 z)) oc s1 s2
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, (Answer.zeros z).1 ans⟩

end NistP.Small.Text
