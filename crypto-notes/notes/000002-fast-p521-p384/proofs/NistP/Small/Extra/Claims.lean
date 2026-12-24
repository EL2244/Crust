import NistP.Small.Extra.Multiples
import NistP.Small.Extra.ClaimUnits
/-! # verify_even and check_claim over the assembly (statements, and soundness of the check) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect
open NistP.SmallBase.Trace (Atoms)
open NistP.SmallBase.Words.Modulus (Gives)
set_option exponentiation.threshold 700
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- What is assumed of the function shorten of the text: on any two arrays it ends, writes these alone, and leaves in them g of what they held.  Of g nothing is asked: the ideal's short names it. -/
def Shortens (C : Curve) (R : C.S) (X : Format C.p) (P : Program) (Y : Outside) (h : ℕ) (g : List W → List W) : Prop :=
  (shortSum h 0).Holds P Y ⟨fun _ => g, fun _ _ => True⟩ ∧ Small.Means X (ideal C R) g 36 [shortLane C.n]

/-- As Answers, if shorten does so -/
def AnswersIf (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (F : Form) (given : List Small.Given) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∀ Y f J control g, Obeying F.runs Y C D R X f J control → Shortens C R (Seam.flat X D.form.limbs) P Y (3 * D.consts.across) g →
    ∀ m args w, P.Loaded m → Sym.Ins m F.entry.objs F.entry.params args w → (F.entry.params.zip args).Pairwise (PairOk F.entry) → (∀ e ∈ given, e.Holds (Seam.flat X D.form.limbs) ι w) →
    ∃ o out, Edge.Call P Y F.entry.name args m (F.entry.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant F.bytes) out ∧ Q out

/-- verify_even (12) and check_claim (13): the status is 0 exactly for valid signatures and true claims. -/
def Decides (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι m h r s, Given C D.consts ι a n m h r s → AnswersIf C D R X P (claimForm D a n) (claimGiven D a n) ι (· = [[if Accepts C a m h r s then 0 else 1]])

def claimTrees (K : Consts) (gen : ℕ × ℕ) (a n : ℕ) : Trees := ⟨fun _ => fun S => verifying S K gen a n 0, fun _ => fun H => verifying_map K H gen a n 0, rfl, fun _ _ => rfl⟩
def shortAt (r : ℕ) : ℕ := r + 100
/-- The functions that a path calls -/
def claimSums (D : Dump) (jobs : List Job) (l : List ℕ) (r : ℕ) (setting : Bool) : List Sum := shortSum (3 * D.consts.across) (shortAt r) :: taken setting (jobs.map (·.sum) ++ outsides D l r)

omit rt in
theorem split_gives {F : Calls} {T : Table} {a b : List Fn} (G : Gives F (T ++ (a ++ b).map some)) : Gives F T ∧ Text.Part F T.length a ∧ Text.Part F (T.length + a.length) b := by
  have B : Text.Part F T.length (a ++ b) := fun i g e => G _ g (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  refine ⟨fun i g e => G i g ?_, B.left, B.right⟩
  have lt : i < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
  rwa [List.getElem?_append_left lt]

def oursOk (h : ℕ) : Bool :=
  let want (k : ℕ) (f : ℕ → SmallBase.Bits.Form) := (grid k 64).map fun e => (e.1, e.2, f (64 * e.1 + e.2))
  givesAt (bitFn 0 0) (want 1 fun i => if i = 0 then bitOf r9 (64 * 0 + 0) else SmallBase.Bits.const false) && givesAt (bitFn 8 63) (want 1 fun i => if i = 0 then bitOf r9 (64 * 8 + 63) else SmallBase.Bits.const false) &&
    givesAt halfFn (want 9 fun i => bitOf r9 (i + 1)) && givesAt (upFn h) (want 9 fun i => if i < h then SmallBase.Bits.const false else bitOf r9 (i - h)) &&
    givesAt largeFn (want 1 fun i => bitOf r9 (i + 574))

theorem ours_mean {R : C.S} {F : Calls} {h L c a} (ok : oursOk h = true) (B : Text.Part F a (ours h L)) : ∀ e ∈ ourLanes h L c a, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2 := by
  simp only [oursOk, Bool.and_eq_true] at ok
  simp only [ourLanes, List.forall_mem_cons, Small.Means]
  refine ⟨fun x => ⟨?_, nofun⟩, fun x => ⟨?_, nofun⟩, fun x => ⟨?_, nofun⟩, fun x => ⟨?_, nofun⟩, fun x => ⟨B 4 _ rfl x ▸ hiding_lane, nofun⟩, fun x => ⟨B 5 _ rfl x ▸ hiding_lane, nofun⟩, fun x => ⟨B 6 _ rfl x ▸ large_lane ok.2, nofun⟩, nofun⟩
  · exact (B 0 _ rfl x : F.fn a x = _) ▸ bit_lane (l := []) (by decide) ok.1.1.1.1 fun a _ => by
      show [[a % 2]] = _
      rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one a with e | e <;> simp [e]
  · exact B 1 _ rfl x ▸ bit_lane (l := [575]) (by decide) ok.1.1.1.2 fun a l => by
      show [[a / 2 ^ 575]] = _
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases (show a / 2 ^ 575 = 0 ∨ a / 2 ^ 575 = 1 by omega) with e | e <;> rw [e] <;> rfl
  · exact B 2 _ rfl x ▸ shift_lane rfl ok.1.1.2
  · exact B 3 _ rfl x ▸ up_lane ok.1.2

/-- The coordinates after ON_CURVE on constants, and what run 46 takes from pick, as run 7 does (a search); seam, a: the first units of Seam and of ours -/
def hidings (D : Dump) (seam a : ℕ) (runs : ℕ → Option ℕ) (body : Array (ℕ × Isa.Stmt)) : Array Plot.Claim := Id.run do
  let L := D.form.limbs
  let mut (digits, out) : ℕ × Array Plot.Claim := (0, #[])
  for (i, s) in body do
    let .app f l _ := s | continue
    if runs f == some 11 then digits := i
    if runs f == some 46 then for (half, q, _, m, at') in Seam.taken D 7 do
      let e := Seam.read D m
      out := out.push ⟨.call (seam + 4 + 15 * (Seam.logs D).idxOf e.log2 + 3 + 8 * half + q % 4) none, Plot.nodes' (72 + (D.comb 0).at'.getD m 0) (2 * L * e) ++ [Isa.Atom.n (digits + q / 4)], (l.drop at').take L⟩
    if runs f == some 97 && ((D.givenOf 97).take 2).all (fun | .data _ pos _ => pos.all (l.getD · (.n 0) matches .c _) | _ => false) then for j in [4, 5] do
      let some (Arg.elem _ pos) := (D.wantOf 97)[j]? | continue
      let e := pos.map fun p => Isa.Atom.n (i + p - 1)
      out := out.push ⟨.call (a + j) none, e, e⟩
  return out

/-- What the checks are given, found on samples (a search) -/
def claimSurvey (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (jobs : List Job) (r : ℕ) (D : Dump) (gen : ℕ × ℕ) (setting : Bool) (paths : List (List Bool)) (l : List (Plot.Hunt × Program × ℕ × ℕ)) : Stocks :=
  Text.survey <| l.map fun (hunt, P, a, n) =>
    let G := claimForm D a n
    .mk hunt (context {} le means .nil (keyed (infos D G.runs r)) .nil) (·.ok inl 4 means) (claimGiven D a n) (pathEnv P rules (claimSums D jobs G.runs r setting) G.entry) G.entry
      fun look S => let t := BT.of look (verifying (lift (cap S)) D.consts gen a n 0); (paths, aims 0 (bitsAny look (Expect.fine S) 0) (a == 12) [] t t)
/-- Part j of k of the paths -/
def share (K : Consts) (a n k j : ℕ) : List (List Bool) := let l := Expect.paths (verifying unit K (0, 0) a n 0); (l.drop (j * l.length / k)).take ((j + 1) * l.length / k - j * l.length / k)

/-- The checks pass on the paths l. -/
def Checked (C : Curve) (D : Dump) (P : Program) (T : Table) (jobs : List Job) (lanes : List (ℕ × ℕ × List Lane)) (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (K : Key) (r a n : ℕ) (setting : Bool) (l : List (List Bool)) : Prop :=
  ∃ A laws known fine late, Lawful T (lanes ++ [(shortAt r, 36, [shortLane C.n])]) means inl laws ∧ Stocked (K.consts false) A known ∧
    (bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ (claimTrees (K.consts false) (C.gx, C.gy) a n).bt A false = late) ∧
    Covered inl P rules (claimSums D jobs (claimForm D a n).runs r setting) (claimForm D a n).entry l
      (context A le means laws (keyed (infos D (claimForm D a n).runs r)) known) (claimGiven D a n) (aims 0 fine (a == 12) [] late late)

/-- STATUS: if the checks pass on groups of paths that cover all, the call over the assembly answers as the specification says. -/
theorem decides {R : ℕ} (ok : D.Ok C R) (far : D.consts.Far C) (bits : C.bits = 384 ∨ C.bits = 521) (root : Rooted C) {P T jobs lanes le r} {K : Key} {means inl a n setting} {groups : List (List (List Bool))}
    (hl : le = X.le) (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (hr : T.length = r)
    (h : (ready D P K (claimForm D a n).runs r && (D.comb 0).shape.count < 50 && a ∈ [12, 13] && (Expect.paths (verifying unit (K.consts false) (C.gx, C.gy) a n 0)).all groups.flatten.contains) = true)
    (v : ∀ l ∈ groups, Checked C D P T jobs lanes le means inl K r a n setting l) : Decides C D R X P a n := by
  intro ι m h' r' s I Y f J control g O sh mem args w ld In pw giv
  simp only [Bool.and_eq_true, decide_eq_true_eq, ready, List.all_eq_true, List.contains_iff_mem, List.mem_flatten] at h
  obtain ⟨⟨⟨⟨⟨fr, k⟩, low⟩, few⟩, ha⟩, all⟩ := h
  subst k hr
  simp only [Checked, ← D.consts_key] at v all
  haveI : Nonempty Atoms := ⟨{}⟩
  haveI : Nonempty BT := ⟨(claimTrees D.consts (0, 0) a n).bt {} false⟩
  haveI {α} : Nonempty (Isa.Sym.Trie α) := ⟨.nil⟩
  choose! A laws known fine late L S e v using v
  have o := ok.of false
  obtain ⟨F, t, G, -, -, hs, op, short⟩ := worldWith (aids := []) g rfl U (by simpa using U.1) fr O
  simp only [List.map_nil, List.append_nil, List.length_nil, add_zero] at G hs op short
  have V (l) (q : l ∈ groups) := (L l q).valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D (claimForm D a n).runs _)) (S l q) rfl hl G
    (List.forall_mem_append.2 ⟨hb F G, List.forall_mem_singleton.2 (by rw [shortAt, short]; exact sh.2)⟩) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  choose! l hl' hπ using all
  choose! more mo c using v
  simp only [Reached] at c
  choose! outs b e1 e2 using fun π q => c (l π) (hl' π q) π (hπ π q)
  have zero : (claimForm D a n).bytes = 0 := by unfold claimForm; split <;> rfl
  have H : Decided (claimTrees D.consts (C.gx, C.gy) a n) C D R ι 0 [] (· = [[if Accepts C a m h' r' s then 0 else 1]]) := fun ι' q => .inl ⟨_, by
    have := verifying_real o far bits root (ok.writable 2 (by decide)) (a := a) (by simp at ha ⊢; omega) (I.congr few q)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact this, rfl⟩
  obtain ⟨π, hπ, lt, ks, o', oc, s1, s2, ans⟩ := over_paths H (fun _ => by
      obtain ⟨⟨a, b⟩, c, d⟩ := I.numbers
      simp only [a, c, values, List.length_map, b, d, show D.form.size = C.bytes from o.size, and_self]) (A := fun π => A (l π)) (fun π q => (V _ (hl' π q)).also ((L _ (hl' π q)).inlines G) (mo _ (hl' π q))) giv
    (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn w) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) w, by
      have := e2 π hπ
      rwa [← (e _ (hl' π hπ)).1, ← (e _ (hl' π hπ)).2] at this⟩
  obtain ⟨res, z, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows t rules_ok (List.forall_mem_cons.2 ⟨by
    intro m args x a b c _
    exact (show F.fn (shortAt T.length) = g from short) ▸ sh.1 m args x a b c nofun, fun u hu => hs u (List.mem_filter.1 hu).1⟩) mem args w ld In pw) oc s1 s2
  exact ⟨res, o', call, zero ▸ (shows_flat (by simp [resultWant, lowArg])).1 z, ans⟩

end NistP.Small.Extra
