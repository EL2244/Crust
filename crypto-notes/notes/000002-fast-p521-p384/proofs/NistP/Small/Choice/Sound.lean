import NistP.Small.Text.AnyJoin
import NistP.Small.Extra.Paths
/-! # fastp_verify_prepared under a wrong word CHOICE (statement and soundness of the check) -/
namespace NistP.Small.Text.Choice
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.SmallBase.Trace Expect
open Isa.Sym (Trie SV)
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxRecDepth 100000

/-- As `anyCaller` and `anyShim` for function 4, with CHOICE from input 0, which the function does not read otherwise; the shim does not ask for it. -/
def driver (D : Dump) (head free : List ℕ) (mask value skew : ℕ) (short : Bool) : String :=
  edits (anyCaller D head 4 mask value skew short) [("all[MODE] =", "all[CHOICE] = in[0], all[MODE] =")] ++ anyShim D (runsFor D 4 (stated D 4 short)) (169 :: free) 4 short

/-- The executor compares unknown words with zero only, so the test of CHOICE is spelled with an exclusive or. -/
def spelled (l : List (String × String)) : List (String × String) := l.map fun u =>
  (u.1, if u.1 == "curve.c" then edits u.2 [("c->constants[CHOICE] == choice(set_of(c), c->bits)", "!(c->constants[CHOICE] ^ choice(set_of(c), c->bits))")] else u.2)

/-- As `AnyWith` for function 4, if input 0 is not v: the call answers as the specification says, or fails. -/
def WrongWith (Y : Outside) (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (short : Bool) (v : ℕ) : Prop :=
  ∀ n, (if short then n < D.form.size ∧ n ≤ unshifted D else D.form.size ≤ n) →
  ∀ ι d k h x y r s valid, Strings C D.consts ι (min n D.form.size) d k h x y r s valid 4 →
    let u := anyEntry D 4 (stated D 4 short)
    ∀ m args w, P.Loaded m → Sym.Ins m u.objs u.params args w → (u.params.zip args).Pairwise (PairOk u) → (w.getD (moreAt D 4 + 1) 0).toNat = n → w.getD 0 0 ≠ .ofNat 64 v →
      (∀ g ∈ givenOver D 4 (stated D 4 short), g.Holds (Seam.flat X D.form.limbs) (padded ι (stated D 4 short - min n D.form.size)) w) →
      ∃ o out, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant 0) out ∧ (Answer C d k h x y r s valid 4 out ∨ out = [[1]])

def Wrong [Routines] (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (short : Bool) (v : ℕ) : Prop :=
  ∀ Y f J control, Obeys Y C D R X f → Leaves Y D J control → WrongWith Y C D X P short v

/-- With t in the place of the last resort, fastp_verify -/
def cut {δ} (t : RTree δ) : RTree δ → RTree δ
  | .fork n c (.fork n' c' a (.fork n'' c'' _ b)) d => .fork n c (.fork n' c' a (.fork n'' c'' t b)) d
  | e => e

theorem cut_map {δ ε} (g : δ → ε) (t e : RTree δ) : (cut t e).map g = cut (t.map g) (e.map g) := by
  rcases e with _ | ⟨_, _, _ | ⟨_, _, _, _ | _ | _⟩ | _, _⟩ | _ <;> rfl

theorem cut_holds {I : Ideal} {e : RTree (List ℕ)} {out} (h : e.Holds I out) : (cut (.ret [] [[1]]) e).Holds I out ∨ (cut (.ret [] [[1]]) e).Holds I [[1]] := by
  rcases e with _ | ⟨_, _, _ | ⟨_, _, _, _ | _ | _⟩ | _, _⟩ | _ <;> try exact .inl h
  obtain ⟨N, k, e, h⟩ := h
  by_cases a : k ≠ 0; swap; · exact .inl ⟨N, k, e, by simpa only [if_neg a] using h⟩
  rw [if_pos a] at h; obtain ⟨N', k', e', h⟩ := h
  by_cases b : k' ≠ 0; · exact .inl ⟨N, k, e, by rw [if_pos a]; exact ⟨N', k', e', by simpa only [if_pos b] using h⟩⟩
  rw [if_neg b] at h; obtain ⟨N'', k'', e'', h⟩ := h
  by_cases c : k'' ≠ 0
  · exact .inr ⟨N, k, e, by rw [if_pos a]; exact ⟨N', k', e', by rw [if_neg b]; exact ⟨N'', k'', e'', by rw [if_pos c]; exact ⟨by simp, rfl⟩⟩⟩⟩
  · exact .inl ⟨N, k, e, by rw [if_pos a]; exact ⟨N', k', e', by rw [if_neg b]; exact ⟨N'', k'', e'', by simpa only [if_neg c] using h⟩⟩⟩

def trees (K : Consts) (n : ℕ) : Extra.Trees where
  tree _ := fun S => cut (status S 1) (api S K 4 n)
  natural _ := fun H => by simp only [cut_map, api_map K H]; simp [status, RTree.map, H.num]
  same := rfl
  tests _ _ := rfl

def cutBits : BT → BT
  | .fork n c (.fork n' c' a (.fork n'' c'' _ b)) d => .fork n c (.fork n' c' a (.fork n'' c'' (.ret 0 [some (.num 1)]) b)) d
  | e => e
theorem bits_cut {A K n} : (trees K n).bt A false = cutBits (treeFor A K 4 n false) := by
  simp only [Extra.Trees.bt, trees, treeFor]
  generalize api (lift (cap A.sig)) K 4 n = e
  rcases e with _ | ⟨_, _, _ | ⟨_, _, _, _ | _ | _⟩ | _, _⟩ | _ <;> rfl

/-- The tests of a path, and which of them are decided: those of the length, and before the last resort that of CHOICE -/
def tests (short : Bool) (π : List Bool) : List (Bool × Bool) := lengthTests 4 short π ++ if π == [true, false, true] then [(true, true)] else []
def choiceTest (v : ℕ) (r : Rev) (t : SV) (b : Bool) : Bool := b && (v == 0 && t == .n 0 || r.any fun e => t == .n e.1 && e.2.same (.op .xor (.n 0) (.c (.ofNat 64 v)) (.c 0)))
def plain (short : Bool) (paths : List (List Bool)) (ρ : List Bool) : Option (List Bool) := paths.find? fun π => (tests short π).map (·.1) == ρ
def aims (short : Bool) (fine : ℕ) (t : BT) (ρ : List Bool) (outs : List Node) : List Aim :=
  match plain short t.paths ρ with
  | some π => Extra.aims 0 fine true [] t t π (strip ((tests short π).map (·.2)) outs)
  | none => []
def ways (D : Dump) (short : Bool) (v : ℕ) (paths : List (List Bool)) (ws : List Way) (_ : Unit) : Bool := paths.all fun π =>
  let mask := (tests short π).map (·.2)
  ws.any fun w => plain short paths w.π == some π && strip mask w.π == π && Nat.blt (moreAt D 4 + 1) w.base &&
    marked (fun t b => lengthTest (moreAt D 4 + 1) D.form.size D.form.bits short t b || choiceTest v w.rev t b) mask w.tests w.π

theorem choiceTest_sound {F σ v r t b} (S : Sats F σ r) (h : σ 0 ≠ .ofNat 64 v) (c : choiceTest v r t b = true) : den σ t ≠ 0 ↔ b = true := by
  simp only [choiceTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at c
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨s, hs, rfl, q⟩⟩ := c
  · simpa [den] using h
  · have S := S s hs
    rw [Isa.Sym.Stmt.eq_of_same q] at S
    simp only [Stmt.Sat, Isa.Atom.eval, Isa.Op.eval] at S
    simp only [den, S, iff_true]
    exact fun z => h (by simpa using z)

variable [Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- STATUS: if the checks on paths pass, fastp_verify_prepared answers as the specification says or fails, under every word CHOICE but v. -/
theorem wrong_covered {R : ℕ} (ok : D.Ok C R) {P T aids' jobs lanes le short n r A v} {K : Key} {means inl laws known fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Part F T.length aids' → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids'.length = r) (wf : wfTable 0 (T ++ aids'.map some) = true) (L : Lawful (T ++ aids'.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (E : Trees (K.consts false) A 4 n fine early late) (h : anyReady D P K r 4 n short = true)
    (c : Together inl P rules (taken 4 (jobs.map (·.sum) ++ outsides D n r)) (anyEntry D 4 n) (context A le means laws (keyed (infos D n r)) known) (givenOver D 4 n)
      (aims short fine (cutBits late)) (ways D short v (cutBits late).paths)) : Wrong C D R X P short v := by
  simp only [anyReady, overReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, k⟩, -⟩, size⟩, low⟩, out⟩, hn⟩, s72⟩, b64⟩ := h
  subst k
  rw [← D.consts_key] at S E
  obtain ⟨more, mo, ws, _, c, q⟩ := c
  obtain ⟨rfl, -, rfl⟩ := E
  rw [← bits_cut] at c q
  intro Y f J control O Lv l hlen ι d k h x y r s valid St u m args w ld I pw len ne giv
  simp only [u, hn] at I pw giv ⊢
  have bits : D.form.bits = C.bits := (ok.of false).bits
  have g4 : 4 ∈ [2, 3, 4] := by decide
  have z : 8 * (n - min l D.form.size + h.length) ≤ C.bits ∨ n - min l D.form.size = 0 := by
    rw [(St.digest g4).2, ← hn, ← bits]
    cases short <;> simp only [stated, g4, if_true, unshifted, Bool.false_eq_true, if_false] at hlen ⊢ <;> omega
  replace St := Strings.padded St (z := n - min l D.form.size) (N := n) fun _ => by
    rw [← hn]
    cases short <;> simp only [stated, g4, if_true, Bool.false_eq_true, if_false] at hlen ⊢ <;> omega
  obtain ⟨F, t, G, GT, GA, hs, op⟩ := world' size hr.symm U wf (List.all_eq_true.1 out) O Lv
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D n _)) S rfl hl G (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, hm, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O _ hm).2 x).1, ((O _ hm).2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G) mo
  simp only [ways, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at q
  choose! W m1 m2 using q
  have bp := (trees D.consts n).bt_paths (A := A) false
  rw [bp] at m1 m2
  have g (π) (hπ) := ((c _ (m1 π hπ)).1.good (F := F) (Y := Y) t rules_ok fun u hu => hs u (List.mem_filter.1 hu).1)
  let mask (π) := (tests short π).map (·.2)
  have o := ok.of false
  have sz : D.form.size = C.bytes := o.size
  have H : Extra.Decided (trees D.consts n) C D R (padded ι (n - min l D.form.size)) 0 [] fun out => Answer C d k (.replicate (n - min l D.form.size) 0 ++ h) x y r s valid 4 out ∨ out = [[1]] := fun ι' e => .inl <| by
    rcases api_real o (ok.writable 2 (by decide)) ha (Strings.congr o e St) with ⟨out, a, b⟩ | ⟨-, -, b⟩
    · exact (cut_holds a).elim (fun a => ⟨_, a, .inl b⟩) fun a => ⟨_, a, .inr rfl⟩
    · omega
  obtain ⟨⟨er, lr⟩, es, ls⟩ := St.signature (by simp)
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := Extra.over_paths (stops := true) H (fun _ => ⟨by rw [er, sz]; simp [values, lr], by rw [es, sz]; simp [values, ls]⟩) (A := fun _ => A) (fun _ _ => V) giv
    (σ := fun π => (W π).at F w) (rev := fun π => (W π).rev) (outs := fun π => strip (mask π) (W π).outs) (base := fun π => (W π).base)
    fun π hπ => ⟨(g π hπ).sats w, Fn.nodes_in F (W π).fn w, by have := (c _ (m1 π hπ)).2; rwa [aims, bp, (m2 π hπ).1.1.1] at this⟩
  obtain ⟨⟨⟨-, e1⟩, e2⟩, e4⟩ := m2 π hπ
  obtain ⟨r1, r2⟩ := strip_all (v := den ((W π).at F w)) (fun t b c => (Bool.or_eq_true_iff.1 c).elim
    (lengthTest_sound (σ := (W π).at F w) s72 b64 (by rw [show (W π).at F w _ = _ from Fn.nodes_in F (W π).fn w _ e2, len]; exact hlen))
    (choiceTest_sound ((g π hπ).sats w) (by rwa [show (W π).at F w 0 = _ from Fn.nodes_in F (W π).fn w _ (Nat.zero_lt_of_lt e2)]))) e4 ((g π hπ).tests.2 w)
  have ev : Fn.eval F { (W π).fn with outs := strip (mask π) (W π).outs } w = strip (mask π) ((W π).fn.eval F w) := (strip_map _ _ _).symm
  rw [e1] at r1 r2
  obtain ⟨res, s, call⟩ := conclude' (g := { (W π).fn with outs := strip (mask π) (W π).outs }) lt (fun z => by rw [ev] at z ⊢; exact r1 ▸ (g π hπ).follows m args w ld I pw (r2 z)) oc s1 s2
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans.imp_left (Answer.zeros z).1⟩

/-- STATUS: the functions of every `JoinedAny` meet the premises of `Wrong`. -/
theorem joined {env p A call D₀ R wide paces} (j : JoinedAny env p A call C D D₀ R X wide paces) (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) :
    ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ D.numbers, ∀ v ∈ paces i, Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
      ∀ J control, (∀ i x, (J i x).length = memoryWords) → ∀ P short v, Wrong C D₀ R X P short v →
        WrongWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)) J control) C D₀ X P short v := by
  obtain ⟨-, g, a, o⟩ := j
  obtain ⟨l, rfl, k⟩ := d
  refine ⟨g, fun i hi v hv => (a i hi v hv).2, fun J control lj P short v h => h _ _ J control (o J control lj).1 ?_⟩
  have r (i) : Dump.runOf { D₀ with constants := l } i = { D₀.runOf i with consts := l.zipIdx.map (·.swap) } := by
    unfold Dump.runOf; split
    exacts [run_with D₀ l i, rfl]
  have L := (outside_yields (f := fun i x => (List.range (Dump.runOf { D₀ with constants := l } i).results).map ((g (paceOf (paces i) (Dump.runOf { D₀ with constants := l } i) x) i x).getD · 0))
    (control := control) (named_all { D₀ with constants := l }) (fun _ _ _ => by simp) lj).2
  exact ⟨fun i hi => by simpa only [leftSum, r, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt] using L.1 i hi, L.2⟩

end NistP.Small.Text.Choice
