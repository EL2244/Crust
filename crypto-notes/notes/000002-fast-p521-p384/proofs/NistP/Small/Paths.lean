import NistP.Small.Chain
/-! # The functions of fastp.h, path by path, from the statements of the executor -/
namespace NistP.Small
variable [rt : Routines]
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {C : Curve} {D : Dump} {X : Format C.p} {ι : ℕ → List ℕ} {A : Atoms} {F : Calls}

omit rt in
theorem bitsAny_iff {look i} : ∀ {l : Needs (Option DT)} {b}, (bitsAny look l b).testBit i = true ↔ b.testBit i = true ∨ ∃ x ∈ l, ((each id x.2).bind fun l => look (needAtom (x.1, l))) = some i
  | [], _ => by simp [bitsAny]
  | x :: r, b => by
    have t (j) : (bit b j).testBit i = true ↔ b.testBit i = true ∨ j = i := by
      rw [bit, show Nat.shiftLeft 1 j = 2 ^ j from Nat.one_shiftLeft j, show (Nat.lor b (2 ^ j)).testBit i = _ from Nat.testBit_or .., Nat.testBit_two_pow]; simp
    simp only [bitsAny, List.mem_cons, exists_eq_or_imp]
    split <;> rename_i q <;> simp [bitsAny_iff (l := r), t, q, or_assoc]

omit rt in
theorem bits_append {look i} {a b : Needs (Option DT)} : (Nat.lor (bitsAny look a 0) (bitsAny look b 0)).testBit i = true → (bitsAny look (a ++ b) 0).testBit i = true := by
  rw [show (Nat.lor _ _).testBit i = _ from Nat.testBit_or .., Bool.or_eq_true]
  simp only [bitsAny_iff, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_append]
  exact fun h => h.elim (fun ⟨x, m, e⟩ => ⟨x, .inl m, e⟩) fun ⟨x, m, e⟩ => ⟨x, .inr m, e⟩

omit rt in
theorem BT.along_of {look w} : ∀ {T : RTree (Option DT × Option (Option Poly))} {π x}, (BT.of look T).along w π = some x →
    ∃ n v, Expect.along w T π = .ret n v ∧ x.2 = v.map (·.1) ∧ ∀ i, x.1.testBit i = true → (bitsAny look (n.map fun x => (x.1, x.2.map (·.1))) 0).testBit i = true
  | .ret n v, [], _, e => by cases w <;> cases e <;> exact ⟨_, _, rfl, rfl, fun _ => id⟩
  | .fork n c a b, y :: π, x, e => by
    simp only [BT.of, BT.along] at e
    obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨n', v, e2, e3, e4⟩ : ∃ n v, Expect.along w (if y then a else b) π = .ret n v ∧ r.2 = v.map (·.1) ∧ ∀ i, r.1.testBit i = true → (bitsAny look (n.map fun x => (x.1, x.2.map (·.1))) 0).testBit i = true := by
      cases y; exacts [BT.along_of e1, BT.along_of e1]
    refine ⟨n ++ n', if w then v else c :: v, by simp only [Expect.along, e2], by cases w <;> simp [e3], fun i h => ?_⟩
    rw [List.map_append]
    refine bits_append ?_
    rw [show (Nat.lor _ _).testBit i = _ from Nat.testBit_or .., Bool.or_eq_true] at h ⊢
    exact h.imp_right (e4 i)

omit rt in
theorem BT.paths_of {α look} : ∀ T : RTree (Option DT × α), (BT.of look T).paths = Expect.paths T
  | .ret .. | .more => rfl
  | .fork _ _ a b => by simp only [BT.of, BT.paths, Expect.paths, BT.paths_of a, BT.paths_of b]

def treeFor (A : Atoms) (K : Consts) (a n : ℕ) (early : Bool) : BT := BT.of A.look (api (lift (cap A.sig)) K a n early)

omit rt in
theorem treeFor_paths {K a n} : (treeFor A K a n false).paths = paths (api unit K a n) := by
  rw [treeFor, BT.paths_of, ← api_map _ (S := lift (cap A.sig)) (T := unit) (φ := fun _ => ()) (g := fun _ => ()) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl), paths_map]

omit rt in
theorem expects_expected {K w a n π} : Expects A (expected · K w a n π) ((treeFor A K a n (!w)).along w π) := fun x e => by
  obtain ⟨n, v, e1, e2, e3⟩ := BT.along_of e
  exact ⟨_, by simp only [expected, e1, lower, e2], e3⟩

omit rt in
theorem expects_refused {K a n π} : Expects A (Expect.refused · K a n π) ((treeFor A K a n true).refused (bitsAny A.look (fine A.sig) 0) (outBytes K.size a) π) := fun x e => by
  obtain ⟨r, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n, v, e1, -, e3⟩ := BT.along_of e0
  refine ⟨_, by simp only [Expect.refused, e1, lower]; rfl, fun i h => bits_append ?_⟩
  rw [show (Nat.lor _ _).testBit i = _ from Nat.testBit_or .., Bool.or_eq_true] at h ⊢
  exact h.imp_right (e3 i)

/-- ts π: the tested words of path π; rs π: its status and output. -/
theorem paths_sound {R : ℕ} (good : D.Ok C R) (apart : Bool) {a n ok : ℕ} {d k h x y r s : Bytes} (ha : a < 6) {ts rs : List Bool → List W} (St : Strings C D.consts ι n d k h x y r s ok a)
    (T : ∀ π ∈ paths (api unit (D.consts apart) a n), ∀ ks, Outcomes ks π → (∀ ι', (∀ i < rawBase, ι' i = ι i) → (expected (real C.p (ideal C R) ι') (D.consts apart) false a n π).Holds (ideal C R) ks) →
      Shows X (ts π) (testsWant π.length) ks)
    (Q : ∀ π ∈ paths (api unit (D.consts apart) a n), ∀ out, (∀ ι', (∀ i < rawBase, ι' i = ι i) → (expected (real C.p (ideal C R) ι') (D.consts apart) true a n π).Holds (ideal C R) out) →
      Shows X (rs π) (resultWant (outBytes C.bytes a)) out)
    (Z : ∀ π ∈ paths (api unit (D.consts apart) a n), opens (D.consts apart) a π → ∀ j ∈ secrets a, (∀ ι', (∀ i < rawBase, ι' i = ι i) → (Expect.refused (real C.p (ideal C R) ι') (D.consts apart) a n π).Holds (ideal C R) (refusal (outBytes C.bytes a))) →
      j < rawBase → Bad D (ι j) → Shows X (rs π) (resultWant (outBytes C.bytes a)) (refusal (outBytes C.bytes a))) :
    ∃ π ∈ paths (api unit (D.consts apart) a n), ∃ ks out, Outcomes ks π ∧ Shows X (ts π) (testsWant π.length) ks ∧ Shows X (rs π) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  have o := good.of apart
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  have ps (b) : paths (api (real C.p (ideal C R) ι0) (D.consts apart) a n b) = paths (api unit (D.consts apart) a n b) := by
    rw [← api_map _ (S := real C.p (ideal C R) ι0) (T := unit) (φ := fun _ => ()) (g := fun _ => ()) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl), paths_map]
  have sz : (D.consts apart).size = C.bytes := o.size
  have tests (π) (m : π ∈ paths (api unit (D.consts apart) a n)) {ks} (oc : Outcomes ks π) (t : (along false (api (real C.p (ideal C R) ι0) (D.consts apart) a n true) π).Holds (ideal C R) ks) :=
    T π m ks oc fun ι' e => by simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t
  have I0 : Strings C (D.consts apart) ι0 n d k h x y r s ok a := Strings.congr o (fun i hi => if_pos hi) ⟨St.1, St.2, St.3, St.4, St.5, St.6, St.7, St.8, St.9, St.10, St.11⟩
  rcases api_real o (good.writable 2 (by decide)) ha I0 with ⟨out, t, q⟩ | ⟨t, q, bad⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps] at m
    exact ⟨π, m, ks, out, oc, tests π m oc ((early_along _ a n).2 π ▸ t1), Q π m out fun ι' e => by simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t2, q⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    have all := opens_of ha (by omega) m t2
    rw [ps, (early_along _ a n).1] at m
    refine ⟨π, m, ks, _, oc, tests π m oc t1, ?_, q⟩
    have go (j) (hj : j ∈ secrets a) {b : Bytes} (e : ι j = values b) (l : b.length = C.bytes) (v : ¬ InRange C b) :=
      Z π m all j hj (fun ι' e => by
        have := lower_real (D.consts apart) (basic (C := C) (R := R)).toBasic _ _ _ _ _ _ _ t2
        simp only [Expect.refused, cp ι' e]
        split
        · rename_i z; rw [z] at this; exact ⟨List.forall_mem_append.2 ⟨fine_real, this.1⟩, by rw [sz]; rfl⟩
        · rename_i z
          revert this z
          cases along true (api (lift (real C.p (ideal C R) ι0)) (D.consts apart) a n true) π <;> simp [lower, RTree.Holds])
        (by unfold secrets at hj; split_ifs at hj <;> simp at hj <;> unfold rawBase <;> omega)
        (by simp only [Bad, e, bigEndian_values]; exact ⟨by rw [values, List.length_map, l]; exact sz.symm, (show D.constant 4 = C.n from o.n) ▸ v⟩)
    rcases bad with ⟨z, v⟩ | ⟨rfl, v⟩
    · have := St.scalar (by simp; omega)
      exact go 0 (by unfold secrets; split_ifs <;> simp; omega) this.1 this.2 v
    · exact go 1 (by simp [secrets]) (St.nonce rfl).1 (St.nonce rfl).2 v

/-- The aims are met on the statements r. -/
def Reaches (c : Ctx) (given : List Given) (n : ℕ) (r : Rev) (l : List Aim) : Prop := ∀ g ∈ l, ∃ v, Ends (c.but v) given n r (g.ok (c.but v))

section
variable {R : ℕ} (good : D.Ok C R) {a n ok : ℕ} {d k h x y r s : Bytes} (ha : a < 6) (St : Strings C D.consts ι n d k h x y r s ok a) {c : Ctx} (V : c.Valid A D X R F)
  {given : List Given} {w : List W} (G : ∀ g ∈ given, g.Holds X ι w) {σ : List Bool → ℕ → W} {rev : List Bool → Rev} {outs : List Bool → List Node} {base : List Bool → ℕ}
include good ha St V G

theorem over_paths (c1 : ∀ π ∈ paths (api unit D.consts a n), Sats F (σ π) (rev π) ∧ (∀ i < base π, σ π i = w.getD i 0) ∧
      Reaches c given (base π) (rev π) (overAims a (outBytes D.form.size a) (bitsAny A.look (fine A.sig) 0) (treeFor A D.consts a n true) (treeFor A D.consts a n false) π (outs π))) :
    ∃ π ∈ paths (api unit D.consts a n), π.length < (outs π).length ∧ ∃ ks out, Outcomes ks π ∧ Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks ∧
      Shows X ((results π.length (outs π)).map (·.eval (σ π))) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  have sz : D.form.size = C.bytes := (good.of false).size
  obtain ⟨π, m, q⟩ := paths_sound (X := X) good false ha (ts := fun π => ((outs π).take π.length).map (·.eval (σ π))) (rs := fun π => (results π.length (outs π)).map (·.eval (σ π))) St
    (fun π m ks oc he => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.head _)
      refine gives_sound (V.but v) S hw G e (fun _ z => (Bool.and_eq_true_iff.1 z).2) (expected_natural _ false a n π) expects_expected he fun ι' ρ vs sd e ev z => ?_
      simp only [stopsAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at z
      obtain ⟨z, v, hv, tr, rfl⟩ := z
      obtain ⟨⟨er, lr⟩, es, ls⟩ := St.signature (by simpa using z)
      refine ⟨?_, by simp [DT.eval, e 5 (by decide), er, values, lr, sz], by simp [DT.eval, e 6 (by decide), es, values, ls, sz]⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      simp only [List.length_zip, lt_min_iff] at hi
      subst ev
      obtain ⟨u, a1, a2⟩ := oc.get (i := i) (by simpa using hi.1) hi.2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip] at a1 a2 tr ⊢
      rw [a1]; simpa using a2.2 tr)
    (fun π m out he => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.tail _ (.head _))
      exact sz ▸ gives_sound (V.but v) S hw G e (fun _ => id) (expected_natural _ true a n π) expects_expected he (by simp))
    fun π m all j hj he lt bad => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.tail _ (.tail _ (List.mem_map_of_mem (a := j) (by rwa [if_pos (by unfold opens at all; split at all <;> simp_all)]))))
      refine sz ▸ gives_sound (V.but v) S hw G e (fun _ => id) (refused_natural _ a n π) expects_refused (sz ▸ he) fun ι' ρ vs sd e' _ z => ?_
      obtain rfl := beq_iff_eq.1 z
      simpa only [Side.Holds, DT.eval, e' j lt] using bad
  obtain ⟨v, _, -, e⟩ := (c1 π m).2.2 _ (.head _)
  exact ⟨π, m, Nat.blt_eq.mp (Bool.and_eq_true_iff.1 e).1, q⟩

theorem portable_paths (nt : D.has 3 = false) (c1 : ∀ π ∈ paths (api unit (D.consts true) a n), Sats F (σ π) (rev π) ∧ (∀ i < base π, σ π i = w.getD i 0) ∧
      Reaches c given (base π) (rev π) (portableAims a (outBytes D.form.size a) D.form.size (D.constant 4) (treeFor A (D.consts true) a n true) (treeFor A (D.consts true) a n false) π (outs π))) :
    ∃ π ∈ paths (api unit (D.consts true) a n), π.length < (outs π).length ∧ ∃ ks out, Outcomes ks π ∧ Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks ∧
      Shows X ((results π.length (outs π)).map (·.eval (σ π))) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  have sz : D.form.size = C.bytes := (good.of false).size
  obtain ⟨π, m, q⟩ := paths_sound (X := X) good true ha (ts := fun π => ((outs π).take π.length).map (·.eval (σ π))) (rs := fun π => (results π.length (outs π)).map (·.eval (σ π))) St
    (fun π m ks oc he => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.head _)
      exact gives_sound (V.but v) S hw G e (fun _ z => (Bool.and_eq_true_iff.1 z).2) (expected_natural _ false a n π) expects_expected he (by simp))
    (fun π m out he => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.tail _ (.head _))
      exact sz ▸ gives_sound (V.but v) S hw G e (fun _ => id) (expected_natural _ true a n π) expects_expected he (by simp))
    fun π m all j hj _ lt bad => by
      obtain ⟨S, hw, c1⟩ := c1 π m
      obtain ⟨v, e⟩ := c1 _ (.tail _ (.tail _ (List.mem_map_of_mem (a := j) (by rwa [if_pos (by simpa [opens, Dump.consts, nt] using all)]))))
      simpa [resultWant, refusal, sz] using refuses_sound (V.but v) S hw G e lt bad.1 bad.2
  obtain ⟨v, _, -, e⟩ := (c1 π m).2.2 _ (.head _)
  exact ⟨π, m, Nat.blt_eq.mp (Bool.and_eq_true_iff.1 e).1, q⟩
end

omit rt in
theorem Dump.consts_key (D : Dump) (apart) : D.consts apart = D.key.consts apart := by
  have e (i : ℕ) : (D.combs.map fun c => (c.shape, D.constant c.offset)).getD i (default, D.constant 0) = ((D.comb i).shape, D.constant (D.comb i).offset) := by
    simp only [Dump.comb, List.getD_eq_getElem?_getD, List.getElem?_map]; cases D.combs[i]? <;> rfl
  simp only [Dump.consts, Key.consts, Dump.key, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, e, show ∀ b : Bool, (b.toNat == 1) = b by decide]

/-- The executor gets through each path, and the aims are met on its statements. -/
def Reached (P : Edge.Program) (rules : List Edge.Sym.Rule) (sums : List Edge.Sym.Sum) (u : Edge.Sym.Sum) (πs : List (List Bool)) (c : Ctx) (given : List Given)
    (aims : List Bool → List Node → List Aim) : Prop :=
  ∀ π ∈ πs, ∃ outs b, Walked P rules sums u π outs b ∧ Reaches c given b.base b.rev (aims π outs)

/-- The same with more laws, which hold over the functions T. -/
def Covered (T : Isa.Sym.Trie Fn) (P : Edge.Program) (rules : List Edge.Sym.Rule) (sums : List Edge.Sym.Sum) (u : Edge.Sym.Sum) (πs : List (List Bool)) (c : Ctx) (given : List Given)
    (aims : List Bool → List Node → List Aim) : Prop :=
  ∃ more, (∀ L ∈ more, L.ok T 4 c.means = true) ∧ Reached P rules sums u πs (c.also more) given aims

omit rt in
theorem Covered.same {T P rules sums u πs c given aims rules' sums' u' given' c'} (a : rules = rules') (b : sums = sums') (d : u = u') (e : given = given') (f : c = c')
    (h : Covered T P rules' sums' u' πs c' given' aims) : Covered T P rules sums u πs c given aims := a ▸ b ▸ d ▸ e ▸ f ▸ h

/-- The same for ways that also pass a check together. -/
def Together (T : Isa.Sym.Trie Fn) (P : Edge.Program) (rules : List Edge.Sym.Rule) (sums : List Edge.Sym.Sum) (u : Edge.Sym.Sum) (c : Ctx) (given : List Given)
    (aims : List Bool → List Node → List Aim) {H : Type} (check : List Way → H → Bool) : Prop :=
  ∃ more, (∀ L ∈ more, L.ok T 4 c.means = true) ∧ ∃ ws h, (∀ w ∈ ws, w.Walked P rules sums u ∧ Reaches (c.also more) given w.base w.rev (aims w.π w.outs)) ∧ check ws h = true

omit rt in
theorem Together.same {T P rules sums u c given aims H check rules' sums' u' given' c'} (a : rules = rules') (b : sums = sums') (d : u = u') (e : given = given') (f : c = c')
    (h : @Together T P rules' sums' u' c' given' aims H check) : Together T P rules sums u c given aims check := a ▸ b ▸ d ▸ e ▸ f ▸ h

theorem Ctx.Valid.also {c : Ctx} {R : C.S} (h : c.Valid A D X R F) {T more} (J : Word.Inlines F T) (m : ∀ L ∈ more, L.ok T 4 c.means = true) : (c.also more).Valid A D X R F :=
  ⟨h.1, h.2, h.3, h.4, h.5, fun k L e => (adding_get e).elim (h.6 k L) fun q => Law.good (m L q) J h.5, h.7, h.8⟩

end NistP.Small
