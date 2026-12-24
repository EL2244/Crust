import Proof.Api.Contract
import Proof.Api.Table
import Spec.KemApi
import Spec.DsaApi
import Spec.Sha3Api
/-! # The contracts of the 63 functions fit the rows of `api.h` -/
namespace PQ.Api
open NistP.Edge PQ.Top Spec
open Spec.Keccak (little)

/-- The parameters with the lengths `ns` for the strings of any length. -/
def filled : List Param → List Nat → List Param
  | [], _ => []
  | a :: l, ns => if isFree a then .input (ns.headD 0) :: filled l ns.tail else a :: filled l ns

theorem like_filled {g0 g : Sig} (h : Like g0 g) : ∃ ns, g = { g with params := filled g0.params ns, status := g0.status } := by
  have : ∀ l l' : List Param, l'.length = l.length → (∀ x ∈ l.zip l', if isFree x.1 then ∃ n, x.2 = .input n else x.2 = x.1) →
      ∃ ns, l' = filled l ns := by
    intro l; induction l with
    | nil => exact fun l' e _ => ⟨[], List.eq_nil_of_length_eq_zero e⟩
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) e k
      · cases e
      obtain ⟨ns, rfl⟩ := ih l' (by simpa using e) fun x hx => k x (List.mem_cons_of_mem _ hx)
      have := k (a, b) (List.mem_cons_self ..)
      cases c : isFree a <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] at this
      · exact ⟨ns, by simp [filled, c, this]⟩
      · obtain ⟨n, rfl⟩ := this; exact ⟨n :: ns, by simp [filled, c]⟩
  obtain ⟨ns, e⟩ := this _ _ h.2.1 h.2.2
  exact ⟨ns, by rw [← e, ← h.1]⟩

def count : Param → Nat
  | .word _ => 1
  | .const _ => 0
  | .buffer _ _ l .. => l.length
  | .pointers _ _ l _ _ n _ => l.length + n

theorem drop_inputs {m B} : ∀ {A : List Param} {args : List Val},
    (∀ (i : Nat) a, (A ++ B)[i]? = some a → ∃ x l, args[i]? = some x ∧ a.areas m x = some l) →
    (((A ++ B).zip args).flatMap (inOf m)).drop (A.map count).sum = (B.zip (args.drop A.length)).flatMap (inOf m)
  | [], _, _ => rfl
  | a :: A, [], h => by obtain ⟨_, _, e, -⟩ := h 0 a rfl; cases e
  | a :: A, x :: t, h => by
    obtain ⟨_, _, e, k⟩ := h 0 a rfl
    cases e
    have : (inOf m (a, x)).length = count a := by cases a <;> cases x <;> simp_all [Param.areas, inOf, count]
    simp only [List.cons_append, List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons, List.drop_succ_cons]
    rw [← this, ← List.drop_drop, List.drop_left, drop_inputs fun i => h (i + 1)]

/-- The word after a string is its length, if the precondition says so of the inputs. -/
theorem length_arg {μ : Meaning} {P m args ins n w} (ad : μ.Admits P m args ins) (A B : List Param) (e : μ.sig.params = A ++ .input n :: .word w :: B)
    {c} (hc : (A.map count).sum = c) (h : little ins[c + 1]! = ins[c]!.length) : args[A.length + 1]? = some (.int n) := by
  obtain ⟨-, S, hS, -⟩ := fits_get ad.2.1
  have d := drop_inputs (m := m) (A := A) (args := args) fun i a k => let ⟨x, a, b, _⟩ := hS i a (e ▸ k); ⟨x, _, a, b⟩
  rw [← e, ← inCells_eq, ad.2.2.2.1, hc, ← List.map_drop] at d
  obtain ⟨x, x1, x2, -⟩ := hS A.length (.input n) (by simp [e])
  obtain ⟨y, y1, y2, -⟩ := hS (A.length + 1) (.word w) (by simp [e])
  obtain ⟨p, rfl, -⟩ := areas_buffer x2
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ^ 64 ∧ y = .int k := by cases y <;> simp_all [Param.areas]
  obtain ⟨i1, x1⟩ := List.getElem?_eq_some_iff.1 x1
  obtain ⟨i2, y3⟩ := List.getElem?_eq_some_iff.1 y1
  rw [List.drop_eq_getElem_cons i1, List.drop_eq_getElem_cons i2, x1, y3] at d
  have d0 := congrArg (·[0]?) d
  have d1 := congrArg (·[1]?) d
  simp only [Param.input, List.zip_cons_cons, List.flatMap_cons, inOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.getElem?_map, List.getElem?_drop, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero, Option.map_eq_some_iff] at d0 d1
  obtain ⟨a, a1, a2⟩ := d0
  obtain ⟨b, b1, b2⟩ := d1
  have : a.length = n := by simpa [cells, spanCells] using congrArg List.length a2
  simp only [List.getElem!_eq_getElem?_getD, a1, b1, Option.getD_some, little_of b2 hk, this] at h
  exact h ▸ y1

def shape (r : Row) (l : List Param) : Bool := l.zipIdx.all fun
  | (.buffer n _ _ o .., i) => (r.strings.contains i || n != 0) && match r.way with
    | .stores j _ => i == j || o.all (·.2 ≤ n)
    | _ => true
  | _ => true

theorem shape_get {r l} (h : shape r l = true) :
    (∀ i : Nat, l[i]? matches some (.buffer 0 ..) → i ∈ r.strings) ∧
    ∀ j n, r.way = .stores j n → ∀ (i : Nat) k a x o y p, i ≠ j → l[i]? = some (.buffer k a x o y p) → ∀ s ∈ o, s.2 ≤ k := by
  have get (i : Nat) a (e : l[i]? = some a) := List.all_eq_true.1 h (a, i) (List.mem_zipIdx_iff_getElem?.2 e)
  refine ⟨fun i e => ?_, fun j n w i k a x o y p ne e s hs => ?_⟩
  · split at e
    · rename_i c; simpa using (Bool.and_eq_true_iff.1 (get i _ c)).1
    · cases e
  · have := get i _ e
    simp only [w, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
    exact this.2.resolve_left ne s hs

theorem flat_of {l : List Param} (h : l.all (fun a => !a matches .pointers ..) = true) : ∀ a ∈ l, ¬a matches .pointers .. := fun a ha => by
  simpa using List.all_eq_true.1 h a ha

/-- A row of `R` has the name and fits the contract, whatever the lengths of the strings. -/
def Listed (R : List Row) (f : String) (μ : Meaning) : Prop := ∀ g, Like μ.sig g → ∃ r ∈ R, r.name = f ∧ Good r { μ with sig := g }

theorem Listed.of {R f} {μ : Meaning} (i : Nat) {r} (e : R[i]? = some r) (name : r.name = f)
    (h : ∀ (g : Sig) ns, Good r { μ with sig := { g with params := filled μ.sig.params ns, status := μ.sig.status } }) : Listed R f μ := fun g l =>
  let ⟨ns, k⟩ := like_filled l; ⟨r, List.mem_of_getElem? e, name, by rw [k]; exact h g ns⟩

/-- Closes what follows from the signature; `small`, the closure of the postcondition after a failure, and `strings` remain. -/
macro "listed " i:num : tactic => `(tactic| (
  refine .of $i rfl rfl fun g ns =>
    { arity := rfl, way := rfl, status := rfl, flat := flat_of rfl, empty := (shape_get rfl).1, inside := (shape_get rfl).2
      key := ?key, sure := ?sure, state := ?state, stores := ?stores, small := ?small, strings := ?strings }
  case key => first | (intro _ h; cases h; done) | (rintro _ ⟨⟩; exact ⟨_, _, rfl, by decide⟩)
  case sure => first | (intro h; cases h; done) | exact fun _ _ => id
  case state => first | (intro _ h; cases h; done) | (rintro _ ⟨⟩; exact ⟨_, _, rfl⟩)
  try case stores => (intro _ _ h; cases h; done)
  try case small => (intro h; cases h; done)
  try case strings => (intro _ h; cases h; done)))

theorem last {o : List Bytes} {n} (h : o.length = n + 1) : o.getLast! = o[n]! := by
  simp [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, h]

theorem kem_listed (K : MlKem.Keys) {P} (hP : P ∈ [Standards.Fips203.ML_KEM_512, Standards.Fips203.ML_KEM_768, Standards.Fips203.ML_KEM_1024]) (s N) : ∀ e ∈ MlKem.functions P K,
    Listed (kemRows s N (MlKem.ekRoom P) (MlKem.dkRoom P)) ("fastpq_mlkem" ++ s ++ "_" ++ e.1) e.2 := by
  have ek s (h : s ∈ K.ek P) : 4 ≤ s.1 := Nat.le_trans (by decide) (K.free P s (List.mem_append_left _ h))
  have dk s (h : s ∈ K.dk P) : 4 ≤ s.1 := Nat.le_trans (by decide) (K.free P s (List.mem_append_right _ h))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  simp only [MlKem.functions, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rcases hP with rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · listed 0
    · listed 1; exact fun _ i o _ h l => by rw [last (n := 2) l, h.2.1]; decide
    · listed 2; exact fun _ i o _ h l => by rw [last (n := 1) l, h.2.1]; decide
    · listed 3
      · exact fun _ i o _ h l => by rw [h.2.1]; decide
      · rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, ek⟩, fun _ _ _ _ h z => nomatch h.2.1.symm.trans z⟩
    · listed 4
      · exact fun _ i o _ h l => by rw [h.2.1]; decide
      · rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, dk⟩, fun _ _ _ _ h z => nomatch h.2.1.symm.trans z⟩
    · listed 5; rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, dk⟩, nofun⟩
    · listed 6
    · listed 7

theorem returns_small {P v pk σ s} (h : MlDsa.Returns P v pk σ s) : s < 2 ^ 32 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

theorem dsa_listed (K : MlDsa.Keys) {P} (hP : P ∈ [Standards.Fips204.ML_DSA_44, Standards.Fips204.ML_DSA_65, Standards.Fips204.ML_DSA_87]) (s N sign) : ∀ e ∈ MlDsa.functions P K,
    Listed (dsaRows s N sign (MlDsa.signerBytes P) (MlDsa.verifierBytes P)) ("fastpq_mldsa" ++ s ++ "_" ++ e.1) e.2 := by
  have sk s (h : s ∈ K.signer P) : 4 ≤ s.1 := Nat.le_trans (by decide) (K.free P s (List.mem_append_left _ h))
  have pk s (h : s ∈ K.verifier P) : 4 ≤ s.1 := Nat.le_trans (by decide) (K.free P s (List.mem_append_right _ h))
  obtain ⟨cs, cv⟩ := K.count P
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  simp only [MlDsa.functions, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rcases hP with rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · listed 0; exact fun _ i o _ h l => by rw [last (n := 2) l]; rcases h with h | h <;> rw [h.1] <;> decide
    · listed 1
      · exact fun _ i o _ h l => by rw [last (n := 1) l, h.2.1]; decide
      · exact List.forall_mem_cons.2 ⟨⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _] _ rfl rfl a.2.2.2.2.1, _, _, _, _, _, _, rfl, nofun⟩,
          List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _, _] _ rfl rfl a.2.2.2.2.2, _, _, _, _, _, _, rfl, nofun⟩⟩
    · listed 2; exact fun _ i o _ h l => by rw [last (n := 1) l, h.1]; decide
    · listed 3
      · refine fun _ i o _ h l => ?_
        rw [last (n := 0) l]; dsimp only [MlDsa.verifyMessage] at h; split at h
        · exact returns_small h
        · omega
      · exact List.forall_mem_cons.2 ⟨⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _] _ rfl rfl a.2.2.2.2.1, _, _, _, _, _, _, rfl, nofun⟩,
          List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _, _] _ rfl rfl a.2.2.2.2.2, _, _, _, _, _, _, rfl, nofun⟩⟩
    · listed 4; exact fun _ i o _ h l => by rw [last (n := 0) l]; exact returns_small h
    · listed 5
      · exact fun _ i o _ h l => by rcases h with h | h <;> rw [h.1] <;> decide
      · rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, sk⟩, fun _ _ _ _ h z e =>
          .inr ⟨e ▸ z, (h.resolve_left fun h => nomatch h.1.symm.trans z).2⟩⟩
    · listed 6
      · exact fun _ i o _ h l => by rcases h with h | h <;> rw [h.1] <;> decide
      · rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, sk⟩, fun _ _ _ _ h z e =>
          .inr ⟨e ▸ z, (h.resolve_left fun h => nomatch h.1.symm.trans z).2⟩⟩
    · listed 7
      · exact fun _ i o ⟨⟨k, p⟩, _⟩ h l => by rw [last (n := 1) l, (h k p).2.1]; decide
      · exact List.forall_mem_cons.2 ⟨⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _] _ rfl ((Nat.zero_add _).trans cs) a.2.2.2.2.2.1, _, _, _, _, _, _, rfl, nofun⟩,
          List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _, _] _ rfl ((Nat.zero_add _).trans (congrArg (· + 2) cs)) a.2.2.2.2.2.2,
            _, _, _, _, _, _, rfl, nofun⟩⟩
    · listed 8; exact fun _ i o ⟨k, p⟩ h l => by rw [last (n := 1) l, (h k p).1]; decide
    · listed 9
      · exact fun _ i o _ h l => by rcases h with h | h <;> rw [h.1] <;> decide
      · rintro _ _ ⟨⟩; exact ⟨by decide, ⟨_, rfl, pk⟩, fun _ _ _ _ h z e =>
          .inr ⟨e ▸ z, (h.resolve_left fun h => nomatch h.1.symm.trans z).2⟩⟩
    · listed 10
      · refine fun _ i o ⟨⟨k, p⟩, _⟩ h l => ?_
        rw [last (n := 0) l]; have h := h k p; split at h
        · exact returns_small h
        · omega
      · exact List.forall_mem_cons.2 ⟨⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _] _ rfl (congrArg (· + 1) cv) a.2.2.2.2.2.1, _, _, _, _, _, _, rfl, nofun⟩,
          List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _, _] _ rfl (congrArg (· + 3) cv) a.2.2.2.2.2.2,
            _, _, _, _, _, _, rfl, nofun⟩⟩
    · listed 11; exact fun _ i o ⟨k, p⟩ h l => by rw [last (n := 0) l]; exact returns_small (h k p)

theorem mu_listed : Listed [muRow] "fastpq_mldsa_mu" MlDsa.muC := by
  listed 0
  · exact fun _ i o _ h l => by rw [last (n := 1) l, h.2.2.1]; decide
  · exact List.forall_mem_cons.2 ⟨⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _] _ rfl rfl a.2.2.2.2.2.1, _, _, _, _, _, _, rfl, nofun⟩,
      List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_, _, _, _, _] _ rfl rfl a.2.2.2.2.2.2, _, _, _, _, _, _, rfl, nofun⟩⟩

theorem absorb_listed (Is) : Listed [absorbRow] "fastpq_sha3_absorb" (Sha3.absorbing Is) := by
  listed 0
  exact List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_] _ rfl rfl a.2.2.2.2.2, _, _, _, _, _, _, rfl, nofun⟩

theorem squeeze_listed (Is n) : Listed [squeezeRow] "fastpq_sha3_squeeze" (Sha3.squeezing Is n) := by
  cases n
  all_goals
    listed 0
    refine List.forall_mem_singleton.2 ⟨_, true, rfl, fun _ _ _ _ a => ?_, _, _, _, _, _, _, rfl, nofun⟩
    obtain ⟨-, _, h, -⟩ := fits_get a.2.1
    obtain ⟨x, e, k, -⟩ := h 2 _ rfl
    cases x <;> simp_all [Param.areas]

theorem Listed.mono {R R' f μ} (h : Listed R f μ) (k : R ⊆ R') : Listed R' f μ := fun g l => let ⟨r, a, b⟩ := h g l; ⟨r, k a, b⟩

theorem exposes {text arm} (c : checked text arm = true) {api : String → String → Meaning → Prop}
    (h : ∀ t f μ, api t (f ++ "_" ++ t) μ → Listed rows f μ) : Exposes (arch arm text) api := fun B _ _ _ g hc a l =>
  let ⟨_, hr, e, G⟩ := h _ _ _ a g l
  e ▸ ⟨public_of (.of c hr) G hc, refuses_of (.of c hr) G.toShaped B⟩

theorem cancel {f g t : String} (h : f ++ "_" ++ t = g ++ "_" ++ t) : f = g := (String.append_left_inj _).1 ((String.append_left_inj _).1 h)

theorem exposes_all {text arm} (c : checked text arm = true) : (∀ K, Exposes (arch arm text) (MlKem.api K)) ∧
    (∀ K, Exposes (arch arm text) (MlDsa.api K)) ∧ ∀ Is, Exposes (arch arm text) (Sha3.api Is) := by
  refine ⟨fun K => exposes c ?_, fun K => exposes c ?_, fun Is => exposes c ?_⟩
  · rintro t f μ ⟨s, hs, e, he, name, rfl⟩
    cases cancel name
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (kem_listed K (by simp) _ 512 e he).mono (by show kemRows _ _ 3520 5632 ⊆ _; intro _ h; simp [rows, h])
    · exact (kem_listed K (by simp) _ 768 e he).mono (by show kemRows _ _ 6976 10112 ⊆ _; intro _ h; simp [rows, h])
    · exact (kem_listed K (by simp) _ 1024 e he).mono (by show kemRows _ _ 11584 15744 ⊆ _; intro _ h; simp [rows, h])
  · rintro t f μ (⟨name, rfl⟩ | ⟨s, hs, e, he, name, rfl⟩)
    · cases cancel (g := "fastpq_mldsa_mu") name; exact mu_listed.mono (by simp [rows])
    cases cancel name
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (dsa_listed K (by simp) _ 44 74 e he).mono (by show dsaRows _ _ _ 29824 23168 ⊆ _; intro _ h; simp [rows, h])
    · exact (dsa_listed K (by simp) _ 65 100 e he).mono (by show dsaRows _ _ _ 49984 40832 ⊆ _; intro _ h; simp [rows, h])
    · exact (dsa_listed K (by simp) _ 87 142 e he).mono (by show dsaRows _ _ _ 83264 70784 ⊆ _; intro _ h; simp [rows, h])
  · rintro t f μ (⟨name, rfl⟩ | ⟨name, n, -, rfl⟩)
    · cases cancel (g := "fastpq_sha3_absorb") name; exact (absorb_listed Is).mono (by simp [rows])
    · cases cancel (g := "fastpq_sha3_squeeze") name; exact (squeeze_listed Is n).mono (by simp [rows])

theorem api : ∀ A ∈ [x86 Text.apiX86, a64 Text.apiA64],
    (∀ K, Exposes A (MlKem.api K)) ∧ (∀ K, Exposes A (MlDsa.api K)) ∧ ∀ Is, Exposes A (Sha3.api Is) :=
  List.forall_mem_cons.2 ⟨exposes_all x86_checked, List.forall_mem_singleton.2 (exposes_all a64_checked)⟩

end PQ.Api
