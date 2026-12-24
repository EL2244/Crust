import Proof.Kem.Lines
import Proof.Kem.Packer
/-! # The claim on lanes for a routine implies its contract -/
namespace PQ.Lanes
open Isa

/-- As `Claim.Gives`, with the claim used for all values of the variables. -/
def Claim.Yields (C : Claim) (μ : Meaning) : Prop :=
  ∀ x, μ.pre (cut μ.sig.inSizes x) → (∃ ν, C.Pre ν x) ∧
    ∀ y, (∀ ν, C.Pre ν x → C.Post ν y) → μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes y)

theorem Claim.Yields.use {C : Claim} {μ : Meaning} {f : Fn} (g : C.Yields μ) (m : C.Met f)
    (s : start μ.sig.inSizes μ.sig.inSizes.length ≤ μ.sig.size) (F : Calls) (x : List W)
    (h : μ.pre (cut μ.sig.inSizes (μ.sig.words x))) :
    f.Pre F x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval F x)) := by
  have e : cut μ.sig.inSizes (μ.sig.words x) = cut μ.sig.inSizes x := cut_congr _ _ _ fun k hk => by
    have : k < μ.sig.size := by omega
    simp [Sig.words, this]
  rw [e] at h ⊢
  obtain ⟨⟨ν, p⟩, k⟩ := g x h
  exact ⟨(m F ν x p).1, k _ fun ν p => (m F ν x p).2⟩

end PQ.Lanes
namespace PQ.Kem
open Isa Lanes Math.Kem
open Spec.Kem hiding piece
open Math.Dsa hiding at_poly poly_ext
open Spec.Keccak (little)

theorem signed_eq (x : List W) (w n c l : Nat) (hc : c = 8 ∨ c = 16) (h : c * (l + 1) ≤ 8 * n) :
    signed c (bytesOf (x.drop w) n) l = (piece w c l true).of x := by
  have e := digit_bytes x w n c l (by rcases hc with rfl | rfl <;> omega) h
  show _ = bits (x.getD (w + c * l / 64) 0).toNat (c * l % 64) c true
  simp only [signed, bits, BitVec.toInt, BitVec.toNat_ofNat, Bool.true_and, decide_eq_true_eq]
  rw [← digit, e]
  split <;> split <;> omega

theorem Form.inside {F : Form} (h : F.width * F.words % 64 = 0) {l} (hl : l < F.words) : F.width * (l + 1) ≤ 8 * F.size := by
  have := Nat.mul_le_mul_left F.width (show l + 1 ≤ F.words from hl)
  unfold Form.size; omega

theorem sum_moved {ν : Nat → Int} {base : Nat} {f : Poly} (s : St ν base f) : ∀ l : List (Int × Nat), l.all (·.2 < 256) = true →
    (3329 : Int) ∣ (moved base l).eval ν - sum f l
  | [], _ => by simp [moved, Lin.eval, sumTerms, sum]
  | t :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have a := sum_moved s r h.2
    have b := Int.dvd_mul_of_dvd_right (z_eq.1 (s.2 _ h.1)) (b := t.1)
    simp only [moved, Lin.eval, List.map_cons, sumTerms, sum, Int.mul_sub] at *
    omega

def Form.ok (F : Form) : Bool :=
  (F.width * F.words % 64 == 0 && (F.width == 8 || F.width == 16)) && (List.range F.words).all fun l => (F.terms l).all (·.2 < 256)

def In.ok (T : Target) : In → Bool
  | .form s => (T.form s).ok
  | .bits n | .skip n => n % 8 == 0

def Out.ok (T : Target) : Out → Bool
  | .form s _ => (T.form s).ok
  | .squeeze d _ => [1, 4, 5, 10, 11].contains d
  | _ => true

def Out.sizes (T : Target) : Out → List Nat
  | .form s _ => [(T.form s).size]
  | .pack12 _ => [384]
  | .squeeze d _ => [32 * d]
  | .unpack => [512, 8]

def Job.ok (J : Job) (T : Target) : Bool :=
  (J.meaning T 0).sig.inSizes == J.ins.map (In.size T) && (J.out.sizes T).isPrefixOf (J.meaning T 0).sig.outSizes &&
  J.ins.all (In.ok T) && J.out.ok T && J.out.expr.ok J.ins && ordered (J.claim T).free (J.claim T).lines

/-! ## Inputs -/

/-- The values of the free variables. -/
def In.value (f : Poly) (b : Bytes) (v : Nat) : In → Int
  | .form _ => (f[v]!).val
  | _ => digit 1 (little b) v

def values (g : Nat → Poly) (i : List Bytes) : List In → Nat → Nat → Int
  | [], _, _ => 0
  | a :: r, j, v => if v < a.vars then a.value (g j) i[j]! v else values g i r (j + 1) (v - a.vars)

theorem values_at (g i) : ∀ (ins : List In) (j₀ j : Nat) (a : In), ins[j]? = some a → ∀ t < a.vars,
    varAt ins j + t < varAt ins ins.length ∧
    values g i ins j₀ (varAt ins j + t) = a.value (g (j₀ + j)) i[j₀ + j]! t
  | b :: r, j₀, 0, a, e, t, ht => by
    obtain rfl : b = a := by simpa using e
    simp [varAt, values, ht]; omega
  | b :: r, j₀, j + 1, a, e, t, ht => by
    obtain ⟨h1, h2⟩ := values_at g i r (j₀ + 1) j a (by simpa using e) t ht
    have e1 : varAt (b :: r) (j + 1) = b.vars + varAt r j := by simp [varAt]
    have e2 : varAt (b :: r) (b :: r).length = b.vars + varAt r r.length := by simp [varAt]
    rw [e1, e2, values, ite_eq_right (by omega), show b.vars + varAt r j + t - b.vars = varAt r j + t by omega, h2,
      show j₀ + 1 + j = j₀ + (j + 1) by omega]
    exact ⟨by omega, rfl⟩

theorem bits_range (x lo len : Nat) : 0 ≤ bits x lo len false ∧ bits x lo len false ≤ 2 ^ len - 1 := by
  have := Nat.mod_lt (x >>> lo) (Nat.two_pow_pos len)
  simp only [bits, Bool.false_and, Bool.false_eq_true, ite_false]
  have e : ((2 ^ len : Nat) : Int) = 2 ^ len := by simp
  omega

theorem in_range {T : Target} {x : List W} : ∀ (ins : List In) (w : Nat), ins.all (In.ok T) = true →
    (∀ j s, ins[j]? = some (.form s) → ∀ l < (T.form s).words,
      (T.form s).lo ≤ (piece (w + start (ins.map (In.size T)) j) (T.form s).width l true).of x ∧
      (piece (w + start (ins.map (In.size T)) j) (T.form s).width l true).of x ≤ (T.form s).hi) → InRange x w (ins.map (In.words T))
  | [], _, _, _ => trivial
  | a :: r, w, ok, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have c : (a.words T).count = (a.size T + 7) / 8 := by
      cases a <;> simp only [In.ok, Form.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok <;>
        simp only [In.words, In.size, Form.size] <;> omega
    refine ⟨fun j t hj ht => ?_, in_range r _ ok.2 fun j s e l hl => ?_⟩
    · cases a with
      | form s =>
        simp only [In.ok, Form.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
        simp only [In.words, Form.size] at hj ht ⊢
        have h := h 0 s rfl
        simp only [piece, start, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h
        obtain ⟨⟨⟨o1, o2 | o2⟩, -⟩, -⟩ := ok <;> rw [o2] at o1 hj ht h ⊢
        · have := h (8 * j + t) (by omega)
          rwa [show 8 * (8 * j + t) / 64 = j by omega, show 8 * (8 * j + t) % 64 = t * 8 by omega] at this
        · have := h (4 * j + t) (by omega)
          rwa [show 16 * (4 * j + t) / 64 = j by omega, show 16 * (4 * j + t) % 64 = t * 16 by omega] at this
      | bits n => exact bits_range ..
      | skip n => exact bits_range ..
    · have := h (j + 1) s (by simpa using e) l hl
      rwa [show w + start ((a :: r).map (In.size T)) (j + 1) = w + (a.words T).count + start (r.map (In.size T)) j by
        simp [start, c]; omega] at this

theorem string_at {T : Target} {ins : List In} {j a} (e : ins[j]? = some a) (x : List W) :
    (cut (ins.map (In.size T)) x)[j]! = bytesOf (x.drop (start (ins.map (In.size T)) j)) (a.size T) := by
  have hj := (List.getElem?_eq_some_iff.1 e).1
  rw [cut_at _ _ _ (by simpa using hj)]; simp [List.getElem!_eq_getElem?_getD, e]

/-- Values for the variables, from polynomials that the inputs hold. -/
theorem premise {T : Target} {J : Job} {g x} (ok : J.ins.all (In.ok T) = true) (o : ordered (J.claim T).free (J.claim T).lines = true)
    (h : T.Given J.ins g (cut (J.ins.map (In.size T)) x)) :
    ∃ ν, (J.claim T).Pre ν x ∧ Df T ν (J.claim T).free (J.claim T).lines ∧
      Env ν (varAt J.ins) J.ins g (cut (J.ins.map (In.size T)) x) := by
  generalize hi : cut (J.ins.map (In.size T)) x = i at h
  obtain ⟨ν, a, d, d'⟩ := (J.claim T).values o (values g i J.ins 0)
  have V := fun j b e t ht => (fun (k : _ ∧ _) => (a _ k.1).trans k.2) (values_at g i J.ins 0 j b e t ht)
  simp only [Nat.zero_add] at V
  have S : ∀ j s, J.ins[j]? = some (.form s) → St ν (varAt J.ins j) (g j) := fun j s e =>
    ⟨(h j s e).1, fun t ht => by rw [V j _ e t ht]; exact z_val _⟩
  have H : ∀ j s, J.ins[j]? = some (.form s) → ∀ l < (T.form s).words,
      signed (T.form s).width i[j]! l = (piece (start (J.ins.map (In.size T)) j) (T.form s).width l true).of x := fun j s e l hl => by
    have ob := List.all_eq_true.1 ok _ (List.mem_of_getElem? e)
    simp only [In.ok, Form.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ob
    rw [← hi, string_at e]; exact signed_eq _ _ _ _ _ ob.1.2 (Form.inside ob.1.1 hl)
  refine ⟨ν, ⟨d, in_range _ 0 ok fun j s e l hl => ?_, fun p hp => ?_, fun _ hw => nomatch hw⟩, d', fun j f => ?_, fun j n b t ht => ?_⟩
  · rw [Nat.zero_add, ← H j s e l hl]; exact ⟨((h j s e).2 l hl).1, ((h j s e).2 l hl).2.1⟩
  · obtain ⟨⟨b, j⟩, m, hp⟩ := List.mem_flatMap.1 hp
    have e : J.ins[j]? = some b := List.mem_zipIdx_iff_getElem?.1 m
    have ob := List.all_eq_true.1 ok b (List.mem_of_getElem? e)
    cases b with
    | form s =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
      have hl := List.mem_range.1 hl
      simp only [In.ok, Form.ok, Bool.and_eq_true, List.all_eq_true (l := List.range _), List.mem_range] at ob
      have a1 := sum_moved (S j s e) _ (ob.2 l hl)
      have a2 := ((h j s e).2 l hl).2.2
      rw [H j s e l hl] at a2
      show ((3329 : Nat) : Int) ∣ _
      simp only [q] at a2; dsimp only; omega
    | bits n =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      have ht := List.mem_range.1 ht
      show Field.of _ _ = ν _
      rw [V j _ e t ht, piece_of x _ n 1 t (by omega) (by omega), ← hi, string_at e]; rfl
    | skip n => exact nomatch hp
  · unfold formIn at f; split at f
    · exact S j _ ‹_›
    · cases f
  · exact V j (.bits n) (by simpa [bitsIn] using b) t ht

/-! ## Results -/

theorem form_holds {F : Form} {ν base f} {y : List W} {r} (ok : F.ok = true) (s : St ν base f)
    (h : ∀ p ∈ formFacts F base, p.Holds 3329 ν y) : F.Holds (cut (F.size :: r) y)[0]! f := by
  simp only [Form.ok, Bool.and_eq_true, List.all_eq_true (l := List.range _), List.mem_range, Bool.or_eq_true, beq_iff_eq] at ok
  refine ⟨s.1, fun l hl => ?_⟩
  have a := h _ (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))
  have b := h _ (List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))
  have c := sum_moved s _ (ok.2 l hl)
  have e : signed F.width (cut (F.size :: r) y)[0]! l = (piece 0 F.width l true).of y := signed_eq y 0 _ _ l ok.1.2 (Form.inside ok.1.1 hl)
  simp only [Fact.Holds, q] at a b ⊢
  rw [e]; omega

theorem encoded {ν : Nat → Int} {base d : Nat} {y : List W} {F r : List Nat} (hl : F.length = 256) (lt : ∀ x ∈ F, x < 2 ^ d)
    (hF : ∀ i < 256, ν (base + i) = ((F[i]! : Nat) : Int)) (h : ∀ p ∈ packed 0 d base, p.Holds 3329 ν y) :
    (cut (32 * d :: r) y)[0]! = byteEncode d F := by
  have e := packed_holds (F := fun i => F[i]!) hF h
  have : (List.range 256).map (fun i => F[i]!) = F := List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [h2]
  rw [this] at e
  refine eq_of_little (by simp [cut, length_byteEncode d hl]) ?_
  rw [byteEncode_eq d hl lt, little_integerToBytes, Nat.mod_eq_of_lt (by
    have := join_lt lt; rwa [hl, show d * 256 = 8 * (32 * d) by omega] at this)]
  exact e

theorem packer_mod (s d : Nat) {a b c : Int} (h : (3329 : Int) ∣ a - c - b) :
    Small.eval (packer s d c) [a] = Small.eval (packer s d 0) [b] := by
  have : (-(1665 ^ s % 3329 * c) + 1665 ^ s % 3329 * a) % 3329 = (-(1665 ^ s % 3329 * 0) + 1665 ^ s % 3329 * b) % 3329 := by
    have := Int.dvd_mul_of_dvd_right h (b := 1665 ^ s % 3329)
    rw [Int.mul_sub, Int.mul_sub] at this; omega
  simp only [packer, Small.eval, runSteps, Step.eval, Lin.eval, sumTerms, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ, Int.zero_add, Int.add_zero, Nat.cast_ofNat, this]
  rfl

theorem Job.gives {J : Job} {T : Target} {s : Nat} (ok : J.ok T = true) : (J.claim T).Yields (J.meaning T s) := by
  simp only [Job.ok, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, o1⟩, o2⟩, o3⟩, o4⟩ := ok
  intro x
  obtain ⟨more, e2⟩ := List.isPrefixOf_iff_prefix.1 e2
  rw [show (J.meaning T s).sig.inSizes = _ from e1, show (J.meaning T s).sig.outSizes = _ from e2.symm]
  refine fun ⟨g, h⟩ => ⟨let ⟨ν, p, _⟩ := premise o1 o4 h; ⟨ν, p⟩, fun y k g h => ?_⟩
  obtain ⟨ν, p, d, E⟩ := premise o1 o4 h
  have post := k ν p
  have st := lines_st E _ _ o3 (Def.left d)
  have d2 := Def.right d rfl
  simp only [Job.claim, Claim.Post] at post d2 d st
  generalize cut (J.ins.map (In.size T)) x = i at *
  generalize J.out = out at *
  cases out with
  | form sh e => exact form_holds o2 st post
  | pack12 e =>
    refine encoded (d := 12) (by rw [List.length_map]; exact st.1) (fun v hv => ?_) (fun t ht => ?_) post
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv; have := a.isLt; simp only [q] at this; omega
    · have l : t < (e.eval g i).length := st.1 ▸ ht
      rw [Def.at d2 ht, Line.eval]
      have := val_z (ν (((Out.pack12 e).expr.lines T (varAt J.ins) (varAt J.ins J.ins.length)).2 + t))
      rw [show z _ = _ from st.2 t ht] at this
      simpa [l, Out.expr] using this.symm
  | squeeze c e =>
    have hc : c ∈ [1, 4, 5, 10, 11] := by simpa [Out.ok] using o2
    refine encoded (by rw [List.length_map]; exact st.1) (fun v hv => ?_) (fun t ht => ?_) post
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · have l : t < (e.eval g i).length := st.1 ▸ ht
      have sm : (small T).getD (12 + c) [] = packer (scale T c) c (lift T c) := by
        have : c < 12 := by simp at hc; omega
        simp [small, List.getElem?_append_right, this]
      rw [(Def.right d2 (length_block ..)).at ht, Line.eval, sm, List.map_cons, List.map_nil, (Def.left d2).at ht]
      have a := Int.dvd_mul_of_dvd_right (z_eq.1 (st.2 t ht)) (b := 2 ^ scale T c)
      rw [packer_mod _ _ (b := 2 ^ scale T c * ((e.eval g i)[t]!).val % 3329) (by
        simp only [Line.eval, Lin.eval, sumTerms, Int.mul_sub, Out.expr] at *; omega), pack_right (scale T c, c) (by
          unfold scale; split
          · rw [(‹_ ∧ _› : c = 1 ∧ _).1]; decide
          · revert hc; clear * -; revert c; decide) _ (Fin.isLt _)]
      simp [l]
  | unpack =>
    refine ⟨form_holds (F := ⟨16, 256, 0, 4095, fun j => [(1, j)]⟩) (r := 8 :: more) (by decide +kernel) st
      fun p hp => post p (List.mem_append_left _ hp), ?_⟩
    have w := post _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have e : (little (cut (512 :: 8 :: more) y)[1]! : Int) = Field.of ⟨64, 0, 64, false⟩ y := by
      have := piece_of y 64 8 64 0 (by omega) (by omega)
      have lt := little_lt (bytesOf (y.drop 64) 8)
      rw [digit, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using lt)] at this
      exact this.symm
    simp only [Fact.Holds, ← e, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at w
    have x := fun t (ht : t < 256) => decode_exact E o3 (Def.left d) ht
    show little (cut (512 :: 8 :: more) y)[1]! = 0 ↔ _
    rw [← Int.ofNat_inj, Nat.cast_zero, w, byteDecode_eq, digits]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Out.expr, PE.lines, q]
    exact forall_congr' fun t => forall_congr' fun ht => by rw [x t ht]; omega

theorem select_gives {T : Target} {n s : Nat} (hn : n % 8 = 0) (o : ordered (selectClaim n).free (selectClaim n).lines = true) :
    (selectClaim n).Yields (select T n s) := by
  intro x _
  obtain ⟨ν, a, d, d'⟩ := (selectClaim n).values o fun v => (piece 0 8 v).of x
  have p : (selectClaim n).Pre ν x := ⟨d, ⟨fun _ _ _ _ => bits_range .., trivial⟩, fun p hp => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    exact (a v (List.mem_range.1 hv)).symm, fun _ hw => nomatch hw⟩
  refine ⟨⟨ν, p⟩, fun y k => ?_⟩
  have post := k ν p
  have byte : ∀ (x : List W) w m t, t < m → (piece 0 8 (8 * w + t)).of x = ((bytesOf (x.drop w) m)[t]!).toNat := fun x w m t ht => by
    have lt : ∀ v ∈ (bytesOf (x.drop w) m).map (·.toNat), v < 2 ^ 8 := fun v hv => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hv; exact y.isLt
    have : piece 0 8 (8 * w + t) = piece w 8 t := by simp only [piece]; congr 1 <;> omega
    rw [this, piece_of x w m 8 t (by omega) (by omega), little_eq, digit_join lt]
    simp [ht]
  have ext : ∀ {a b : Bytes} {m}, a.length = m → b.length = m → (a = b ↔ ∀ t < m, ((a[t]!).toNat : Int) = (b[t]!).toNat) :=
    fun ha hb => ⟨fun e _ _ => e ▸ rfl, fun h => List.ext_getElem (ha.trans hb.symm) fun t h1 h2 =>
      BitVec.eq_of_toNat_eq (by simpa [h1, h2] using h t (ha ▸ h1))⟩
  have e : (4 + (4 + (n + 7) / 8)) * 8 = 64 + n := by omega
  have e1 : (select T n s).sig.inSizes = [32, 32, n, n] := by unfold select; cases T.a64 <;> rfl
  have e2 : (select T n s).sig.outSizes = [32] := by unfold select; cases T.a64 <;> rfl
  rw [e1, e2]
  show bytesOf (y.drop 0) 32 = if bytesOf ((x.drop 4).drop 4) n = bytesOf (((x.drop 4).drop 4).drop ((n + 7) / 8)) n then bytesOf (x.drop 0) 32
    else bytesOf (x.drop 4) 32
  simp only [List.drop_drop]
  simp only [selectClaim] at a d' post
  have df : ∀ t < n, ν (64 + 2 * n + t) = ((bytesOf (x.drop (4 + 4)) n)[t]!).toNat - ((bytesOf (x.drop (4 + 4 + (n + 7) / 8)) n)[t]!).toNat := fun t ht => by
    rw [(Def.left d').at ht, ← byte _ _ _ _ ht, ← byte _ _ _ _ ht, ← a _ (by omega), ← a _ (by omega),
      show 8 * (4 + 4 + (n + 7) / 8) + t = 64 + n + t by omega]
    simp [lin, Line.eval, Lin.eval, sumTerms, Int.sub_eq_add_neg]
  have r := Def.right d' (length_block ..)
  have same : ν (64 + 2 * n + n + 1) = 1 - (if ν (64 + 3 * n) = 0 then 0 else 1) := by
    have h0 := r 0 _ rfl
    rw [r 1 _ rfl, show 64 + 3 * n = 64 + 2 * n + n + 0 by omega]
    simp only [Line.eval, Lin.eval, sumTerms] at h0 ⊢
    rw [h0]; split <;> rfl
  have any : ν (64 + 3 * n) = 0 ↔ bytesOf (x.drop (4 + 4)) n = bytesOf (x.drop (4 + 4 + (n + 7) / 8)) n := by
    have := r 0 _ rfl
    rw [show 64 + 3 * n = 64 + 2 * n + n + 0 by omega, this, ext (length_bytesOf ..) (length_bytesOf ..)]
    simp only [Line.eval, ite_eq_left_iff, Int.one_ne_zero, imp_false, Decidable.not_not, List.all_eq_true, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, beq_iff_eq]
    exact forall_congr' fun t => forall_congr' fun ht => by rw [df t ht]; omega
  have out : ∀ t < 32, (((bytesOf (y.drop 0) 32)[t]!).toNat : Int) = if ν (64 + 3 * n) = 0 then ν t else ν (32 + t) := fun t ht => by
    have h1 := post _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    have h2 := (Def.right (a := [_, _]) r rfl).at ht
    rw [← byte _ _ _ _ ht, Nat.mul_zero, Nat.zero_add, show (piece 0 8 t).of y = _ from h1,
      show 64 + 3 * n + 2 + t = 64 + 2 * n + n + [0, 0].length + t by simp; omega]
    rw [show 64 + 2 * n + n + 1 = 64 + 3 * n + 1 by omega] at same
    refine h2.trans ?_
    by_cases c : ν (64 + 3 * n) = 0 <;> simp [Line.eval, Small.eval, runSteps, Step.eval, Lin.eval, sumTerms, same, c]
  split <;> rename_i c <;> refine (ext (length_bytesOf ..) (length_bytesOf ..)).2 fun t ht => ?_
  · rw [out t ht, ite_eq_left (any.2 c), a _ (by omega), ← byte _ _ _ _ ht, Nat.mul_zero, Nat.zero_add]
  · rw [out t ht, ite_eq_right (mt any.1 c), a _ (by omega), ← byte _ _ _ _ ht]

end PQ.Kem
