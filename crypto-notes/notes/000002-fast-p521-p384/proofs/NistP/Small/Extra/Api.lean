import NistP.Small.Check.ExtraApi
import NistP.Small.Macro
/-! # What the further functions of fastp.h on secrets promise (statements), and their trees -/
namespace NistP.Small.Extra
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree Sig SigHom)
variable (C : Curve) (K : Consts) (ι : ℕ → List ℕ)

/-- The inputs: strings of the right lengths.  The first 32 bytes of r are the seed, which are arbitrary. -/
structure Strings (n : ℕ) (d k h x y r : Bytes) (a : ℕ) : Prop where
  scalar : a = 6 → ι 0 = values d ∧ d.length = C.bytes
  scalars : a ∈ [8, 9] → ι 0 = values d ∧ d.length = 8 * C.bytes
  nonces : a = 9 → ι 1 = values k ∧ k.length = 8 * C.bytes
  digests : a = 9 → ι 2 = values h ∧ h.length = 8 * n
  point : a ∈ [6, 7, 10] → (ι 3 = values x ∧ x.length = C.bytes) ∧ ι 4 = values y ∧ y.length = C.bytes
  seed : a = 6 → ι 5 = values r ∧ 32 ≤ r.length
  secret : a ∈ [8, 9] → HasComb K 1 ι C.G

/-- The bytes of the points with these coordinates -/
noncomputable def written (l : List ℕ) (u v : ℕ → C.F) : Bytes := l.flatMap fun i => beBytes C.bytes (u i).val ++ beBytes C.bytes (v i).val

/-- The status and the bytes of the output. -/
def Answer (n : ℕ) (d k h x y : Bytes) : ℕ → List (List ℕ) → Prop
  | 6, out => if InRange C d ∧ ∃ P, Names C x y P then ∃ P u v, Names C x y P ∧ IsAff ((beNat d : C.S) • P) u v ∧ out = [0] :: shown (beBytes C.bytes u.val ++ beBytes C.bytes v.val)
    else out = refusal (2 * C.bytes)
  | 7, out => out = [[if ∃ P, Names C x y P then 0 else 1]]
  | 8, out => if ∀ i < 8, InRange C (part C.bytes d i) then ∃ u v, (∀ i < 8, IsAff ((beNat (part C.bytes d i) : C.S) • C.G) (u i) (v i)) ∧ out = [0] :: shown (written C eight u v)
    else out = refusal (16 * C.bytes)
  | 9, out => let signs (i a b : ℕ) := C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (Exec.bits2int C.toParams (part n h i) : ℕ) a b
    if n ≤ longest C.bits ∧ ∀ i < 8, InRange C (part C.bytes d i) ∧ InRange C (part C.bytes k i) ∧ ∃ a b : C.S, C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (Exec.bits2int C.toParams (part n h i) : ℕ) a b then
      ∃ a b : ℕ → ℕ, (∀ i < 8, a i < C.n ∧ b i < C.n ∧ signs i (a i) (b i)) ∧ out = [0] :: shown (eight.flatMap fun i => beBytes C.bytes (a i) ++ beBytes C.bytes (b i))
    else out = refusal (16 * C.bytes)
  | _, out => if ∃ P, Names C x y P then ∃ P u v, Names C x y P ∧ (∀ j ∈ List.range' 1 (n - 1), IsAff ((2 ^ place C.bits n j : C.S) • P) (u j) (v j)) ∧
      out = [0] :: shown (x ++ y ++ written C (List.range' 1 (n - 1)) u v) else out = refusal (2 * C.bytes * n)

section
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g)
include H
theorem zeros_map (n) : (zeros S n).map g = zeros T n := by simp [zeros, RTree.map, H.num]
theorem multiples_map (n) : ∀ l out, (multiples S K n l out).map g = multiples T K n l (out.map g)
  | [], _ => by simp [multiples, RTree.map, H.num]
  | j :: l, out => point_map K H (zeros_map H _) fun t => by
    have a := run_map K H 20 ((0, power S K (place K.bits n j)) :: t) H.inp
    have p : g (power S K (place K.bits n j)) = power T K (place K.bits n j) := by simp [power, f_map H, H.num, Function.comp_def]
    simp only [program, pairs, List.map_cons, p] at a
    simp only [pairs, a, RTree.map, needs_map, vals_map, nth_map H, zeros_map H, multiples_map n l, List.map_append, List.map_tail]
theorem api_map (a n early) : (api S K a n early).map g = api T K a n early := by
  unfold api
  split
  · exact point_map K H (zeros_map H _) fun l => by split; exacts [rfl, (run_map K H 20 l H.inp).symm]
  · have a := run_map K H 9 [(10, load S K 3), (11, load S K 4), (13, S.num K.b)] H.inp
    simp only [program, pairs, List.map_cons, List.map_nil, load_map H, H.num] at a
    simp [checkPoint, a, RTree.map, needs_map, vals_map, nth_map H, status_map H, isZero, f_map H, load_map H, H.num]
  · split; exacts [rfl, keys8_natural K H]
  · split; · exact zeros_map H _
    have a := digests8_natural K n (with_hom H [(0, S.inp 2)] H.inp)
    have b (v : List δ) := signs8_natural K (with_hom H (eight.map fun i => (50 + i, kept S v (1 + i))) H.inp)
    simp only [pairs, List.map_cons, List.map_nil, H.inp, List.map_map, Function.comp_def] at a b
    split; · simp only [← a, needs_map, RTree.map, List.map_nil]
    simp only [sign8, ← a, vals_map, kept_map H, ← b, needs_map, RTree.map, List.map_append]
  · rw [multiples_map K H]; simp [H.call, H.inp, Function.comp_def]
end

variable {C K ι} {R : C.S} {n a : ℕ} {d k h x y r : Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

theorem Strings.congr {ι' : ℕ → List ℕ} (o : K.Of C R) (e : ∀ i < rawBase, ι' i = ι i) (I : Strings C K ι n d k h x y r a) : Strings C K ι' n d k h x y r a := by
  have z (i) (hi : i < 6 := by decide) : ι' i = ι i := e i (by unfold rawBase; omega)
  exact ⟨z 0 ▸ I.scalar, z 0 ▸ I.scalars, z 1 ▸ I.nonces, z 2 ▸ I.digests, z 3 ▸ z 4 ▸ I.point, z 5 ▸ I.seed, fun c => (I.secret c).congr e (o.few 1 (by decide))⟩

theorem zeros_hold (m) : (zeros (S) m).Holds (D) (refusal m) := ⟨by simp, rfl⟩

theorem checkPoint_real (o : K.Of C R) (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes) :
    (checkPoint (S) K).Holds (D) [[if ∃ P, Names C x y P then 0 else 1]] := by
  simp only [checkPoint, load_real ex (lx.trans o.size.symm), load_real ey (ly.trans o.size.symm), num_real, o.p, with_real, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
  refine fork_if (by simp) (fun hx => fork_if (by simp) (fun hy => ?_) fun c => ?_) fun c => ?_
  · obtain ⟨σ, η, t, H, ct, -⟩ := curveTest_real (R := R) (K := K) (ι := laid [(10, [beNat x]), (11, [beNat y]), (13, [K.b])] (S).inp) hx hy rfl rfl (congrArg ([·]) o.b)
    obtain ⟨v, n⟩ := vals_of ct ⟨_, _, rfl⟩
    rw [v, nth_real]
    simp only [List.getD_cons_succ, List.getD_cons_zero, zero_real, ZMod.val_eq_zero, offBy_zero]
    refine fork_if n (fun on => ?_) fun on => ?_
    · obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn on
      rw [if_pos ⟨P, hx, hy, hP⟩]; exact status_holds 0
    · rw [if_neg fun ⟨_, h⟩ => on h.2.2.eqn]; exact status_holds 1
  · rw [if_neg fun ⟨_, h⟩ => c h.2.1]; exact status_holds 1
  · rw [if_neg fun ⟨_, h⟩ => c h.1]; exact status_holds 1

theorem Names.unique {P Q : C.Point} (a : Names C x y P) (b : Names C x y Q) : P = Q := a.2.2.point_eq b.2.2

theorem multiples_real (o : K.Of C R) (w : Writable (K.shape 2) true) (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes) {P} (hP : Names C x y P) (big : C.n < 256 ^ C.bytes) :
    ∀ (l : List ℕ) (out : Bytes), (∀ j ∈ l, 2 ^ place C.bits n j < C.n) → ∃ u v : ℕ → C.F, (∀ j ∈ l, IsAff ((2 ^ place C.bits n j : C.S) • P) (u j) (v j)) ∧
      (multiples (S) K n l (shown out)).Holds (D) ([0] :: shown (out ++ written C l u v))
  | [], out, _ => ⟨0, 0, nofun, by simp, by simp [written, num_real]⟩
  | j :: l, out, lt => by
    have lj := lt j (.head _)
    have bn : beNat (beBytes C.bytes (2 ^ place C.bits n j)) = 2 ^ place C.bits n j := beNat_beBytes (lj.trans big)
    obtain ⟨u0, v0, a0⟩ : ∃ u v, IsAff ((2 ^ place C.bits n j : C.S) • P) u v := exists_isAff (smul_ne_zero (pow_ne_zero _ two_S) hP.2.2.ne_zero)
    obtain ⟨u, v, a, b⟩ := multiples_real o w ex ey lx ly hP big l (out ++ (beBytes C.bytes u0.val ++ beBytes C.bytes v0.val)) fun i hi => lt i (.tail _ hi)
    have same (i) (hi : i ∈ l) (c : i = j) : u i = u0 ∧ v i = v0 := (a i hi).unique (c ▸ a0)
    refine ⟨fun i => if i = j then u0 else u i, fun i => if i = j then v0 else v i, fun i hi => by
      by_cases c : i = j
      · simpa [c] using a0
      · simpa [c] using a i ((List.mem_cons.1 hi).resolve_left c), ?_⟩
    have wr : written C (j :: l) (fun i => if i = j then u0 else u i) (fun i => if i = j then v0 else v i) = beBytes C.bytes u0.val ++ beBytes C.bytes v0.val ++ written C l u v := by
      simp only [written, List.flatMap_cons, if_true]
      exact congrArg _ (List.flatMap_congr fun i hi => by split; exacts [by rw [(same i hi ‹_›).1, (same i hi ‹_›).2], rfl])
    obtain ⟨_, t, rfl⟩ := point_real o (seed := false) (sd := []) nofun w ex ey lx ly (Q := (· = [0] :: shown (out ++ (beBytes C.bytes u0.val ++ beBytes C.bytes v0.val) ++ written C l u v)))
      (bad := zeros (S) (2 * K.size * n)) (go := fun tables => let t := times (with' (S) ((0, power (S) K (place K.bits n j)) :: tables)) K 2 true
        .fork (needs t) (nth (S) (vals t) 0) (zeros (S) (2 * K.size * n)) (multiples (S) K n l (shown out ++ (vals t).tail))) (fun c => absurd ⟨P, hP⟩ c) fun Q t hQ hc _ => by
        obtain rfl := Names.unique hP hQ
        have pw : power (S) K (place K.bits n j) = values (beBytes C.bytes (2 ^ place C.bits n j)) := by
          show List.flatten _ = _
          simp only [num_real, o.size, o.bits, beBytes_values, shown, values]
          generalize beBytes _ _ = L; induction L <;> simp [*]
        obtain ⟨u1, v1, a1, b1⟩ := times_real (ι := laid ([(0, power (S) K (place K.bits n j))] ++ t) ι) o (i := 2) (by simp) true hP.2.2.ne_zero (hc _ _ (by simp)) pw (by simp) (by rw [bn]; positivity) (by rwa [bn])
        rw [bn, Nat.cast_pow, Nat.cast_ofNat] at a1
        obtain ⟨rfl, rfl⟩ := a1.unique a0
        obtain ⟨e1, e2⟩ := vals_of b1 ⟨_, _, rfl⟩
        refine ⟨_, ⟨e2, 0, ?_, ?_⟩, rfl⟩
        · exact (congrArg (nth (S) · 0) e1).trans rfl
        · rw [if_neg (by simp)]
          exact (congrArg (fun z => (multiples (S) K n l (shown out ++ List.tail z)).Holds (D) _) e1).mpr (by simpa [shown] using b)
    rw [wr, ← List.append_assoc]; exact t

/-- STATUS: the trees give the answers; or a secret is out of range, and the run on it is reached. -/
theorem api_real (o : K.Of C R) (w : Writable (K.shape 2) true) (ha : a ∈ [6, 7, 8, 9, 10]) (I : Strings C K ι n d k h x y r a)
    (short : a = 9 → n ≤ longest C.bits → 8 * min n C.bytes ≤ C.bits) (few : a = 10 → n ∈ [2, 3, 6] ∧ C.n < 256 ^ C.bytes ∧ ∀ j ∈ List.range' 1 (n - 1), 2 ^ place C.bits n j < C.n) :
    (∃ out, (api (S) K a n).Holds (D) out ∧ Answer C n d k h x y a out) ∨
    (api (S) K a n true).Holds (D) [] ∧ Answer C n d k h x y a (refusal (outBytes C.bytes a n)) ∧
      (a = 6 ∧ ¬ InRange C d ∨ (a = 8 ∨ a = 9 ∧ n ≤ longest C.bits) ∧ (¬ ∀ i < 8, InRange C (part C.bytes d i)) ∨ (a = 9 ∧ n ≤ longest C.bits) ∧ ¬ ∀ i < 8, InRange C (part C.bytes k i)) := by
  have nil : RTree.Holds (D) (.ret [] []) [] := ⟨by simp, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e, l⟩ := I.scalar rfl
    obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    simp only [api, if_true, Bool.false_eq_true, if_false]
    by_cases v : InRange C d ∨ ¬ ∃ P, Names C x y P
    · refine .inl (point_real o (fun _ => I.seed rfl) w ex ey lx ly (Q := Answer C n d k h x y 6) (bad := zeros (S) (2 * K.size))
        (go := fun t => times (with' (S) t) K 2 true) (fun c => ⟨_, zeros_hold _, by simp [Answer, c, o.size]⟩) fun P t hP hc lt => ?_)
      have v := v.resolve_right (not_not.2 ⟨P, hP⟩)
      obtain ⟨u, z, a, b⟩ := times_real (ι := laid t ι) o (i := 2) (by simp) true hP.2.2.ne_zero (hc [] _ (by simp))
        (by rw [laid, List.lookup_eq_none_iff.2 fun a ha => by have := lt a ha; simp; omega]; exact e) l v.1 v.2
      exact ⟨_, b, by simp only [Answer]; rw [if_pos ⟨v, P, hP⟩]; exact ⟨P, u, z, hP, a, by simp⟩⟩
    · rw [not_or, not_not] at v
      obtain ⟨_, a, rfl⟩ := point_real o (fun _ => I.seed rfl) w ex ey lx ly (Q := (· = [])) (bad := zeros (S) (2 * K.size)) (go := fun _ => .ret [] [])
        (fun c => absurd v.2 c) fun _ _ _ _ _ => ⟨_, nil, rfl⟩
      exact .inr ⟨a, by simp [Answer, v.1, outBytes], .inl ⟨trivial, v.1⟩⟩
  · obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    exact .inl ⟨_, checkPoint_real o ex ey lx ly, rfl⟩
  · obtain ⟨e, l⟩ := I.scalars (by simp)
    by_cases v : ∀ i < 8, InRange C (part C.bytes d i)
    · obtain ⟨u, z, a, b⟩ := keys8_real o (I.secret (by simp)) e l v
      exact .inl ⟨_, b, by rw [Answer, if_pos v]; exact ⟨u, z, a, rfl⟩⟩
    · exact .inr ⟨nil, by rw [Answer, if_neg v]; rfl, .inr (.inl ⟨.inl rfl, v⟩)⟩
  · obtain ⟨e0, l0⟩ := I.scalars (by simp)
    obtain ⟨e1, l1⟩ := I.nonces rfl
    obtain ⟨e2, l2⟩ := I.digests rfl
    by_cases ln : n ≤ longest C.bits; swap
    · exact .inl ⟨_, by simp only [api, o.bits, not_le.1 ln, if_true, Bool.false_eq_true, if_false]; exact zeros_hold _, by simp only [Answer]; rw [if_neg fun c => ln c.1, o.size]⟩
    have bi (i) (hi : i < 8) : beNat ((part n h i).take C.bytes) = Exec.bits2int C.toParams (part n h i) := by
      have : ((part n h i).take C.bytes).length ≤ min n C.bytes := by simp [part]
      have s := short rfl ln
      rw [← bits2int_take, Exec.bits2int, show 8 * ((part n h i).take C.bytes).length - C.toParams.bits = 0 from Nat.sub_eq_zero_of_le (le_trans (by omega) s), Nat.shiftRight_zero]
    obtain ⟨v1, n1⟩ := vals_of (digests8_real (ι := laid [(0, ι 2)] ι) o e2 l2 fun i hi => bi i hi ▸ bits2int_lt C _) ⟨_, _, rfl⟩
    have er : (api (S) K 9 n true).Holds (D) [] := by simp only [api, o.bits, not_lt.2 ln, if_true, if_false, with_real, show (S).inp = ι from rfl]; exact ⟨n1, rfl⟩
    by_cases v : ∀ i < 8, InRange C (part C.bytes d i); swap
    · exact .inr ⟨er, by simp only [Answer]; rw [if_neg fun c => v fun i hi => (c.2 i hi).1]; rfl, .inr (.inl ⟨.inr ⟨rfl, ln⟩, v⟩)⟩
    by_cases u : ∀ i < 8, InRange C (part C.bytes k i); swap
    · exact .inr ⟨er, by simp only [Answer]; rw [if_neg fun c => u fun i hi => (c.2 i hi).2.1]; rfl, .inr (.inr ⟨⟨rfl, ln⟩, u⟩)⟩
    let L := eight.map fun i => (50 + i, kept (S) ([0] :: eight.map fun i => [beNat ((part n h i).take C.bytes) % C.n]) (1 + i))
    have out (j) (hj : j < 50 ∨ 58 ≤ j) : laid L ι j = ι j := by rw [laid, List.lookup_eq_none_iff.2 fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; have := mem_eight.1 hi; simp; omega]; rfl
    obtain ⟨F, t, f1, f2, f3, f4⟩ := I.secret (by simp)
    obtain ⟨res, a, b⟩ := signs8_real (ι := laid L ι) (e := fun i => beNat ((part n h i).take C.bytes) % C.n) o ⟨F, t, f1, f2, fun m hm => by rw [out _ (by omega), out _ (by omega)]; exact f3 m hm, f4⟩
      ((out 0 (by omega)).trans e0) ((out 1 (by omega)).trans e1) (fun i hi => ⟨by
        rw [laid, show L.lookup (50 + i) = _ from lookup_range _ 50 8 i hi, Option.getD_some, kept_real, add_comm 1, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa [eight] using hi)]
        simp [eight], Nat.mod_lt _ C.n_prime.pos⟩) l0 l1 v u
    obtain ⟨v2, n2⟩ := vals_of a ⟨_, _, rfl⟩
    have ce (i) (hi : i < 8) : ((beNat ((part n h i).take C.bytes) % C.n : ℕ) : C.S) = (Exec.bits2int C.toParams (part n h i) : ℕ) := by rw [ZMod.natCast_mod, bi i hi]
    refine .inl ⟨res, ?_, ?_⟩
    · simp only [api, o.bits, not_lt.2 ln, Bool.false_eq_true, if_false, sign8, with_real, show (S).inp = ι from rfl, v1]
      exact ⟨List.forall_mem_append.2 ⟨n1, n2⟩, v2⟩
    · simp only [Answer]
      rcases b with ⟨r, σ, b⟩ | b
      · rw [if_pos ⟨ln, fun i hi => ⟨v i hi, u i hi, _, _, ce i hi ▸ (b.1 i hi).2.2⟩⟩]; exact ⟨r, σ, fun i hi => ce i hi ▸ b.1 i hi, b.2⟩
      · rw [if_neg fun c => b.2 fun i hi => ce i hi ▸ (c.2 i hi).2.2, b.1, refusal]
  · obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    obtain ⟨two, big, lt⟩ := few rfl
    have it {h} {b : Bytes} (e : ι h = values b) (l : b.length = C.bytes) : (List.range K.size).map ((S).call "items" · [(S).inp h]) = shown b :=
      List.ext_getElem (by simp [shown, l, o.size]) fun i h1 h2 => by
        simp only [List.getElem_map, List.getElem_range]
        show ((ι h).map ([·])).getD i [] = _
        simp [e, values, shown, List.getD_eq_getElem?_getD, show i < b.length by simpa [shown] using h2]
    simp only [api, List.flatMap_cons, List.flatMap_nil, List.append_nil, it ex lx, it ey ly]
    by_cases c : ∃ P, Names C x y P
    · obtain ⟨P, hP⟩ := c
      obtain ⟨u, v, a, b⟩ := multiples_real o w ex ey lx ly hP big _ (x ++ y) lt
      exact .inl ⟨_, by simpa only [shown, List.map_append] using b, by simp only [Answer]; rw [if_pos ⟨P, hP⟩]; exact ⟨P, u, v, hP, a, by simp only [shown, List.map_append]⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at two; omega⟩
      refine .inl (point_real o (seed := false) (sd := []) nofun w ex ey lx ly (Q := Answer C (m + 2) d k h x y 10) (fun _ => ⟨_, zeros_hold _, by simp [Answer, c, o.size]⟩) fun P _ hP => absurd ⟨P, hP⟩ c)

end NistP.Small.Extra
