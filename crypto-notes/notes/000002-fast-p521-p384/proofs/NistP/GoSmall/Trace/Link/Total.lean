import NistP.GoSmall.Trace.Link.All
/-! # The relations can be met -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {C : Curve}

theorem exists_whole (h : Pair C F) (v : C.F) : ∃ y, y.length = F.words ∧ ∀ c, 0 < c → whole F C.p c y v := by
  have lt := (ZMod.val_lt v).trans (p_lt h)
  have e := ZMod.natCast_zmod_val v
  have l := ZMod.val_lt v
  generalize v.val = n at *
  rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
  · exact ⟨(nine n).take 6, by simp [forms384], fun c _ => ⟨⟨by simp, (val_take n lt).symm ▸ l⟩, (congrArg _ (val_take n lt)).trans e, fun _ => (val_take n lt).symm ▸ l⟩⟩
  · refine ⟨(List.range 9).map fun i => .ofNat 64 (n / 2 ^ (58 * i) % 2 ^ 58), rfl, fun c c0 => ?_⟩
    have lt : n < 2 ^ 521 := lt
    have t : Tight ((List.range 9).map fun i => BitVec.ofNat 64 (n / 2 ^ (58 * i) % 2 ^ 58)) := ⟨rfl, fun i hi => by interval_cases i <;> simp [List.range_succ] <;> omega⟩
    have v : val 58 ((List.range 9).map fun i => BitVec.ofNat 64 (n / 2 ^ (58 * i) % 2 ^ 58)) = n := by simp [List.range_succ, val]; omega
    refine ⟨(if_neg (show ¬ 7 = 1 by decide)).mpr ?_, (congrArg _ v).trans e, fun _ => v.symm ▸ l⟩
    split
    · exact ⟨rfl, fun i hi => (t.2 i hi).trans ((show _ ≤ 1 * _ by split <;> decide).trans (Nat.mul_le_mul_right _ c0))⟩
    · exact t

/-- The tasks can be done, and the classes have all residues. -/
structure Total (V : Vector) (p : ℕ) : Prop where
  unit : ∀ u l t m, V.task u (fun _ => 0) l = some t → ∃ m0 m', t.sources.map m = t.sources.map m0 ∧ V.Does p u l m0 m'
  full : 0 < V.planes → ∀ c ∈ V.cut :: V.stored :: [16], ∀ v, ∃ x, V.Holds p c x v
  scan : ∀ len off n l s, V.scan len off n l = some s → ∀ x ∈ s.lanes, x.1.cells.length = V.planes ∧ x.1.cls ∈ V.cut :: V.stored :: [16]
  weave : V.woven → ∀ x y o, (V.planes, x, y, o) ∈ wovenCalls → ∀ w, ∃ r, Weaves V x y o w r

theorem Total.sure {V : Vector} {p} (T : Total V p) (p0 : 0 < V.planes) {c} (hc : c ∈ V.cut :: V.stored :: [16]) (c' x) (f : ZMod p → ZMod p) : ∃ y : List W, y.length = V.planes ∧ ∀ v, V.Holds p c' x v → V.Holds p c y (f v) :=
  (T.full p0 c hc (f _)).imp fun _ y => ⟨y.1, fun _ e => e.2.2 ▸ y⟩

theorem two_total {n L} {R : List W → List W → List W → Prop} (h : ∀ a b, a.length = n → b.length = n → ∃ y : List W, y.length = L ∧ R a b y) (x) :
    ∃ y : List W, y.length = L ∧ two n R x y := by
  by_cases c : ∃ a b, x = a ++ b ∧ a.length = n ∧ b.length = n
  · obtain ⟨a, b, rfl, la, lb⟩ := c
    obtain ⟨y, l, r⟩ := h a b la lb
    exact ⟨y, l, fun a' b' e la' _ => by obtain ⟨rfl, rfl⟩ := List.append_inj e (la.trans la'.symm); exact r⟩
  · exact ⟨.replicate L 0, by simp, fun a b e la lb => absurd ⟨a, b, e, la, lb⟩ c⟩

theorem sign_total {L} {P : List W → Bool → List W → Prop} (h : ∀ a s, ∃ y : List W, y.length = L ∧ P a s y) (x : List W) :
    ∃ y : List W, y.length = L ∧ ∀ a (s : Bool), x = a ++ [if s then -1 else 0] → P a s y := by
  obtain ⟨y, l, r⟩ := h x.dropLast (x.getLast? = some (-1))
  exact ⟨y, l, fun a s e => by subst e; cases s <;> simpa using r⟩

theorem negates_total (h : Pair C F) (x) : ∃ y : List W, y.length = F.words ∧ Negates C.toParams F x y :=
  sign_total (fun a s => (exists_whole h _).imp fun _ y => ⟨y.1, fun _ => ⟨(y.2 32 (by decide)).1, (y.2 32 (by decide)).2.1⟩⟩) x

theorem picks_total {l n neg} (h : ∀ x, ∃ y : List W, y.length = l ∧ neg x y) (x) : ∃ a b : List W, a.length = l ∧ b.length = l ∧ Picks l n neg x (a ++ b) := by
  by_cases c : Digit l n x
  · obtain ⟨y, ly, r⟩ := h _
    refine ⟨_, y, ?_, ly, fun _ => ⟨y, rfl, r⟩⟩
    have : 2 * l * ((x.getD (2 * l * n) 0).toNat / 2 + 1) ≤ 2 * l * n := Nat.mul_le_mul_left _ (by have := c.2; omega)
    rw [List.length_take, List.length_drop, c.1, mul_add] at *; omega
  · exact ⟨.replicate l 0, .replicate l 0, by simp, by simp, fun d => absurd d c⟩

theorem number_total {n : ℕ} (h : n < 2 ^ 576) : ∃ y : List W, y.length = 9 ∧ val 64 y = n := ⟨nine n, length_nine n, val_nine h⟩

theorem byteWords_inj {a b : Bytes} (e : byteWords a = byteWords b) : a = b :=
  List.map_injective_iff.2 (fun x y e => UInt8.toNat_inj.1 (by
    have := congrArg BitVec.toNat e; have := x.toNat_lt; have := y.toNat_lt; simp only [BitVec.toNat_ofNat] at *; omega)) e

theorem bytes_total {n} {g : Bytes → ℕ} (x : List W) (hg : ∀ h : Bytes, h.length = n → g h < 2 ^ 576) :
    ∃ y : List W, y.length = 9 ∧ ∀ h : Bytes, h.length = n → x = byteWords h → y.length = 9 ∧ val 64 y = g h := by
  by_cases c : ∃ h : Bytes, h.length = n ∧ x = byteWords h
  · obtain ⟨h, l, rfl⟩ := c
    exact ⟨nine (g h), length_nine _, fun h' _ e => byteWords_inj e ▸ ⟨length_nine _, val_nine (hg h l)⟩⟩
  · exact ⟨nine 0, length_nine _, fun h l e => absurd ⟨h, l, e⟩ c⟩

theorem getD_range {α : Type} (f : ℕ → α) (z : α) {n i} (h : i < n) : ((List.range n).map f).getD i z = f i := by simp [List.getD_eq_getElem?_getD, h]

theorem val_add {b} : ∀ (x y : List W), x.length = y.length → (∀ i, (x.getD i 0).toNat + (y.getD i 0).toNat < 2 ^ 64) → val b (List.zipWith (· + ·) x y) = val b x + val b y
  | [], [], _, _ => rfl
  | a :: x, c :: y, l, h => by
    have := h 0
    simp only [List.getD_cons_zero] at this
    rw [List.zipWith_cons_cons, val, val, val, val_add x y (by simpa using l) fun i => h (i + 1), BitVec.toNat_add, Nat.mod_eq_of_lt this]; ring

/-- The words that a relation gives. -/
def Rel.out (F : Forms) : Rel → ℕ
  | .mul | .sqr | .add | .sub | .setWords | .negate | .scan _ => F.words
  | .put step => step * (F.words - 1) + 1 | .pick _ => 2 * F.words | .split n => n | .weave _ _ o => 2 * F.vec.planes * o.length | .entry n _ => 2 * n | .diff => 10 | .fillBytes n => n | .readDER n => 2 * n + 1 | .writeDER n => 2 * n + 10 | .isZero | .inRange _ | .touch .. => 1
  | .digits s .. => s.columns | .three _ => 12
  | _ => 9

def Rel.fine (c : Params) (F : Forms) : Rel → ℕ → Bool
  | .setWords, n => n == 9 | .words, n => n == F.words | .sqr, _ => F.heaviest != 1 | .scan .., _ => true | .setBytes n, _ => n ≤ 72 | .writeDER n, _ => n ≤ 66
  | .reduce m, _ | .inverse m .., _ => 0 < m && m < 2 ^ 576 | .digits s m z, _ => s.first m < s.first (m + 1) && (s.first (m + 1) - s.first m < 60 && z ≤ 1)
  | .split n, _ | .entry n _, _ => 0 < F.vec.planes && F.vec.planes ≤ n | .weave x y o, _ => F.vec.woven && (F.vec.planes, x, y, o) ∈ wovenCalls | .unit .., _ | .look .., _ | .six .., _ => false
  | _, _ => true

theorem flat_total (h : Pair C F) (T : Total F.vec C.p) (r : Rel) (x : List W) (f : r.fine C.toParams F x.length) : ∃ y : List W, y.length = r.out F ∧ Rel.flat C.toParams F r x y := by
  have bin (op) (x) : ∃ y : List W, y.length = F.words ∧ binary C.toParams F op x y :=
    two_total (fun a b _ _ => (exists_whole h _).imp fun _ y => ⟨y.1, fun _ _ => ⟨(y.2 1 one_pos).1, (y.2 1 one_pos).2.1⟩⟩) x
  have big : C.p < 2 ^ 576 ∧ C.n < 2 ^ 576 ∧ C.bits ≤ 576 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide +kernel
  have res (v : C.F) : ∃ y : List W, y.length = 9 ∧ Below 9 C.p y ∧ (val 64 y : C.F) = v :=
    (number_total ((ZMod.val_lt v).trans big.1)).imp fun y e => ⟨e.1, ⟨e.1, by rw [e.2]; exact ZMod.val_lt v⟩, by rw [e.2]; exact ZMod.natCast_zmod_val v⟩
  cases r <;> simp only [Rel.fine, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.false_eq_true] at f <;> simp only [Rel.flat, Rel.out]
  case mul => exact bin ..
  case sub => exact bin ..
  case sqr =>
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact absurd rfl f
    · exact (exists_whole h _).imp fun _ y => ⟨y.1, fun _ => ⟨(y.2 1 one_pos).1, (y.2 1 one_pos).2.1⟩⟩
  case add =>
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact bin ..
    · refine two_total (fun a b la lb => ⟨List.zipWith (· + ·) a b, by simp [la, lb, forms521], fun i j ij ha hb => ?_⟩) x
      have no (k) : (a.getD k 0).toNat + (b.getD k 0).toNat < 2 ^ 64 ∧ (k < 9 → (a.getD k 0).toNat + (b.getD k 0).toNat ≤ (i + j) * if k < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) := by
        by_cases c : k < 9
        · have := ha.2 k c; have := hb.2 k c
          split at this <;> rename_i e <;> simp only [e, if_true, if_false] at * <;> omega
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show a.length ≤ k by omega), List.getElem?_eq_none (show b.length ≤ k by omega), c]
      refine ⟨⟨by simp [la, lb], fun k hk => ?_⟩, val_add a b (la.trans lb.symm) fun k => (no k).1⟩
      have := no k
      rw [getD_get _ _ (by omega), getD_get _ _ (by omega)] at this
      rw [getD_get _ _ (by simp; omega), List.getElem_zipWith, BitVec.toNat_add, Nat.mod_eq_of_lt this.1]; exact this.2 hk
  case setWords =>
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact ⟨x.take 6, by simp [f, forms384], fun _ => rfl⟩
    · exact (exists_whole h _).imp fun _ y => ⟨y.1, fun _ => ⟨(y.2 33 (by decide)).1, (y.2 33 (by decide)).2.1⟩⟩
  case words =>
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact ⟨x ++ [0, 0, 0], by simp [f, forms384], fun _ => rfl⟩
    · exact (res _).imp fun _ y => ⟨y.1, fun _ => y.2⟩
  case put step =>
    obtain ⟨k, -, hk⟩ := exists_whole h (val (radix F) (x.take (x.length - (step * (F.words - 1) + 1))))
    by_cases c : step * (F.words - 1) + 1 ≤ x.length
    swap; · exact ⟨.replicate _ 0, List.length_replicate, fun a t e l => absurd (by rw [e, List.length_append]; omega) c⟩
    refine ⟨spread step (if F.heaviest = 1 then x.take (x.length - (step * (F.words - 1) + 1)) else k) (x.drop (x.length - (step * (F.words - 1) + 1))), by simp [spread]; omega, ?_⟩
    rintro a t rfl l
    simp only [List.length_append, l, Nat.add_sub_cancel, List.take_left', List.drop_left'] at hk ⊢
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact fun _ => rfl
    · exact fun _ => ⟨k, ⟨(hk 34 (by decide)).1, (hk 34 (by decide)).2.2 rfl⟩, (hk 34 (by decide)).2.1, rfl⟩
  case scan n =>
    refine ⟨((List.range F.words).map fun j => (x.getLast?.getD 0).toNat / 4 * 4 * F.words + 4 * j + (x.getLast?.getD 0).toNat % 4).map (x.dropLast.getD · 0), by simp, ?_⟩
    rintro t i rfl - -; simp
  case pick n => obtain ⟨a, b, la, lb, r⟩ := picks_total (n := n) (negates_total h) x; exact ⟨a ++ b, by simp [la, lb, two_mul], r⟩
  case negate => exact negates_total h x
  case weave a b o => obtain ⟨r, e⟩ := T.weave f.1 _ _ _ f.2 (x ++ []); exact ⟨r, e.1, [], e⟩
  case split n =>
    obtain ⟨y, hy⟩ := T.full f.1 _ (.head _) (val 64 (x.drop n))
    refine ⟨y ++ .replicate (n - F.vec.planes) 0, by simp [hy.1]; omega, ?_⟩
    rintro l a rfl la -
    rw [List.take_left' hy.1]; rwa [List.drop_left' la] at hy
  case merge n =>
    obtain ⟨y, l, r⟩ := res (F.vec.scale * ((F.vec.bits.zip (F.vec.read (x.take F.vec.planes))).map fun e => (2 : C.F) ^ e.1 * e.2).sum)
    exact ⟨y, l, fun v _ e => by rw [List.take_of_length_le l.le]; exact e.2.2 ▸ r⟩
  case entry n len =>
    let d := (x.getLast?.getD 0).toNat
    obtain ⟨a, la, ra⟩ := T.sure f.1 (.tail _ (.head _)) F.vec.stored (F.vec.entry (x.dropLast.drop (2 * n)) 0 (d / 2) 0) id
    obtain ⟨b, lb, rb⟩ := T.sure f.1 (c := 16) (by simp) F.vec.stored (F.vec.entry (x.dropLast.drop (2 * n)) 0 (d / 2) 1) fun v => if d % 2 = 1 then -v else v
    refine ⟨(a ++ .replicate (n - F.vec.planes) 0) ++ (b ++ .replicate (n - F.vec.planes) 0), by simp [la, lb]; omega, ?_⟩
    rintro u t w rfl lu - y hy v e
    simp only [d, List.getLast?_concat, Option.getD_some, List.dropLast_concat, List.drop_left' lu] at ra rb
    interval_cases y
    · simpa [List.take_left' la] using ra v e
    · rw [one_mul, List.drop_left' (by simp [la]; omega), List.take_left' lb]; simpa using rb v e
  case three g =>
    refine ⟨(List.range 12).map fun i => x.getD ((Asm.threeLook g).entry (i % 3) ((Asm.threeLook g).digit x (i / 3) / 2)) 0, rfl, fun j hj _ k hk => ?_⟩
    have hj : j < 4 := hj
    have hk : k < 3 := hk
    rw [show (Asm.threeLook g).out j k = 3 * j + k from rfl, getD_range _ _ (by omega), show (3 * j + k) % 3 = k by omega, show (3 * j + k) / 3 = j by omega]; rfl
  case touch => exact ⟨[0], rfl, trivial⟩
  case setBytes n => exact bytes_total x fun b l => (beNat_lt b).trans_le (by rw [l]; exact (Nat.pow_le_pow_right (by decide) f).trans (by decide))
  case leftmost => exact bytes_total x fun b _ => (Exec.bits2int_spec C.toParams b).1.trans_le (Nat.pow_le_pow_right two_pos big.2.2)
  case readDER n =>
    by_cases c : ∃ d, x = byteWords d
    · obtain ⟨d, rfl⟩ := c
      exact ⟨filledWords (2 * n) (Der.raw n d), length_filled (by unfold Der.raw; split <;> simp [two_mul]), fun _ e => byteWords_inj e ▸ rfl⟩
    · exact ⟨.replicate _ 0, List.length_replicate, fun d e => absurd ⟨d, e⟩ c⟩
  case writeDER n =>
    by_cases c : ∃ d : Bytes, d.length = 2 * n ∧ x = byteWords d
    · obtain ⟨d, l, rfl⟩ := c
      exact ⟨_, length_filled (signature_fits l f), fun _ _ e => byteWords_inj e ▸ rfl⟩
    · exact ⟨.replicate _ 0, List.length_replicate, fun d l e => absurd ⟨d, l, e⟩ c⟩
  case fillBytes n => exact ⟨_, by simp [byteWords], rfl⟩
  case sum => exact two_total (fun a b _ _ => (number_total (Nat.mod_lt _ (by positivity))).imp fun _ y => ⟨y.1, y⟩) x
  case diff =>
    refine two_total (fun a b la lb => ?_) x
    have ha := val_lt a; have hb := val_lt b
    rw [la] at ha; rw [lb] at hb
    obtain ⟨z, l, e⟩ := number_total (Nat.mod_lt (val 64 a + 2 ^ 576 - val 64 b) (by positivity : 0 < 2 ^ 576))
    exact ⟨z ++ [_], by simp [l], z, _, rfl, l, rfl, by rw [e]; split <;> simp <;> omega⟩
  case half => exact two_total (fun a b _ _ => (number_total ((Nat.div_le_self ..).trans_lt (Nat.mod_lt _ (by positivity)))).imp fun _ y => ⟨y.1, y⟩) x
  case veil => exact ⟨_, by simp [veilWords], rfl⟩
  case unveil =>
    by_cases c : ∃ a < 2 ^ 540, x = veilWords a
    · obtain ⟨a, ha, rfl⟩ := c
      exact (number_total (ha.trans (by decide))).imp fun _ y => ⟨y.1, fun b hb e => veiled_inj ha hb (congrArg (val 64) e) ▸ y⟩
    · exact ⟨nine 0, length_nine _, fun a ha e => absurd ⟨a, ha, e⟩ c⟩
  case isZero => exact ⟨_, rfl, fun _ => rfl⟩
  case inRange => exact ⟨_, rfl, fun _ => rfl⟩
  case reduce m => exact (number_total ((Nat.mod_lt _ f.1).trans f.2)).imp fun _ y => ⟨y.1, fun _ _ => y⟩
  case inverse m scale _ _ =>
    haveI : NeZero m := ⟨f.1.ne'⟩
    exact (number_total ((ZMod.val_lt ((scale : ZMod m) * (val 64 x : ZMod m)⁻¹)).trans f.2)).imp fun _ y => ⟨y.1, fun _ _ => ⟨y.1, by rw [y.2]; exact ZMod.val_lt _, by rw [y.2]; exact ZMod.natCast_zmod_val _⟩⟩
  case product =>
    refine two_total (fun a b _ _ => (number_total ((ZMod.val_lt ((val 64 a : C.S) * (val 64 b : C.S) / 2 ^ (64 * F.words))).trans big.2.1)).imp fun _ y => ⟨y.1, fun _ _ => ⟨y.1, by rw [y.2]; exact ZMod.val_lt _, ?_⟩⟩) x
    rw [y.2, ZMod.natCast_zmod_val]; exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_S)
  case digits s m z =>
    refine ⟨(List.range s.columns).map fun j => .ofNat 64 (s.mark (val 64 x) m j + 2 ^ 15 * z), by simp, ?_⟩
    rw [List.map_map]
    refine List.map_congr_left fun j _ => Nat.mod_eq_of_lt ?_
    have := s.index_lt (val 64 x) j (s.first (m + 1) - s.first m - 1) (s.first m)
    have : 2 ^ (s.first (m + 1) - s.first m - 1) ≤ 2 ^ 60 := Nat.pow_le_pow_right two_pos (by omega)
    simp only [SmallBase.Shape.mark]
    split <;> omega

end NistP.GoSmall.Trace.Link
