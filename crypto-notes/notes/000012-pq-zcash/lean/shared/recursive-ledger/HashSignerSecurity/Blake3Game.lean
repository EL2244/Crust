import HashSignerSecurity.QuantumQueries
/-! The game on the scheme's own functions: one H on (P, words), one B on (key, 8 words, block number). The scheme on BLAKE3 is a point of its space. -/
open Classical Finset BigOperators
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds HashSigs.QuantumForgery
open ChainSigSet (kL ad low_n low_bits bits_lt)
open WordSigSet (L Sig Sec lo thr ady)
variable (c : Cf) (S : WordSigSet.Set) (U : Type)
abbrev Xb := Dg × Dg × K
abbrev W1 := (U → Dg) × (Dg × Xb → Out) × (Dg × Pt → Out)
inductive Q1 | pub (u : U) | sign (u : U) (m : Dg) | corrupt (u : U) | evH (x : Dg × Pt) | evB (x : Dg × Xb)
inductive A1 | pub (p ak : Dg) | sig (g : Option (Sig K)) | seed (s : Dg) | out (y : Out)
variable {U}
def Q1.isEval : Q1 U → Bool | .evH _ | .evB _ => true | _ => false
namespace W1
variable (w : W1 U)
def H (p : Dg) (l : List K) : Out := w.2.2 (p, pt l)
def B (k : Dg) (a b : K) (y : Dg) (t : ℕ) : Out := w.2.1 (k, ⟨a, b, 0, 0⟩, y, n64 t)
def wds (q : Dg) (a b : K) (ts : List ℕ) : List K := ts.flatMap fun t => (w.B q a b Z t).1.l ++ (w.B q a b Z t).2.l
def sec (q : Dg) : Sec := ⟨fun l bs => thr S.v (w.wds q ((kL c).n 0 bs) (ad (kL c) 9 l 0) (.range ((3 * S.v + 7) / 8))),
  fun ib i b => let j := 3 * LedgerRules.ChainCircuits.ofBits b; (thr 1 ((w.wds q ((kL c).n 0 ib) (ad (kL c) 10 0 (1024 * i)) [j / 8, j / 8 + 1]).drop (j % 8))).headD (0, 0, 0)⟩
def sub (u : U) (r : ℕ) : Out := w.B (w.1 u) 0 (ad (kL c) 11 0 r) S.id 0
def ak (u : U) : Dg := key c (w.sec c S (w.sub c S u 0).1) S w.H (w.sub c S u 1).1
def sg (u : U) (m : Dg) : Option (Sig K) := sign c (w.sec c S (w.sub c S u 0).1) S w.H (w.sub c S u 1).1 (fun j => lo (w.B (w.sub c S u 0).2 0 12 m j).1) m
def ans : Q1 U → A1
  | .pub u => .pub (w.sub c S u 1).1 (w.ak c S u) | .sign u m => .sig (w.sg c S u m) | .corrupt u => .seed (w.1 u) | .evH x => .out (w.2.2 x) | .evB x => .out (w.2.1 x)
/-- the verifier accepts (m, g) under a key that was not stolen and never signed m; and that signed at most its cap of messages (other keys: any number) -/
def Wins (Q : U → ℕ) (x : U × Dg × Sig K) (θ : List (Q1 U × A1)) : Prop :=
  verify c S w.H (w.ak c S x.1) x.2.1 x.2.2 ∧ ¬ asked θ (.corrupt x.1) ∧ ¬ asked θ (.sign x.1 x.2.1) ∧ Set.ncard {m | asked θ (.sign x.1 m)} ≤ Q x.1
end W1
/-- BLAKE3's point -/
def b3 (sd : U → Dg) : W1 U := (sd, fun x => c x.2.2.2 (n64 (8 + 2 ^ 32 * 26)) (cmpC c 64 17 x.1 x.2.1 x.2.2.1) ⟨1, 0, 0, 0⟩ Z, fun x => xo c S x.1 x.2.1)
/-! Words of B that the scheme reads. -/
def wd (y : Out) (i : Fin 8) : K := (y.1.l ++ y.2.l).getD i 0
def ofw (f : Fin 8 → K) : Out := (⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩)
theorem wd_ofw (f) : wd (ofw f) = f := funext fun i => by fin_cases i <;> rfl
variable [F : Fact (Fit S)]
abbrev Ix := Fin 12 ⊕ ScF S × Fin 3 ⊕ (Fin (2 ^ 16) × Dg) × Fin 3
abbrev Bt := (Dg × Dg × Dg) × (ScF S → L K) × (Fin (2 ^ 16) × Dg → L K)
def pre : Ix S → List Bool × ℕ × ℕ × ℕ × Dg × ℕ
  | .inl n => ([], 11, 0, n / 8, S.id, n % 8)
  | .inr (.inl (⟨.st l b i, _⟩, j)) => (b, 9, l, 0, Z, 3 * i + j)
  | .inr (.inl (⟨.fs ib i b, _⟩, j)) => (ib, 10, 0, 1024 * i, Z, 3 * LedgerRules.ChainCircuits.ofBits b + j)
  | .inr (.inr (x, j)) => ([], 12, 0, 0, x.2, 8 * x.1 + j)
def pl (ι : Ix S) : Xb × Fin 8 := let x := pre S ι; ((⟨(kL c).n 0 x.1, ad (kL c) x.2.1 x.2.2.1 x.2.2.2.1, 0, 0⟩, x.2.2.2.2.1, n64 (x.2.2.2.2.2 / 8)), .ofNat 8 x.2.2.2.2.2)
variable {S}
def Bt.at (b : Bt S) : Ix S → K
  | .inl n => (b.1.1.l ++ b.1.2.1.l ++ b.1.2.2.l).getD n 0
  | .inr (.inl (s, j)) => (WordSigSet.flat [b.2.1 s]).getD j 0
  | .inr (.inr (x, j)) => (WordSigSet.flat [b.2.2 x]).getD j 0
def mkB (f : Ix S → K) : Bt S := let g := fun n => f (.inl n)
  ((⟨g 0, g 1, g 2, g 3⟩, ⟨g 4, g 5, g 6, g 7⟩, ⟨g 8, g 9, g 10, g 11⟩), fun s => (f (.inr (.inl (s, 0))), f (.inr (.inl (s, 1))), f (.inr (.inl (s, 2)))), fun x => (f (.inr (.inr (x, 0))), f (.inr (.inr (x, 1))), f (.inr (.inr (x, 2)))))
theorem at_mk (f : Ix S → K) : (mkB f).at = f := funext fun ι => by rcases ι with n | ⟨_, n⟩ | ⟨_, n⟩ <;> fin_cases n <;> rfl
theorem pre_lt (ι : Ix S) : let x := pre S ι; x.2.1 < 16 ∧ x.2.2.1 < 1024 ∧ x.2.2.2.1 < 2 ^ 18 ∧ x.2.2.2.2.2 < 2 ^ 19 := by
  have := F.out.n; have := F.out.v; have := F.out.k; have := F.out.a
  rcases ι with n | ⟨⟨_ | ⟨_, _, b⟩, ⟨_, _, _⟩⟩, n⟩ | ⟨⟨_, _⟩, n⟩ <;> simp only [pre] <;> try omega
  have := bits_lt b; have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b.length ≤ 10 by omega); omega
theorem pl_inj : Function.Injective (pl c S) := fun ι κ e => by
  have a := pre_lt ι; have b := pre_lt κ; have p := ady (c := c) a.1 a.2.1 a.2.2.1; have q := ady (c := c) b.1 b.2.1 b.2.2.1
  simp only [pl, Prod.mk.injEq, D.mk.injEq, Fin.ext_iff, Fin.val_ofNat, ← BitVec.toNat_inj (x := n64 _), n64, BitVec.toNat_ofNat] at e
  rw [e.1.1.2.1] at p
  have n : (pre S ι).2 = (pre S κ).2 := Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext e.1.2.1 (by omega))))
  have m : ∀ l, (pre S ι).1.length = l → (pre S κ).1.length = l → l ≤ S.hs.sum → (pre S ι).1 = (pre S κ).1 := fun l x y z => by
    have := F.out.ix; rw [← low_n (c := c) x (by omega), e.1.1.1, low_n y (by omega)]
  clear a b p q e
  rcases ι with _ | ⟨⟨_ | ⟨_, _, x⟩, o⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rcases κ with _ | ⟨⟨_ | ⟨_, _, y⟩, o'⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;>
    simp only [pre, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Sc.st.injEq, Sc.fs.injEq, Fin.ext_iff] at n m ⊢ <;> try omega
  · exact ⟨⟨n.2.1, m _ o.2.1 (n.2.1 ▸ o'.2.1) (nl_le _), by omega⟩, by omega⟩
  · exact ⟨⟨m _ o.1 o'.1 (Nat.le_refl _), by omega, by have := o.2.2; have := o'.2.2; rw [← low_bits x, ← low_bits y]; congr 1 <;> omega⟩, by omega⟩
  · exact ⟨⟨by omega, n.2.2.2.1⟩, by omega⟩
def W0.bt (w : W0 S U) (k : Dg) : Bt S := (w.2.1 k, w.2.2.1 k, w.2.2.2.1 k)
noncomputable def blk (f : Ix S → K) (J : Xb × Fin 8 → K) (x : Xb) : Out := ofw fun i => ovr (pl c S · = ·) f J (x, i)
theorem blk_at (f J) (ι : Ix S) : wd (blk c f J (pl c S ι).1) (pl c S ι).2 = f ι := (congrFun (wd_ofw _) _).trans (ovr_at rfl fun _ h => pl_inj c h)
theorem blk_eq {f : Ix S → K} {J x y} (a : ∀ ι i, pl c S ι = (x, i) → f ι = wd y i) (b : ∀ i, (¬ ∃ ι, pl c S ι = (x, i)) → J (x, i) = wd y i) : blk c f J x = y :=
  congrArg ofw (a₂ := wd y) (funext fun i => by unfold ovr; split; exact a _ _ ‹∃ _, _›.choose_spec; exact b _ ‹_›)
noncomputable def lensB : Lens ((Dg → Xb × Fin 8 → K) × W0 S U) (W1 U) where
  get ω := (ω.2.1, fun x => blk c (ω.2.bt x.1).at (ω.1 x.1) x.2, ω.2.2.2.2.2)
  set ω v := let b := fun k => mkB fun ι => wd (v.2.1 (k, (pl c S ι).1)) (pl c S ι).2
    (fun k x => if ∃ ι, pl c S ι = x then ω.1 k x else wd (v.2.1 (k, x.1)) x.2, v.1, fun k => (b k).1, fun k => (b k).2.1, fun k => (b k).2.2, v.2.2)
  gs ω v := Prod.ext rfl (Prod.ext (funext fun x => blk_eq c (fun ι i h => (congrFun (at_mk fun ι => wd (v.2.1 (x.1, (pl c S ι).1)) (pl c S ι).2) ι).trans (by rw [h])) fun i h => if_neg h) rfl)
  sg ω v := Prod.ext (funext fun k => funext fun x => by
    by_cases h : ∃ ι, pl c S ι = x
    · exact (if_pos h).trans (if_pos h)
    · exact (if_neg h).trans ((congrFun (wd_ofw _) _).trans (ovr_off (not_exists.1 h)))) (by simp only [blk_at]; rfl)
def g1 : Q1 U → Q0 U
  | .pub u => .pub u | .sign u m => .sign u m | .corrupt u => .corrupt u | .evH x => .ev x
  | .evB x => let t := x.2.1.b.toNat % 2 ^ 32 % 16; if t = 11 then .b11 x.1 else if t = 12 then .b12 x.1 else .b9 x.1
noncomputable def f1 (J : Dg → Xb × Fin 8 → K) : Q1 U → A0 S → A1
  | .evB x, .keys k => .out (blk c (Bt.at (S := S) (k, fun _ => (0, 0, 0), fun _ => (0, 0, 0))) (J x.1) x.2)
  | .evB x, .secs k => .out (blk c (Bt.at ((Z, Z, Z), k, fun _ => (0, 0, 0))) (J x.1) x.2)
  | .evB x, .rs k => .out (blk c (Bt.at (S := S) ((Z, Z, Z), fun _ => (0, 0, 0), k)) (J x.1) x.2)
  | _, .pub p a => .pub p a | _, .sig g => .sig g | _, .seed s => .seed s | _, .out y => .out y | _, _ => .sig none
variable {c}
omit F in
theorem thr_eq : ∀ n l, thr n l = (List.range n).map fun i => (l.getD (3 * i) 0, l.getD (3 * i + 1) 0, l.getD (3 * i + 2) 0)
  | 0, _ => rfl
  | n + 1, l => by simp [thr, thr_eq n, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm 3, Nat.add_right_comm _ 3]
omit F in
theorem wds_get (w : W1 U) {q a b} : ∀ N s n, n < 8 * N → (w.wds q a b (.range' s N)).getD n 0 = wd (w.B q a b Z (s + n / 8)) (.ofNat 8 n)
  | N + 1, s, n, h => by
    rw [W1.wds, List.range'_succ, List.flatMap_cons]
    by_cases g : n < 8
    · rw [List.getD_append _ _ _ _ g, Nat.div_eq_of_lt g, wd, Fin.val_ofNat, Nat.mod_eq_of_lt g]; rfl
    · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt g)]
      exact (wds_get w N (s + 1) (n - 8) (by omega)).trans (congr (congrArg (wd <| w.B q a b Z ·) (by omega)) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
omit F in
theorem grind_map {α : Type} {p : α → Bool} {f g : K → α} : ∀ n i, (∀ t < i + n, f (n64 t) = g (n64 t)) → (ChainSigSet.grind (p <| f ·) n i).map f = (ChainSigSet.grind (p <| g ·) n i).map g
  | 0, _, _ => rfl
  | n + 1, i, h => by
    rw [ChainSigSet.grind, ChainSigSet.grind, h i (by omega)]; split
    · exact congrArg some (h i (by omega))
    · exact grind_map n (i + 1) fun t a => h t (by omega)
/-- key and signature read H on one chunk, the secrets in range, and 2^16 randomisers -/
theorem same (w : W0 S U) (u) {O z R} (h : ∀ l, l.length ≤ 120 → O (w.kp u).2.2 l = w.O (w.kp u).2.2 l) (a : ∀ l b, ok S (.lf l b) → z.w l b = (w.z u).w l b) (b : ∀ ib i b, ok S (.fn ib i 0 b) → z.f ib i b = (w.z u).f ib i b) :
    key c z S O (w.kp u).2.2 = w.ak c u ∧ ∀ m, (∀ j < 2 ^ 16, R j = w.2.2.2.1 (w.kp u).2.1 (.ofNat _ j, m)) → .sig (sign c z S O (w.kp u).2.2 R m) = w.ans c (.sign u m) := by
  obtain ⟨ω, rfl⟩ : ∃ ω, (lens c).get ω = w := ⟨_, (lens c).gs (Classical.arbitrary _) w⟩
  have t := tab (c := c) ω u
  have t' : Tab c S (O (ω.2.P u) · |>.1) _ _ z := ⟨fun T o => (congrArg (·.1) (h _ (dec_enc F.out o (List.length_map _)).2.1)).trans (t.k T o), a, b⟩
  refine ⟨(root_tab F.out t').trans (root_tab F.out t).symm, fun m r => congrArg A0.sig (congrArg₂ Option.bind ?_ (funext fun x => (sgn_tab F.out t' _ x).trans (sgn_tab F.out t _ x).symm))⟩
  refine grind_map (p := fun x : Dg × Out => zero S x.2) _ _ fun i l => ?_
  simp only [tr, r _ (show (n64 i).toNat / 256 < 2 ^ 16 by simp only [n64, BitVec.toNat_ofNat]; omega), h (digI _ _) (by decide : 8 ≤ 120)]
variable (ω : (Dg → Xb × Fin 8 → K) × W0 S U)
local notation "w₁" => Lens.get (lensB c) ω
theorem B_at (k ι t) (i : Fin 8) (h : 8 * t + i = (pre S ι).2.2.2.2.2) : let x := pre S ι
    wd (W1.B w₁ k ((kL c).n 0 x.1) (ad (kL c) x.2.1 x.2.2.1 x.2.2.2.1) x.2.2.2.2.1 t) i = (ω.2.bt k).at ι := by
  rw [show t = (pre S ι).2.2.2.2.2 / 8 by omega, show i = .ofNat 8 (pre S ι).2.2.2.2.2 from Fin.ext (by rw [Fin.val_ofNat]; omega)]; exact blk_at ..
theorem same1 (u) {O} (h : ∀ p l, l.length ≤ 120 → O p l = ω.2.O p l) : let s := W1.sub c S w₁ u
    (s 1).1 = (ω.2.kp u).2.2 ∧ key c (W1.sec c S w₁ (s 0).1) S O (s 1).1 = ω.2.ak c u ∧ ∀ m, .sig (sign c (W1.sec c S w₁ (s 0).1) S O (s 1).1 (fun j => lo (W1.B w₁ (s 0).2 0 12 m j).1) m) = ω.2.ans c (.sign u m) := by
  have a := fun n => B_at (c := c) ω (ω.2.1 u) (.inl n) 0 (.ofNat 8 n) (Nat.zero_add _)
  have e0 : W1.sub c S w₁ u 0 = ((ω.2.kp u).1, (ω.2.kp u).2.1) := Prod.ext (D.ext (a 0) (a 1) (a 2) (a 3)) (D.ext (a 4) (a 5) (a 6) (a 7))
  have e1 : (W1.sub c S w₁ u 1).1 = (ω.2.kp u).2.2 := D.ext (a 8) (a 9) (a 10) (a 11)
  simp only [e0, e1, true_and]
  have s := fun R => same (c := c) (z := W1.sec c S w₁ (ω.2.kp u).1) (R := R) ω.2 u (h _) (fun l x o => by
    refine (thr_eq ..).trans (List.map_congr_left fun i m => ?_); rw [List.range_eq_range' (n := _ / 8)]
    have m := List.mem_range.1 m; have o : ok S (leafA (.st l x i)) := ⟨o.1, o.2, m, by omega⟩
    have b := fun j : Fin 3 => (wds_get w₁ ((3 * S.v + 7) / 8) 0 (3 * i + j) (by omega)).trans (B_at ω (ω.2.kp u).1 (.inr (.inl (⟨_, o⟩, j))) _ _ (by simp only [pre, Fin.val_ofNat]; omega))
    exact .trans (Prod.ext (b 0) (Prod.ext (b 1) (b 2))) (show ext S _ (.st l x i) = _ from dif_pos o).symm) fun ib i x o => by
    have b := fun j : Fin 3 => (wds_get w₁ 2 (3 * LedgerRules.ChainCircuits.ofBits x / 8) (3 * LedgerRules.ChainCircuits.ofBits x % 8 + j) (by omega)).trans (B_at ω (ω.2.kp u).1 (.inr (.inl (⟨.fs ib i x, o⟩, j))) _ _ (by simp only [pre, Fin.val_ofNat]; omega))
    simp only [List.getD_eq_getElem?_getD, ← List.getElem?_drop] at b
    exact .trans (Prod.ext (b 0) (Prod.ext (b 1) (b 2))) (show ext S _ (.fs ib i x) = _ from dif_pos o).symm
  refine ⟨(s fun _ => (0, 0, 0)).1, fun m => (s _).2 m fun j l => ?_⟩
  have b := fun i : Fin 3 => B_at (c := c) ω (ω.2.kp u).2.1 (.inr (.inr ((.ofNat _ j, m), i))) j (i.castLE (by decide)) (by simp only [pre, Fin.val_ofNat, Fin.val_castLE]; omega)
  rw [← show ad (kL c) 12 0 0 = 12 by simp [ad, kL, n64]]
  exact Prod.ext (b 0) (Prod.ext (b 1) (b 2))
theorem f1_ans (q) : f1 c ω.1 q (ω.2.ans c (g1 q)) = W1.ans c S w₁ q := by
  cases q with
  | pub u => have := same1 (c := c) ω u fun _ _ _ => rfl; exact congrArg₂ A1.pub this.1.symm this.2.1.symm
  | sign u m => exact congrArg (f1 c ω.1 _) ((same1 ω u fun _ _ _ => rfl).2.2 m).symm
  | evB x =>
    have : ∀ ι i, pl c S ι = (x.2, i) → x.2.1.b.toNat % 2 ^ 32 % 16 = (pre S ι).2.1 := fun ι i e => by have a := pre_lt ι; rw [← show _ = x.2 from congrArg (·.1) e]; exact (ady a.1 a.2.1 a.2.2.1).1
    simp only [g1]; split_ifs <;> refine congrArg (A1.out <| ofw ·) (funext fun i => ovr_congr (fun _ => .rfl) (fun ι e => ?_) rfl) <;> have := this ι i e <;>
      rcases ι with _ | ⟨⟨_ | _, _⟩, _⟩ | _ <;> first | rfl | (simp only [pre] at this; omega)
  | _ => rfl
instance : Nonempty (W0 S U) := ⟨(lens realC).get (Classical.arbitrary _)⟩
/-- at BLAKE3's point the game's key, device and verdict are those of the specified scheme, against which the circuit is proved -/
theorem b3_text (sd : U → Dg) (u m g ak) : (b3 c S sd).ak c S u = WordSigSet.keyOf c S (sd u) ∧ (b3 c S sd).sg c S u m = WordSigSet.signOf c S m (sd u) ∧ verify c S (b3 c S sd).H ak m g = WordSigSet.verify c S ak m g := by
  have h : ∀ p l, l.length ≤ 120 → xo c S p l = (b3 c S sd).H p l := fun p l a => congrArg _ (List.take_of_length_le a).symm
  obtain ⟨ω, e⟩ : ∃ ω, (lensB (S := S) c).get ω = b3 c S sd := ⟨_, (lensB c).gs (Classical.arbitrary _) _⟩
  have a := same1 (c := c) ω u fun _ _ _ => rfl; have b := same1 (c := c) ω u (e ▸ h :)
  have z : ∀ q, (b3 c S sd).sec c S q = WordSigSet.secOf c S.v q := fun q => by simp only [W1.sec, WordSigSet.secOf, W1.wds, WordSigSet.wds, ChainSigSet.xof, List.flatMap_map]; rfl
  rw [show ω.2.O = (b3 c S sd).H from e ▸ rfl, e] at a; rw [e] at b; simp only [z] at b
  refine ⟨a.2.1.trans (b.2.1.symm.trans (key_xo _)), (A0.sig.inj ((a.2.2 m).trans (b.2.2 m).symm)).trans (sign_xo ..), .trans ?_ (verify_xo ..)⟩
  by_cases s : g.shape S
  · exact verify_local fun l x => (h _ l ((calls_sz F.out s).1 l x)).symm
  · simp [verify, ver, s]
/-- the event is not empty: a device's signature that the history does not show wins -/
theorem b3_wins {sd : U → Dg} {u m g} (Q) (h : WordSigSet.signOf c S m (sd u) = some g) : (b3 c S sd).Wins c S Q (u, m, g) [] :=
  ⟨by rw [(b3_text sd u m g _).2.2, (b3_text sd u m g Z).1]; exact (WordSigSet.signOf_ok F.out.toOk h).1, asked_nil _, asked_nil _, by simp⟩
variable [Fintype U] {G : QuantumForgery.Reg (Q1 U) A1} (hG : ∀ x, (G.pt x).isEval = true) {ψ : G.St} (hψ : ‖ψ‖ = 1) {q e : ℕ} {O : Type} (r : O → U × Dg × Sig K) {p : QuantumForgery.Prog G O} (hq : nq p q) (hc : nc (·.isEval = true) p e)
include hG hψ hq hc
/-- EUF-CMA of the signature scheme; H, B random; q quantum and e classical evaluations; adaptive theft of seeds; r reads the forgery off the output -/
theorem eufW (Q) : √(𝔼 w : W1 U, prob (fun _ => w.ans c S) (w.Wins c S Q <| r ·) p [] ψ) ≤ bound S U q (e + nVf S) Q := by
  have ev : ∀ x : Q1 U, (g1 x).isEval = x.isEval := fun x => by cases x <;> first | rfl | (simp only [g1]; split_ifs <;> rfl)
  rw [← (lensB (S := S) (U := U) c).expect_get, ex_prod]
  refine sqrt_ex fun J => le_trans (Real.sqrt_le_sqrt (expect_le_expect fun w _ => ?_)) (eufQ (c := c) (G := G.map g1 (f1 c J)) (fun x => (ev _).trans (hG x)) hψ Q (r ·.1) (nq_map _ _ _ [] _ hq) (nc_map _ _ _ _ _ _ (by simpa only [ev] using hc)))
  rw [← funext (f1_ans (J, w)), prob_map g1 (f1 c J) _ _ p [] [] ψ rfl]
  refine prob_mono ?_ _ _ _
  rintro ⟨x, η⟩ θ ⟨⟨a, b, d, f⟩, h⟩
  have h : ∀ y, y.isEval = false → asked θ (g1 y) → asked η y := fun y z k => by
    obtain ⟨v, k', n⟩ := (asked_of h _).1 k
    have := ((ev v).symm.trans (congrArg _ n)).trans ((ev y).trans z)
    cases v <;> cases y <;> cases this
    all_goals first | (cases z; done) | (cases n <;> exact k')
  exact ⟨(same1 (J, w) (r x).1 fun _ _ _ => rfl).2.1 ▸ a, mt (h (.corrupt _) rfl) b, mt (h (.sign ..) rfl) d, (Set.ncard_le_ncard fun m => h (.sign _ m) rfl).trans f⟩
omit F in
/-- the chosen parameter set; 2^46 keys, of which 2^30 sign up to 2^64 messages and the others up to 32: 151.98 classical, 74.99 quantum bits -/
theorem eufW_std (ctx) (B : Finset U) (hB : B.card ≤ 2 ^ 30) (hU : crd U ≤ 2 ^ 46) : let S := WordSigSet.Set.of c ctx WordSigSet.std
    √(𝔼 w : W1 U, prob (fun _ => w.ans c S) (w.Wins c S (fun u => if u ∈ B then 2 ^ 64 else 32) <| r ·) p [] ψ) ≤
      q * (10053 / 10000 / 2 ^ 75) + √((e + 3072) * (1011 / 1000 / 2 ^ 152) + crd U ^ 2 / 2 * (5 / 2 ^ 256)) := by
  intro S
  have a := eps2_le (S := S) (Q := fun u => if u ∈ B then 2 ^ 64 else 32) B (fun u => by split <;> rfl) hB hU rfl rfl rfl rfl rfl; have b := eps1_le (S := S) hU
  refine (eufW hG hψ r hq hc _).trans (add_le_add ?_ (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)))
  · have x := (Real.sqrt_le_left (y := 1 / 2 ^ 88) (by positivity)).2 (b.trans (by norm_num)); have y := (Real.sqrt_le_left (y := 1005 / 1000 / 2 ^ 76) (by positivity)).2 (a.trans (by norm_num))
    rw [mul_comm 2, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · rw [show nVf S = 3072 by rw [nVf, show S.k = 26 from rfl, show S.a = 8 from rfl, show S.hs.length = 12 from rfl, show S.hs.sum = 64 from rfl, show S.v = 77 from rfl]]; push_cast; exact mul_le_mul_of_nonneg_left ((add_le_add b a).trans (by norm_num)) (by positivity)
end QuantumVerifier
#print axioms QuantumVerifier.b3_text
#print axioms QuantumVerifier.eufW
#print axioms QuantumVerifier.eufW_std
