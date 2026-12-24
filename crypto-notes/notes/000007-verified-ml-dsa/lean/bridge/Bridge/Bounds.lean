import Bridge.Main
import Bridge.Long
/-! Algorithms 6, 7 and 8 give a value, and none only at a bound. -/
namespace Bridge
open MlDsa PQ.Spec Sig

def Total {α : Type} (T : Orc α) : Prop := ∃ v, Gives keccakOracle T v
theorem Total.pure {α : Type} {a : α} : Total (pure a) := ⟨a, rfl⟩
theorem Total.bind {α β : Type} {T : Orc α} {f : α → Orc β} (h : Total T) (k : ∀ x, Total (f x)) : Total (T >>= f) :=
  have ⟨x, a⟩ := h; have ⟨y, b⟩ := k x; ⟨y, a.bind b⟩
theorem Total.hash {d x n} : Total (MlDsa.hash d x n) := ⟨_, Lang.hash_gives ..⟩
theorem Total.mapM {α β : Type} {f : α → Orc β} (h : ∀ a, Total (f a)) : ∀ l : List α, Total (l.mapM f)
  | [] => .pure
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Total.mapM h l).bind fun _ => .pure
theorem Total.ite {α : Type} {p : Prop} [Decidable p] {a b : Orc α} (h : Total a) (k : Total b) : Total (if p then a else b) := by
  split <;> assumption
theorem Total.noneIff {α : Type} {T : Orc (Option α)} {p : Prop} (h : Total T) (k : ∀ r, Gives keccakOracle T r → (r = none ↔ p)) :
    NoneIff T p := h.imp fun r g => ⟨g, k r g⟩

attribute [local irreducible] MlDsa.hash List.mapM
theorem total_A (ρ) : Total (Fips.expandA ρ) := .mapM (fun _ => .bind .hash fun _ => .pure) _
theorem total_S (ρ) : Total (Fips.expandS ρ) := .mapM (fun _ => .bind .hash fun _ => .pure) _
theorem total_y (ρ κ) : Total (Fips.expandMask ρ κ) := .mapM (fun _ => .bind .hash fun _ => .pure) _
theorem total_c (ct) : Total (Fips.sampleInBall ct) := .bind .hash fun _ => .pure

attribute [local irreducible] Fips.nttInv Dsa.ntt Dsa.nttInv Fips.poly Dsa.poly Sig.sumTo dot Dsa.H
  Fips.expandA Fips.expandS Fips.expandMask Fips.sampleInBall Dsa.expandA Dsa.expandS Dsa.expandMask Dsa.sampleInBall
  Encode.bitPack Dsa.bitPack Dsa.pkEncode matrix nat Twin.LongA Twin.LongS Twin.LongC
  product Encode.weight Rounding.modpm Dsa.w1Encode

theorem total_pass (A a b c μ ρ κ) : Total (Fips.pass A a b c μ ρ κ) :=
  .bind (total_y ..) fun _ => .bind .hash fun _ => .bind (total_c _) fun _ => .ite .pure (.ite .pure .pure)
theorem total_passes {f} (h : ∀ κ, Total (f κ)) : ∀ n κ, Total (Fips.passes f n κ)
  | 0, _ => .pure
  | n + 1, κ => (h κ).bind fun r => by
    split
    · exact total_passes h n _
    · exact .pure
theorem total_signMu (sk μ rnd) : Total (Fips.signMu sk μ rnd) :=
  .bind (total_A _) fun _ => .ite .pure (.bind .hash fun _ => total_passes (total_pass _ _ _ _ _ _) ..)

theorem keyGen_none (ξ : List Byte) : let x := Dsa.H (ξ ++ Dsa.integerToBytes P.k 1 ++ Dsa.integerToBytes P.l 1) 128
    NoneIff (Fips.keyGen (nat ξ)) (Twin.LongA P (x.take 32) ∨ Twin.LongS P ((x.drop 32).take 64)) := by
  refine Total.noneIff (.bind .hash fun _ => .bind (total_A _) fun _ => .bind (total_S _) fun _ => .ite .pure (.bind .hash fun _ => .pure))
    fun r g => ?_
  simp only [Fips.keyGen_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left, take_nat, drop_nat, byt_append, byt_nat] at g
  obtain ⟨A, gA, s, gs, g⟩ := g
  rw [List.append_assoc]
  erw [← long_A gA, ← long_S gs]
  split at g
  · next h => exact iff_of_true g h
  · next h => obtain ⟨_, -, g⟩ := Gives.bind_iff.1 g; exact iff_of_false (by cases g; nofun) h

/-- The string c~ of an attempt. -/
def commit (A : List (List Dsa.Poly)) (μ ρ : List Byte) (κ : Nat) : List Byte := Dsa.H (μ ++ Dsa.w1Encode P
  (Dsa.each (Dsa.highBits P.γ2) ((Dsa.matrixVectorNTT A ((Dsa.expandMask P ρ κ).map Dsa.ntt)).map Dsa.nttInv))) (P.lam / 4)

set_option maxRecDepth 20000 in
theorem pass_none {A a b c μ ρ κ r} (g : Gives keccakOracle (Fips.pass A a b c (nat μ) (nat ρ) κ) r) :
    r = none ↔ Twin.LongC P (commit (matrix A) μ ρ κ) := by
  simp only [Fips.pass, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left] at g
  obtain ⟨y, gy, c, gc, g⟩ := g
  obtain ⟨u, hu, rfl⟩ := expandMask_eq gy
  rw [times_eq A fun i _ => near_poly (w := u i) fun _ _ => rfl] at gc
  simp only [commit, hu, List.map_map, Function.comp_def, matrix_eq, each_range (Dsa.highBits _)]
  erw [w1Encode_eq (fun i hi j hj => by erw [get_tab _ hi, get_arr, ← highBits_eq, ← at_map (Dsa.highBits P.γ2) _ hj]) (by exact fun _ _ => high_lt _)] at gc
  simp only [byt_append, byt_nat] at gc
  erw [← long_C gc]
  split at g
  · next h => exact iff_of_true g h
  · next h => exact iff_of_false (by split at g <;> cases g <;> nofun) h

theorem passes_none {f : Nat → Orc (Option (Option Bytes))} {a : Nat → Option (Option (List Byte))} {L : Nat → Prop}
    (h : ∀ κ r, Gives keccakOracle (f κ) (some r) → (a κ).map (·.map nat) = some r)
    (h' : ∀ κ r, Gives keccakOracle (f κ) r → (r = none ↔ L κ)) : ∀ n κ r, Gives keccakOracle (Fips.passes f n κ) r →
    (r = none ↔ ∃ m ≤ n, (∀ j < m, a (κ + P.l * j) = some none) ∧ (m = n ∨ L (κ + P.l * m)))
  | 0, _, _, g => iff_of_true g ⟨0, Nat.le_refl _, nofun, .inl rfl⟩
  | n + 1, κ, r, g => by
    obtain ⟨x, gx, g⟩ := gives_bind.1 g
    have no := h' κ x gx
    match x, gx, g, no with
    | none, _, g, no => exact iff_of_true g ⟨0, Nat.zero_le _, nofun, .inr (no.1 rfl)⟩
    | some x, gx, g, no =>
      replace no : ¬L κ := fun l => by cases no.2 l
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 (h κ x gx)
      have s (j) : κ + P.l + P.l * j = κ + P.l * (j + 1) := by rw [Nat.mul_succ]; omega
      cases t with
      | none =>
        refine (passes_none h h' n (κ + P.l) r g).trans ⟨fun ⟨m, m1, m2, m3⟩ => ⟨m + 1, by omega, fun j hj => ?_, ?_⟩, fun ⟨m, m1, m2, m3⟩ => ?_⟩
        · cases j with
          | zero => exact e
          | succ j => exact s j ▸ m2 j (by omega)
        · exact m3.imp (congrArg _) (s m ▸ id)
        · cases m with
          | zero => exact m3.elim nofun (absurd · no)
          | succ m => exact ⟨m, by omega, fun j hj => s j ▸ m2 (j + 1) (by omega), m3.imp Nat.succ.inj (s m ▸ id)⟩
      | some t =>
        refine iff_of_false (by cases g; nofun) fun ⟨m, _, m2, m3⟩ => ?_
        cases m with
        | zero => exact m3.elim nofun no
        | succ m => exact nomatch e.symm.trans (m2 0 (by omega))

theorem signMu_iff (sk μ rnd r) (g : Gives keccakOracle (Fips.signMu (nat sk) (nat μ) (nat rnd)) r) : r = none ↔ Twin.LongSign P sk μ rnd := by
  have part (c a b o n : Nat) (b' : Int) (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) :
      ((List.range n).map fun i => Fips.ntt (Fips.poly (Encode.bitUnpack c b' (nat ((sk.drop (o + 32 * c * i)).take (32 * c)))))) =
      (List.range n).map fun i => (Dsa.ntt (Dsa.bitUnpack (part sk (o + 32 * c * i) (32 * c)) a b)).toArray :=
    tab_congr fun i _ => ntt_eq (near_poly fun j hj => by rw [bitUnpack_eq hc hb _ hj]; rfl)
  simp only [Fips.signMu, Fips.secrets_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, take_nat, drop_nat] at g
  obtain ⟨A, gA, g⟩ := g
  simp only [Twin.LongSign, skDecode_eq P sk rfl]
  erw [← long_A gA]
  split at g
  · next h => exact iff_of_true g (.inl h)
  rename_i full
  simp only [gives_bind, hash256, exists_eq_left, byt_append, byt_nat] at g
  rw [part 13 4095 4096 _ _ 4096 rfl rfl, part _ P.η P.η _ _ _ (by rfl) (by rfl), part _ P.η P.η _ _ _ (by rfl) (by rfl)] at g
  erw [expandA_eq gA full]
  have k := passes_none (fun κ r => pass (ρ₀ := Bridge.part sk 0 32) (K := Bridge.part sk 32 32) (tr := Bridge.part sk 64 64)) (fun κ r => pass_none) _ _ _ g
  simp only [Nat.zero_add] at k
  exact k.trans ⟨fun h => .inr ⟨_, rfl, h⟩, fun h => h.elim (absurd · full) fun ⟨_, e, h⟩ => by cases e; exact h⟩

theorem sign_none (sk M rnd) : NoneIff (Fips.sign (nat sk) (nat M) (nat rnd))
    (P = Dsa.mldsa87 ∧ M = [] ∨ Twin.LongSign P sk (Dsa.H ((Dsa.skDecode P sk).tr ++ M) 64) rnd) := by
  have go (r) (g : Gives keccakOracle (MlDsa.hash .shake256 (((nat sk).drop 64).take 64 ++ nat M) 64 >>= fun μ =>
      Fips.signMu (nat sk) μ (nat rnd)) r) : r = none ↔ Twin.LongSign P sk (Dsa.H ((Dsa.skDecode P sk).tr ++ M) 64) rnd := by
    simp only [gives_bind, hash256, exists_eq_left, take_nat, drop_nat, byt_append, byt_nat] at g
    exact signMu_iff _ _ _ _ g
  have e : nat M = [] ↔ M = [] := by unfold nat; simp
  first
  | exact Total.noneIff (.bind .hash fun _ => total_signMu ..) fun r g =>
      (go r g).trans (or_iff_right fun h => absurd (congrArg (·.k) h.1) (by decide)).symm
  | refine Total.noneIff (.ite .pure (.bind .hash fun _ => total_signMu ..)) fun r g => ?_
    unfold Fips.sign at g
    split at g
    · next h => exact iff_of_true g (.inl ⟨rfl, e.1 h⟩)
    · next h => exact (go r g).trans (or_iff_right fun k => h (e.2 k.2)).symm

theorem verify_none (pk M σ) : NoneIff (Fips.verify (nat pk) (nat M) (nat σ))
    (Twin.Fits P pk M σ ∧ (Dsa.sigDecode P σ).2.2 ≠ none ∧ (Twin.LongA P (Dsa.pkDecode P pk).1 ∨ Twin.LongC P (Dsa.sigDecode P σ).1)) := by
  refine Total.noneIff (Orc.verify_eq .. ▸ .ite .pure ?_) fun r g => ?_
  · split
    · exact .pure
    · exact .bind (total_A _) fun _ => .bind .hash fun _ => .bind .hash fun _ => .bind (total_c _) fun _ => .ite .pure (.bind .hash fun _ => .pure)
  rw [Orc.verify_eq] at g
  split at g
  · next bad =>
    refine iff_of_false (by cases g; nofun) fun ⟨⟨h1, h2, h3⟩, _⟩ => ?_
    simp only [length_nat] at bad
    first | exact bad.elim (· h1) (· h2) | exact bad.elim (· h1) (·.elim (· h2) fun e => h3 rfl (by unfold nat at e; simpa using e))
  rename_i good
  simp only [length_nat, not_or, Decidable.not_not] at good
  have fits : Twin.Fits P pk M σ := by
    first | exact ⟨good.1, good.2, fun e => absurd (congrArg (·.k) e) (by decide)⟩ | exact ⟨good.1, good.2.1, fun _ e => good.2.2 (by unfold nat; simp [e])⟩
  obtain ⟨hc, hd⟩ := sigDecode_eq fits.2.1
  rw [hd]
  split at g
  · next e => exact iff_of_false (by cases g; nofun) fun h => h.2.1 (by rw [e]; rfl)
  rename_i h e
  simp only [hc, rho_nat (Nat.le_trans (by decide) (Nat.le_of_eq good.1.symm)), Gives.bind_iff, hash256, exists_eq_left, take_nat] at g
  obtain ⟨A, gA, c, gc, g⟩ := g
  erw [e, ← long_A gA, ← long_C gc]
  split at g
  · next k => exact iff_of_true g ⟨fits, nofun, k⟩
  · next k => obtain ⟨_, -, g⟩ := Gives.bind_iff.1 g; exact iff_of_false (by cases g; nofun) fun h => k h.2.2

theorem boundedTwin : Twin.Bounded P :=
  ⟨keyGen_none, sign_none, fun _ _ _ => Total.noneIff (total_signMu ..) (signMu_iff _ _ _), verify_none⟩

end Bridge
