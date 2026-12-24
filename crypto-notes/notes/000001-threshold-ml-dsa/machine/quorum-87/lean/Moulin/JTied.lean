import Moulin.JInj
import Oracle.Verify
import Prog.RefineA
/-! The oracles read from Ω are tied. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
set_option exponentiation.threshold 600

theorem digits_core {m N x : Nat} (hm : 0 < m) (hN : 0 < N) {v : Nat → Nat} : ∀ k, (∀ i, i < k → v i < m) →
    x * m ^ k / N = (List.range k).foldl (fun a i => a * m + v i) 0 → ∀ i, i < k → x * m ^ i % N * m / N = v i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hv, hx, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
    have s : x * m ^ (k + 1) / N = x * m ^ k / N * m + x * m ^ k % N * m / N := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_add_div hN, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
    have d : x * m ^ k % N * m / N < m := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hN) hm)
    have w := hv k (Nat.lt_succ_self k)
    have e := s.symm.trans hx
    have e1 := congrArg (· % m) e
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d, Nat.mod_eq_of_lt w] at e1
    rw [e1] at e
    have e2 := Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel e)
    by_cases c : i = k
    · rw [c, e1]
    · exact digits_core hm hN k (fun j hj => hv j (by omega)) e2 i (by omega)
theorem fold_lt {m : Nat} {v : Nat → Nat} : ∀ k, (∀ i, i < k → v i < m) → (List.range k).foldl (fun a i => a * m + v i) 0 < m ^ k
  | 0, _ => Nat.one_pos
  | k + 1, hv => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
    have a := Nat.mul_le_mul_right m (fold_lt k fun j hj => hv j (by omega))
    have := hv k (Nat.lt_succ_self k)
    rw [Nat.succ_mul] at a
    omega
theorem between {M N a z : Nat} (hM : 0 < M) (hk : M ≤ N) (ha : a < M) (hz : z < N) :
    let lo := (a * N + M - 1) / M; let hi := ((a + 1) * N + M - 1) / M; let x := lo + z * (hi - lo) / N
    x < N ∧ x * M / N = a := by
  intro lo hi x
  have hN : 0 < N := by omega
  have l1 : a * N ≤ lo * M := by
    have : M * lo + (a * N + M - 1) % M = a * N + M - 1 := Nat.div_add_mod ..
    have := Nat.mod_lt (a * N + M - 1) hM
    rw [Nat.mul_comm lo]; omega
  have h1 : hi * M < (a + 1) * N + M := by
    have : hi * M ≤ (a + 1) * N + M - 1 := Nat.div_mul_le_self ..
    omega
  have lt : lo < hi := by
    have : lo + 1 ≤ hi := by
      rw [← Nat.add_div_right _ hM]
      exact Nat.div_le_div_right (by rw [Nat.succ_mul]; omega)
    omega
  have xl : x < hi := by
    have : z * (hi - lo) / N < hi - lo := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hz (by omega))
    omega
  have x1 : a * N ≤ x * M := Nat.le_trans l1 (Nat.mul_le_mul_right M (Nat.le_add_right ..))
  have x2 : x * M < (a + 1) * N := by
    have := Nat.mul_le_mul_right M (show x + 1 ≤ hi from xl)
    rw [Nat.succ_mul] at this; omega
  refine ⟨?_, Nat.div_eq_of_lt_le x1 x2⟩
  have := Nat.mul_le_mul_right N (show a + 1 ≤ M from ha)
  rw [Nat.mul_comm M] at this
  exact Nat.lt_of_mul_lt_mul_right (a := M) (by omega)
theorem digit_unext {m k : Nat} (hm : 0 < m) (hk : m ^ k ≤ 2 ^ 512) {v : Nat → Nat} (hv : ∀ i, i < k → v i < m) {z : Nat} (hz : z < 2 ^ 512) :
    unext m k v z < 2 ^ 512 ∧ ∀ i, i < k → digit m (unext m k v z) i = v i :=
  have b := between (Nat.pow_pos hm) hk (fold_lt k hv) hz
  ⟨b.1, digits_core hm (Nat.pow_pos (by decide)) k hv b.2⟩

theorem bytes_yOf {b : Bytes} (hl : b.length = 64) (hb : ∀ x ∈ b, x < 256) : Chunk.bytes (yOf b) = b := by
  apply List.ext_getElem (by simp [Chunk.bytes, hl])
  intro i h1 h2
  simp only [Chunk.bytes, yOf, List.getElem_map, List.getElem_finRange, Fin.val_ofNat, Fin.cast_mk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))
theorem byte_lt (b : Big) (n : Nat) : b.byte n < 256 := by
  unfold Big.byte; split
  · exact Fin.isLt _
  · decide
theorem pad_lt (b : Big) (o : Nat) : num (tab 64 fun i => b.byte (o + i)) < 2 ^ 512 :=
  Nat.lt_of_lt_of_le (num_lt fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact byte_lt ..) (by rw [tab, List.length_map, List.length_range] <;> decide)
theorem num_yOf {x : Nat} (h : x < 2 ^ 512) : num (Chunk.bytes (yOf (le 64 x))) = x := by
  rw [bytes_yOf (length_le ..) (le_lt _ _), num_le]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))
theorem bigP_lt (b : Big) (n : Nat) : bigP b n < P := by
  unfold bigP; split
  · exact Sig.ZP.val_lt _
  · decide
theorem bigQ_lt (b : Big) (n : Nat) : bigQ b n < q := by
  unfold bigQ; split
  · exact Sig.ZP.val_lt _
  · decide
theorem bigG_lt (b : Big) (n k : Nat) : bigG b n k < 256 ^ 16 := by
  unfold bigG; split
  · exact Nat.lt_of_lt_of_le (Fin.isLt _) (by decide)
  · decide
theorem cut_four (g : Nat → Nat) {t : Nat} (ht : t < 4) :
    cut ((List.range 4).flatMap fun i => le 16 (g i)) (16 * t) 16 = le 16 (g t) := by
  have e : ((List.range 4).flatMap fun i => le 16 (g i)) = le 16 (g 0) ++ (le 16 (g 1) ++ (le 16 (g 2) ++ (le 16 (g 3) ++ []))) := rfl
  have d : ∀ x (r : Bytes) n, (le 16 x ++ r).drop (16 + n) = r.drop n := fun x r n => by
    rw [← List.drop_drop, List.drop_left' (length_le ..)]
  have k : ∀ x (r : Bytes), (le 16 x ++ r).take 16 = le 16 x := fun x r => List.take_left' (length_le ..)
  rw [e, cut]
  match t, ht with
  | 0, _ => exact k ..
  | 1, _ => exact (congrArg _ (d _ _ 0)).trans (k ..)
  | 2, _ => exact (congrArg _ ((d _ _ 16).trans (d _ _ 0))).trans (k ..)
  | 3, _ => exact (congrArg _ ((d _ _ 32).trans ((d _ _ 16).trans (d _ _ 0)))).trans (k ..)

theorem oracle_named (Ω : Pt → Big) (E : Env) (pad : Orc.Pad) {c : RCall} {t j : Nat} (h : Wf c) (ht : t < (use c).blocks) (hj : j < 64) :
    oracleOf Ω E pad (.cshake, input c t, j) = chunkOf (use c) (Ω (.ro c)) t j := by
  rw [oracleOf, Orc.answer_cshake]
  show (route _).2 (Ω (route _).1) = _
  rw [id, route_named h ht hj]
theorem oracle_h (Ω : Pt → Big) (E : Env) (pad : Orc.Pad) {x : Bytes} (h : x.length ≠ 64) :
    oracleOf Ω E pad (.shake256, x, 0) = (Ω (.h x)).y := by
  rw [oracleOf, Orc.answer_h _ _ _ h]
  show (route _).2 (Ω (route _).1) = _
  rw [id, route, if_pos ⟨rfl, rfl⟩]

attribute [local irreducible] Fips.matA Fips.challenge Pf.matA Pf.sib Gives in
theorem tied (Ω : Pt → Big) {E : Env} {pad : Orc.Pad} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) :
    Tied (oracleOf Ω E pad) (opsOf Ω E) where
  H x hx := oracle_h Ω E pad hx
  xa ρ := (Prog.gives_matA _ _).unique (Orc.gives_of_tr (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_matA id hE hp ρ))
  sib c := (Prog.gives_challenge _ _).unique (Orc.gives_of_tr (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_challenge id E pad c))
  bytes c b t h hu hb ht := by
    rw [oracle_named Ω E pad h (by rw [hu]; exact hb) (by omega), hu]
    have m : t % 64 < 64 := Nat.mod_lt _ (by decide)
    show (tab 64 _).getD (t % 64) 0 % 256 = _
    rw [getD_tab' _ _ m, Nat.mod_eq_of_lt (byte_lt ..)]
    exact congrArg _ (by omega)
  modP c n h hu := by
    have := n.isLt
    rw [oracle_named Ω E pad h (by rw [hu]; show _ < 2 ^ 13; omega) (by omega), hu]
    have d := digit_unext (m := P) (k := 8) (by decide) (by decide) (v := fun i => bigP (Ω (.ro c)) (512 * (n / 512) + 8 * (n % 512 / 8) + i))
      (fun _ _ => bigP_lt ..) (pad_lt (Ω (.ro c)) (4096 * (n / 512) + 64 * (n % 512 / 8)))
    dsimp only [chunkOf]
    rw [num_yOf d.1, d.2 _ (Nat.mod_lt _ (by decide)), show 512 * (n.val / 512) + 8 * (n.val % 512 / 8) + n.val % 8 = n by omega, bigP, dif_pos n.isLt]; rfl
  modQ c n h hu := by
    have := n.isLt
    rw [oracle_named Ω E pad h (by rw [hu]; show _ < 2 ^ 12; omega) (by omega), hu]
    have d := digit_unext (m := q) (k := 16) (by decide) (by decide)
      (v := fun i => bigQ (Ω (.ro c)) (1024 * (n / 1024) + 16 * (n % 1024 / 16) + i))
      (fun _ _ => bigQ_lt ..) (pad_lt (Ω (.ro c)) (4096 * (n / 1024) + 64 * (n % 1024 / 16)))
    dsimp only [chunkOf]
    rw [num_yOf d.1, d.2 _ (Nat.mod_lt _ (by decide)), show 1024 * (n.val / 1024) + 16 * (n.val % 1024 / 16) + n.val % 16 = n by omega, bigQ, dif_pos n.isLt]; rfl
  gauss c n k h hu := by
    have := n.isLt; have := k.isLt
    rw [oracle_named Ω E pad h (by rw [hu]; show _ < 315; omega) (by omega), hu]
    show num (cut (Chunk.bytes (yOf ((List.range 4).flatMap fun i => le 16 (bigG (Ω (.ro c)) _ _)))) _ _) = _
    rw [bytes_yOf (length_flat fun _ _ => length_le ..) fun x hx => by
        obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hx; exact le_lt _ _ x hi,
      cut_four _ (Nat.mod_lt _ (by decide)), num_le, Nat.mod_eq_of_lt (bigG_lt ..),
      show 256 * ((15 * k.val + n.val / 256) % 15) + 4 * (n.val % 256 / 4) + n.val % 4 = n by omega,
      show (15 * k.val + n.val / 256) / 15 = k by omega, bigG, dif_pos ⟨n.isLt, k.isLt⟩]; rfl
theorem gives_onto {Q A Q' A' α : Type} {O : Q → A} {O' : Q' → A'} {f : Q → Prog Q' A' A} (hf : ∀ p, Gives O' (f p) (O p)) {T : Prog Q A α}
    {a : α} (h : Gives O T a) : Gives O' (onto f T) a := by
  induction T with
  | ret x => exact h
  | ask p k ih => exact (hf p).bind (ih _ h)
  | coin d k ih => exact h.elim
theorem gives_askE (Ω : Pt → Big) (E : Env) (pad : Orc.Pad) (p : XQ) : Gives Ω (askE E pad p) (oracleOf Ω E pad p) := by
  unfold askE oracleOf
  cases Orc.answer id E pad p <;> exact rfl
attribute [local irreducible] Fips.challenge Fips.verify verifyProg Fips.expandA in
/-- The strict verifier accepts only if the verifier of the model does. -/
theorem strict_gives (Ω : Pt → Big) {E : Env} {pad : Orc.Pad} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (k : Key) (M σ : Bytes)
    {v : Option Bool} (h : Gives (oracleOf Ω E pad) (Orc.strict k.pk M σ) v) (hv : v ≠ some false) :
    Gives (opsOf Ω E).H (verifyProg E k M σ) true := by
  obtain ⟨r, hr, e⟩ := Gives.bind_iff.1 h
  have e : v = some (r == some true) := e
  have c : r = some true := by
    rcases r with _ | _ | _
    · exact absurd e hv
    · exact absurd e hv
    · rfl
  subst c
  have g := Orc.verify_gives (oracleOf Ω E pad) E k (Orc.gives_of_tr (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_expandA id E hp k.ρ))
    (fun c => Orc.gives_of_tr (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_challenge id E pad c)) M σ hr
  have hM : M ≠ [] := fun z => by
    rw [Orc.verify_eq, if_pos (.inr (.inr z))] at hr
    exact absurd (Orc.gives_ret hr) (by decide)
  have l : ∀ (y : Y) (x : Bytes), x ≠ [] → (bytesOf y ++ x).length ≠ 64 := fun y x hx => by
    have := List.length_pos_iff.2 hx
    rw [List.length_append, length_bytesOf]; omega
  have lw : ∀ w, Sig.Encode.w1Encode w ≠ [] := fun w z => absurd ((Orc.length_w1 w).symm.trans (congrArg List.length z)) (by decide)
  rw [Orc.verifyProg_gives] at g ⊢
  simp only [oracle_h Ω E pad (l _ _ hM), oracle_h Ω E pad (l _ _ (lw _)), oracle_h Ω E pad (x := k.pk) (by rw [(Orc.pk_facts k).1]; decide)] at g
  exact g
end Threshold.Moulin
