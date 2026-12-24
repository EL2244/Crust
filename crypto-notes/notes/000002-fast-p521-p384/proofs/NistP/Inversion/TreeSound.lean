import NistP.Inversion.TreeKnownSound

/-!
# Soundness of the search of `Tree.lean`

Controls: `tools-divstep/search_faults.py` and `search_controls.lean`.
-/
namespace NistP.Inversion.Tree
open Int64 (ofInt)

private theorem le_spread (ab : Array Nat) (i : Nat) (h : i < ab.size) : ((ab[i] : Int) - 1073741824).natAbs ≤
    ab.foldl (fun z (n : Nat) => max z ((n : Int) - 1073741824).natAbs) 0 := by
  refine Array.foldl_induction (motive := fun k z => ∀ j (h : j < ab.size), j < k → ((ab[j] : Int) - 1073741824).natAbs ≤ z)
    (fun _ _ h => by omega) (fun k z ih j hj h => ?_) i h h
  by_cases e : j = k.val
  · subst e; exact le_max_right _ _
  · exact (ih j hj (by omega)).trans (le_max_left _ _)

/-- `(x, z)` times `S` is off `(f, g)` by at most `W` in all. -/
def Near (S W : Nat) (f g x z : Int) : Prop := (f - x * S).natAbs + (g - z * S).natAbs ≤ W

private theorem pass_true {ab : Array Nat} {rho S E : Nat} {f g x z : Int} (hS : 0 < S) (h : Bounds ab rho f g)
    (hc : cutBound rho S E ab < 2 ^ 62) (hn : Near S (E * (S - 1)) f g x z) (i : UInt8) :
    pass ab (.ofNat (cutBound rho S E ab)) i (ofInt x) (ofInt z) = true := by
  unfold pass
  split
  · rename_i hi
    have e : ∀ n : Nat, n.toInt64 - 1073741824 = ofInt ((n : Int) - 1073741824) := fun n => by
      rw [Int64.ofInt_sub, Int64.ofInt_eq_ofNat]; rfl
    rw [decide_eq_true_eq, e, e, ← Int64.ofInt_mul, ← Int64.ofInt_mul, ← Int64.ofInt_add]
    refine within hc ((Nat.le_div_iff_mul_le hS).2 ?_)
    have ha := le_spread ab (i.toNat + i.toNat) (by omega)
    have hb := le_spread ab (i.toNat + i.toNat + 1) hi
    have hi' := h i.toNat
    simp only [entry, Nat.two_mul, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem (show i.toNat + i.toNat < ab.size by omega), Option.getD_some] at hi'
    rw [← Int.natCast_natAbs] at hi'
    generalize (ab[i.toNat + i.toNat] : Int) - 1073741824 = a at *
    generalize (ab[i.toNat + i.toNat + 1] : Int) - 1073741824 = b at *
    generalize ab.foldl _ 0 = Z at *
    have h1 := Nat.mul_le_mul_right (f - x * S).natAbs ha
    have h2 := Nat.mul_le_mul_right (g - z * S).natAbs hb
    have h3 := Nat.mul_le_mul_left Z hn
    rw [← Int.natAbs_mul] at h1 h2
    rw [Nat.mul_add] at h3
    have h4 : (a * x + b * z).natAbs * S = (a * f + b * g - a * (f - x * S) - b * (g - z * S)).natAbs := by
      rw [← Int.natAbs_natCast S, ← Int.natAbs_mul, Int.natAbs_natCast]; congr 1; ring
    omega
  · rfl

/-- The level describes a step of kind `k`, and its tests let numbers near the state pass. -/
structure Level.Good (lv : Level) (k : Kind) (S W : Nat) (s : State) : Prop where
  inc : (lv.inc : Int) = bit k.inc
  off : (lv.off : Int) = bit k.off
  keep : lv.keep = ofInt (sign k.keepAdd)
  swap : lv.swap = ofInt (sign k.swapAdd)
  one : ∀ u (h : u < lv.nodes.size) x z i, Near S W s.f s.g x z → -(u : Int) - bit k.inc = s.y →
    pass lv.nodes[u].ab₁ lv.nodes[u].c₁ i (ofInt x) (ofInt z) = true
  two : ∀ u (h : u < lv.nodes.size) x z i, Near S W s.f s.g x z → (u : Int) - bit k.off = s.y →
    pass lv.nodes[u].ab₂ lv.nodes[u].c₂ i (ofInt x) (ofInt z) = true

private theorem pass_atY {slabs : Array (Array Nat)} {D rho S E : Nat} {y f g x z : Int} (hS : 0 < S)
    (h : Bounds (atY slabs D y #[]) rho f g) (hn : Near S (E * (S - 1)) f g x z) (i : UInt8) :
    pass (if atY (slabs.map (cutBound rho S E)) D y 0 < 2 ^ 62 then atY slabs D y #[] else #[])
      (.ofNat (atY (slabs.map (cutBound rho S E)) D y 0)) i (ofInt x) (ofInt z) = true := by
  have e : atY (slabs.map (cutBound rho S E)) D y 0 = cutBound rho S E (atY slabs D y #[]) ∨ atY slabs D y #[] = #[] := by
    unfold atY
    split
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases slabs[(y + D).toNat]? <;> simp
    · exact .inr rfl
  split
  · rename_i hc
    rcases e with e | e <;> rw [e]
    · exact pass_true hS h (e ▸ hc) hn i
    · rfl
  · rfl

private theorem level_good {e : Entry} {D S E : Nat} {s : State} (hS : 0 < S)
    (h : Bounds (atY e.slabs D s.y #[]) e.rho s.f s.g) : (e.level D S E).Good e.kind S (E * (S - 1)) s where
  inc := by show ((e.kind.inc.toNat : Nat) : Int) = _; cases e.kind.inc <;> rfl
  off := by show ((e.kind.off.toNat : Nat) : Int) = _; cases e.kind.off <;> rfl
  keep := rfl
  swap := rfl
  one u hu x z i hn hy := by
    simp only [Entry.level, Array.getElem_ofFn, mkNode, hy]
    exact pass_atY hS h hn i
  two u hu x z i hn hy := by
    simp only [Entry.level, Array.getElem_ofFn, mkNode, hy]
    exact pass_atY hS h hn i

/-- The array holds the state. -/
def Has (R : Nat) (a : Array Item) (s : State) : Prop := ∃ it ∈ a, it.n.Ok ∧ it.state R = s

private theorem expand_mono {R : Nat} {t : Limbs} {s : State} : ∀ (l : List Level) (Y : Nat) (x z P Q : Int64)
    (acc : Array Item), Has R acc s → Has R (expand R t l Y x z P Q acc) s
  | [], _, _, _, _, _, _, ⟨it, h, h'⟩ => ⟨it, Array.mem_push_of_mem _ h, h'⟩
  | lv :: l, Y, x, z, P, Q, acc, h => by
    have step : ∀ (c : Prop) [Decidable c] Y x z P Q acc, Has R acc s →
        Has R (if c then expand R t l Y x z P Q acc else acc) s := fun c _ Y x z P Q acc h => by
      split
      · exact expand_mono l _ _ _ _ _ _ h
      · exact h
    rw [expand]
    split
    · exact step _ _ _ _ _ _ _ (step _ _ _ _ _ _ _ (step _ _ _ _ _ _ _ h))
    · dsimp only
      split
      · exact expand_mono l _ _ _ _ _ _ (expand_mono l _ _ _ _ _ _ (expand_mono l _ _ _ _ _ _ h))
      · exact expand_mono l _ _ _ _ _ _ h

/-- The levels describe the steps `j - 1, .., i` of the run; the room for dropped bits doubles with each. -/
inductive LevelsFit (r : Rule) (s : State) (S : Nat) : Nat → Nat → List Level → Nat → Prop
  | nil {E : Nat} (j : Nat) : E ≤ 2 ^ 29 → LevelsFit r s S E j [] j
  | cons {E j i : Nat} {lv : Level} {l : List Level} : lv.Good (r j) S (2 * E * (S - 1)) (run r s j) →
    LevelsFit r s S (2 * E) j l i → LevelsFit r s S E (j + 1) (lv :: l) i

/-- The entries of the matrix are at most `E` in all. -/
private def Small (E : Nat) (p q u v : Int) : Prop := p.natAbs + q.natAbs + u.natAbs + v.natAbs ≤ E

private theorem twice₁ (a b : Int) : a.natAbs + (b + b).natAbs ≤ 2 * (a.natAbs + b.natAbs) := by omega

private theorem twice₂ {e : Int} (h : e = 1 ∨ e = -1) (a b : Int) :
    a.natAbs + (b + b - e * a).natAbs ≤ 2 * (a.natAbs + b.natAbs) := by rcases h with rfl | rfl <;> omega

private theorem twice₃ {e : Int} (h : e = 1 ∨ e = -1) (a b : Int) :
    (e * (b + b - a)).natAbs + a.natAbs ≤ 2 * (a.natAbs + b.natAbs) := by rcases h with rfl | rfl <;> omega

private theorem expand_has {r : Rule} {s : State} (hf : s.f % 2 = 1) {R S : Nat} {t : Limbs} (ht : t.Ok)
    {E j i : Nat} {l : List Level} (hl : LevelsFit r s S E j l i) (hR : |s.y| + j ≤ R) :
    ∀ (Y : Nat) (x z p q u v : Int) (acc : Array Item), (Y : Int) = (run r s j).y + R →
      (run r s j).f = p * t.f + q * t.g → (run r s j).g = u * t.f + v * t.g →
      Small E p q u v → Near S (E * (S - 1)) (run r s j).f (run r s j).g x z →
      Has R (expand R t l Y (ofInt x) (ofInt z) (ofInt (p + 4294967296 * q)) (ofInt (u + 4294967296 * v)) acc)
        (run r s i) := by
  induction hl with
  | nil j hE =>
    intro Y x z p q u v acc hY h1 h2 hm _
    obtain ⟨a, b, c⟩ := apply_spec (le_trans hm hE) ht
    refine ⟨_, Array.mem_push_self, a, ?_⟩
    simp only [Item.state, b, c, ← h1, ← h2, hY, add_sub_cancel_right]
  | @cons E j i lv l hg _ ih =>
    intro Y x z p q u v acc hY h1 h2 hm hn
    push_cast at hR
    replace ih := ih (by linarith)
    have hy := abs_le.1 ((run_y_abs_le r s j).trans (show _ ≤ (R : Int) by linarith))
    have hc := step_cases (r j) (run r s j) (run_odd r s hf j)
    change Near S _ (step (r j) (run r s j)).f (step (r j) (run r s j)).g x z at hn
    change _ = (step (r j) (run r s j)).y + _ at hY
    change (step (r j) (run r s j)).f = _ at h1
    change (step (r j) (run r s j)).g = _ at h2
    generalize step (r j) (run r s j) = b at *
    obtain ⟨gi, go, gk, gs, g1, g2⟩ := hg
    generalize run r s j = a at *
    have mono : ∀ (c : Prop) [Decidable c] Y x z P Q acc, Has R acc (run r s i) →
        Has R (if c then expand R t l Y x z P Q acc else acc) (run r s i) := fun c _ Y x z P Q acc h => by
      split
      · exact expand_mono l _ _ _ _ _ _ h
      · exact h
    have hi := bit_cases (r j).inc
    have ho := bit_cases (r j).off
    rw [expand, gk, gs]
    simp only [← Int64.ofInt_add, ← Int64.ofInt_sub, ← Int64.ofInt_mul]
    rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy', e1, e2, e3⟩ | ⟨_, hy', e1, e2, e3⟩
    · have n : Near S (2 * E * (S - 1)) a.f a.g x (z + z) := by
        have := twice₁ (b.f - x * S) (b.g - z * S)
        unfold Near at hn ⊢
        rw [← e2, show a.g - (z + z) * S = b.g - z * S + (b.g - z * S) by rw [← e3]; ring]
        linarith
      have k := fun acc => ih (Y - lv.inc) x (z + z) p q (u + u) (v + v) acc (by omega) (e2 ▸ h1)
        (by rw [← e3, h2]; ring) (by have := twice₁ p u; have := twice₁ q v; unfold Small at hm ⊢; linarith) n
      rw [show u + u + 4294967296 * (v + v) = u + 4294967296 * v + (u + 4294967296 * v) by ring] at k
      split
      · rename_i h
        exact mono _ _ _ _ _ _ _ (mono _ _ _ _ _ _ _ (by rw [ite_eq_left (g1 _ h.2 _ _ _ n (by omega))]; exact k _))
      · split
        · exact expand_mono l _ _ _ _ _ _ (expand_mono l _ _ _ _ _ _ (k _))
        · exact k _
    · obtain ⟨e, he⟩ : ∃ e, sign (r j).swapAdd = e := ⟨_, rfl⟩
      have se := sign_cases (r j).swapAdd
      rw [he] at e3 se ⊢
      have ef : a.f = e * (2 * b.g - b.f) := by rcases se with rfl | rfl <;> omega
      have n : Near S (2 * E * (S - 1)) a.f a.g (e * (z + z - x)) x := by
        have := twice₃ se (b.f - x * S) (b.g - z * S)
        unfold Near at hn ⊢
        rw [← e2, show a.f - e * (z + z - x) * S = e * (b.g - z * S + (b.g - z * S) - (b.f - x * S)) by rw [ef]; ring]
        linarith
      have k := fun acc => ih (R + R - lv.off - Y) (e * (z + z - x)) x (e * (u + u - p)) (e * (v + v - q)) p q acc
        (by omega) (by rw [ef, h1, h2]; ring) (e2 ▸ h1)
        (by have := twice₃ se p u; have := twice₃ se q v; unfold Small at hm ⊢; linarith) n
      rw [show e * (u + u - p) + 4294967296 * (e * (v + v - q)) =
        e * (u + 4294967296 * v + (u + 4294967296 * v) - (p + 4294967296 * q)) by ring] at k
      split
      · rename_i h
        rw [ite_eq_left (by
          rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, g2 _ h.2 _ _ _ n (by omega)⟩)]
        exact k _
      · rw [ite_eq_left (by omega)]; exact k _
    · obtain ⟨e, he⟩ : ∃ e, sign (r j).keepAdd = e := ⟨_, rfl⟩
      have se := sign_cases (r j).keepAdd
      rw [he] at e3 se ⊢
      have eg : a.g = 2 * b.g - e * b.f := by rw [e3, e2]; ring
      have n : Near S (2 * E * (S - 1)) a.f a.g x (z + z - e * x) := by
        have := twice₂ se (b.f - x * S) (b.g - z * S)
        unfold Near at hn ⊢
        rw [← e2, show a.g - (z + z - e * x) * S = b.g - z * S + (b.g - z * S) - e * (b.f - x * S) by rw [eg]; ring]
        linarith
      have k := fun acc => ih (Y - lv.inc) x (z + z - e * x) p q (u + u - e * p) (v + v - e * q) acc
        (by omega) (e2 ▸ h1) (by rw [eg, h1, h2]; ring)
        (by have := twice₂ se p u; have := twice₂ se q v; unfold Small at hm ⊢; linarith) n
      rw [show u + u - e * p + 4294967296 * (v + v - e * q) =
        u + 4294967296 * v + (u + 4294967296 * v) - e * (p + 4294967296 * q) by ring] at k
      split
      · rename_i h
        refine mono _ _ _ _ _ _ _ ?_
        rw [ite_eq_left (by
          rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, g1 _ h.2 _ _ _ n (by omega)⟩)]
        exact k _
      · rw [ite_eq_left (by omega)]; exact expand_mono l _ _ _ _ _ _ (k _)

/-- The blocks describe the steps `j - 1, .., i` of the run. -/
inductive BlocksFit (r : Rule) (s : State) : Nat → List Block → Nat → Prop
  | nil (j : Nat) : BlocksFit r s j [] j
  | cons {j m i : Nat} {b : Block} {l : List Block} : LevelsFit r s (2 ^ b.shift) 2 j b.levels m → m ≤ j →
    BlocksFit r s m l i → BlocksFit r s j (b :: l) i

private theorem levels_fit {r : Rule} {s : State} {D S : Nat} (hS : 0 < S) : ∀ (k E j : Nat) (l : List Entry),
    Chain r s D j l → E * 2 ^ k ≤ 2 ^ 29 → LevelsFit r s S E j (levels D S k E l).1 (j - k) ∧
      Chain r s D (j - k) (levels D S k E l).2
  | 0, E, j, l, h, hE => by
    rw [levels]
    · exact ⟨.nil j (by simpa using hE), h⟩
    · intro _ _ _ e; cases e
  | k + 1, E, _, [], .nil, hE => by
    rw [levels]
    · have := Nat.two_pow_pos (k + 1)
      exact ⟨by simpa using .nil 0 (le_trans (Nat.le_mul_of_pos_right _ this) hE), by simpa using .nil⟩
    · intro _ _ _ _ e; cases e
  | k + 1, E, j + 1, e :: l, .cons h1 h2 h3, hE => by
    have ih := levels_fit hS k (2 * E) j l h3 (by rw [pow_succ] at hE; linarith)
    rw [levels, Nat.add_sub_add_right]
    exact ⟨.cons (h1 ▸ level_good hS h2) ih.1, ih.2⟩

private theorem blocks_fit {r : Rule} {s : State} {T : Tune} : ∀ (n j : Nat) (l : List Entry),
    Chain r s T.D j l → j ≤ n → BlocksFit r s j (blocks T n l) 0
  | n, _, [], .nil, _ => by
    rw [blocks]
    · exact .nil 0
    · intro _ _ _ _ e; cases e
  | 0, _, _ :: _, .cons .., hn => by omega
  | n + 1, j + 1, e :: l, h, hn => by
    have h1 := levels_fit (Nat.two_pow_pos (e.rho.log2 - T.beta - T.p)) (min T.k 27 + 1) 2 _ _ h (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [blocks]
    exact .cons h1.1 (by omega) (blocks_fit n _ _ h1.2 (by omega))

private theorem BlocksFit.split {r : Rule} {s : State} {j i : Nat} {l : List Block} (h : BlocksFit r s j l i) :
    ∀ e, ∃ m ≤ j, BlocksFit r s j (l.take e) m ∧ BlocksFit r s m (l.drop e) i := by
  induction h with
  | nil j => exact fun e => ⟨j, le_rfl, by simpa using .nil j, by simpa using .nil j⟩
  | cons h1 h2 h3 ih =>
    rintro (_ | e)
    · exact ⟨_, le_rfl, .nil _, .cons h1 h2 h3⟩
    · obtain ⟨m, a, b, c⟩ := ih e
      exact ⟨m, by omega, .cons h1 h2 b, c⟩

private theorem expandAll_has {r : Rule} {s : State} (hf : s.f % 2 = 1) {R j m : Nat} {b : Block}
    (hl : LevelsFit r s (2 ^ b.shift) 2 j b.levels m) (hR : s.y.natAbs + j ≤ R) {a : Array Item}
    (h : Has R a (run r s j)) : Has R (expandAll R b a) (run r s m) := by
  obtain ⟨it, hit, ok, e⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hit
  refine Array.foldl_induction (motive := fun k acc => i < k → Has R acc (run r s m)) (by omega)
    (fun k acc ih h => ?_) hi
  by_cases c : i = k.val
  · subst c
    have hr := Nat.mod_lt b.shift (show 0 < 32 by decide)
    have ef : (run r s j).f = a[k.val].n.f := by rw [← e]; rfl
    have eg : (run r s j).g = a[k.val].n.g := by rw [← e]; rfl
    have cut : ∀ f : Int, (f - f / 2 ^ b.shift * (2 ^ b.shift : Nat)).natAbs ≤ 2 ^ b.shift - 1 := fun f => by
      have p : (0 : Int) < (2 ^ b.shift : Nat) := by positivity
      have := Int.emod_add_ediv_mul f (2 ^ b.shift : Nat)
      have := Int.emod_nonneg f p.ne'
      have := Int.emod_lt_of_pos f p
      rw [show (2 : Int) ^ b.shift = (2 ^ b.shift : Nat) by push_cast; rfl]
      omega
    show Has R (expand R a[k.val].n b.levels a[k.val].Y _ _ (ofInt (1 + 4294967296 * 0)) (ofInt (0 + 4294967296 * 1)) acc) _
    rw [Fin.getElem_fin, cutF_eq hr _ _ ok, cutG_eq hr _ _ ok, Nat.div_add_mod]
    refine expand_has hf ok hl (by rw [← Int.natCast_natAbs]; exact_mod_cast hR) _ _ _ _ _ _ _ _
      (by rw [← e]; simp [Item.state]) (by simp [ef]) (by simp [eg]) (by simp [Small]) ?_
    have := cut (run r s j).f
    have := cut (run r s j).g
    unfold Near
    rw [← ef, ← eg]; omega
  · exact expand_mono _ _ _ _ _ _ _ (ih (by omega))

/-- The test refuses every array that holds the state. -/
def Rejects (R : Nat) (last : Array Item → Bool) (s : State) : Prop := ∀ a, Has R a s → last a = false

theorem search_rejects {r : Rule} {s : State} (hf : s.f % 2 = 1) {R C j i : Nat} {l : List Block}
    (hl : BlocksFit r s j l i) (hR : s.y.natAbs + j ≤ R) {last : Array Item → Bool}
    (h : Rejects R last (run r s i)) : Rejects R (search R C last l) (run r s j) := by
  induction hl with
  | nil j => exact h
  | @cons j m i b l h1 h2 _ ih =>
    intro a ha
    obtain ⟨it, hi, ok⟩ := expandAll_has hf h1 hR ha
    rw [search]
    generalize expandAll R b a = o at *
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hi
    obtain ⟨n, hn⟩ : ∃ n, o.size / C + 1 = n := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, o.size / n + 1 = w := ⟨_, rfl⟩
    have n0 : 0 < n := hn ▸ Nat.succ_pos _
    have w0 : 0 < w := hw ▸ Nat.succ_pos _
    simp only [hn, hw, Bool.or_eq_false_iff, List.all_eq_false, List.mem_range, Bool.not_eq_true]
    refine ⟨by rw [Array.isEmpty_eq_false_iff]; rintro rfl; simp at hk, k / w, ?_, ih (by omega) h _ ⟨o[k], ?_, ok⟩⟩
    · rw [Nat.div_lt_iff_lt_mul w0]
      exact hk.trans (hw ▸ Nat.lt_mul_div_succ _ n0)
    · have a := Nat.div_add_mod' k w
      have b := Nat.mod_lt k w0
      rw [Array.mem_extract_iff_getElem]
      exact ⟨k % w, by rw [Nat.add_mul]; omega, by simp only [a]⟩

private theorem run_neg (r : Rule) (y f g : Int) (hf : f % 2 = 1) : ∀ n, run r ⟨y, -f, -g⟩ n =
    ⟨(run r ⟨y, f, g⟩ n).y, -(run r ⟨y, f, g⟩ n).f, -(run r ⟨y, f, g⟩ n).g⟩
  | 0 => rfl
  | n + 1 => by
    show step _ (run r _ n) = _
    rw [run_neg r y f g hf n, step_neg _ _ _ _ (run_odd r ⟨y, f, g⟩ hf n)]; rfl

private theorem ends_has {R D q : Nat} {K : Known} {s : State} (h : K.Holds R D s) (hy : s.y.natAbs ≤ R)
    (hB : K.box.all (fun B => B.1 * B.2 ≤ 2 ^ 20) = true) (hf : s.f % 2 = 1) (h0 : 0 ≤ s.f) (hq : q ≤ s.f)
    (hg : s.g ≠ 0) : Has R (ends q K) s := by
  obtain ⟨h1, h2, -⟩ := h
  unfold atY at h1 h2
  rw [ite_eq_left (by omega), abs_le] at h1 h2
  have hi : (s.y + R).toNat < K.box.size := by
    by_contra c
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h1
    dsimp only [Option.getD] at h1; omega
  have hb := Array.all_eq_true.1 hB _ hi
  rw [show K.box[(s.y + R).toNat] = K.box.getD (s.y + R).toNat (0, 0) by simp [hi]] at hb
  rw [decide_eq_true_eq] at hb
  have b1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hb
  have b2 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hb
  have ef := toInt_ofInt (v := s.f) (by omega)
  have eg := toInt_ofInt (v := s.g) (by omega)
  refine ⟨⟨(s.y + R).toNat, .top (ofInt s.f) (ofInt s.g)⟩, ?_, by simp only [Limbs.Ok, ef, eg]; omega, ?_⟩
  · simp only [ends, List.mem_toArray, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨_, hi, s.f.toNat, by omega, s.g.natAbs - 1, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    rcases le_total 0 s.g with p | p
    · left; congr 3; omega
    · right; congr 3; omega
  · simp only [Item.state, Limbs.f, Limbs.g, ef, eg]
    congr 1; omega

private theorem check_pos {T : Tune} {r : Rule} {S : Start} {last : State → Bool} {n q e N : Nat} (hd : 0 < S.d)
    (hN : 0 < N) (h : ∀ i < N, check T r S last n q e N i = true) {s : State} (hf : s.f % 2 = 1)
    (hs : S.misses s = false) (hl : last s = false) (h0 : 0 ≤ (run r s n).f) (hq : q ≤ (run r s n).f) :
    (run r s n).g = 0 := by
  by_contra hg
  have hy : s.y = S.y := by
    simp only [Start.misses, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1
  obtain ⟨k1, k2⟩ := build_sound (T := T) (r := r) hd hf hs n le_rfl hg
  obtain ⟨m, hm, b1, b2⟩ := (blocks_fit n n _ k2 le_rfl).split e
  have := h _ (Nat.mod_lt (run r s m).g.natAbs hN)
  simp only [check, Bool.and_eq_true] at this
  have hb := run_y_abs_le r s n
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hb
  rw [search_rejects hf b1 (by omega) (fun a ⟨it, h1, h2, h3⟩ => search_rejects hf b2 (by omega)
    (fun a ⟨it, h1, _, h3⟩ => Array.all_eq_false'.2 ⟨it, h1, by rw [h3]; simpa [run] using hl⟩) _
    ⟨it, Array.mem_filter.2 ⟨h1, by rw [← h3]; simp [Item.state]⟩, h2, h3⟩) _
    (ends_has k1 (by omega) this.1 (run_odd r s hf n) h0 hq hg)] at this
  exact absurd this.2 (by simp)

/-- STATUS: if `check` is true for all `N > 0` parts and `d > 0`, then for odd `0 ≤ f ≤ M` with `lo f ≤ d g ≤ hi f`, where `last`
is false on `(y, f, g)` and on `(y, -f, -g)`, the run of `n` steps from counter `y` ends with `|f| < q` or `g = 0`. -/
theorem check_sound {T : Tune} {r : Rule} {S : Start} {last : State → Bool} {n q e N : Nat} (hd : 0 < S.d)
    (hN : 0 < N) (h : ∀ i < N, check T r S last n q e N i = true) {f g : Int} (hf : f % 2 = 1) (hs : S.has f g = true)
    (hl : last ⟨S.y, f, g⟩ = false) (hl' : last ⟨S.y, -f, -g⟩ = false) :
    |(run r ⟨S.y, f, g⟩ n).f| < q ∨ (run r ⟨S.y, f, g⟩ n).g = 0 := by
  refine or_iff_not_imp_left.2 fun hq => ?_
  rcases le_total 0 (run r ⟨S.y, f, g⟩ n).f with p | p
  · rw [abs_of_nonneg p] at hq
    exact check_pos hd hN h hf (by simp [Start.misses, hs]) hl p (by omega)
  · rw [abs_of_nonpos p] at hq
    have := check_pos (s := ⟨S.y, -f, -g⟩) hd hN h (by dsimp only; omega) (by simp [Start.misses, hs]) hl'
    rw [run_neg r _ _ _ hf] at this
    simpa using this (by dsimp only; omega) (by dsimp only; omega)

/-- STATUS: with `last = misses` the same holds for every such input. -/
theorem check_misses {T : Tune} {r : Rule} {S : Start} {n q e N : Nat} (hd : 0 < S.d) (hN : 0 < N)
    (h : ∀ i < N, check T r S S.misses n q e N i = true) {f g : Int} (hf : f % 2 = 1) (hs : S.has f g = true) :
    |(run r ⟨S.y, f, g⟩ n).f| < q ∨ (run r ⟨S.y, f, g⟩ n).g = 0 :=
  check_sound hd hN h hf hs (by simp [Start.misses, hs]) (by simp [Start.misses, hs])

end NistP.Inversion.Tree
