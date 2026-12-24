import LedgerRules.ByteHash
/-! Wires: every word inside the compression that a child's row computes is an XOR-linear form of the row's limbs. -/
namespace LedgerRules.ChainCircuits.First
open ByteBridge List
def xrU (r : Nat) (a b : UInt32) : UInt32 := ror (a ^^^ b) (.ofNat r)
def qs : List (Nat × Nat × Nat × Nat × Nat) := [(0,4,8,12,0),(1,5,9,13,2),(2,6,10,14,4),(3,7,11,15,6),(0,5,10,15,8),(1,6,11,12,10),(2,7,8,13,12),(3,4,9,14,14)]
/-- rounds over any quarter round g, which lists the words it makes, the new a, b, c, d first -/
def qr {α} (z : α) (g : α → α → α → α → α → α → Option (List α)) (m : List α) (s : List α × List α) (q : Nat × Nat × Nat × Nat × Nat) : Option (List α × List α) := let u := (s.2.getD · z)
  (g (u q.1) (u q.2.1) (u q.2.2.1) (u q.2.2.2.1) (m.getD q.2.2.2.2 z) (m.getD (q.2.2.2.2 + 1) z)).map fun w => (w ++ s.1, (((s.2.set q.1 (w.getD 0 z)).set q.2.1 (w.getD 1 z)).set q.2.2.1 (w.getD 2 z)).set q.2.2.2.1 (w.getD 3 z))
def run {α} (z : α) (g : α → α → α → α → α → α → Option (List α)) : Nat → List α → List α × List α → Option (List α × List α)
  | 0, _, s => some s
  | n + 1, m, s => (qs.foldlM (qr z g m) s).bind (run z g n ([2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8].map (m.getD · z)))
/-- ByteBridge.gU with all its words, and the partial sums a + x, a1 + y that the rows hold -/
def gW (a b c d x y : UInt32) : Option (List UInt32) := let a1 := a + b + x; let d1 := xrU 16 d a1; let c1 := c + d1; let b1 := xrU 12 b c1; let a2 := a1 + b1 + y; let d2 := xrU 8 d1 a2; let c2 := c1 + d2
  some [a2, xrU 7 b1 c2, c2, d2, a1, b1, c1, d1, a + x, a1 + y]
def toL (s : S) : List UInt32 := [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]
/-- on words this is BLAKE3's rnds -/
theorem run_rnds : ∀ n m s w, ∃ u, run 0 gW n (toL m) (w, toL s) = some (u, toL (rnds n s m)) ∧ u.length = w.length + 80 * n
  | 0, _, _, _ => ⟨_, rfl, rfl⟩
  | n + 1, m, s, w => by
    have g : ∀ a b c d x y, ∃ l : List _, l.length = 6 ∧ gW a b c d x y = let z := gU a b c d x y; some (z.1 :: z.2.1 :: z.2.2.1 :: z.2.2.2 :: l) := fun _ _ _ _ _ _ => ⟨_, rfl, rfl⟩
    obtain ⟨g, h⟩ : ∃ f : _ → _ → _ → _ → _ → _ → List _, ∀ a b c d x y, (f a b c d x y).length = 6 ∧ gW a b c d x y = let z := gU a b c d x y; some (z.1 :: z.2.1 :: z.2.2.1 :: z.2.2.2 :: f a b c d x y) := ⟨fun a b c d x y => (g a b c d x y).choose, fun a b c d x y => (g a b c d x y).choose_spec⟩
    obtain ⟨u, a, b⟩ : ∃ u, qs.foldlM (qr 0 gW (toL m)) (w, toL s) = some (u, toL (rnd s m)) ∧ u.length = w.length + 80 := by
      simp only [qs, foldlM_cons, foldlM_nil, qr, toL, h, rnd, Option.map_some, Option.bind_eq_bind, Option.bind_some, getD_cons_zero, getD_cons_succ, set_cons_zero, set_cons_succ, Nat.reduceAdd]; exact ⟨_, rfl, by simp [h]; omega⟩
    obtain ⟨v, c, d⟩ := run_rnds n (prm m) (rnd s m) u; exact ⟨v, by rw [run, a]; exact c, by omega⟩
variable (adds : List (Nat × Nat × Nat)) (nodes : List (Nat × Nat × Nat × Nat)) (nb alt : Nat)
/-- the same on names; alt = a second name of word 63 -/
def adN (a b : Nat) : Option Nat := ((adds.find? fun e => e.2.1 = a ∧ (e.2.2 = b ∨ b = 63 ∧ e.2.2 = alt)).map (·.1)).or (if b = 0 then a else none)
def xrN (r a b : Nat) : Option Nat := (nodes.find? fun e => e.2 = (a, b, r)).map (·.1)
def gN (a b c d x y : Nat) : Option (List Nat) := do
  let t ← adN adds alt a x; let a1 ← adN adds alt t b; let d1 ← xrN nodes 16 d a1; let c1 ← adN adds alt c d1; let b1 ← xrN nodes 12 b c1; let u ← adN adds alt a1 y; let a2 ← adN adds alt u b1; let d2 ← xrN nodes 8 d1 a2; let c2 ← adN adds alt c1 d2
  some [a2, ← xrN nodes 7 b1 c2, c2, d2, a1, b1, c1, d1, t, u]
def half (T : Nat → UInt64) (h : Nat) : UInt32 := if h % 2 = 0 then lo (T (240 + h / 2)) else hi (T (240 + h / 2))
def nd (h : Nat) := nodes.getD (h - (nb + 1)) (0, 0, 0, 0)
def lin (T : Nat → UInt64) (h : Nat) : UInt32 := if _ : nb < h ∧ (nd nodes nb h).2.1 < h ∧ (nd nodes nb h).2.2.1 < h ∧ (nd nodes nb h).2.2.2 ∈ [7, 8, 12, 16] then xrU (nd nodes nb h).2.2.2 (lin T (nd nodes nb h).2.1) (lin T (nd nodes nb h).2.2.1) else if h = 0 then 0 else half T (h - 1)
decreasing_by all_goals omega
def ok (s m : List Nat) : Bool := (run 0 (gN adds nodes alt) 7 m ([], s)).any (fun r => (r.1 ++ r.2).all (· ≤ nb + nodes.length)) && nodes.zipIdx.all fun e => e.1.1 = nb + 1 + e.2 ∧ e.1.2.1 < e.1.1 ∧ e.1.2.2.1 < e.1.1 ∧ e.1.2.2.2 ∈ [7, 8, 12, 16]
theorem ror_xor (a b : UInt32) {r} (h : r ∈ [7, 8, 12, 16]) : ror (a ^^^ b) (.ofNat r) = ror a (.ofNat r) ^^^ ror b (.ofNat r) := by
  have : ∀ x : UInt32, (ror x (.ofNat r)).toBitVec = x.toBitVec.rotateRight r := fun x => by simp at h; rcases h with rfl | rfl | rfl | rfl <;> rfl
  refine UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i _ => ?_); simp only [this, UInt32.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight]; by_cases c : i < 32 - r % 32 <;> simp [*]
theorem lin_xor (T T' : Nat → UInt64) (h) : lin nodes nb (fun i => T i ^^^ T' i) h = lin nodes nb T h ^^^ lin nodes nb T' h := by
  induction h using Nat.strongRecOn with | _ h i => ?_
  rw [lin, lin.eq_1 _ _ T, lin.eq_1 _ _ T']; split
  · rename_i c; rw [i _ c.2.1, i _ c.2.2.1, xrU, xrU, xrU, ← ror_xor _ _ c.2.2.2]; congr 1; ac_rfl
  · split; rfl; unfold half; split <;> simp [lo, hi, UInt64.shiftRight_xor]
variable {adds nodes nb alt} {v : Nat → UInt32} {T s m}
theorem sim {g} (z : v 0 = 0) (G : ∀ a b c d x y w, g a b c d x y = some w → gW (v a) (v b) (v c) (v d) (v x) (v y) = some (w.map v)) :
    ∀ n m s r, run 0 g n m s = some r → run 0 gW n (m.map v) (s.1.map v, s.2.map v) = some (r.1.map v, r.2.map v)
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, m, s, r, h => by
    have d : ∀ (l : List Nat) i, (l.map v).getD i 0 = v (l.getD i 0) := fun l i => by simp only [getD_eq_getElem?_getD, getElem?_map]; cases l[i]? <;> simp [z]
    have f : ∀ (q : List _) s u, q.foldlM (qr 0 g m) s = some u → q.foldlM (qr 0 gW (m.map v)) (s.1.map v, s.2.map v) = some (u.1.map v, u.2.map v) := fun q => by
      induction q with | nil => exact fun _ _ h => by cases h; rfl | cons x q i => ?_
      intro s u h; obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨w, c, rfl⟩ := Option.map_eq_some_iff.1 a
      rw [← i _ _ b, foldlM_cons, qr]; simp only [d, G _ _ _ _ _ _ _ c, Option.map_some, map_append, map_set, Option.bind_eq_bind, Option.bind_some]
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 h; exact Option.bind_eq_some_iff.2 ⟨_, f _ _ _ a, by simpa only [d, map_map, Function.comp_def] using sim z G n _ _ _ b⟩
/-- WIRES: rows that hold put the i-th word of the compression at a fixed linear form -/
theorem wires_lin (k : ok adds nodes nb alt s m = true) (z : v 0 = 0) (b : ∀ h < nb, v (h + 1) = half T h) (N : ∀ e ∈ nodes, v e.1 = ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2)) (A : ∀ e ∈ adds, v e.1 = v e.2.1 + v e.2.2) (w : v alt = v 63) :
    let r := (run 0 (gN adds nodes alt) 7 m ([], s)).getD default; run 0 gW 7 (m.map v) ([], s.map v) = some (r.1.map (lin nodes nb T), r.2.map (lin nodes nb T)) := by
  simp only [ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at k
  have l : ∀ h ≤ nb + nodes.length, v h = lin nodes nb T h := fun h => by
    induction h using Nat.strongRecOn with | _ h i => ?_
    intro c; rw [lin, nd]; by_cases u : nb < h
    · have j : h - (nb + 1) < nodes.length := by omega
      have := k.2 (nodes[h - (nb + 1)], h - (nb + 1)) (mem_zipIdx_iff_getElem?.2 (by simp [j])); have y := N _ (getElem_mem j); dsimp only at this
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem j, Option.getD_some, dif_pos ⟨u, by omega, by omega, this.2.2.2⟩, ← i _ (by omega) (by omega), ← i _ (by omega) (by omega), xrU, ← y]; congr 1; omega
    · rw [dif_neg (by omega)]; split; simp [*]; rw [← b _ (by omega)]; congr 1; omega
  have ad : ∀ {a b x}, adN adds alt a b = some x → v x = v a + v b := fun e => by
    obtain e | ⟨-, e⟩ := Option.or_eq_some_iff.1 e; rotate_left; split at e <;> cases e; simp [*]
    obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some f; replace u := of_decide_eq_true u; rw [A _ (mem_of_find?_eq_some f), u.1]; obtain h | ⟨rfl, h⟩ := u.2 <;> simp [h, w]
  have xr : ∀ {r a b x}, xrN nodes r a b = some x → v x = xrU r (v a) (v b) := fun e => by
    obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some f; rw [N _ (mem_of_find?_eq_some f), of_decide_eq_true u]; rfl
  obtain ⟨r, e, q⟩ := (Option.any_eq_true ..).1 k.1; simp only [all_eq_true, decide_eq_true_eq, mem_append] at q
  rw [e]; refine (sim z (fun a b c d x y w h => ?_) 7 m _ r e).trans (by rw [map_congr_left fun x m => l x (q x (.inl m)), map_congr_left fun x m => l x (q x (.inr m))]; rfl)
  simp only [gN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, _, h0, rfl⟩ := h
  have e : ∀ a b x : UInt32, a + b + x = a + x + b := fun _ _ _ => by ac_rfl
  simp only [gW, e _ _ (v x), e _ _ (v y), ← ad h1, ← ad h2, ← xr h3, ← ad h4, ← xr h5, ← ad h6, ← ad h7, ← xr h8, ← ad h9, ← xr h0, map]
end LedgerRules.ChainCircuits.First
