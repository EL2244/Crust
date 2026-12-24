import LedgerRules.Device
import LedgerRules.DefaultMemoPages
/-! The bytes of the screen: pages are cut apart, titles tell kinds, a page of the recursive design fixes its word and numbers. -/
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat
variable {W : Type} [DecidableEq W] {P : Par} {un : W → Nat}
theorem hex_print (x) : ∀ b ∈ DefaultFormat.hex x, 32 ≤ b ∧ b < 127 := fun b m => by
  simp only [DefaultFormat.hex, map_cons, map_nil, mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> split <;> omega
theorem hex_inj : ∀ l l' : List Nat, (∀ x ∈ l ++ l', x < 256) → l.flatMap DefaultFormat.hex = l'.flatMap DefaultFormat.hex → l = l'
  | [], [], _, _ => rfl
  | a :: l, c :: l', b, e => by
    have := b a (by simp); have := b c (by simp)
    obtain ⟨x, y⟩ := append_inj e rfl
    simp only [DefaultFormat.hex, map_cons, map_nil, cons.injEq, and_true] at x
    rw [hex_inj l l' (fun z m => b z (by simp at m ⊢; tauto)) y, show a = c by obtain ⟨x, y⟩ := x; split at x <;> split at x <;> split at y <;> split at y <;> omega]
theorem le_inj : ∀ k a b, le k a = le k b → a % 256 ^ k = b % 256 ^ k
  | 0, _, _, _ => by simp [Nat.mod_one]
  | k + 1, a, b, e => by
    have i := le_inj k a b; simp only [le, range_succ, map_append] at e i
    obtain ⟨x, y⟩ := append_inj' e rfl
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, i x, show a / 256 ^ k % 256 = b / 256 ^ k % 256 from (cons.inj y).1]
theorem nums_inj : ∀ u v : List Int, (∀ n ∈ u ++ v, n.natAbs < 256 ^ 16) → (u.flatMap fun n => (decide (n < 0)).toNat :: le 16 n.natAbs) =
    (v.flatMap fun n => (decide (n < 0)).toNat :: le 16 n.natAbs) → u = v
  | [], [], _, _ => rfl
  | a :: u, c :: v, b, e => by
    have p := b a (by simp); have q := b c (by simp)
    obtain ⟨x, y⟩ := append_inj e rfl
    have z := le_inj _ _ _ (cons.inj x).2; have s := (cons.inj x).1
    rw [Nat.mod_eq_of_lt p, Nat.mod_eq_of_lt q] at z
    rw [nums_inj u v (fun z m => b z (by simp at m ⊢; tauto)) y, show a = c by by_cases a < 0 <;> by_cases c < 0 <;> simp_all <;> omega]
omit [DecidableEq W] in
theorem inf_inj {t t' w w' ns ns'} (b : ∀ n ∈ ns ++ ns', n.natAbs < 256 ^ 16) (e : Pg.body P un (.inf t w ns) = Pg.body P un (.inf t' w' ns')) :
    t = t' ∧ un w % 256 ^ 32 = un w' % 256 ^ 32 ∧ ns = ns' := by
  obtain ⟨x, y⟩ := append_inj (hex_inj _ _ (fun x m => by
    simp only [le, mem_append, mem_map, mem_flatMap, mem_cons] at m
    rcases m with (⟨_, _, rfl⟩ | ⟨n, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl⟩ | ⟨n, _, rfl | ⟨_, _, rfl⟩⟩ <;> first | omega | (cases decide (n < 0) <;> decide)) (cons.inj e).2) (by simp [le])
  exact ⟨by have := (cons.inj e).1; revert this; cases t <;> cases t' <;> decide, le_inj _ _ _ x, nums_inj _ _ b y⟩
omit [DecidableEq W] in
/-- no text draws a page of the recursive design -/
theorem apart (p t w ns) : (Pg.body P un (.pg p)).head? ≠ (Pg.body P un (.inf t w ns)).head? := by
  rcases p with _ | ⟨_, _ | _⟩ | _ | _ <;> cases t <;> exact fun e => by cases e
theorem cut_drawK (on : ∀ c, P.off c = false) : ∀ ps : List (Pg W), cutAt [] (drawK P un ps) = ps.map (Pg.body P un)
  | [] => rfl
  | p :: ps => by
    have : ∀ (x acc r : List Nat), 12 ∉ x → cutAt acc (x ++ 12 :: r) = (acc.reverse ++ x) :: cutAt [] r := fun x => by
      induction x with
      | nil => simp [cutAt]
      | cons b x i => intro acc r n; simp only [mem_cons, not_or] at n; simp [cutAt, Ne.symm n.1, i _ _ n.2]
    have i := cut_drawK on ps
    simp only [drawK, flatMap_cons, append_assoc, singleton_append, map_cons] at i ⊢
    rw [this _ _ _ fun m => ?_, i]; · rfl
    cases p with
    | pg p => have := body_print on _ m; omega
    | inf t => rcases mem_cons.1 m with m | m; cases t <;> cases m; obtain ⟨_, _, m⟩ := mem_flatMap.1 m; have := hex_print _ _ m; omega
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.inf_inj
#print axioms LedgerRules.ChainCircuits.DevicePress.cut_drawK
