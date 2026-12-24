import LedgerRules.OrderTransport
/-! The first clause of PrivOn with alignment: the payments that strangers and miners of several stamps read at equal places are matched by the views, as far as they show. -/
namespace LedgerRules.Criterion
/-- no pair of words that one recipe yields separates a from b -/
def TT (S : Term → Term → Prop) (a b : Term) : Prop := ∀ x y, C2 S x y → (x = a ↔ y = b)
def proved (x : List Ev) (v : Nat) : Bool := x.any fun | .prove u .. => u == v | _ => false
/-- packs read by a stranger, or by an honest miner of two or more stamps -/
def aggArgs : Ev → List Nat | .agg _ _ _ _ a _ => a | .block _ _ _ vs _ true _ => if vs.length ≤ 1 then [] else vs | _ => []
variable {D D' : Design} {accts : List Acct} {roles : List Role}
/-- the transactions of pack v -/
def txD (p : Play D accts roles) (v : Nat) : Doc Term :=
  .list (((p.w.pack? v).toList.flatMap fun y => (D Term (symOps p.lt)).packTxs y.pack).map (D Term (symOps p.lt)).docTx)
def AlS (p : Play D accts roles) (q : Play D' accts roles) (i : Nat) (S : Term → Term → Prop) : Prop := ∀ k, k + i < p.ms.length → ∀ e e' (j : Nat) v v',
  p.x[k]? = some e → q.x[k]? = some e' → (aggArgs e)[j]? = some v → (aggArgs e')[j]? = some v' → proved p.x v = true → proved q.x v' = true →
  ∀ y ∈ (txD p v).words.zip (txD q v').words, TT S y.1 y.2
/-- aligned but for the newest i events -/
def Al (p q : Play D accts roles) (i : Nat) : Prop := AlS p q i (Z (p.seen i) (q.seen i))
variable (D) in
/-- the first clause of PrivOn with Al as a further premise and a further conclusion -/
def PrivAl (mde : Mode) (B : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ p q : Play D accts roles,
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) → Al p q 1 →
  ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.x = q.x ∧ q'.good mde B = true ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0) ∧ Al p q' 0
theorem named_sub {D accts roles} {p : Play D accts roles} {ms w r} (h : p.named = true) (s : ∀ m ∈ ms, m ∈ p.ms ∨ m.input = .nil) :
    Play.named (⟨p.lt, p.ord, ms, w, r⟩ : Play D accts roles) = true := by
  simp only [Play.named, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun m u => (s m u).elim (fun v => ?_) fun e => ?_⟩
  · have := h.2 m v; cases m <;> exact this
  cases m <;> first | rfl | (dsimp only; rw [e]; rfl)
theorem TT.flip {S a b} (h : TT S a b) : TT (flip S) b a := fun _ _ r => (h _ _ r.flip).symm
theorem AlS.flip {p : Play D accts roles} {q : Play D' accts roles} {i S} (h : AlS p q i S) (n : p.ms.length = q.ms.length) : AlS q p i (flip S) :=
  fun k l e e' j v v' a b c d f g y m => (h k (n ▸ l) e' e j v' v b a d c g f (y.2, y.1) (by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    exact List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 (List.getElem?_zip_eq_some.1 m).symm))).flip
end LedgerRules.Criterion
