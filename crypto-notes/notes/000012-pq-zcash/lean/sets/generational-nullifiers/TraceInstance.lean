import SpendAuthority
/-! A chain at the parameters of section 11 (H0 = 4096, J = 3, G = Δ = 2048) on 256-bit digests. An honest account opens in
class 0, two tables are built, and the account then spends in class 1 with a lookup in each. The hash is a compressing toy
function, which has no collision on the calls of this chain. -/
namespace GenerationalTrace
open LedgerInvariants Generational SpendAuthority
abbrev D := BitVec 256
def mix (l : List ℕ) : D := .ofNat 256 (l.foldl (fun a x => (a * a + 0x9e3779b97f4a7c15 * x + 7) % (2 ^ 255 - 19)) 3)
def H : Hashes D := ⟨fun a b => mix [1, a.toNat, b.toNat], fun a b c => mix [2, a.toNat, b, c], fun a b => mix [3, a.toNat, b.toNat],
  fun a b => mix [4, a.toNat, b.toNat]⟩
def AH : AHashes D ℕ := ⟨fun x => mix [5, x.1.toNat, x.2.1.toNat, x.2.2],
  fun u => mix [6, u.args.sh.toNat, u.args.fl', u.args.feemax, u.args.bmax, u.args.expiry, u.nf.toNat, u.nxt'.toNat, u.rho'.toNat],
  fun m => mix [7, m], fun r c => mix [8, r.toNat, c.1, c.2.1.toNat, c.2.2.1, c.2.2.2]⟩
def mk (i : ℕ) : D := .ofNat 256 (100 + i)
def rho (i : ℕ) : D := .ofNat 256 (200 + i)
def nxt (i : ℕ) : D := H.hnxt 1 (mk i)
def ident : D := H.hid (nxt 0) 0 0
def pos (t i : ℕ) : ℕ := t * 2 ^ 24 + i
def P0 : Params D :=
  { H with
    made := (· ∈ [Call.nxt 1 (mk 0), .nxt 1 (mk 1), .nxt 1 (mk 2), .id (nxt 0) 0 0, .addr ident 5, .own (H.haddr ident 5) 6])
    noColl := fun x y a b => by revert y; revert x; decide +kernel
    ht := (· / 2 ^ 24), ep := fun x => x / 4096 * 4096, ep_le := fun x => Nat.div_mul_le_self x _ }
def u1 : Args D := ⟨AH.sh 1, 0, 1, 0, 100⟩
def u2 : Args D := ⟨AH.sh 2, 0, 0, 1, 20000⟩
def msg (i : ℕ) (u : Args D) : Msg D := ⟨u, AH.hnf (mk i, ident, i), nxt (i + 1), rho (i + 1)⟩
def A0 : AP D ℕ :=
  { AH with
    made := (· ∈ [ACall.nf (mk 0, ident, 0), .nf (mk 1, ident, 1), .msg (msg 0 u1), .msg (msg 1 u2), .sh 1, .sh 2,
      .bl (rho 1) (10, AH.sh 1, 1, 0), .bl (rho 2) (12290, AH.sh 2, 0, 0)])
    noColl := fun x y a b => by revert y; revert x; decide +kernel
    shows := fun m _ => if m = 1 then ({(H.hown (H.haddr ident 5) 6, 7)}, -10) else (0, 4)
    J := fun _ => 3, J_mono := fun _ _ _ => le_rfl
    Sig := fun k m => k = 1 → m = AH.hmsg (msg 0 u1) ∨ m = AH.hmsg (msg 1 u2) }
/-- labels of 40 bits, and keys that hold the label and the first 216 bits of the nullifier -/
def Γ0 : GP D := regular 3 4096 2048 AH.hnf (fun x j p => mix [9, x.1.toNat, x.2.1.toNat, x.2.2, j, p] >>> 216) fun l n => l <<< 216 ||| n >>> 40
def Λ0 : Lane P0 A0 where
  pk _ := 1
  mk' := mk
  rho := rho
  birth := 0
  fl0 := 0
  signed i u := (i = 0 ∧ u = u1) ∨ (i = 1 ∧ u = u2)
  made0 := ⟨.head _, .tail _ (.tail _ (.tail _ (.head _)))⟩
  made := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.tail _ (.head _), .head _, .tail _ (.tail _ (.head _))⟩
    · exact ⟨.tail _ (.tail _ (.head _)), .tail _ (.head _), .tail _ (.tail _ (.tail _ (.head _)))⟩
  unforge := fun _ _ s => (s rfl).elim (fun e => ⟨0, u1, .inl ⟨rfl, rfl⟩, e⟩) fun e => ⟨1, u2, .inr ⟨rfl, rfl⟩, e⟩

def s0 : L D := ⟨0, ∅, fun _ => .note 0 0, 0, [], [], 0⟩
def st1 : St D := ⟨ident, nxt 1, ∅, 2, AH.hbl (rho 1) (10, AH.sh 1, 1, 0), 1, 0⟩
/-- opens the account in block 11, takes an issuance of 10, pays 7 to its own address and a fee of 1 -/
def g1 : Seg D := ⟨.gen ident, ⟨ident, nxt 0, ∅, 0, 77, 0, 0⟩, 0, 1, mk 0, [], st1, pos 11 0, {pos 11 1},
  fun _ => H.hown (H.haddr ident 5) 6, fun _ => 7, -10, 1, 0⟩
/-- in block 12,291, claims that note, pays out 4 as public value and burns 1 -/
def g2 : Seg D := ⟨.pos (pos 11 0), st1, 0, 1, mk 1, [pos 11 1],
  ⟨ident, nxt 2, {pos 11 1}, 4, AH.hbl (rho 2) (12290, AH.sh 2, 0, 0), 2, 0⟩, pos 12291 0, ∅, fun _ => 0, fun _ => 0, 4, 0, 1⟩
def a1 : Aux D ℕ := ⟨1, rho 1, 1, 0, 100, 10, 0⟩
def a2 : Aux D ℕ := ⟨2, rho 2, 0, 1, 20000, 12290, 0⟩
def wait (s : L D) (n : ℕ) : L D := { s with e := s.e + n }
theorem ticks {s E Tb gs} (h : Full P0 A0 Γ0 s E Tb gs) : ∀ n, Full P0 A0 Γ0 (wait s n) E Tb gs
  | 0 => h
  | n+1 => .tick (ticks h n)
theorem per0 (x : ℕ) : per Γ0 0 x = x / 4096 := per_regular 0 x
theorem per1 (x : ℕ) : per Γ0 1 x = x / 65536 := per_regular 1 x
def E1 := [entry Γ0 g1 0 10]
def T (t Pd : ℕ) : Tab D := ⟨0, Pd, 4096 * Pd, 4096 * Pd + 4096,
  {u | ∃ x ∈ E1, Retained Γ0 t x ∧ x.k = 0 ∧ per Γ0 0 x.h = Pd ∧ u = Γ0.key x.lab x.nf}⟩
theorem span (Pd : ℕ) : Span Γ0 0 Pd (4096 * Pd) (4096 * Pd + 4096) := fun x => by rw [per0]; omega
theorem w1 : GValid P0 Γ0 (wait s0 11) [] [] g1 0 10 fun _ => 0 := by
  refine ⟨⟨⟨rfl, ⟨Λ0.made0.2, rfl⟩, rfl, rfl, rfl⟩, ⟨Λ0.made0.1, rfl⟩, by simp [g1], rfl, by simp [g1, st1], rfl, rfl, by simp [g1, wait, s0, pos]⟩,
    fun j hj x => ?_, Nat.zero_le _, ⟨le_rfl, le_rfl⟩, by simp, by decide, by simp⟩
  obtain rfl : j = 0 := by omega
  simp [per0]
def t1 := wait (wait (wait (apply (wait s0 11) g1) 8181) 4096) 3
theorem w2 : GValid P0 Γ0 t1 E1 [T 12288 1, T 8192 0] g2 1 12290 fun j => if j = 0 then 8192 else 0 := by
  refine ⟨⟨⟨by simp [t1, wait, apply, g1], by simp [t1, wait, apply, g1, g2], by decide⟩, ⟨.tail _ (.head _), rfl⟩, ?_, by simp [g2, st1, Claims],
    by simp [t1, wait, apply, g1, g2, st1, pos, nval], rfl, rfl, by simp [t1, wait, apply, g1, g2, s0, pos]⟩,
    fun j hj x => ?_, by show pos 11 0 / 2 ^ 24 ≤ 12290; decide, ⟨le_rfl, Nat.zero_le _⟩, fun j _ hj => ?_, by decide, ?_⟩
  · refine List.forall_mem_singleton.2 ⟨by simp [t1, wait, apply, g1], 5, 6, 7, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by simp [t1, wait, apply, g1, g2, pos]; rfl⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [per0, if_true]; omega
    · simp [per1]
  · obtain rfl : j = 0 := by omega
    refine ⟨4096, 8192, .inr ⟨by decide, T 8192 0, by simp, rfl, by decide, by decide, ?_, rfl⟩,
      .inr ⟨by decide, T 12288 1, by simp, rfl, by decide, by decide, ?_, rfl⟩⟩ <;>
    · rintro ⟨x, hx, -, -, -, e⟩
      rw [List.mem_singleton.1 hx] at e; revert e; decide +kernel
  · refine List.forall_mem_singleton.2 fun _ _ => ?_
    decide +kernel
theorem v1 : AValid A0 g1 a1 := ⟨fun _ => .inl rfl, rfl, by decide, rfl, .nil, le_rfl, le_rfl, by decide,
  .head _, .tail _ (.tail _ (.head _)), by simp [A0, a1], by simp [A0, a1, g1, ctxOf]⟩
theorem v2 : AValid A0 g2 a2 := ⟨fun _ => .inr rfl, rfl, by decide, rfl, by simp [g2], le_rfl, le_rfl, by decide,
  .tail _ (.head _), .tail _ (.tail _ (.tail _ (.head _))), by simp [A0, a2], by simp [A0, a2, g2, ctxOf]⟩
theorem reach : ∃ s E Tb, Full P0 A0 Γ0 s E Tb [(g2, a2), (g1, a1)] ∧ s.pool = 5 ∧ s.spent.length = 2 :=
  ⟨_, _, _, .seg g2 a2 1 _ (ticks (.table 0 1 _ _ (ticks (.table 0 0 _ _ (ticks (.seg g1 a1 0 _ (ticks (.init _) 11) w1 v1 rfl) 8181)
      (per0 _) (span 0)) 4096) (per0 _) (span 1)) 3) w2 v2 rfl, by simp [apply, wait, g1, g2], rfl⟩
theorem authorised : Authd Λ0 (g2, a2) := reach.elim fun _ ⟨_, _, h, _⟩ => auth Λ0 h _ (.head _) rfl
#print axioms reach
#print axioms authorised
end GenerationalTrace
