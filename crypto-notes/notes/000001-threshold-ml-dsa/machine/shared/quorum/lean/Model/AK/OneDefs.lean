import Model.AK.At
import Model.AK.Src
import Model.AK.Stmt
import Model.SB.DFull
/-! The invariant of hop 1. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1}

abbrev HA (K : Kem1) := List (BQA K × BAA K)
def ShN (kd : HK) (n : KN K) : Prop :=
  if D.treeK kd then isTree n ∧ ncls n = some kd else isVal n ∨ (kd = .pair ∧ isPair n) ∨ ((kd = .out ∨ kd = .inn) ∧ isBase n)
def Holds (s : NSt K) (a : Nat) (p : Party) (ct : K.CT) : Prop := a < s.names.length ∧
  ((∃ m, s.name a = .base m ∧ (p, ct, m) ∈ s.made) ∨ ((∃ v, s.name a = .val v) ∧ ct ∈ s.decd ∧ ∀ m, (p, ct, m) ∉ s.made))
/-- History, names and the KEM game. -/
structure Ledger (h : HA K) (s : NSt K) (κ : Nat → Made K) (o : OSt K) : Prop where
  hf : D.HF ShN (base h) s.names
  form : ∀ n ∈ s.names, isVal n ∨ (∃ m p ct, n = .base m ∧ (p, ct, m) ∈ s.made) ∨ (ncls n ≠ none ∧ (isTree n ∨ isPair n))
  labn : ∀ n, look s.lab n ≠ none → n ∈ s.names ∨ ∃ p, n = .hedge p
  par : ∀ a, a < s.names.length → isTree (s.name a) → (∃ p, (makers (base h))[a]? = some (.hedge p) ∧ s.name a = .hedge p) ∨
    ∃ b c, (makers (base h))[a]? = some (.derive b c) ∧ b < s.names.length ∧ s.name a = .der (s.name b) c ∧ ncls (s.name b) = cls c
  henc : ∀ sv tk i j p c a, (.enc sv tk i j p, .ct c a) ∈ base h → p = partyAt tk.1 j ∧ Holds s a p c
  hto : ∀ sv tk i j e c a, (.encTo sv tk i j e, .ct c a) ∈ base h → Holds s a (partyAt tk.1 j) c
  hdec : ∀ p c a, (.dec p c, .h a) ∈ base h → Holds s a p c
  made : ∀ p ct m, (p, ct, m) ∈ s.made → (κ m).p = p ∧ (κ m).ct = ct ∧ m < s.names.length ∧
    (∃ x, o.k.keys p = some x ∧ K.dec x.2 ct = (κ m).k ∧ K.encI x.1 (κ m).m = (ct, (κ m).k)) ∧ (look s.opn m = none → κ m ∈ o.shut) ∧
    ∃ sv tk i j a, (.enc sv tk i j p, a) ∈ base h
  shut : ∀ e ∈ o.shut, ∃ m, (e.p, e.ct, m) ∈ s.made ∧ κ m = e ∧ look s.opn m = none
  opn : ∀ e ∈ s.opn, ∃ p ct, (p, ct, e.1) ∈ s.made
  encs : ∀ n tk i j x, look s.encs ((n, tk), i, j) = some x → ∃ m y, x = ((κ m).ct, .base m) ∧ (partyAt tk.1 j, (κ m).ct, m) ∈ s.made ∧
    o.k.keys (partyAt tk.1 j) = some y ∧ look s.cn (n, .coins tk i j y.1) = some m
  cn : ∀ n c m, look s.cn (n, c) = some m → ∃ tk i j e sv p a, c = .coins tk i j e ∧ look s.encs ((n, tk), i, j) = some ((κ m).ct, .base m) ∧
    sv < s.names.length ∧ s.name sv = n ∧ isTree n ∧ (.enc sv tk i j p, a) ∈ base h
  hot : ∀ n, Nm s n → (look s.lab n ≠ none ↔ s.Hot n)
  corrupted : o.corrupted = s.corrupted ∧ ∀ p ∈ s.corrupted, ∃ a, (.corruption p, a) ∈ h
  pairs : ∀ a b i j cx lo hi, Nm s (.pair a b i j cx lo hi) →
    i < j ∧ At (base h) s a j cx lo ∧ At (base h) s b i cx hi ∧ look s.memo (.pair a b i j cx lo hi) ≠ none
  made0 : o.k.made = []
/-- Which slots are drawn, and which are hidden. -/
structure Drawn (h : HA K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) : Prop where
  wf : Wf s t
  src : Src (base h) s t
  row : ∀ n c, t (.row n c) ≠ none → isBase n ∨ (Nm s n ∧ (look s.lab n ≠ none ∨ ((treeCall c → .der n c ∈ s.names) ∧
    ∀ tk i j e, c = .coins tk i j e → ∃ sv a, sv < s.names.length ∧ s.name sv = n ∧ (.encTo sv tk i j e, a) ∈ base h)))
  junk : ∀ n c, t (.junk n c) ≠ none → Nm s n ∧ (look s.cn (n, c) ≠ none ∨ runCall c ∨ seedCall c)
  hedge : ∀ p, t (.hedge p) ≠ none → Nm s (.hedge p)
  cold : ∀ n, Nm s n → ∀ j ∈ s.parts n, Cold s j → j ∈ u
  rows : ∀ e ∈ s.rows, s.Shut e.1 → .row e.1 e.2 ∈ u
structure Full1 (h : HA K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (κ : Nat → Made K) (r : D.RS K) (o : OSt K) : Prop where
  core : Core s t u κ r.1.ro o
  ledger : Ledger h s κ o
  drawn : Drawn h s t u
  memo : ∀ a b i j cx lo hi m, look s.memo (.pair a b i j cx lo hi) = some m → a ∈ s.names ∧ b ∈ s.names ∧
    (isVal m ∨ (m ∈ s.names ∧ isPair m)) ∧ ∃ x y, look r.1.ro (.key (tv s t κ a) (.pair i j cx lo hi)) = some x ∧
      look r.1.ro (.key (tv s t κ b) (.pair j i cx lo hi)) = some y ∧ tv s t κ m = xorB (x.take 64) (y.take 64)
  τ : r.1.τ = s.τ
  vals : r.1.vals = s.names.map (tv s t κ)
  hedges : ∀ p, look r.1.hedges p = (t (.hedge p)).map (·.y)
  cnt : r.1.cnt = o.k.cnt
  kem : r.2 = D.kOf o.k
noncomputable def stepRA (cd : Codec) (nk cm : Nat) : Step (D.RS K) (BQA K) (BAA K) := (boxRA K cd nk cm).step
structure Ctx1 (cd : Codec) (h : HA K) (q : BQA K) (Φ : BAA K × D.RS K → Rat)
    (F : BAA K × NSt K → Tab (Slot K) → List (Slot K) → OSt K → Rat) : Prop where
  fair : FairA cd h q
  le : ∀ y, Φ y ≤ 1
  nn : ∀ y t u o, 0 ≤ F y t u o ∧ F y t u o ≤ 1
  halt : ∀ s t u o, 1 ≤ F (.halt, s) t u o
  cut : (∃ a, q = .q (.tell a)) → ∀ s t u o, 1 ≤ F (.a (.bit false), s) t u o
  ih : ∀ a r s t u κ o, Full1 ((q, a) :: h) s t u κ r o → Φ (a, r) ≤ F (a, s) t u o
def Step1 (K : Kem1) (q : BQA K) : Prop := ∀ cd nk cm h Φ F s t u κ r o, Ctx1 cd h q Φ F → Full1 h s t u κ r o →
  (stepRA cd nk cm r q).E Φ ≤ V nk cm F (boxN cd s q) t u o

end E2E.AK
