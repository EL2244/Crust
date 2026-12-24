import Model.AK.Stmt
import Model.AK.Pair
import Model.SB.DFull
import Model.SB.Full
/-! The relation of hop 2: N with its slots; the layer of labels, boxJ and the KEM with fresh keys. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1}

/-- Values and names below. -/
noncomputable def iv (t : Tab (Slot K)) : KN K → Bytes | .val v => v | .base m => tk 32 (t (.ik m)) | n => sumT t (NSt.iparts n) zeros64
noncomputable def dn (w : KN K → Bytes) (n : KN K) : KN K := if isTree n then n else .val (w n)
def Deep : Slot K → Prop | .ik _ => True | .irow .. => True | _ => False
/-- Slots that the layer of labels draws itself. -/
def Own : Slot K → Prop
  | .plain (.key _ c) => pairCall c | .plain _ => False | .row n c => isBase n ∨ (isTree n ∧ ¬ D.privCall c) | .junk .. => True | .hedge _ => True | _ => False
def kemE : BQ K → Prop | .enc .. => True | .encTo .. => True | .dec .. => True | _ => False
def Sh2 : HK → KN K → Prop
  | .out, n => isVal n ∨ isBase n | .inn, n => isVal n ∨ isBase n | .pair, n => isVal n ∨ isPair n
  | kd, n => if D.treeK kd then isTree n ∧ ncls n = some kd else isVal n
def kept (k : Option HK) : Prop := k = some .out ∨ k = some .inn ∨ k = some .pair
section
variable (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (w : KN K → Bytes)
def Below : Call K → Prop
  | .pub _ => False
  | .key v c => pairCall c ∨ ∃ n ∈ s.names, isPair n ∧ cls c = some .pair ∧ w n = v
def Carries (n : KN K) (ct : K.CT) : Prop := (∃ p m, n = .base m ∧ (p, ct, m) ∈ s.made) ∨ (isVal n ∧ ct ∈ s.decd)
/-- The tables: lt of the layer, ro and pv of the store. -/
structure Tb (lt : Table (Slot K) Big) (ro : RT K) (pv : Table (KN K × KCall K) Big) : Prop where
  own : ∀ j, Own j → look lt j = t j
  priv : ∀ n c, isTree n → D.privCall c → look pv (n, c) = t (.row n c)
  sec : ∀ n ∈ s.names, isPair n → ∀ c, cls c = some .pair → look ro (.key (iv t n) c) = t (.row n c)
  half : ∀ a c, t (.irow a c) ≠ none → look ro (.key (iv t a) c) = t (.irow a c) ∧ ∃ ct, ctOf c = some ct ∧ Carries s a ct ∧
    ∀ p m, (p, ct, m) ∈ s.made → iv t a = iv t (.base m) → a = .base m
  free : ∀ v c, pairCall c → (∀ a, t (.irow a c) ≠ none → iv t a ≠ v) → look ro (.key v c) = none
  out : ∀ c, ¬ Below s (iv t) c → look ro c = t (.plain c)
  inj : ∀ n ∈ s.names, isPair n → (∀ n' ∈ s.names, isPair n' → iv t n = iv t n' → n = n') ∧ ∀ e ∈ s.ks, iv t n ≠ e.2
  plain : ∀ v c, cls c = some .pair → t (.plain (.key v c)) ≠ none → (.pair, v) ∈ s.ks
  fresh : ∀ n c, isPair n → t (.row n c) ≠ none → n ∈ s.names
  drawn : ∀ n ∈ s.names, (NSt.iparts n).Nodup ∧ ∀ j ∈ NSt.iparts n, t j ≠ none
  ord : ∀ a b i j cx lo hi, .pair a b i j cx lo hi ∈ s.names → i < j
  ik : ∀ m, t (.ik m) ≠ none ↔ ∃ e ∈ s.made, e.2.2 = m
  hid : ∀ j, t j ≠ none → Deep j → j ∈ u
/-- The histories above and below. -/
structure Hs (g x : BH K) : Prop where
  len : (makers x).length = (makers g).length
  mkr : ∀ (a : Nat) q, (makers g)[a]? = some q → q.hk ≠ none → if q.hk = some .pair then kindAt x a = some .pair else (makers x)[a]? = some q
  mem : ∀ e : BQ K × BA K, kemE e.1 → (e ∈ g ↔ e ∈ x)
  ct : ∀ q c a, (q, .ct c a) ∈ g → kemE q
  par : ∀ (a : Nat) p c, (makers g)[a]? = some (.derive p c) → ∃ y z, c.makes = some (y, z) ∧ kindAt g p = some y
  sv : ∀ sv tk i j a, (∀ p, (.enc sv tk i j p, a) ∈ g → kindAt g sv = some .sv) ∧ ∀ e, (.encTo sv tk i j e, a) ∈ g → kindAt g sv = some .sv
/-- Names by handle; bn are those below. -/
structure Nr (g : BH K) (l : LSt K) (bn : List (KN K)) : Prop where
  hf : D.HF Sh2 g s.names
  len : bn.length = s.names.length
  kind : ∀ a, kindAt g a ≠ none → bn.getD a (.val []) = dn w (s.name a)
  nok : ∀ a, kindAt g a = none → s.name a = .val [] ∧ isVal (bn.getD a (.val []))
  pv : ∀ a v, kindAt g a = some .pair → s.name a = .val v → (.pair, v) ∈ s.ks
  mk' : ∀ a, look l.mk' a = if kept (kindAt g a) then some (s.name a) else none
  memo : ∀ n, (look l.memo n).map (·.2) = look s.memo n ∧ ∀ x, look l.memo n = some x → s.name x.1 = x.2 ∧ kindAt g x.1 = some .pair
  car : ∀ a ct, Car g a ct → a < s.names.length ∧ Carries s (s.name a) ct
  bas : ∀ m, .base m ∈ s.names → ∃ e ∈ s.made, e.2.2 = m
  lists : l.n = { encs := s.encs, made := s.made, opn := s.opn, cn := s.cn, rows := s.rows, lab := s.lab, corrupted := s.corrupted }
  lab : ∀ e ∈ s.lab, (e.1 ∈ s.names ∨ ∃ p, e.1 = .hedge p) ∧ ∀ x ∈ s.ks, ncls e.1 = some x.1 → e.2 ≠ x.2
  labv : ∀ e ∈ s.lab, ¬ isVal e.1
  rows : ∀ e ∈ s.rows, isBase e.1
  cn : ∀ e, look s.cn e ≠ none → D.isCoins e.2
/-- Ciphertexts and keys. -/
structure Km (o : OSt K) (b : ISt K) (k : KX K) : Prop where
  encs : ∀ y i j, look b.encs (y, i, j, .inl (partyAt y.2.1 j)) = (look s.encs (y, i, j)).map (fun c => (c.1, .val (w c.2))) ∧
    ∀ c, look s.encs (y, i, j) = some c → ∃ m, c.2 = .base m ∧ (partyAt y.2.1 j, c.1, m) ∈ s.made
  made : b.made.map (·.2.1) = s.made.map (·.2.1)
  decd : ∀ c ∈ b.decd, c ∈ s.decd
  keys : k.1.made.map (fun e => (e.1, e.2.1, bytesOf e.2.2)) = s.made.map fun e => (e.1, e.2.1, w (.base e.2.2))
  uniq : (s.made.map (·.2.1)).Nodup
  idx : (∀ e ∈ s.made, e.2.2 < s.names.length ∧ k.1.keys e.1 ≠ none) ∧ (s.made.map (·.2.2)).Nodup ∧ ∀ e ∈ s.opn, e.1 < s.names.length
  kst : o.k = { k.1 with made := [] }
  corrupted : o.corrupted = s.corrupted
  log : k.2.map (fun e => (e.p, e.ct)) = s.made.map fun e => (e.1, e.2.1)
  shut : o.shut = k.2.filter fun e => ∀ x ∈ s.made, x.2.1 = e.ct → look s.opn x.2.2 = none
/-- Encapsulations below come from the history, and draws are named by their makers. -/
structure En (g : BH K) (be : Table ((KN K × Tk) × Id × Id × (Party ⊕ K.EK)) (K.CT × KN K)) : Prop where
  eh : ∀ n tk i j tg, look be ((n, tk), i, j, tg) ≠ none → ∃ cv a, cv < s.names.length ∧ s.name cv = n ∧ (D.encQ cv tk i j tg, a) ∈ g
  pl : ∀ n tk i j e c, look be ((n, tk), i, j, .inr e) = some c → ∃ z, t (.row n (.coins tk i j e)) = some z ∧ c = D.encOf e z
  par : ∀ a : Nat, (∀ p, (makers g)[a]? = some (.hedge p) → s.name a = .hedge p) ∧
    ∀ p c, (makers g)[a]? = some (.derive p c) → treeCall c → p < s.names.length ∧ s.name a = .der (s.name p) c
def Read (g : BH K) (e : Await) : Prop :=
  kindAt g e.x.2 = some .pair ∧ isPair (s.name e.x.2) ∧ t (.row (s.name e.x.2) (.vtag e.x.1 e.i e.th e.w)) ≠ none
end
structure Rel0 (g : BH K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (o : OSt K) (l : LSt K) (x : BH K) (b : ISt K) (k : KX K) : Prop where
  tb : Tb s t u l.t b.ro b.priv
  hs : Hs g x
  nr : Nr s (iv t) g l b.names
  km : Km s (iv t) o b k
  τ : b.τ = s.τ
  cold : ∀ e ∈ l.cold, Read s t g e
structure Rel2 (g : BH K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (o : OSt K) (l : LSt K) (x : BH K) (b : ISt K) (k : KX K) : Prop
    extends Rel0 g s t u o l x b k where
  en : En s t g b.encs

abbrev AH (K : Kem1) := List (BQA K × BAA K)
abbrev XH (K : Kem1) := List (BQX K × BAX K)
abbrev XS (K : Kem1) := XH K × ISt K × KX K
noncomputable def xb (cd : Codec) (nk cm : Nat) : Step (ISt K × KX K) (BQX K) (BAX K) := (boxX (boxJ cd) nk cm).step
noncomputable def xst (cd : Codec) (nk cm : Nat) : Step (XS K) (BQX K) (BAX K) := fun x q =>
  if FairX cd x.1 q then (xb cd nk cm x.2 q).map fun r => (r.1, (q, r.1) :: x.1, r.2) else .zero
/-- The values on the two sides. -/
noncomputable def W {α : Type} (nk cm : Nat) (F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat) (T : NP K α) := von false 0 (ko K nk cm) F T
noncomputable def X {α : Type} (cd : Codec) (nk cm : Nat) (G : α × XS K → Rat) (T : XP K α) (x : XH K) (b : ISt K) (k : KX K) : Rat :=
  (T.run (xst cd nk cm) (x, b, k)).E G
abbrev FN (K : Kem1) := BAA K × NSt K → Tab (Slot K) → List (Slot K) → OSt K → Rat
abbrev GL (K : Kem1) := (BAA K × LSt K) × XS K → Rat
structure Ctx2 (cd : Codec) (h : AH K) (q : BQA K) (F : FN K) (G : GL K) : Prop where
  fair : FairA cd h q
  nn : ∀ r, 0 ≤ G r
  halt : ∀ s t u o, F (.halt, s) t u o = 0
  ih : ∀ a s t u o l x b k, Rel2 (base ((q, a) :: h)) s t u o l (baseX x) b k → F (a, s) t u o ≤ G ((a, l), x, b, k)
def Step2 (cd : Codec) (nk cm : Nat) (q : BQA K) : Prop := ∀ h F G, Ctx2 cd h q F G → ∀ s t u o l x b k, Rel2 (base h) s t u o l (baseX x) b k →
  W nk cm F (boxN cd s q) t u o ≤ X cd nk cm G (boxL l q) x b k

end E2E.AK
