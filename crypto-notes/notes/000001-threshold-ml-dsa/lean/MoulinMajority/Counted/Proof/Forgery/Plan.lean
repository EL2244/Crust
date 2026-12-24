import Cost.Proof.Sound
import Moulin.Counted.Form
import MoulinMajority.Counted.Forgery
import MoulinMajority.Counted.Proof.Programs.RelaySpec
open Cost Cost.Circuit
noncomputable section
namespace MoulinMajority.Counted.Forgery
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open Cost.Circuit (lay)
variable {G : Setup} {Q' Z : Type} {V : Z → Type}

def Since (κ : ℕ) (w₀ w : Val) : Prop := w₀.fst.nat ≤ w.fst.nat ∧ ∃ K : Finset Val, #K ≤ w.fst.nat - w₀.fst.nat ∧
  (∀ k ∈ K, k.size ≤ κ) ∧ ∀ k ∉ K, w₀.snd.get k.path = w.snd.get k.path
def Tab (κ b n : ℕ) (w : Val) : Prop := (∃ m ≤ n, w.fst = num m) ∧ Lean [] w.snd ∧
  (∀ k : Val, ∃ i, w.snd.get k.path = num i ∧ i.size ≤ b) ∧ Since κ (num 0) w
def namesAt (b n : ℕ) : _root_.Cost.Rep (Bytes → Option ℕ) := fun f w => Tab 520 b n w ∧
  ∀ y, w.snd.get (code y).path = (f y).elim (num 0) fun c => num (c + 1)
def flagged {n : ℕ} (o : Option (Fin n → Fin 256)) : Val := o.elim (num 0) fun u => num (2 * digits u + 1)
def streamsAt (n : ℕ) : _root_.Cost.Rep (Key → Option Stream) := fun f w => Tab 25600 (2 ^ 28 + 1) n w ∧
  ∀ x, w.snd.get (code x).path = flagged (f x) ∧ (f x ≠ none → x.2.1.length ≤ 24 ∧ x.2.2.length ≤ 3100)
def setAt (n : ℕ) : _root_.Cost.Rep Moulin.Proof.Chain.Cover := fun f w => Tab (2 ^ 13) 2049 n w ∧
  ∀ y, w.snd.get (code y).path = flagged (f y) ∧ (f y ≠ none → y.length = 832)
def names (t : Val) : Val := t.snd.get (num 15).path
def streams (t : Val) : Val := t.snd.get (num 16).path
def cells (t : Val) : Val := t.fst.snd
class Tolls (E : Library) (g : outParam ℕ) : Prop where
  bits : ∀ v, E.toll (.inr (1, v)) ≤ g * (v.size / 1088 + v.snd.nat / 1088 + 1)
  mat : ∀ v, E.toll (.inr (2, v)) ≤ g * (v.size / 1088 + 300)
  hash : ∀ n, E.toll (.inl (num n)) ≤ g * ((num n).size / 1088 + 2)
def near (g : ℕ) : ℕ := g * (2 ^ 18 + 400)
def far (β g : ℕ) : ℕ := g * (big β / 1088 + 300)
def hashTo (b f : ℕ) : Port Bytes fun _ => Out :=
  ⟨fun y u => u = .inl (code y) ∧ (code y).size ≤ b, fun _ => sized (2 ^ 14), fun _ => f⟩
variable (k : Kit G)

def RelayCert (s : ℕ) (p : Prices4) (e n : Price) : Prop := Each k false s fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α), ∃ S,
  let C (S) (i : _root_.Cost.Rep (Party G → Bytes)) (i' : _root_.Cost.Rep Unit) := CertTo' E δ M Beneath.isOra N (marked (relay' k α) heavier)
    (beneathPort β (p.at π φ) true) (asking (movePort β φ) (evenPort β φ.sec φ.ora)) S i r i' r (e.at π φ + n.at π φ * G.n)
    (fun _ => u + 16) fun _ => u
  C S hostKeys any ∧ (∀ j c x t, j ≤ N → S j c x t → namesAt (N + 1).size j x.named (names t) ∧ streamsAt x.count x.held (streams t)) ∧
    ∀ a b, C (fun j c x t => S j c x t ∧ Since 520 a (names t) ∧ Since 25600 b (streams t)) never never
open MoulinMajority.Reduction in
def KeyCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u =>
  (∀ y : Bytes, (code y).size ≤ big β → E.toll (.inr (hAt y)) ≤ φ.ora) → ∃ S,
  let C (S) (i : _root_.Cost.Rep Mat) (i' : _root_.Cost.Rep (Mat × Vec 6 Fq)) := CertTo' E δ M Ask.isOra N (toMLWE G.caps) (askPort β (p.at π φ))
    (ontoPort E nothing 0 hAt fun _ => outOf) S i (claimed β) i' (sized 2) (e.at π φ) (fun _ => e.at π φ + u) fun _ => u
  C S (fun A w => w = code A) (fun x w => w = code x) ∧ (∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t)) ∧
    ∀ a, C (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (cells t)) never never
open MoulinMajority.Reduction in
def SisCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  let C (S) (i : _root_.Cost.Rep Mat) (i' : _root_.Cost.Rep (Mat × Vec 6 Fq)) := CertTo' E δ M Ask.isOra N (toSelfTarget G.caps) (askPort β (p.at π φ))
    (atop E (hashTo (big β) φ.ora)) S i (claimed β) i' (sized (2 ^ 16)) (e.at π φ)
    (fun _ => e.at π φ + u) fun _ => u
  C S (fun A w => w = code A) (fun x w => w = code x) ∧ (∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t)) ∧
    ∀ a, C (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (cells t)) never never

def upForm (b : ℕ) : Shape := .node (marked' (.bits b)) (.node (marked' (.bits (2 ^ 28 + 1))) (.node nought' (marked' (.bits 2049))))
def Reads (shelf : Programs.Shelf G) (rho : Shared.Gauss.Key) (A : Mat) (set : Moulin.Proof.Chain.Cover) (b : ℕ) (v : Val) : Prop := ∃ i j l t₁ t₂ t₃,
  namesAt b i shelf.named t₁ ∧ streamsAt j shelf.held t₂ ∧ setAt l set t₃ ∧ v = pair t₁.snd (pair t₂.snd (pair (code (rho, A)) t₃.snd))
variable [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)]
def Answers (E : Library) (y : Prices) (c : ℕ → ℕ) (b : ℕ) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z)
    (ans : (z : Call G) → Prog (Q' ⊕ Z) (Two R' V) z.Reply) (a : Code) (below : Bool) (φ : Shape) (v : Val) : Prop :=
  (∀ z : Call G, z.isOra → Sim 0 (Port.low E R' (2 ^ 14) e n)
    (fun r (w : Val × ℕ) g => sized (2 ^ 29) r w.1 ∧ w.2 + (code z).size + g ≤ steps y c z.kind (code z).size)
    (ans z) (run E a (pair (code z) v))) ∧
  ∀ j < 5, ∀ a' ≥ b, ∀ g u u' u'', ∃ x ∈ lay (lends below) a' g a (.node (site j u u' u'') (φ.fill v)),
    ∀ d, x.pre + (x.back d).1 ≤ units c a' g j (u + u' + u'') (perms j d)
end MoulinMajority.Counted.Forgery
