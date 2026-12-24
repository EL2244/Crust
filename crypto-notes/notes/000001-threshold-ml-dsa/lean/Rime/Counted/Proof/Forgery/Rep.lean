import Rime.Counted.Proof.Forgery.Work
import Rime.Counted.Proof.Library.ShapeSetLedger
import Rime.Counted.Proof.Signing.Part
open Cost Rime.Counted.Protocol
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Mark)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {v w : Val} {c c' : Code} {a b j m n : ℕ} {α : Type}

instance : Cost.Data (HonestParty x.G) := ⟨fun i => code i.1⟩
instance {i : HonestParty x.G} [h : Ev E v i (sized b) c m] : Ev E v i.1 (sized b) c m := h.as fun _ => id
theorem party_size (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (code i).size ≤ 4 :=
  Nat.succ_le_succ (Nat.size_le.2 (i.2.trans_le ((rows_n h).trans (by decide))))
instance evGoods [h : Fact (x.ρ ∈ Rime.rows)] : Ev E v (goods x.G) (many (sized 4) 5) (Protocol.fixed (goods x.G) 26) 26 :=
  have l : (goods x.G).length ≤ 5 := (List.length_filterMap_le ..).trans (List.length_finRange.trans_le (rows_n h.out))
  ev_fixed ((Cost.Met.list_size _ fun i _ => party_size h.out i.1).trans (by omega)) ((many_code fun i _ => ⟨rfl, party_size h.out i.1⟩).le l)
def honest (x : Caps) : Party x.G → Prop := Honest
instance evHonest [L : Lends E x φ] {i : Party x.G} [h : Ev E v i (sized b) c m] :
    Ev E v (Honest i) (sized 2) (atParty (Protocol.fixed (honest x) 16) c) (16 + m + 45) :=
  have : Source v (honest x) := ⟨⟩
  evAt (f := honest x) (h := ev_fixed ((Cost.Met.fun_size (b := 2) _ fun _ => Small.out _).trans (by
    have := rows_n L.row; change x.ρ.n * _ + 1 ≤ _; omega)) (Protocol.listed_code fun _ => ⟨rfl, Small.out _⟩))
instance evHost [L : Lends E x φ] : Ev E v x.W.h (sized 4) (Protocol.fixed x.W.h 4) 4 := ev_fixed (party_size L.row _) ⟨rfl, party_size L.row _⟩
instance evSeed : Ev E v (0 : Key) (sized 258) (.num (2 ^ 256)) 258 := ⟨_, _, rfl, ⟨zero_key, by decide +kernel⟩, by decide +kernel⟩
instance evGid {g : Rime.Group x.G} [h : Ev E v g (sized b) c m] : Ev E v g.gid (sized 514) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, ⟨by rw [p.1]; rfl, by rw [p.1]; exact (dig_size g.gid).le⟩, le_rfl⟩
theorem var_code [Cost.Data α] {y : α} (c : Code) (h : (code y).size ≤ b) (e : ∀ E, run E c v = pure (code y, n)) : Var v y (sized b) c n :=
  Var.by e ⟨rfl, h⟩
theorem ex_elim {β Q : Type} {R : Q → Type} {J : Port Q R} {o : Option α} {p : Prog Q R β} {k : α → Prog Q R β} {r : Cost.Rep α} {r' : Cost.Rep β} {c'' n'}
    (h : Ev E v o (maybe r) c m) (h' : Cost.Ex E δ J v p r' c' n) (h'' : ∀ a w, r a w → o = some a → Cost.Ex E δ J (pair v w) (k a) r' c'' n') :
    Cost.Ex E δ J v (o.elim p k) r' (orElse c c'' c') (m + max n n' + 11) :=
  Ex.caseOption (r := fun a w => r a w ∧ o = some a) (·.elim p k) (h.as fun _ g => by cases o; exacts [g, ⟨g.1, g.2, rfl⟩]) h'
    fun z => h'' z.a z.w z.ok.1 z.ok.2

abbrev Insts (x : Caps) := ℕ × (ℕ → Option (Party x.G × Option (Run x.G))) × ℕ
abbrev Signers (x : Caps) := ℕ × (ℕ → Option (Rime.Group x.G × Rime.Held x.G))
abbrev Parts (x : Caps) := Option (RecoveryData x.G) × Option (Description x.G) × Insts x × Signers x × (ℕ × ℕ → Masked.Link x.ρ x.W) × Log x ×
  List (Party x.G × Signed) × Option (Shell.Forged x.G)
def parts (s : Kept x) : Parts x := (s.1, s.2.1.description, (s.2.1.runs.length, (s.2.1.runs[·]?), s.2.1.runs.countP (·.1 = x.W.h)),
  (s.2.1.signers.length, (s.2.1.signers[·]?)), s.2.1.links, s.2.1.log, s.2.2.signed, s.2.2.forged)
abbrev offered (b : ℕ) : Cost.Rep (Shell.Forged x.G) := both (sized 4) (both (sized 669) (sized b))
def forged (b : ℕ) : Cost.Rep (Shell.Forged x.G) := fun f w => offered b f w ∧ f.2.2.1.1 = f.2.1
abbrev partsAt (θ : Ghost x) (φ : Fees) (a b c d : ℕ) : Cost.Rep (Parts x) := both (maybe (sized φ.β)) (both (maybe (named θ φ))
  (both (both (upto a) (both (table (maybe (both (sized 4) (maybe inst)))) (upto b))) (both (both (upto c) (table (maybe (both group holder))))
  (both (table linked) (both (logAt d) (both asSet (maybe (forged φ.β))))))))
structure Inv (θ : Ghost x) (s : Kept x) : Prop where
  (seed : s.2.1.seed = 0) (away : s.2.1.away = []) (vk : s.2.1.vk = θ.vk) (good : ∀ z ∈ s.2.1.runs, Honest z.1)
def st (θ : Ghost x) (φ : Fees) (j : ℕ) : Cost.Rep (Kept x) := fun s w => Inv θ s ∧ partsAt θ φ j j j (2 * j) (parts s) w
theorem parts_le {a b c d a' b' c' d' : ℕ} {z : Parts x} (h : partsAt θ φ a b c d z w) (ha : a ≤ a' := by omega) (hb : b ≤ b' := by omega)
    (hc : c ≤ c' := by omega) (hd : d ≤ d' := by omega) : partsAt θ φ a' b' c' d' z w :=
  ⟨h.1, h.2.1, ⟨⟨h.2.2.1.1.1, h.2.2.1.1.2.trans ha⟩, h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.trans hb⟩,
    ⟨⟨h.2.2.2.1.1.1, h.2.2.2.1.1.2.trans hc⟩, h.2.2.2.1.2⟩, h.2.2.2.2.1, h.2.2.2.2.2.1.mono hd, h.2.2.2.2.2.2⟩
theorem st.mono {s : Kept x} {j' : ℕ} (h : st θ φ j s w) (e : j ≤ j') : st θ φ j' s w := ⟨h.1, parts_le h.2⟩
theorem get_append (l : List α) (y : α) : ((l ++ [y])[·]?) = update (fun i : ℕ => l[i]?) l.length (some y) :=
  congrArg (·.2.1) (ledger_append (f := fun _ => ()) (l := l) (y := y))
theorem get_set {l : List α} {i : ℕ} (h : i < l.length) (y : α) : ((l.set i y)[·]?) = update (fun i : ℕ => l[i]?) i (some y) := funext fun k => by
  by_cases e : k = i
  · simp [e, h]
  · simp [e, Ne.symm e]
def Does (E : Library) (δ : ℝ≥0∞) (θ : Ghost x) (φ : Fees) (z : Rime.Call x.T) (p : Kept x → Mid x (z.Reply × Kept x)) (c : Code) (n : ℕ) : Prop :=
  ∀ j s u t, j < 2 ^ 292 → (callPort θ (textFees φ)).call z (.inl u) → st θ (textFees φ) j s t →
    Cost.Ex E δ (widePort θ φ) (pair u t) (p s) (both ((callPort θ (textFees φ)).reply z) (st θ (textFees φ) (j + 1))) c n
structure Plainly (θ : Ghost x) : Prop where (τ : θ.τ = 1) (vk : ∀ i : Party x.G, Honest i → (θ.vk i).isSome)
theorem ev_same {α : Type} {y : α} {r : Cost.Rep α} {s : Kept x} {u t k} (e : r y (num k)) (h : st θ φ j s t) (hk : k.size ≤ 1 := by decide) :
    Ev E (pair u t) (y, s) (both r (st θ φ (j + 1))) (.pair (.num k) .snd) 4 := ⟨_, _, rfl, ⟨e, h.mono (by omega)⟩, by omega⟩

theorem spot_eq (P : Plainly θ) {s : Kept x} (I : Inv θ s) (l) : spot s.2 l = (l.getD []).find? fun f =>
    f.2.2.1.1 = f.2.1 ∧ ¬ (f.1.1, f.2.1) ∈ (parts s).2.2.2.2.2.2.1 := by
  unfold spot; congr 1; funext f
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (P.vk f.1 f.1.2)
  exact decide_eq_decide.2 (by simp [I.vk, e, parts])
theorem spot_made : Made 200 fun c => ∀ (x : Caps) E (θ : Ghost x) φ j b (s : Kept x) l u t w, Plainly θ → st θ φ j s t → maybe (many (offered b) 5) l w →
    Ev E (pair (pair u t) w) (spot s.2 l) (maybe (forged b)) c (5 * b + 11000) := by
  apply Exists.intro; refine ⟨fun x E θ φ j b s l u t w P h g => ?_, ?_⟩
  · have : Has _ (parts s) t := ⟨h.2⟩
    have : Has _ l w := ⟨g⟩
    rw [spot_eq P h.1]
    refine Ev.mono inferInstance (fun w g => ?_) ?_
    · generalize e : List.find? _ _ = o at g ⊢
      cases o
      exacts [g, ⟨g.1, g.2, by have := List.find?_some e; exact (of_decide_eq_true this).1⟩]
    · simp only [Nat.max_zero, show Nat.size 5 = 3 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Forgery
