import Proof.Dsa.Quiet
import Proof.Top.Sound
/-! # From a checked tree to the claim on a function -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top Isa.Sym
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

/-- The sizes of the inputs; none for a string of variable length. -/
def shape (g : List Param) : List (Option Nat) := g.flatMap fun p =>
  if isFree p then [none] else (Sig.inSizes { a64 := false, params := [p] }).map some

def Shaped : List (Option Nat) → List Bytes → Prop
  | [], [] => True
  | n :: r, b :: t => (∀ k, n = some k → b.length = k) ∧ Shaped r t
  | _, _ => False

def fresh : Nat → S
  | 0 => ⟨0, .nil, [], []⟩
  | n + 1 => (fresh n).push ⟨.free, none⟩

def names : List (Option Str) → Nat → Names
  | [], n => ⟨n, .nil, .nil⟩
  | some x :: r, n => let E := names r (n + 1); { E with strs := E.strs.set n x }
  | none :: r, n => let E := names r (n + 1); { E with whole := E.whole.set n n }

def plainNames : List (Option Nat) → Nat → List (Option Str)
  | [], _ => []
  | k :: r, n => k.map (atom n) :: plainNames r (n + 1)

/-- Word j + 1 is the length of string j. -/
def lengths (s : S) (l : List Nat) : S :=
  { s with known := l.map (fun j => (.sat (.inr (.fact .len [atom (j + 1) 8] [j])), true)) ++ s.known }

/-- The calls that would have made a precomputed key: their first results. -/
def ghosts (tag : List Nat) : List Str → S → List Str × S
  | [], s => ([], s)
  | x :: r, s => let y := plain (sizes T P cm tag) tag [.part x] s; let z := ghosts tag r y.1; (strAt y.2 0 :: z.1, z.2)

def entriesFrom : List Str := (List.range (P.l * P.k)).map fun n => atom (1 + n) 1024

/-- The initial state for a call with a precomputed signing key and n inputs; the encoded key is atom n. -/
def signerStart (n : Nat) : List Str × S :=
  let sk := atom n (skBytes P)
  let w := ghosts T P cm [106] (upTo (P.l + P.k) (shortAt P sk)) (learn (learn (fresh (n + 1)) .rows (sk :: entriesFrom P)) .inr [sk])
  let t := ghosts T P cm [111] (upTo P.k (t0At P sk)) w.2
  (sub sk 32 96 :: (entriesFrom P ++ (w.1 ++ t.1)), t.2)

def verifierStart (n : Nat) : List Str × S :=
  let pk := atom n (pkBytes P)
  let h := (learn (fresh (n + 1)) .rows (pk :: entriesFrom P)).xof 136 pk 64
  let t := ghosts T P cm [114] (upTo P.k fun r => sub pk (32 + 320 * r) 320) h.2
  (h.1 :: (entriesFrom P ++ t.1), t.2)

structure Start where
  strs : List (Option Str)
  st : S

def Start.plain (g : List Param) (free : List Nat) : Start := ⟨plainNames (shape g) 0, lengths (fresh (shape g).length) free⟩
def Start.keyed (g : List Param) (free : List Nat) (key : Nat → List Str × S) : Start :=
  let x := key (shape g).length
  ⟨x.1.map some ++ (plainNames (shape g) 0).drop x.1.length, lengths x.2 free⟩

def ends (fin : Nat → S → List Str → Bool) (y : S × List (Leaf N)) : Bool := y.2.all fun l => l.vals.all (good l.st) && fin l.code l.st l.vals

def passes (C : Ctx) (a : Start) (t : Tree) (fin : Nat → S → List Str → Bool) : Bool :=
  (walk (marking T P cm C) t a.st (names a.strs 0)).any (ends fin)

/-! ## The checks for each function -/

def tooLong (s : S) (j : Nat) : Bool := isLength s (atom (j + 1) 8) j && isByte s (atom (j + 1) 8) == some false
def notLong (s : S) (j : Nat) : Bool := isLength s (atom (j + 1) 8) j && isByte s (atom (j + 1) 8) == some true

def finKeygen (c : Nat) (s : S) (o : List Str) : Bool := c == 0 && generated T P cm s (atom 0 32) (strAt o 0) (strAt o 1) (strAt o 2)

def finSignMu (sk : Str) (j c : Nat) (s : S) (o : List Str) : Bool :=
  if c = 0 then signed T P cm s sk (atom (j + 1) 32) (· == atom j 64) (strAt o 0) (strAt o 1)
  else refusing T P cm s sk (atom (j + 1) 32) (· == atom j 64)

def finSign (sk : Str) (j c : Nat) (s : S) (o : List Str) : Bool :=
  let mu := isMu s (· == sub sk 64 64) (j + 2) j
  if c = 0 then notLong s (j + 2) && signed T P cm s sk (atom (j + 4) 32) mu (strAt o 0) (strAt o 1)
  else tooLong s (j + 2) || refusing T P cm s sk (atom (j + 4) 32) mu

def finVerifyMu (pk : Str) (j c : Nat) (s : S) (o : List Str) : Bool :=
  c == 0 && verified T P cm s pk (atom j (sigBytes P)) (· == atom (j + 1) 64) (strAt o 0)

def finVerify (pk : Str) (j c : Nat) (s : S) (o : List Str) : Bool :=
  c == 0 && ((tooLong s (j + 3) && s.value (strAt o 0) == some 0) ||
    (notLong s (j + 3) && verified T P cm s pk (atom j (sigBytes P)) (isMu s (hashed s pk) (j + 3) (j + 1)) (strAt o 0)))

def lastOf (o : List Str) : Str := strAt o (o.length - 1)

def finPrepareSk (c : Nat) (s : S) (o : List Str) : Bool :=
  let sk := atom 0 (skBytes P)
  c == 0 && verdict (either (inR T P cm s sk) (fullA P s sk)) (signer T P cm · sk o) s (lastOf o)

def finPreparePk (c : Nat) (s : S) (o : List Str) : Bool :=
  let pk := atom 0 (pkBytes P)
  c == 0 && verdict (fullA P s pk) (verifier T P cm · pk o) s (lastOf o)

variable {T P cm} {τ ρ : List Bytes} {s : S}

variable {π}

theorem shaped_append : ∀ {a b x y}, Shaped a x → Shaped b y → Shaped (a ++ b) (x ++ y)
  | [], _, [], _, _, k => k
  | _ :: _, _, _ :: _, _, h, k => ⟨h.1, shaped_append h.2 k⟩

theorem shaped_some : ∀ x : List Bytes, Shaped ((x.map (·.length)).map some) x
  | [] => trivial
  | _ :: r => ⟨fun _ e => Option.some.inj e, shaped_some r⟩

theorem like_shaped : ∀ {g g' : List Param} {ins : List Bytes}, g'.length = g.length →
    (∀ x ∈ g.zip g', if isFree x.1 then ∃ n, x.2 = .input n else x.2 = x.1) →
    ins.map (·.length) = Sig.inSizes { a64 := false, params := g' } → Shaped (shape g) ins
  | [], [], ins, _, _, e => by obtain rfl : ins = [] := by simpa [Sig.inSizes] using e
                               trivial
  | p :: g, q :: g', ins, l, h, e => by
    have sp : Sig.inSizes { a64 := false, params := q :: g' } = Sig.inSizes { a64 := false, params := [q] } ++
      Sig.inSizes { a64 := false, params := g' } := by simp [Sig.inSizes]
    obtain ⟨x, y, rfl, ex, ey⟩ := List.map_eq_append_iff.1 (e.trans sp)
    refine shaped_append ?_ (like_shaped (by simpa using l) (fun x hx => h x (List.mem_cons_of_mem _ hx)) ey)
    have := h (p, q) (List.mem_cons_self ..)
    dsimp only at this ⊢
    split <;> rename_i c <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] at this
    · obtain ⟨n, rfl⟩ := this
      obtain ⟨b, rfl, -⟩ : ∃ b, x = [b] ∧ b.length = n := by simpa [Sig.inSizes, Param.input] using ex
      exact ⟨nofun, trivial⟩
    · rw [← this, ← ex]; exact shaped_some x

theorem Shaped.length : ∀ {l x}, Shaped l x → l.length = x.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

theorem Shaped.at : ∀ {l x} (_ : Shaped l x) {j k}, l[j]? = some (some k) → j < x.length ∧ (x.getD j []).length = k
  | _ :: _, _ :: _, h, 0, _, e => ⟨by simp, h.1 _ (Option.some.inj e)⟩
  | _ :: _, _ :: _, h, j + 1, _, e => ⟨Nat.succ_lt_succ (h.2.at e).1, (h.2.at e).2⟩

variable [π] in
theorem fresh_ok : ∀ (τ : List Bytes), Fine T P cm τ (fresh τ.length) := fun τ => by
  induction τ using List.reverseRec with
  | nil => exact ⟨rfl, fun _ _ e => by simp [fresh] at e, nofun⟩
  | append_singleton τ x ih => rw [List.length_append]; exact ih.push ⟨rfl, trivial, nofun⟩

variable [π]

/-- The strings name the inputs from number n on. -/
def Naming (τ : List Bytes) : List (Option Str) → List Bytes → Nat → Prop
  | [], [], _ => True
  | some x :: r, b :: t, n => Mt τ x b ∧ Naming τ r t (n + 1)
  | none :: r, b :: t, n => (n < τ.length ∧ τ.getD n [] = b) ∧ Naming τ r t (n + 1)
  | _, _, _ => False

variable {π}

theorem names_ok : ∀ {l t} {σ : List Bytes}, Naming τ l t σ.length → Named τ (σ ++ t) (names l σ.length)
  | [], [], σ, _ => ⟨by simp [names], fun _ _ e => by simp [names] at e, fun _ _ e => by simp [names] at e⟩
  | some x :: r, b :: t, σ, h => by
    have := names_ok (σ := σ ++ [b]) (by simpa using h.2)
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil] at this
    refine ⟨this.m, fun a l e => ?_, this.whole⟩
    simp only [names, Trie.get_set] at e
    split at e
    · cases e; subst a; exact ⟨by simp, by simpa using h.1⟩
    · exact this.strs a l e
  | none :: r, b :: t, σ, h => by
    have := names_ok (σ := σ ++ [b]) (by simpa using h.2)
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil] at this
    refine ⟨this.m, this.strs, fun a l e => ?_⟩
    simp only [names, Trie.get_set] at e
    split at e
    · cases e; subst a; exact ⟨by simp, h.1.1, by simpa using h.1.2.symm⟩
    · exact this.whole a l e

theorem plain_naming : ∀ {l t} (σ ρ : List Bytes), Shaped l t → Naming (σ ++ t ++ ρ) (plainNames l σ.length) t σ.length
  | [], [], _, _, _ => trivial
  | k :: r, b :: t, σ, ρ, h => by
    have := plain_naming (σ ++ [b]) ρ h.2
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil] at this ⊢
    have g : (σ ++ b :: (t ++ ρ)).getD σ.length [] = b := by simp
    cases k with
    | none => exact ⟨⟨by simp, g⟩, this⟩
    | some k => exact ⟨by have := Mt.seg (τ := σ ++ b :: (t ++ ρ)) (a := σ.length) (by simp) (g ▸ h.1 k rfl); rwa [g] at this, this⟩

theorem naming_keyed : ∀ {x : List Str} {l t n}, Naming τ l t n → Mts τ x (t.take x.length) → Naming τ (x.map some ++ l.drop x.length) t n
  | [], _, _, _, h, _ => h
  | _ :: _, some _ :: _, _ :: _, _, h, m | _ :: _, none :: _, _ :: _, _, h, m => ⟨m.1, naming_keyed h.2 m.2⟩
  | _ :: _, [], [], _, _, m => m.elim

theorem atom_bytes {j k : Nat} (h : (τ.getD j []).length = k) : (atom j k).bytes τ = τ.getD j [] := by
  rw [atom, bytes_seg (by omega), part, List.drop_zero, List.take_of_length_le (by omega)]

theorem input_bytes {l ins j k} (h : Shaped l ins) (e : l[j]? = some (some k)) (ρ) : (atom j k).bytes (ins ++ ρ) = ins[j]! := by
  have := h.at e
  rw [atom_bytes (by rw [getD_old this.1]; exact this.2), getD_old this.1]; simp; rfl

theorem lengths_ok {ins l free} (sh : Shaped l ins) (h : Fine T P cm (ins ++ ρ) s)
    (k : ∀ j ∈ free, l[j + 1]? = some (some 8) ∧ little ins[j + 1]! = ins[j]!.length) : Fine T P cm (ins ++ ρ) (lengths s free) :=
  ⟨h.n, h.tab, fun e he => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have lt := (sh.at (k j hj).1).1
      refine ⟨by simp [Cond.under, Sem.sponge, sem, X.below, atom, Str.below]; omega, fun _ => rfl, fun _ => ?_⟩
      change little ((atom (j + 1) 8).bytes _) = ((ins ++ ρ).getD j []).length
      rw [input_bytes sh (k j hj).1, (k j hj).2, getD_old (by omega)]; simp; rfl
    · exact h.known e he⟩

theorem ghosts_ok {tag} : ∀ {xs : List Str} {bs : List Bytes} {s τ}, Fine T P cm τ s → xs.all (·.below τ.length) = true → xs.all Str.solid = true →
    List.Forall₂ (fun x b => ∃ r, (table T P cm tag).post [x] (b :: r) ∧ (b :: r).map (·.length) = sizes T P cm tag) (vals τ xs) bs →
    ∃ ρ, Fine T P cm (τ ++ ρ) (ghosts T P cm tag xs s).2 ∧ Mts (τ ++ ρ) (ghosts T P cm tag xs s).1 bs
  | [], _, _, _, h, _, _, k => by cases k; exact ⟨[], by simpa [ghosts] using h, trivial⟩
  | x :: xs, _, s, τ, h, b, so, k => by
    cases k with | cons k1 k2 =>
    simp only [List.all_cons, Bool.and_eq_true] at b so
    obtain ⟨r, p, l⟩ := k1
    obtain ⟨ρ, h1, m⟩ := sized_ok (args := [.part x]) (i := [x.bytes τ]) h ⟨Mt.of b.1 so.1, trivial⟩ p ((table_sig tag).symm ▸ l)
    obtain ⟨ρ', h2, m'⟩ := ghosts_ok h1 (List.all_eq_true.2 fun y hy => Str.below_le (by simp) (List.all_eq_true.1 b.2 y hy)) so.2
      (by rw [vals_mono b.2]; exact k2)
    refine ⟨ρ ++ ρ', by rwa [← List.append_assoc], ?_⟩
    rw [← List.append_assoc]
    refine ⟨Mt.mono ?_ _, m'⟩
    change Mts _ (plain (sizes T P cm tag) tag [.part x] s).2 _ at m
    generalize (plain (sizes T P cm tag) tag [.part x] s).2 = u at m ⊢
    match u, m with
    | _ :: _, m => exact m.1

theorem passes_ok (v : Valid P) {C a t fin ins} {Φ : Nat → List Bytes → Prop} (e : passes T P cm C a t fin = true)
    (h : Fine T P cm (ins ++ ρ) a.st) (n : Naming (ins ++ ρ) a.strs ins 0)
    (k : ∀ c s o ε, Fine T P cm (ins ++ ρ ++ ε) s → o.all (·.below (ins ++ ρ ++ ε).length) = true → fin c s o = true →
      Φ c (vals (ins ++ ρ ++ ε) o)) : Good (table T P cm) t ins Φ := by
  obtain ⟨y, e1, e⟩ := (Option.any_eq_true ..).1 e
  refine (walk_sound (marking_ok v) t e1 h (names_ok (σ := []) n)).mono fun c w p => ?_
  obtain ⟨l, hl, ε, rfl, h', m⟩ := p.ends
  have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 e l hl)
  have eq : ∀ {x w}, Mts (ins ++ ρ ++ ε) x w → x.all (good l.st) = true → w = vals (ins ++ ρ ++ ε) x := by
    intro x w m g
    induction x generalizing w with
    | nil => cases w; rfl; exact m.elim
    | cons x r ih =>
      cases w; exact m.elim
      simp only [List.all_cons, Bool.and_eq_true] at g
      rw [m.1.eq (good_ok h' g.1).1, ih m.2 g.2]; rfl
  exact eq m this.1 ▸ k _ _ _ _ h' (goods h' this.1) this.2

/-! ## Initial states -/

variable [π] in
theorem plain_start {g free ins} (sh : Shaped (shape g) ins)
    (k : ∀ j ∈ free, (shape g)[j + 1]? = some (some 8) ∧ little ins[j + 1]! = ins[j]!.length) :
    Fine T P cm (ins ++ []) (Start.plain g free).st ∧ Naming (ins ++ []) (Start.plain g free).strs ins 0 :=
  ⟨lengths_ok sh (by rw [List.append_nil, sh.length]; exact fresh_ok ins) k, plain_naming [] [] sh⟩

theorem keyed_start {g free ins key} (sh : Shaped (shape g) ins)
    (k : ∀ j ∈ free, (shape g)[j + 1]? = some (some 8) ∧ little ins[j + 1]! = ins[j]!.length)
    (h : Fine T P cm (ins ++ ρ) (key ins.length).2 ∧ Mts (ins ++ ρ) (key ins.length).1 (ins.take (key ins.length).1.length)) :
    Fine T P cm (ins ++ ρ) (Start.keyed g free key).st ∧ Naming (ins ++ ρ) (Start.keyed g free key).strs ins 0 := by
  simp only [Start.keyed, sh.length]
  exact ⟨lengths_ok sh h.1 k, naming_keyed (plain_naming [] ρ sh) h.2⟩

theorem mts_of : ∀ {x : List Str} {b : List Bytes}, x.length ≤ b.length → (∀ j < x.length, Mt τ (strAt x j) b[j]!) → Mts τ x (b.take x.length)
  | [], _, _, _ => by simp [Mts]
  | _ :: _, _ :: _, l, h => ⟨h 0 (by simp), mts_of (by simpa using l) fun j hj => h (j + 1) (by simpa using hj)⟩

theorem mts_at : ∀ {x : List Str} {b : List Bytes}, Mts τ x b → ∀ j, Mt τ (strAt x j) b[j]!
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, h, 0 => h.1
  | _ :: _, _ :: _, h, j + 1 => mts_at h.2 j

theorem key_atom {ins : List Bytes} {key : Bytes} {n} (l : key.length = n) : Mt (ins ++ [key]) (atom ins.length n) key := Mt.new l

theorem rows_start {ins : List Bytes} {key : Bytes} {n} (l : key.length = n) (e : Entries P (part key 0 32) ins)
    (sz : ∀ j < P.l * P.k, 1 + j < ins.length ∧ (ins.getD (1 + j) []).length = 1024) :
    Fine T P cm (ins ++ [key]) (learn (fresh (ins.length + 1)) .rows (atom ins.length n :: entriesFrom P)) ∧
      Mts (ins ++ [key]) (entriesFrom P) (upTo (P.l * P.k) fun j => ins[1 + j]!) := by
  have m : Mts (ins ++ [key]) (entriesFrom P) (upTo (P.l * P.k) fun j => ins[1 + j]!) := Mts.map fun j hj => by
    have := sz j (List.mem_range.1 hj)
    have k := (Mt.seg this.1 this.2).mono [key]
    rwa [show ins.getD (1 + j) [] = ins[1 + j]! by simp; rfl] at k
  have f := fresh_ok (T := T) (P := P) (cm := cm) (ins ++ [key])
  rw [List.length_append] at f
  refine ⟨learn_ok f (List.all_eq_true.2 fun x hx => ?_) fun r hr c hc => ?_, m⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact (key_atom l).below
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have := (sz j (List.mem_range.1 hj)).1
      simp [atom, Str.below]; omega
  · have lt : P.l * r + c < P.l * P.k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr)
    have := (mts_at m (P.l * r + c)).eq (by simp [strAt, entriesFrom, lt, atom, Str.solid])
    rw [← List.append_nil (upTo _ _), upTo_at _ _ lt, ← Nat.add_assoc] at this
    rw [vals_at _ 0, vals_at, show strAt (atom ins.length n :: entriesFrom P) 0 = atom ins.length n from rfl, ← (key_atom l).eq rfl, Nat.add_assoc, Nat.add_comm 1,
      show strAt (atom ins.length n :: entriesFrom P) (P.l * r + c + 1) = strAt (entriesFrom P) (P.l * r + c) from rfl, ← this]
    exact e r hr c hc

theorem forall_upTo {R : Bytes → Bytes → Prop} {n : Nat} {f : Nat → Str} {g : Nat → Bytes} (h : ∀ j < n, R ((f j).bytes τ) (g j)) :
    List.Forall₂ R (vals τ (upTo n f)) (upTo n g) := by
  rw [vals_upTo, upTo, upTo, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun j hj => h j (List.mem_range.1 hj)

theorem solid_sub {a n o k : Nat} : (sub (atom a n) o k).solid = true := by
  simp only [sub, atom, Str.part, Str.drop, Str.take]
  cases Nat.ble (Piece.seg ⟨a, 0, n⟩).len o
  · simp only [cond_false, Str.take, Piece.drop]
    cases Nat.ble _ k <;> simp only [cond_false, cond_true, Str.norm, Str.push, Piece.take] <;> cases Nat.beq _ 0 <;> rfl
  · rfl

theorem all_upTo {n : Nat} {f : Nat → Str} {p : Str → Bool} (h : ∀ j, p (f j) = true) : (upTo n f).all p = true :=
  List.all_eq_true.2 fun _ hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact h j

theorem length_ghosts {tag} : ∀ (xs : List Str) (s : S), (ghosts T P cm tag xs s).1.length = xs.length
  | [], _ => rfl
  | _ :: r, _ => congrArg (· + 1) (length_ghosts r _)

theorem take_upTo {ins : List Bytes} {a n : Nat} (h : a + n ≤ ins.length) : ins.take (a + n) = ins.take a ++ upTo n fun j => ins[a + j]! := by
  rw [List.take_add]; congr 1
  exact List.ext_getElem (by simp [upTo]; omega) fun i h1 h2 => by
    have : i < n := by simpa [upTo] using h2
    simp [upTo, List.getElem?_eq_getElem (show a + i < ins.length by omega)]

theorem signer_start {ins : List Bytes} {sk : Bytes} (e : Signer T P sk ins) (n : signerCount P ≤ ins.length)
    (sz : ∀ j < P.l * P.k, 1 + j < ins.length ∧ (ins.getD (1 + j) []).length = 1024) (w : T.windowSize ≤ 832) :
    ∃ ρ, (Fine T P cm (ins ++ ρ) (signerStart T P cm ins.length).2 ∧
      Mts (ins ++ ρ) (signerStart T P cm ins.length).1 (ins.take (signerStart T P cm ins.length).1.length)) ∧
      (atom ins.length (skBytes P)).bytes (ins ++ ρ) = sk ∧ ins.length < (ins ++ ρ).length := by
  obtain ⟨l, e0, en, ir, ws, ts⟩ := e
  have k := key_atom (ins := ins) l
  have kb := (k.eq rfl).symm
  obtain ⟨h1, m1⟩ := rows_start (T := T) (cm := cm) l en sz
  have h2 := learn_ok (op := .inr) (xs := [atom ins.length (skBytes P)]) h1 (by simp only [List.all_cons, k.below]; rfl) (by
    change InRange P ((atom _ _).bytes _); rwa [kb])
  obtain ⟨ρ1, h3, m3⟩ := ghosts_ok (tag := [106]) (bs := upTo (P.l + P.k) fun n => ins[1 + P.l * P.k + n]!) h2
    (all_upTo (f := shortAt P _) fun _ => below_sub k.below ..) (all_upTo fun _ => solid_sub) (forall_upTo fun j hj => ⟨[word 0], by
      rw [shortAt, bytes_sub, kb]
      exact ⟨⟨fun _ => ir j hj, fun _ => little_word' 0⟩, fun _ => ws j hj⟩, by
      rw [ws j hj]; simp [bytesAt, word, sizes, table, windows, sig, Sig.outSizes, Param.output, Param.input, scratch, Param.scratch]⟩)
  have k1 := k.mono ρ1
  obtain ⟨ρ2, h4, m4⟩ := ghosts_ok (tag := [111]) (bs := upTo P.k fun r => ins[1 + P.l * P.k + (P.l + P.k) + r]!) h3
    (all_upTo (f := t0At P _) fun _ => below_sub k1.below ..) (all_upTo fun _ => solid_sub) (forall_upTo fun j hj => ⟨[], by
      rw [t0At, bytes_sub, ← k1.eq rfl]; exact ts j hj, by rw [ts j hj]; simp only [bytesAt, List.map_cons, List.length_map, List.length_range']; rfl⟩)
  refine ⟨[sk] ++ ρ1 ++ ρ2, ⟨by simpa only [List.append_assoc, signerStart] using h4, ?_⟩, by
    simpa only [List.append_assoc] using ((k1.mono ρ2).eq rfl).symm, by simp⟩
  have len : (signerStart T P cm ins.length).1.length = 1 + P.l * P.k + (P.l + P.k) + P.k := by
    simp [signerStart, length_ghosts, entriesFrom, upTo]; omega
  rw [signerCount] at n
  rw [len, take_upTo n, take_upTo (by omega), take_upTo (by omega), take_upTo (a := 0) (n := 1) (by omega)]
  simp only [← List.append_assoc ins, List.take_zero, List.nil_append, List.append_assoc (upTo 1 _), List.append_assoc (upTo (P.l * P.k) _)]
  exact ⟨by change Mt _ _ ins[0]!; rw [e0]; exact ((k1.mono ρ2).part 32 96).norm, ((m1.mono _).mono _).append ((m3.mono _).append m4)⟩

theorem verifier_start {ins : List Bytes} {pk : Bytes} (e : Verifier T P pk ins) (n : verifierCount P ≤ ins.length)
    (sz : ∀ j < P.l * P.k, 1 + j < ins.length ∧ (ins.getD (1 + j) []).length = 1024)
    (st : ∀ r < P.k, ins[1 + P.l * P.k + r]!.length = 1024) :
    ∃ ρ, (Fine T P cm (ins ++ ρ) (verifierStart T P cm ins.length).2 ∧
      Mts (ins ++ ρ) (verifierStart T P cm ins.length).1 (ins.take (verifierStart T P cm ins.length).1.length)) ∧
      (atom ins.length (pkBytes P)).bytes (ins ++ ρ) = pk ∧ ins.length < (ins ++ ρ).length := by
  obtain ⟨l, e0, en, ts⟩ := e
  have k := key_atom (ins := ins) l
  obtain ⟨h1, m1⟩ := rows_start (T := T) (cm := cm) l en sz
  obtain ⟨ρ1, h3, m3⟩ := h1.xof (rate := 136) (by decide) (by decide) k 64
  have k1 := k.mono ρ1
  obtain ⟨ρ2, h4, m4⟩ := ghosts_ok (tag := [114]) (xs := upTo P.k fun r => sub (atom ins.length (pkBytes P)) (32 + 320 * r) 320)
    (bs := upTo P.k fun r => ins[1 + P.l * P.k + r]!) h3
    (all_upTo fun _ => below_sub k1.below ..) (all_upTo fun _ => solid_sub) (forall_upTo fun j hj => ⟨[], by
      rw [bytes_sub, ← k1.eq rfl]; exact ts j hj, by simp only [List.map_cons, st j hj]; rfl⟩)
  refine ⟨[pk] ++ ρ1 ++ ρ2, ⟨by simpa only [List.append_assoc, verifierStart] using h4, ?_⟩, by
    simpa only [List.append_assoc] using ((k1.mono ρ2).eq rfl).symm, by simp⟩
  have len : (verifierStart T P cm ins.length).1.length = 1 + P.l * P.k + P.k := by
    simp [verifierStart, length_ghosts, entriesFrom, upTo]; omega
  rw [verifierCount] at n
  rw [len, take_upTo n, take_upTo (by omega), take_upTo (a := 0) (n := 1) (by omega)]
  simp only [← List.append_assoc ins, List.take_zero, List.nil_append, List.append_assoc (upTo 1 _)]
  exact ⟨by change Mt _ _ ins[0]!; rw [e0]; exact m3.mono _, ((m1.mono _).mono _).append m4⟩

end PQ.Dsa
