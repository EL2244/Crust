import Graupel.Keygen.Links.Witness.BytesSpec
import Graupel.Keygen.Links.Proof.Encodes
import MoulinUnaided.Witness.EngineWireRun
import Fips204.Proof.Keccak
import Mathlib.Data.Nat.Digits.Lemmas
/-! # The specified digest as a writing: the proofs -/
noncomputable section
namespace Graupel.Keygen.Links.Bytes.Specified
open Classical Function Common
open Moulin.Engine (Setup)
open Fips204.Keccak (leftEncode leftEncode_form encodeString_form)

/-! ## The framing -/
def digits (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 256 x).reverse
theorem left_eq (x : ℕ) : leftEncode x = .ofNat 256 (digits x).length :: (digits x).map (.ofNat 256) := leftEncode_form x
theorem digits_length (x : ℕ) : (digits x).length = max (Nat.digits 256 x).length 1 := by
  unfold digits
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem digits_value (x : ℕ) : Nat.ofDigits 256 (((digits x).map (Fin.ofNat 256)).map Fin.val).reverse = x := by
  unfold digits
  split
  · rename_i h; subst h; simp
  · rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_congr_left (g := id), List.map_id, Nat.ofDigits_digits]
    intro d hd
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
theorem string_prefix {a b u v : Common.Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : Fips204.Keccak.encodeString a ++ u = Fips204.Keccak.encodeString b ++ v) : a = b ∧ u = v := by
  have short {x : ℕ} (hx : x < 2 ^ 61) : (digits (8 * x)).length < 256 := by
    have : (Nat.digits 256 (8 * x)).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by omega)
    rw [digits_length]; omega
  simp only [encodeString_form, left_eq, List.append_assoc, List.cons_append, List.cons.injEq] at h
  have e : (digits (8 * a.length)).length = (digits (8 * b.length)).length := by
    have := congrArg Fin.val h.1
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (short ha), Nat.mod_eq_of_lt (short hb)] at this
  obtain ⟨p, r⟩ := List.append_inj h.2 (by rw [List.length_map, List.length_map, e])
  have : 8 * a.length = 8 * b.length := by rw [← digits_value (8 * a.length), p, digits_value]
  exact List.append_inj r (by omega)
theorem string_inj {a b : Common.Bytes} (h : Fips204.Keccak.encodeString a = Fips204.Keccak.encodeString b) : a = b := by
  have rises {x y : ℕ} (l : x ≤ y) : (digits (8 * x)).length ≤ (digits (8 * y)).length := by
    rw [digits_length, digits_length]
    exact max_le_max_right _ (Nat.le_length_digits_le 256 _ _ (by omega))
  simp only [encodeString_form, left_eq] at h
  have len := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_map] at len
  refine (List.append_inj' h ?_).2
  rcases le_total a.length b.length with l | l <;> have := rises l <;> omega
theorem flat_inj : ∀ {l l' : List Common.Bytes}, (∀ a ∈ l, a.length < 2 ^ 61) → (∀ a ∈ l', a.length < 2 ^ 61) →
    l.flatMap Fips204.Keccak.encodeString = l'.flatMap Fips204.Keccak.encodeString → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by simp [encodeString_form, left_eq] at h
  | a :: l, [], _, _, h => by simp [encodeString_form, left_eq] at h
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h⟩ := string_prefix (h1 a (by simp)) (h2 b (by simp)) h
    rw [e, flat_inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]
theorem framed_eq {m m' : List Char} {l l' : List Common.Bytes} (a : m.length < 9) (b : m'.length < 9) (e : framed m l = framed m' l') :
    m.length = m'.length ∧ l.flatMap Fips204.Keccak.encodeString = l'.flatMap Fips204.Keccak.encodeString := by
  simp only [framed, List.flatMap_cons] at e
  obtain ⟨p, r⟩ := string_prefix (by simp [ascii]; omega) (by simp [ascii]; omega) e
  exact ⟨by simpa [ascii] using congrArg List.length p, r⟩

/-! ## Numbers and nonces -/
theorem bytes64_length (x : ℕ) : (bytes64 x).length = 64 := List.length_ofFn
theorem low_eq {x y : ℕ} : ∀ n, (∀ i < n, x / 256 ^ i % 256 = y / 256 ^ i % 256) → x % 256 ^ n = y % 256 ^ n
  | 0, _ => by simp [Nat.mod_one]
  | n + 1, h => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, low_eq n fun i l => h i (by omega), h n (by omega)]
theorem bytes64_inj {x y : ℕ} (a : x < 2 ^ 512) (b : y < 2 ^ 512) (e : bytes64 x = bytes64 y) : x = y := by
  have size : (256 : ℕ) ^ 64 = 2 ^ 512 := by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  have := low_eq (x := x) (y := y) 64 fun i l => congrArg Fin.val (congrFun (List.ofFn_injective e) ⟨i, l⟩)
  rwa [size, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
theorem nonce_inj {x y : ℕ ⊕ ℕ} (a : Small x) (b : Small y) (e : nonce x = nonce y) : x = y := by
  have below : (2 : ℕ) ^ 64 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  have small (z : ℕ ⊕ ℕ) (h : Small z) : z.elim id (2 ^ 64 + ·) < 2 ^ 512 := by
    rcases z with z | z
    exacts [lt_trans h below, h]
  have := bytes64_inj (small x a) (small y b) e
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg _ this
  · exact absurd (lt_of_eq_of_lt this.symm a) (not_lt.2 (Nat.le_add_right _ _))
  · exact absurd (lt_of_eq_of_lt this b) (not_lt.2 (Nat.le_add_right _ _))
  · exact congrArg _ (Nat.add_left_cancel this)
theorem listed_inj {N : ℕ} {ns ns' : Fin N → ℕ ⊕ ℕ} (a : ∀ j, Small (ns j)) (b : ∀ j, Small (ns' j))
    (e : List.ofFn (nonce ∘ ns) = List.ofFn (nonce ∘ ns')) : ns = ns' :=
  funext fun j => nonce_inj (a j) (b j) (congrFun (List.ofFn_injective e) j)
theorem task_short {N no : ℕ} (few : N ≤ 128) (ns : Fin N → ℕ ⊕ ℕ) : ∀ a ∈ task N no ++ List.ofFn (nonce ∘ ns), a.length < 2 ^ 61 := by
  intro a m
  rcases List.mem_append.1 m with m | m
  · simp only [task, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ascii, bytes64_length, List.length_flatMap]
    omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 m
    simp [nonce, bytes64_length]

theorem framing : Framing := by
  have sid (b : Common.Bytes) : string (.inl b) = Fips204.Keccak.encodeString (ascii (['m', 'o', 'u', 'l', 'i', 'n', '-', 'u', '/'] ++ ['s', 'i', 'd'])) ++ b := by
    simp [string, framed]
  have apart (b : Common.Bytes) (x) : string (.inl b) ≠ string (.inr x) := fun e => by
    rw [sid] at e
    simpa [ascii] using congrArg List.length (string_prefix (by simp [ascii]) (by simp [ascii]) e).1
  rintro (b | x) (b' | x') e
  · exact congrArg _ (List.append_cancel_left e)
  · exact (apart _ _ e).elim
  · exact (apart _ _ e.symm).elim
  · have := (framed_eq (by decide) (by decide) e).2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
    obtain ⟨p, r⟩ := string_prefix (by simp) (by simp) this
    exact congrArg _ (Prod.ext (List.ofFn_injective p) (string_inj r))

/-! ## The parts of replies -/
variable {G : Setup} (f : Format G) (gap : Prop)
def parts (c : Reply G) : List Common.Bytes := if Lists (nonces c) then [f.common c, (List.ofFn (nonce ∘ nonces c)).flatten] else f.later gap c
def Form (k : ℕ) (c : Reply G) : Prop := f.Shape k c ∧ (gap → (Opened c ↔ k = 21)) ∧ if k = 0 then Fit (nonces c) else ¬ Lists (nonces c)
def Forms : List (Reply G) → Prop | [] => True | c :: l => Form f gap l.length c ∧ Forms l
def count (k : ℕ) : ℕ := (if k = 0 ∨ gap ∧ k = 21 then 1 else 0) + 1
variable {f gap}
theorem parts_count {k c} (a : Form f gap k c) : (parts f gap c).length = count gap k := by
  have b := a.2.2
  unfold parts count
  by_cases h : k = 0
  · rw [if_pos h] at b; rw [if_pos b.1, if_pos (.inl h)]; rfl
  · rw [if_neg h] at b
    rw [if_neg b, Format.later]
    by_cases g : gap ∧ Opened c
    · rw [if_pos g, if_pos (.inr ⟨g.1, (a.2.1 g.1).1 g.2⟩)]; rfl
    · rw [if_neg g, if_neg fun u => u.elim h fun u => g ⟨u.1, (a.2.1 u.1).2 u.2⟩]; rfl
theorem parts_reply {k c c'} (a : Form f gap k c) (b : Form f gap k c') (e : parts f gap c = parts f gap c') : c = c' := by
  have p := a.2.2; have r := b.2.2
  unfold parts at e
  by_cases h : k = 0
  · rw [if_pos h] at p r
    rw [if_pos p.1, if_pos r.1, List.cons.injEq, List.cons.injEq] at e
    refine f.fixes k c c' a.1 b.1 (fun _ => listed_inj p.2 r.2 (List.eq_iff_flatten_eq.2 ⟨e.2.1, ?_⟩)) e.1
    simp [List.map_ofFn, comp_def, nonce, bytes64_length]
  · rw [if_neg h] at p r
    rw [if_neg p, if_neg r] at e
    exact f.fixes k c c' a.1 b.1 (fun u => (h u).elim) (List.cons.inj e).1
theorem parts_length : ∀ l, Forms f gap l → (l.flatMap (parts f gap)).length = ∑ k ∈ Finset.range l.length, count gap k
  | [], _ => rfl
  | c :: l, a => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Finset.sum_range_succ, parts_count a.1, parts_length l a.2, add_comm]
theorem parts_fix (l l' : List (Reply G)) (a : Forms f gap l) (b : Forms f gap l') (e : l.flatMap (parts f gap) = l'.flatMap (parts f gap)) :
    l = l' := by
  have rises : StrictMono fun n => ∑ k ∈ Finset.range n, count gap k :=
    strictMono_nat_of_lt_succ fun n => by rw [Finset.sum_range_succ]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have len : l.length = l'.length := rises.injective ((parts_length l a).symm.trans (e ▸ parts_length l' b))
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.1 len.symm).symm
  | cons c l ih => cases l' with
    | nil => cases len
    | cons c' l' =>
      have len' : l.length = l'.length := Nat.succ_injective len
      have b' : Form f gap l.length c' := len' ▸ b.1
      obtain ⟨head, tail⟩ := List.append_inj e ((parts_count a.1).trans (parts_count b').symm)
      rw [parts_reply a.1 b' head, ih l' a.2 b.2 tail len']
theorem kept_forms {ns} (fit : Fit ns) : ∀ l, l ≠ [] → f.Kept gap ns l →
    Forms f gap l ∧ l.flatMap (parts f gap) = l.flatMap (f.later gap) ++ [(List.ofFn (nonce ∘ ns)).flatten]
  | c :: l, _, ⟨shape, own, place, rest⟩ => by
    by_cases e : l = []
    · subst e
      rw [if_pos rfl] at own
      subst own
      have one : f.later gap c = [f.common c] := by rw [Format.later, if_neg fun g => absurd ((place g.1).1 g.2) (by simp)]
      exact ⟨⟨⟨shape, place, (if_pos rfl).mpr fit⟩, trivial⟩, by simp [parts, if_pos fit.1, one]⟩
    · rw [if_neg e] at own
      obtain ⟨formed, same⟩ := kept_forms fit l e rest
      exact ⟨⟨⟨shape, place, (if_neg (mt List.length_eq_zero_iff.1 e)).mpr own⟩, formed⟩,
        by rw [List.flatMap_cons, List.flatMap_cons, same, parts, if_neg own, List.append_assoc]⟩

/-! ## The writing -/
variable (f gap) {S : Type} (cited : S → ℕ) (listed : S → Fin G.n → ℕ ⊕ ℕ) (Ok : S → Prop) (few : G.n ≤ 128)
  (fixed : ∀ s s', Ok s → Ok s' → cited s = cited s' → listed s = listed s' → s = s') (H : Common.Bytes → Digest)
include few fixed in
def writing : Writing S (Reply G) Common.Bytes where
  bytes x := (named (cited x.1) (listed x.1), x.2.flatMap (parts f gap))
  Formed x := (Ok x.1 ∧ cited x.1 < 2 ^ 512 ∧ ∀ j, Small (listed x.1 j)) ∧ Forms f gap x.2
  fixes x x' a b e := by
    obtain ⟨p, r⟩ := List.append_inj (flat_inj (task_short few _) (task_short few _) (congrArg Prod.fst e)) rfl
    simp only [task, List.cons.injEq, true_and, and_true] at p
    exact Prod.ext (fixed _ _ a.1.1 b.1.1 (bytes64_inj a.1.2.1 b.1.2.1 p) (listed_inj a.1.2.2 b.1.2.2 r))
      (parts_fix _ _ a.2 b.2 (congrArg Prod.snd e))
/-- One call of H for a name, and one for each part of a reply. -/
def hash : S ⊕ Digest × Reply G → Digest
  | .inl s => H (string (.inl (named (cited s) (listed s)))) | .inr (d, c) => (parts f gap c).foldr (view H) d
theorem chain_view (b : Common.Bytes) : ∀ l, Channels.chain (H ∘ string) b l = l.foldr (view H) (H (string (.inl b)))
  | [] => rfl
  | p :: l => by rw [Channels.chain, chain_view b l]; rfl
theorem chain_parts (s : S) : ∀ l, Channels.chain (hash f gap cited listed H) s l =
    (l.flatMap (parts f gap)).foldr (view H) (H (string (.inl (named (cited s) (listed s)))))
  | [] => rfl
  | c :: l => by rw [Channels.chain, chain_parts s l, hash, List.flatMap_cons, List.foldr_append]
theorem takes : (writing f gap cited listed Ok few fixed).Takes (hash f gap cited listed H) (H ∘ string) := fun x _ =>
  (chain_parts f gap cited listed H x.1 x.2).trans (chain_view H _ _).symm
theorem reads (s : S) (ok : Ok s) (no : cited s < 2 ^ 512) (fit : Fit (listed s)) :
    Reads f gap (writing f gap cited listed Ok few fixed) (hash f gap cited listed H) H s (cited s) (listed s) := by
  have name : H (string (.inl (named (cited s) (listed s)))) = sid H (cited s) (listed s) := by simp [string, named, sid, framed]
  refine ⟨⟨⟨ok, no, fit.2⟩, trivial⟩, rfl, name, fun l ne kept => ?_⟩
  obtain ⟨formed, same⟩ := kept_forms fit l ne kept
  exact ⟨⟨⟨ok, no, fit.2⟩, formed⟩, congrArg (Prod.mk _) same, by rw [chain_parts, same, name, List.foldr_append]; rfl⟩

theorem meets : Meets := fun T N C R J₀ f H home K few => by
  let h := hash f False (S := J₀.late.Name) (cited ·.1) (·.2) H
  let J : Joint (Program.setup T N C R) :=
    { J₀ with hash := Sum.elim (fun y => J₀.bytes.symm (h (y.map id (Prod.map J₀.bytes id)))) fun r => J₀.hash (.inr r) }
  have same : J.late.hash = h := funext fun y => by rcases y with s | ⟨d, c⟩ <;> simp [J, Joint.later]
  refine ⟨J, writing f False (S := J₀.late.Name) (cited ·.1) (·.2) (fun s => ∃ no, s.1 = ⟨.batch Finset.univ home no K⟩) few
    fun s s' a b c d => Prod.ext (by
      obtain ⟨no, a⟩ := a; obtain ⟨no', b⟩ := b
      rw [a, b] at c ⊢
      exact congrArg (fun x => (⟨.batch Finset.univ home x K⟩ : Moulin.Engine.Task _)) c) d, rfl, ?_, fun no small =>
    ⟨⟨⟨Exists.intro no rfl, small, fun _ => Nat.pow_lt_pow_right (a := 2) (by decide) (by decide : 64 < 512)⟩, trivial⟩, fun ns fit => ?_⟩⟩ <;>
    rw [same]
  exacts [takes f False _ _ _ few _ H,
    reads f False _ _ _ few _ H ((⟨.batch Finset.univ home no K⟩, ns) : J₀.late.Name) (Exists.intro no rfl) small fit]
theorem kept : Kept := fun G => by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (Reply G)
  refine ⟨⟨fun c => List.replicate (n (if Lists (nonces c) then c.map (fun r => { r with nonces := fun _ => .inr 0 }) id else c)) 0,
    fun k c => k = 0 ↔ Lists (nonces c), fun k c c' a b e u => ?_⟩, fun _ _ => id⟩
  have := hn (by simpa using congrArg List.length u)
  by_cases h : k = 0
  · rw [if_pos (a.1 h), if_pos (b.1 h)] at this
    have e := e h
    clear a b u
    rcases c with ⟨b, x, a, h⟩ | c <;> rcases c' with ⟨b', x', a', h'⟩ | c' <;> simp_all [nonces]
  · rwa [if_neg (mt a.2 h), if_neg (mt b.2 h)] at this
theorem control : Control := by
  refine ⟨fun H x x' common inj => ?_, .inl (2 ^ 64), .inr 0, nofun, rfl⟩
  have := Fintype.card_le_of_injective _ (Injective.of_comp (f := (linked · common)) inj)
  have pos : 0 < Fintype.card Digest := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_bool] at this
  omega
end Graupel.Keygen.Links.Bytes.Specified
