import MoulinHelped.Sealed.OnBytes.Tables.Plan
import MoulinHelped.Proof.ByteEncode
/-! # An input names one atom -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}
open MoulinHelped.Byte
set_option exponentiation.threshold 2100
/-- An input by its function, its key, its label and its parts. -/
inductive Spelt | h (w : String) (parts : List Bytes) | x (w : String) (parts : List Bytes) | p (key : Dig) (w : String) (parts : List Bytes)
def Spelt.fn : Spelt → Fun | h w l => hashIn w l | x w l => xofIn w l | p k w l => prfIn k w l
def spellings : List String := ["rid", "view", "sign", "private", "run", "echo", "view tag", "failed tag", "sealed draw", "sealed nonce", "sealed secret",
  "sealed seed", "key", "seed", "sealed tag hash", "view stream", "failed stream", "audit", "point", "deal", "show pad", "round pad", "field pad", "dither", "mask", "pad"]
def Short (l : List Bytes) : Prop := l.length < 2 ^ 64 ∧ ∀ p ∈ l, p.length < 2 ^ 64
def Spelt.Good : Spelt → Prop | h w l | x w l | p _ w l => w ∈ spellings ∧ Short l
theorem spellings_apart : (spellings.map label).Nodup ∧ ∀ w ∈ spellings, (label w).length < 64 := by decide +kernel
theorem encode_bound (l : List Bytes) (h : ∀ p ∈ l, p.length < 2 ^ 64) : (encode l).length ≤ l.length * 2 ^ 66 := by
  induction l with
  | nil => simp [encode_form]
  | cons p l ih =>
    have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
    have c : lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold lenBytes; omega
    rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length]; omega
theorem encode_short {l : List Bytes} (n : l.length ≤ 2 ^ 64) (h : ∀ p ∈ l, p.length < 2 ^ 64) : (encode l).length < 2 ^ 2037 :=
  (encode_bound l h).trans_lt ((Nat.mul_le_mul_right _ n).trans_lt (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
theorem label_eq {w w' : String} (a : w ∈ spellings) (b : w' ∈ spellings) (e : label w = label w') : w = w' :=
  List.inj_on_of_nodup_map spellings_apart.1 a b e
theorem Spelt.fn_inj {s s' : Spelt} (a : s.Good) (b : s'.Good) (e : s.fn = s'.fn) : s = s' := by
  cases s <;> cases s' <;> simp only [Spelt.fn, hashIn, xofIn, prfIn, Fun.hash.injEq, Fun.g.injEq, Fun.prf.injEq, reduceCtorEq] at e
  · have := encode_inj _ _ (encode_short (by have := a.2.1; simp only [List.length_cons]; omega) fun p m => (List.mem_cons.1 m).elim
      (fun u => u ▸ (spellings_apart.2 _ a.1).trans (by norm_num)) (a.2.2 p)) e
    obtain ⟨e₁, rfl⟩ := List.cons.inj this
    rw [label_eq a.1 b.1 e₁]
  · rw [label_eq a.1 b.1 e.1, encode_inj _ _ (encode_short a.2.1.le a.2.2) e.2]
  · rw [List.ofFn_injective e.1, label_eq a.1 b.1 e.2.1, encode_inj _ _ (encode_short a.2.1.le a.2.2) e.2.2]

variable (N : Setting G V)
def wideNum (j : Party G) : Bytes := le 2 (Fin.ofNat (2 ^ 16) (G.point j))
def Atom.spell : Atom G → Spelt
  | whole (.hash (.rid parts row)) => .h "rid" (parts ++ row.map List.ofFn)
  | whole (.hash (.view th common row)) => .h "view" [List.ofFn th, common, row.flatMap List.ofFn]
  | whole (.hash (.next th common)) => .h "view" [List.ofFn th, common.map (Fin.ofNat 256)]
  | whole (.hash (.opening th fast ts msg)) => .h "sign" [List.ofFn th, counted ts, msg, [if fast then 1 else 2]]
  | whole (.hash (.deposit rid y)) => .h "mask" [List.ofFn rid, y]
  | whole (.hash (.context v z)) => .h "mask" [List.ofFn v, z.facts, z.common]
  | whole (.hash (.part y)) => .x "private" [y]
  | whole (.keyed k (.run rid p)) => .p k "run" [List.ofFn rid, part p.1, part p.2]
  | whole (.keyed k (.echo a b th (.inl y))) => .p k "echo" [y.1, part a, part b, List.ofFn th, y.2]
  | whole (.keyed k (.mark l a b v)) => .p k l.tag [num a, num b, List.ofFn v]
  | whole (.draw hedge s) => .p hedge "sealed draw" [[.ofNat 256 (s.1 / 2 ^ 64), 0], le 8 (s.1 % 2 ^ 64), List.ofFn s.2]
  | whole (.nonce dr i p) => .p dr "sealed nonce" [N.key i, le 8 p]
  | whole (.secret dr i p) => .p dr "sealed secret" [N.key i, le 8 p]
  | whole (.seeds sv th i) => .p sv "sealed seed" [List.ofFn th, num i]
  | whole (.bindKey rk rid p) => .x "key" [List.ofFn rk, List.ofFn rid, num p.1, num p.2]
  | whole (.bindSeed seed nonce i c) => .x "seed" [List.ofFn seed, List.ofFn nonce, num i, le 2 c]
  | whole (.markHash v a b y) => .x "sealed tag hash" [List.ofFn v, num a, num b, List.ofFn y]
  | whole (.cover l sum v i) => .x l.stream [List.ofFn sum, List.ofFn v, num i]
  | whole (.audit rid word) => .x "audit" [List.ofFn rid, word]
  | stream rk a b (.point d) h => .x "point" [List.ofFn rk, wideNum a, wideNum b, text (if d then "kept" else "plain"), le 8 (modulus h)]
  | stream rk a b (.deal d) h => .x "deal" [List.ofFn rk, wideNum a, wideNum b, text (if d then "kept" else "plain"), le 8 (modulus h)]
  | stream rk a b (.opening n) _ => .x "show pad" [List.ofFn rk, wideNum a, wideNum b, le 2 n]
  | stream rk a b .rounding h => .x (if h then "field pad" else "round pad") [List.ofFn rk, wideNum a, wideNum b, le 2 0]
  | dither seed rid salt i c j => .x "dither" [List.ofFn seed, List.ofFn rid, List.ofFn salt, num i, le 2 c, le 2 j]
  | pad k v p h => .p k "pad" [List.ofFn v, part p.1, part p.2, le 8 (modulus h)]
  | _ => .h "" []
def Atom.Ok : Atom G → Prop
  | whole (.hash (.rid parts row)) => N.Names [] (parts ++ row.map List.ofFn) ∧ parts.getLast? = some (text "sealed")
  | whole (.hash (.view _ common row)) => N.Names [] [common, row.flatMap List.ofFn]
  | whole (.hash (.next _ common)) => N.Names [] [common.map (Fin.ofNat 256)] ∧ ∀ n ∈ common, n < 256
  | whole (.hash (.deposit _ y)) => N.Names [] [y]
  | whole (.hash (.context _ z)) => N.Names [] [z.facts, z.common] ∧ z.live = z.count
  | whole (.hash (.opening _ _ ts msg)) => N.Names [] [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256
  | whole (.hash (.part y)) => N.Names [] [y]
  | whole (.keyed _ (.run _ p)) | whole (.bindKey _ _ p) | pad _ _ p _ => N.Names [p.1, p.2]
  | whole (.keyed _ (.echo a b _ (.inl y))) => N.Names [a, b] [y.1, y.2]
  | whole (.keyed _ (.mark _ a b _)) | whole (.markHash _ a b _) => N.Names [a, b]
  | whole (.draw _ s) => s.1 < 2 ^ 72
  | whole (.nonce _ i p) | whole (.secret _ i p) => N.Names [i] ∧ p < 2 ^ 64
  | whole (.seeds _ _ i) | whole (.bindSeed _ _ i _) | whole (.cover _ _ _ i) | dither _ _ _ i _ _ => N.Names [i]
  | whole (.audit _ word) => N.Names [] [word]
  | stream _ a b (.point _) _ | stream _ a b (.deal _) _ | stream _ a b (.opening _) false | stream _ a b .rounding _ => N.Names [a, b]
  | _ => False
variable {N}
theorem ite_some {c : Prop} {_ : Decidable c} {x y : α} (e : (if c then some x else none) = some y) : c ∧ x = y := by
  split_ifs at e with u; exact ⟨u, Option.some.inj e⟩
theorem Atom.of_input {a : Atom G} {f} (e : a.input N = some f) : a.Ok N ∧ (a.spell N).fn = f := by
  rcases a with ((_ | _ | _ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨_, _, _, _ | _ | _ | _ | _, _ | _⟩ | _ | _
  all_goals first | exact ite_some e | cases e | (simp only [Atom.input] at e; split_ifs at e <;> cases e)
theorem counted_length (ts : List ℕ) : (counted ts).length = 1 + ts.length := by
  rw [counted, List.length_append, le_length]; congr 1
  induction ts with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, le_length, ih, List.length_cons, Nat.add_comm]
theorem key_length (i : Party G) : (N.key i).length ≤ 1568 := by rw [Setting.key, List.length_take]; exact min_le_left ..
theorem Atom.good {a : Atom G} (h : a.Ok N) : (a.spell N).Good := by
  have k := key_length (N := N)
  have t (d : Bool) : (text (if d then "kept" else "plain")).length ≤ 5 := by cases d <;> decide +kernel
  rcases a with ((_ | _ | _ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | ⟨_ | _, _, _, _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _, _ | _ | _ | _ | _, _ | _⟩ | _ | _
  case whole.hash.rid => exact ⟨by decide +kernel, h.1.2⟩
  all_goals first | exact h.elim | refine ⟨by decide +kernel, by simp, ?_⟩
  all_goals
    simp only [Atom.Ok, Setting.Names, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and] at h
    simp only [List.forall_mem_cons, List.length_ofFn, part, num, wideNum, le_length, counted_length, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      List.length_cons, List.length_nil]
    first | omega | exact ⟨(k _).trans_lt (by norm_num), by norm_num⟩ | exact ⟨by norm_num, by norm_num, by norm_num, (t _).trans_lt (by norm_num), by norm_num⟩
def Spelt.rank : Spelt → ℕ
  | h w l => if w = "view" ∧ l.length = 2 then 30 else if w = "mask" ∧ l.length = 2 then 31 else spellings.idxOf w
  | x w _ | p _ w _ => spellings.idxOf w
def Atom.rank : Atom G → ℕ
  | whole (.hash (.rid ..)) => 0 | whole (.hash (.view ..)) => 1 | whole (.hash (.next ..)) => 30 | whole (.hash (.opening ..)) => 2
  | whole (.hash (.part _)) => 3 | whole (.keyed _ (.run ..)) => 4 | whole (.keyed _ (.echo ..)) => 5
  | whole (.keyed _ (.mark .view ..)) => 6 | whole (.keyed _ (.mark .failed ..)) => 7 | whole (.draw ..) => 8 | whole (.nonce ..) => 9
  | whole (.secret ..) => 10 | whole (.seeds ..) => 11 | whole (.bindKey ..) => 12 | whole (.bindSeed ..) => 13 | whole (.markHash ..) => 14
  | whole (.cover .view ..) => 15 | whole (.cover .failed ..) => 16 | whole (.audit ..) => 17 | stream _ _ _ (.point _) _ => 18
  | stream _ _ _ (.deal _) _ => 19 | stream _ _ _ (.opening _) _ => 20 | stream _ _ _ .rounding false => 21 | stream _ _ _ .rounding true => 22
  | dither .. => 23 | whole (.hash (.deposit ..)) => 31 | whole (.hash (.context ..)) => 24 | pad .. => 25 | _ => 40
theorem Atom.rank_eq {a : Atom G} (h : a.Ok N) : (a.spell N).rank = a.rank := by
  rcases a with ((_ | _ | _ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | ⟨_ | _, _, _, _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _, _ | _ | _ | _ | _, _ | _⟩ | _ | _
  all_goals first | exact h.elim | (simp only [Atom.spell, Spelt.rank, Atom.rank, Label.tag, Label.stream, List.length_cons, List.length_nil]; first | decide +kernel | (simp; decide +kernel))
variable (hG : G.Ok)
include hG in
theorem point_inj {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (e : G.point a = G.point b) : a = b :=
  (hG.2 N.home).1.injOn ha hb e
include hG in
theorem part_inj {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (e : part a = part b) : a = b :=
  point_inj hG ha hb (le_inj (by have := (hG.1 a).2; omega) (by have := (hG.1 b).2; omega) e)
include hG in
theorem num_inj {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (e : num a = num b) : a = b :=
  point_inj hG ha hb (le_inj (by have := (hG.1 a).2; omega) (by have := (hG.1 b).2; omega) e)
include hG in
theorem wide_inj {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (e : wideNum a = wideNum b) : a = b := by
  have := le_inj (n := 2) (Fin.is_lt _) (Fin.is_lt _) e
  have := (hG.1 a).2; have := (hG.1 b).2
  simp only [Fin.val_ofNat] at *
  exact point_inj hG ha hb (by omega)
theorem fin_inj {n : ℕ} (hn : n ≤ 256 ^ 2) {a b : Fin n} (e : le 2 a = le 2 b) : a = b := Fin.ext (le_inj (a.2.trans_le hn) (b.2.trans_le hn) e)
theorem blocks_inj {n : ℕ} (hn : 0 < n) {l l' : List (Fin n → Fin 256)} (e : l.flatMap List.ofFn = l'.flatMap List.ofFn) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons b l' => have := congrArg List.length e; simp at this; omega
  | cons a l ih => cases l' with
    | nil => have := congrArg List.length e; simp at this; omega
    | cons b l' =>
      obtain ⟨e₁, e₂⟩ := List.append_inj (show List.ofFn a ++ _ = List.ofFn b ++ _ from e) (by simp)
      rw [List.ofFn_injective e₁, ih e₂]
theorem small_inj {l l' : List ℕ} (h : ∀ n ∈ l, n < 256) (h' : ∀ n ∈ l', n < 256) (e : l.map (Fin.ofNat 256) = l'.map (Fin.ofNat 256)) : l = l' := by
  have back (l : List ℕ) (h : ∀ n ∈ l, n < 256) : (l.map (Fin.ofNat 256)).map (·.val) = l := by
    rw [List.map_map]; exact (List.map_congr_left fun n m => Nat.mod_eq_of_lt (h n m)).trans (List.map_id _)
  rw [← back l h, e, back l' h']
theorem counted_inj {l l' : List ℕ} (h : ∀ n ∈ l, n < 256) (h' : ∀ n ∈ l', n < 256) (e : counted l = counted l') : l = l' := by
  have one (l : List ℕ) : l.flatMap (le 1) = l.map (Fin.ofNat 256) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; simp [le]
  refine small_inj h h' ?_
  rw [← one, ← one]; exact (List.append_inj e (by simp [le_length])).2
theorem rid_inj {p p' : List Bytes} {r r' : List Dig} (h : p.getLast? = some (text "sealed")) (h' : p'.getLast? = some (text "sealed"))
    (e : p ++ r.map List.ofFn = p' ++ r'.map List.ofFn) : p = p' ∧ r = r' := by
  have six : (text "sealed").length = 6 := by decide +kernel
  have no {p p' : List Bytes} {r : List Dig} {q z} (h' : p'.getLast? = some (text "sealed")) (a : p' = p ++ q) (b : r.map List.ofFn = q ++ z) : q = [] := by
    by_contra c
    have m : text "sealed" ∈ q := by
      rw [a, List.getLast?_append_of_ne_nil _ c] at h'; exact List.mem_of_getLast? h'
    obtain ⟨y, -, u⟩ := List.mem_map.1 (b ▸ List.mem_append_left z m)
    have := congrArg List.length u; simp [six] at this
  have : p = p' := by
    rcases List.append_eq_append_iff.1 e with ⟨q, a, b⟩ | ⟨q, a, b⟩
    · rw [a, no h' a b, List.append_nil]
    · rw [a, no h a b, List.append_nil]
  subst this
  exact ⟨rfl, List.map_injective_iff.2 List.ofFn_injective (List.append_cancel_left e)⟩
theorem source_inj {s s' : ℕ} (h : s < 2 ^ 72) (h' : s' < 2 ^ 72) (e : Fin.ofNat 256 (s / 2 ^ 64) = Fin.ofNat 256 (s' / 2 ^ 64))
    (e' : le 8 (s % 2 ^ 64) = le 8 (s' % 2 ^ 64)) : s = s' := by
  have a := congrArg Fin.val e; have b := le_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) e'
  simp only [Fin.val_ofNat] at a; omega
theorem kept_inj {d d' : Bool} (e : text (if d then "kept" else "plain") = text (if d' then "kept" else "plain")) : d = d' := by
  revert e; cases d <;> cases d' <;> decide +kernel
theorem modulus_inj {d d' : Bool} (e : le 8 (modulus d) = le 8 (modulus d')) : d = d' := by
  revert e; cases d <;> cases d' <;> decide +kernel
theorem kind_inj {d d' : Bool} (e : (if d then 1 else 2 : Fin 256) = if d' then 1 else 2) : d = d' := by
  revert e; cases d <;> cases d' <;> decide
theorem told_inj {a b : ℕ} {x y : Bytes} (h : a = Told.count ⟨a, x, y⟩) (h' : b = Told.count ⟨b, x, y⟩) : a = b := h.trans h'.symm
include hG in
theorem Atom.spell_inj (hN : N.Apart) {a a' : Atom G} (h : a.Ok N) (h' : a'.Ok N) (e : a.spell N = a'.spell N) : a = a' := by
  have hr : a.rank = a'.rank := by rw [← rank_eq h, e, rank_eq h']
  rcases a with ((_ | _ | _ | _ | _ | ⟨_, _, _, _⟩ | _) | ⟨_, _ | ⟨_, _, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _, _⟩ | _⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _, _ | _ | _ | _ | _, hh⟩ | _ | _
  all_goals try (first | exact h.elim | (cases hh <;> try exact h.elim))
  all_goals
    rcases a' with ((_ | _ | _ | _ | _ | ⟨_, _, _, _⟩ | _) | ⟨_, _ | ⟨_, _, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _, _⟩ | _⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _, _ | _ | _ | _ | _, _ | _⟩ | _ | _
    all_goals first | exact h'.elim | cases hr
  all_goals
    simp only [Atom.spell, Spelt.h.injEq, Spelt.x.injEq, Spelt.p.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    simp only [Atom.Ok, Setting.Names, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and] at h h'
    first | (obtain ⟨rfl, rfl⟩ := rid_inj h.2 h'.2 e; rfl) | (obtain ⟨rfl, rfl, rfl⟩ := e; obtain rfl := told_inj h.2 h'.2; rfl) | skip
  all_goals
    casesm* _ ∧ _
    subst_vars
    congr
  all_goals try (refine Prod.ext ?_ ?_)
  all_goals first
    | (refine part_inj (N := N) hG ?_ ?_ ?_ <;> assumption) | (refine num_inj (N := N) hG ?_ ?_ ?_ <;> assumption)
    | (refine wide_inj (N := N) hG ?_ ?_ ?_ <;> assumption) | (refine hN _ ?_ _ ?_ ?_ <;> assumption)
    | (refine fin_inj (by norm_num) ?_; assumption) | (refine blocks_inj (by norm_num) ?_; assumption)
    | (refine small_inj ?_ ?_ ?_ <;> assumption) | (refine counted_inj ?_ ?_ ?_ <;> assumption) | (refine source_inj ?_ ?_ ?_ ?_ <;> assumption)
    | (refine kept_inj ?_; assumption) | (refine kind_inj ?_; assumption) | (refine modulus_inj ?_; assumption) | (refine le_inj (n := 8) ?_ ?_ ?_ <;> assumption)
theorem oneToOne : OneToOne := fun _ _ _ hG hN _ _ _ e e' =>
  let ⟨a, b⟩ := Atom.of_input e; let ⟨a', b'⟩ := Atom.of_input e'
  Atom.spell_inj hG hN a a' (Spelt.fn_inj (Atom.good a) (Atom.good a') (b.trans b'.symm))
end MoulinHelped.Sealed.OnBytes
