import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresPlan
import MoulinHelped.Sealed.OnBytes.Witness.RunTable
import MoulinHelped.Witness.Bytes.RunTableWide
/-! # The table of the runs that store and sign -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Run (streamOf streamOf_draw side)
open MoulinHelped.OnBytes.Witness (tbWide tw_gauss)
open MoulinHelped.Sealed.OnBytes.Run (still still_zero lane nth_nil bytes_zero nth_back side_back eval_mapM)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac)

theorem wide_zero : wideOf (fun _ => tbWide) = 0 := by
  funext k
  have (n : Fin 1301) : drawGa (nth fun _ : Fin 4 => tbWide) (13, 0) n = 0 := by
    simp only [drawGa]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have a := (List.mem_zipIdx hx).2.1
    have b : (Moulin.Sampler.weights 13 0).length ≤ 2 ^ 10 := by simp [Moulin.Sampler.weights]
    have : n / 4 * (Moulin.Sampler.weights 13 0).length ≤ 2 ^ 9 * 2 ^ 10 := Nat.mul_le_mul (by omega) b
    rw [show nth (fun _ : Fin 4 => tbWide) (n % 4) = tbWide from dif_pos (Nat.mod_lt _ (by norm_num)), tw_gauss _ (by omega), mul_zero]
  simp only [wideOf, this]
  unfold nth; split_ifs <;> exact Int.cast_zero

abbrev pk : Sit → Bytes := RealKem.publicKeys kem seed
abbrev N₀ : Setting Tri Unit := site.setting pk
theorem key_of (c : Sit) : N₀.key c = pk c := by
  have len (j : Sit) : (pk j).length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have cut (A B : Bytes) (e : site.bytes pk = A ++ (pk c ++ B)) (n : A.length = 4 + 1568 * (Tri.point c - 1)) : N₀.key c = pk c := by
    show ((site.bytes pk).drop (4 + 1568 * (Tri.point c - 1))).take 1568 = _
    rw [e, List.drop_left' n, List.take_left' (len c)]
  have all : site.bytes pk = [2, 3, 72, 1] ++ (pk s0 ++ (pk s1 ++ (pk s2 ++ zeros 96))) := by
    rw [Site.bytes, show site.home = 0 from rfl, trio_on0, sorted]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
  rcases sit c with rfl | rfl | rfl
  · exact cut [2, 3, 72, 1] _ all rfl
  · exact cut ([2, 3, 72, 1] ++ pk s0) _ (all.trans (by simp only [List.append_assoc]; rfl)) (by rw [List.length_append, len]; rfl)
  · exact cut ([2, 3, 72, 1] ++ pk s0 ++ pk s1) _ (all.trans (by simp only [List.append_assoc]; rfl)) (by rw [List.length_append, List.length_append, len, len]; rfl)
theorem apart : N₀.Apart := fun a _ b _ e => by
  rw [key_of, key_of] at e
  have := congrArg (fun y : Bytes => (y.getD 0 0).val) e; have u : a.val < 3 := a.2; have v : b.val < 3 := b.2
  have z (c : Sit) : (pk c).getD 0 0 = .ofNat 256 c := by
    show (List.ofFn (seed c) ++ _).getD 0 0 = _
    rw [List.ofFn_succ]; rfl
  simp only [z, Fin.val_ofNat] at this; exact Fin.ext (by omega)

/-! ## The table -/
/-- The bytes of a point that one call answers. -/
def wholeOf : Point Tri → ℕ → Fin 256 | .hash x => nth (hashed x) | .keyed _ (.run rid _) => nth rid | _ => 0
/-- The bytes at the input of an atom. -/
def wordOf : OnBytes.Atom Tri → ℕ → Fin 256
  | .whole x => wholeOf x | .stream k a b u q => nth (streamOf q ((if k = one then T' else T) a b u)) | .dither _ _ _ i _ j => nth (still i j)
  | .pad _ v p q => nth (streamOf q (if v = one then lane p else T p.1 p.2 .online))
def restOf : Fun → ℕ → Fin 256 | .g w _ => if w = label "draw" then nth tbWide else 0 | _ => 0
def funs (f : Fun) : f.Ans := ofBytes f (if e : ∃ a : OnBytes.Atom Tri, a.input N₀ = some f then wordOf T T' e.choose else restOf f)
def spares : (x : Point Tri) → x.Ans | .streams k a b => (if k = one then T' else T) a b | x => x.cut (wholeOf x)
abbrev tbl := tableAt (G := Tri) g (funs T T') (spares T T') m
abbrev low : (z : OnBytes.Octet Tri) → OnBytes.Octet.Ans Tri z := fun z => tbl g T T' m (.inl z)
/-- The oracles of the process at the table. -/
def ω (z : Oracle Tri) : Oracle.Ans Tri z := eval (tbl g T T' m) (site.oracle pk (zeros 64) z)
def γ (z : OnBytes.Oracle Tri) : OnBytes.Oracle.Ans Tri z := eval (low g T T' m) (N₀.oracle z)
variable {g T T' m}
theorem eval_lifted (p : OnBytes.Octets Tri α) : eval (tbl g T T' m) (lifted p) = eval (low g T T' m) p := eval_via ..
theorem ω_low (z) : ω g T T' m (.inl z) = γ g T T' m z := eval_lifted _
theorem fn_at {a : OnBytes.Atom Tri} {f} (e : a.input N₀ = some f) : funs T T' f = ofBytes f (wordOf T T' a) := by
  have c : ∃ a : OnBytes.Atom Tri, a.input N₀ = some f := ⟨a, e⟩
  rw [funs, dif_pos c, oneToOne _ _ N₀ trio_ok apart _ _ _ c.choose_spec e]
theorem fn_rest {f : Fun} (h : ∀ s : OnBytes.Spelt, s.Good → s.fn ≠ f) : funs T T' f = ofBytes f (restOf f) := by
  rw [funs, dif_neg fun ⟨a, e⟩ => let ⟨u, v⟩ := OnBytes.Atom.of_input e; h _ (OnBytes.Atom.good u) v]
theorem rest_xof {w : String} (h : label w ∉ spellings.map label) (l) : funs T T' (xofIn w l) = ofBytes _ (restOf (xofIn w l)) := fn_rest fun s u e => by
  cases s with
  | x => exact h (List.mem_map.2 ⟨_, u.1, (Fun.g.inj e).1⟩)
  | _ => cases e
theorem rest_prf {w : String} (h : label w ∉ spellings.map label) (k y) : funs T T' (.prf k (label w) y) = ofBytes _ 0 := fn_rest fun s u e => by
  cases s with
  | p => exact h (List.mem_map.2 ⟨_, u.1, (Fun.prf.inj e).2.1⟩)
  | _ => cases e
/-- A hash under another label is 0. -/
theorem hash_other {w : String} (h : ∀ w' ∈ ["rid", "view", "sign", "mask"], ¬ encode [label w] <+: encode [label w'] ∧ ¬ encode [label w'] <+: encode [label w]) (l) :
    funs T T' (hashIn w l) = (0 : Dig) := by
  have no {w' l'} (u : w' ∈ ["rid", "view", "sign", "mask"]) (e : hashIn w' l' = hashIn w l) : False := by
    have e : encode ([label w'] ++ l') = encode ([label w] ++ l) := Fun.hash.inj e
    exact (List.prefix_or_prefix_of_prefix (l₃ := encode ([label w] ++ l)) ⟨encode l, (List.flatMap_append ..).symm⟩ (e ▸ ⟨encode l', (List.flatMap_append ..).symm⟩)).elim (h _ u).1 (h _ u).2
  refine (congrArg (ofBytes _) (dif_neg fun ⟨a, e⟩ => ?_)).trans rfl
  obtain ⟨u, v⟩ := OnBytes.Atom.of_input e
  rcases a with ((_ | _ | _ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨_, _, _, _ | _ | _ | _ | _, _ | _⟩ | _ | _
  all_goals first | exact u.elim | exact no (by simp) v | cases v
theorem names (l : List Sit) : N₀.Names l := ⟨fun j _ => by rw [show N₀.home = 0 from rfl, trio_on0]; exact mem_univ j, by simp, by simp⟩
theorem named {x : Point Tri} {f} (e : N₀.input x = some f) : eval (low g T T' m) ((N₀.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) =
    x.cut (bytesOf f (ofBytes f (wholeOf x))) := by
  rw [e]
  show x.cut (bytesOf f (funs T T' f)) = _
  rw [fn_at (a := .whole x) e]; rfl
theorem named_zero {x : Point Tri} {f} (e : N₀.input x = some f) (z : wholeOf x = 0) :
    eval (low g T T' m) ((N₀.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut 0 := by rw [named e, z, bytes_zero]
theorem back (f : Fun) (y : Dig) (k : Fin 64) : bytesOf f (ofBytes f (nth y)) k = y k := by
  cases f <;> exact (dif_pos (by have := k.2; omega)).trans (dif_pos k.2)
theorem valued : Valued (γ g T T' m) g T T' := by
  refine ⟨fun _ => rfl, fun x => ?_, fun d i p u => named_zero (x := .nonce d i p) (if_pos ⟨names _, u⟩) rfl, fun k l a b v => named_zero (x := .keyed k (.mark l a b v)) (if_pos (names _)) rfl,
    fun k a b v x y hx hy => ?_, fun r w => ?_, fun l s v i => named_zero (x := .cover l s v i) (if_pos (names _)) rfl,
    fun k rid p => (named (x := .keyed k (.run rid p)) (if_pos (names _))).trans (funext (back (prfIn k "run" _) rid)), fun k a b => ?_, fun x y z i c => ?_,
    fun v a b y => named_zero (x := .markHash v a b y) (if_pos (names _)) rfl, fun k v p => ?_⟩
  · show eval _ ((N₀.input (.hash x)).elim _ _) = _
    rcases e : N₀.input (.hash x) with _ | f
    · exact funext fun k => dif_pos k.2
    · rw [← e]; exact (named e).trans (funext (back f _))
  · refine named_zero (x := .keyed k (.echo a b v (.inl (x, y)))) (if_pos ⟨(names _).1, by simp, fun p u => ?_⟩) rfl
    rcases List.mem_cons.1 u with rfl | u
    · exact hx
    · rw [List.mem_singleton.1 u]; exact hy
  · show eval _ ((N₀.input (.audit r w)).elim _ _) = _
    rcases e : N₀.input (.audit r w) with _ | f
    · rfl
    · rw [← e]; exact named_zero e rfl
  · generalize hU : (if k = one then T' else T) = U
    have one' (u : Use) (q : Bool) : eval (low g T T' m) ((streamIn k a b u q).elim (pure none) fun f =>
        (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f y k) (modulus q) n) <$> fn f : OnBytes.Octets Tri (Option Drawn)) =
        (streamIn k a b u q).map fun _ n => side q (U a b u n) := by
      rcases e : streamIn k a b u q with _ | f
      · rfl
      · refine (eval_map ..).trans (congrArg some (funext fun n => ?_))
        have s : (fun k : Fin (2 ^ 25) => bytesOf f (funs T T' f) k) = streamOf q (U a b u) := by
          rw [fn_at (a := .stream k a b u q) ((if_pos (names _)).trans e), ← hU]
          obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact nth_back _
        exact (congrArg (Stream.draw · (modulus q) n) s).trans (streamOf_draw q _ n)
    show eval _ (N₀.value (.streams k a b)) = _
    rw [Setting.value, if_pos (names _), eval_bind]
    dsimp only
    rw [eval_bind, eval_mapM, eval_pure]
    funext u n
    have hu : u ∈ uses := by simp [uses]
    simp only [seq_eq_bind_map, eval_bind, eval_map, one']
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
    have sp : eval (low g T T' m) (spare (.streams k a b)) = U a b := hU ▸ rfl
    rw [sp]
    refine Prod.ext ?_ ?_
    · cases streamIn k a b u false
      exacts [rfl, (side_back _).1]
    · cases streamIn k a b u true
      exacts [rfl, (side_back _).2]
  · show ditherAt i (eval _ (N₀.value (.dither x y z i c))) = 0
    rw [Setting.value, if_pos (names _), ← still_zero i]
    refine congrArg _ ((eval_each _ (α := Stream) _).trans (funext fun j => ?_))
    show funs T T' (ditherIn x y z i c j) = _
    rw [fn_at (a := .dither x y z i c j) (if_pos (names _))]
    exact funext fun k => dif_pos k.2
  · generalize hU : (if v = one then lane p else T p.1 p.2 .online) = U
    have one' (q : Bool) : funs T T' (padIn k v p q) = streamOf q U := by
      rw [fn_at (a := .pad k v p q) (if_pos (names _)), ← hU]
      exact funext fun k => dif_pos k.2
    show eval _ (N₀.value (.keyed k (.pad v p))) = _
    rw [Setting.value, if_pos (names _), eval_bind, eval_bind, eval_pure]
    funext n
    show (((Stream.draw (funs T T' (padIn k v p false)) (modulus false) n : ℕ) : Moulin.Fp), ((Stream.draw (funs T T' (padIn k v p true)) (modulus true) n : ℕ) : Fq)) = _
    rw [one', one', streamOf_draw, streamOf_draw]
    exact Prod.ext (side_back _).1 (side_back _).2
theorem ω_wide (k) : ω g T T' m (.inr (.wide k)) = fun _ => tbWide := by
  refine (eval_lifted _).trans ((eval_each ..).trans (funext fun j => ?_))
  show funs T T' (xofIn "draw" _) = _
  rw [rest_xof (by decide +kernel)]
  funext n
  show (if label "draw" = label "draw" then nth tbWide else 0 : ℕ → Fin 256) n = _
  rw [if_pos rfl]; exact dif_pos n.2
theorem more_zero {x : More Tri} {c : Prop} [Decidable c] {f : Fun} (h : funs T T' f = ofBytes f 0) :
    eval (tbl g T T' m) ((if c then some f else none).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f) : Octets Tri x.Ans) = x.cut 0 := by
  split_ifs
  · exact (eval_lifted _).trans ((eval_map ..).trans (congrArg x.cut ((congrArg (bytesOf f) h).trans (bytes_zero f))))
  · rfl
theorem ω_half (k a b h) : ω g T T' m (.inr (.half k a b h)) = (0 : Dig) := more_zero (x := .half k a b h) (rest_prf (by decide +kernel) _ _)
theorem ω_coins (k t a b) : ω g T T' m (.inr (.coins k t a b)) = (0 : Short) := more_zero (x := .coins k t a b) (rest_prf (by decide +kernel) _ _)
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
