import MoulinHelped.Sealed.OnBytes.Witness.RunPlan
import MoulinHelped.Sealed.OnBytes.Tables.Atoms
import MoulinHelped.Sealed.OnBytes.Proof.Eight
import MoulinHelped.Witness.OnBytes.MachTableDraw
import Moulin.Proof.Chain.WitLive
/-! # The run on bytes: the table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority
open MoulinHelped.ByteMove.Two (Tri Sit tb)
open MoulinHelped.ByteMove.Run (streamOf streamOf_draw side)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable (N : Setting Tri Unit) (h : Oracles) (T : Table Tri)

/-- Eight streams that give the dither 0. -/
def still (i : Sit) : Eight := (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose
theorem still_zero (i : Sit) : ditherAt i (still i) = 0 := (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose_spec
/-- The bytes at the input of an atom. -/
def wordOf : Atom Tri → ℕ → Fin 256
  | .whole _ => 0 | .stream _ a b u q => nth (streamOf q (T a b u)) | .dither _ _ _ i _ j => nth (still i j)
  | .pad _ _ p q => nth (streamOf q (lane p))
def fnAt (f : Fun) : f.Ans := ofBytes f (if e : ∃ a : Atom Tri, a.input N = some f then wordOf T e.choose else 0)
def spareAt : (x : Point Tri) → x.Ans | .streams _ a b => T a b | x => x.cut 0
def tableAt : (z : Octet Tri) → Octet.Ans Tri z | .inl z => h z | .inr (.inl f) => fnAt N T f | .inr (.inr x) => spareAt T x
variable {N h T}
theorem fn_at (hN : N.Apart) {a : Atom Tri} {f} (e : a.input N = some f) : fnAt N T f = ofBytes f (wordOf T a) := by
  have c : ∃ a : Atom Tri, a.input N = some f := ⟨a, e⟩
  rw [fnAt, dif_pos c, oneToOne _ _ N MoulinHelped.ByteMove.Two.trio_ok hN _ _ _ c.choose_spec e]
theorem nth_nil {n : ℕ} (k : ℕ) : nth (fun _ : Fin n => (0 : Fin 256)) k = 0 := by unfold nth; split <;> rfl
theorem bytes_zero (f : Fun) : bytesOf f (ofBytes f 0) = 0 := by cases f <;> exact funext nth_nil
theorem nth_back {n : ℕ} (s : Fin n → Fin 256) : (fun k : Fin n => nth (fun k : Fin n => nth s k) k) = s :=
  funext fun k => (dif_pos k.2).trans (dif_pos k.2)
theorem fn_hash (y : Bytes) : fnAt N T (.hash y) = (0 : Dig) := by
  unfold fnAt
  split
  · rename_i c
    have e := c.choose_spec
    generalize c.choose = a at e
    cases a with
    | whole x => rfl
    | stream rk a b u q =>
      simp only [Atom.input] at e
      split at e
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
      · cases e
    | dither => simp only [Atom.input] at e; split at e <;> cases e
    | pad => simp only [Atom.input] at e; split at e <;> cases e
  · rfl
theorem list_mapM {Z α β : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (l : List α) : eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, eval_bind, eval_bind, ih]; rfl
theorem side_back (a : Twin) : ((side false a : ℕ) : Moulin.Fp) = a.1 ∧ ((side true a : ℕ) : Fq) = a.2 :=
  ⟨ZMod.natCast_zmod_val (n := Moulin.P) a.1, ZMod.natCast_zmod_val (n := q) a.2⟩

theorem tabled : Tabled := fun N h T home hN => ⟨tableAt N h T, fun o al => by
  have fo (f : Fun) : o (.inr (.inl f)) = fnAt N T f := al.2.1 f
  have names (l : List Sit) : N.Names l := ⟨fun j _ => by rw [home, MoulinHelped.ByteMove.Two.trio_on0]; exact mem_univ j, by simp, by simp⟩
  have named {x : Point Tri} {f} (e : N.input x = some f) :
      eval o ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut 0 := by
    rw [e]
    show x.cut (bytesOf f (o (.inr (.inl f)))) = _
    rw [fo, fn_at hN (a := .whole x) e]
    exact congrArg x.cut (bytes_zero f)
  have whole (x : Point Tri) (s : o (.inr (.inr x)) = x.cut 0) :
      eval o ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut 0 := by
    rcases e : N.input x with _ | f
    · exact s
    · rw [← e]; exact named e
  refine ⟨al.1, fun y => (fo _).trans (fn_hash y), al.1, fun x => whole (.hash x) (al.2.2.1 x),
    fun d i p u => named (x := .nonce d i p) (if_pos ⟨names _, u⟩), fun k l a b v => named (x := .keyed k (.mark l a b v)) (if_pos (names _)), fun k a b v x y hx hy => ?_,
    fun r w => whole (.audit r w) (al.2.2.2.1 r w), fun l s v i => named (x := .cover l s v i) (if_pos (names _)), fun k a b => ?_, fun x y z i c => ?_,
    fun v a b y => named (x := .markHash v a b y) (if_pos (names _)), fun k v p => ?_⟩
  · refine named (x := .keyed k (.echo a b v (.inl (x, y)))) (if_pos ⟨(names _).1, by simp, fun p m => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    · exact hx
    · rw [List.mem_singleton.1 m]; exact hy
  · have one (u : Use) (q : Bool) : ∀ d ∈ eval o ((streamIn k a b u q).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus q) n) <$> fn f : Octets Tri (Option Drawn)), ∀ n, d n = side q (T a b u n) := by
      rcases e : streamIn k a b u q with _ | f
      · nofun
      · intro d hd n
        have hd : d = fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f (o (.inr (.inl f))) k) (modulus q) n := (Option.some.inj hd).symm
        have s : (fun k : Fin (2 ^ 25) => bytesOf f (o (.inr (.inl f))) k) = streamOf q (T a b u) := by
          rw [fo, fn_at hN (a := .stream k a b u q) ((if_pos (names _)).trans e)]
          obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact nth_back _
        rw [hd, s]
        exact streamOf_draw q _ n
    show eval o (N.value (.streams k a b)) = _
    rw [Setting.value, if_pos (names _), eval_bind, eval_bind, list_mapM, eval_pure]
    funext u n
    have hu : u ∈ uses := by simp [uses]
    obtain ⟨w₁, w₂⟩ := al.2.2.2.2 k a b u n
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf, seq_eq_bind_map, eval_bind, eval_map, eval_map]
    have gap (q : Bool) : eval o ((streamIn k a b u q).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus q) n) <$> fn f : Octets Tri (Option Drawn)) = none → streamIn k a b u q = none := by
      rcases streamIn k a b u q with _ | f
      exacts [fun _ => rfl, nofun]
    have a1 := one u false
    have a2 := one u true
    have g1 := gap false
    have g2 := gap true
    generalize Hop.eval o ((streamIn k a b u false).elim _ _) = y₁ at a1 g1 ⊢
    generalize Hop.eval o ((streamIn k a b u true).elim _ _) = y₂ at a2 g2 ⊢
    refine Prod.ext ?_ ?_
    · rcases y₁ with _ | d
      · exact w₁ (g1 rfl)
      · exact (congrArg Nat.cast (a1 d rfl n)).trans (side_back (T a b u n)).1
    · rcases y₂ with _ | d
      · exact w₂ (g2 rfl)
      · exact (congrArg Nat.cast (a2 d rfl n)).trans (side_back (T a b u n)).2
  · show ditherAt i (eval o (N.value (.dither x y z i c))) = 0
    rw [Setting.value, if_pos (names _), ← still_zero i]
    refine congrArg _ ((eval_each o (α := Stream) _).trans (funext fun j => ?_))
    show o (.inr (.inl (ditherIn x y z i c j))) = _
    rw [fo, fn_at hN (a := .dither x y z i c j) (if_pos (names _))]
    exact funext fun k => dif_pos k.2
  · have one (q : Bool) : o (.inr (.inl (padIn k v p q))) = streamOf q (lane p) := by
      rw [fo, fn_at hN (a := .pad k v p q) (if_pos (names _))]
      exact funext fun k => dif_pos k.2
    show eval o (N.value (.keyed k (.pad v p))) = _
    rw [Setting.value, if_pos (names _), eval_bind, eval_bind, eval_pure]
    funext n
    show (((Stream.draw (o (.inr (.inl (padIn k v p false)))) (modulus false) n : ℕ) : Moulin.Fp), ((Stream.draw (o (.inr (.inl (padIn k v p true)))) (modulus true) n : ℕ) : Fq)) = _
    rw [one, one, streamOf_draw, streamOf_draw]
    exact Prod.ext (side_back _).1 (side_back _).2⟩
end MoulinHelped.Sealed.OnBytes.Run
