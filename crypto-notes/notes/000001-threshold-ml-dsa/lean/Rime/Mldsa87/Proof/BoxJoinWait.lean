import Rime.Mldsa87.Proof.BoxJoinCells
import Rime.Proof.Lemmas.Sampler.Hop
open Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {κ κ' α β : Type} (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
abbrev Coins (ρ : Row) := Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)
abbrev Open (ρ : Row) := Fin ρ.K → (Fin ρ.n → Bool) × PMF (Option (Vec 7 Fq))
structure Wait (ρ : Row) (W : World ρ.n) where (img : Fin W.qC → Img ρ) (plan : At W → Option (Open ρ))
abbrev put (s : Front ρ W κ) (x : κ') : Front ρ W κ' := ⟨s.k, s.asked, s.img, s.shares, s.lost, s.book, x⟩
def sumOf (s : Front ρ W (Wait ρ W)) (a : Slot ρ W) (k : Fin ρ.K) (u : Digits ρ) (c : Challenge) : PMF (Vec 7 Fq) :=
  (released .peeled s.k.A c (honest a.S) (s.share · a.S) fun j => ((a.mates j).elim .mute s.x.img).cell O s.k.A k u).map fun z =>
    modq z.1 + a.mixed s.x.img u + scale c ((ρ.L : Fq)⁻¹ • modq (∑ j ∈ honest a.S, s.share j a.S).1)
def one (s : Front ρ W (Wait ρ W)) (a : Slot ρ W) (k : Fin ρ.K) (u : Digits ρ) (p : Option Pick) (b : Fin ρ.n → Fin (2 ^ 128)) :
    (Fin ρ.n → Bool) × PMF (Option (Vec 7 Fq)) := p.elim (fun _ => false, pure none) fun y =>
  (fun j => decide (j ∈ honest a.S) && Ideal.heads ρ (b j),
    if ∀ j ∈ honest a.S, Ideal.heads ρ (b j) then (sumOf O s a k u y.c).map some else pure none)
def showsLaw (s : Front ρ W (Wait ρ W)) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (x : Fin ρ.K → Bytes) (q : Open ρ) :
    PMF (Fin ρ.K → Option (Vec 7 Fq)) :=
  each ρ.K fun k => if (s.book.give n a (.inl (tk, mu)) (fun k => (q k).1 i) x).Released a (.inl (tk, mu)) k then (q k).2 else pure none
def showsMk (s : Front ρ W (Wait ρ W)) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (x : Fin ρ.K → Bytes) (q : Open ρ)
    (z : Fin ρ.K → Option (Vec 7 Fq)) : (Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Wait ρ W) :=
  let b := s.book.give n a (.inl (tk, mu)) (fun k => (q k).1 i) x
  (some (some fun k => ((q k).1 i, z k)), { s with book := b, x := { s.x with plan := update s.x.plan (tk, mu) (some
    fun k => ((q k).1, if b.Released a (.inl (tk, mu)) k then pure (z k) else (q k).2)) } })
variable (get : At W → SP W Cn (Coins ρ))
def late (s : Front ρ W (Wait ρ W)) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (u : Mixes ρ) (x : Fin ρ.K → Bytes)
    (p : Fin ρ.K → Option Pick) : SP W Cn ((Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Wait ρ W)) :=
  if (a.full s.x.img tk).isSome then
    (s.x.plan (tk, mu)).elim (get (tk, mu) >>= fun b => let q := fun k => one O s a k (u k) (p k) (b k)
      showsMk s n tk mu i a x q <$> sample (showsLaw s n tk mu i a x q))
      fun q => showsMk s n tk mu i a x q <$> sample (showsLaw s n tk mu i a x q)
  else (fun f => (some (some fun k => (f k, none)), { s with book := s.book.note n (.inl (tk, mu)) f })) <$> sample (tosses ρ.rate p)
def waiting : (x : Call ρ W) → Front ρ W (Wait ρ W) → SP W Cn (x.Reply × Front ρ W (Wait ρ W))
  | .commit i S, s => match s.fresh i S with
    | some n => sample (voidLaw ρ) >>= fun b => if b then pure (none, { s with book := s.book.made n none }) else
        (fun r => (some r.1, { s with
          book := s.book.made n (some (i, S)), lost := decide (Leads i S ∧ ¬ ∀ k, O.serves (r.1.1 k))
          x := { s.x with img := update s.x.img n r.2 } })) <$> sample (makeLaw O s.k.A (unif _) (Leads i S))
    | none => pure (none, s)
  | .ask n tk mu, s => match (s.book.may n tk mu).filter fun _ => ¬ s.lost with
    | some (i, a) => (tested tk mu).via route >>= fun r => r.elim (pure (none, s)) fun u =>
        sample ((s.x.img n).stops O) >>= fun b => if b then pure (some none, { s with book := s.book.stop n }) else
          (picked s.k.A a.total tk mu u).via route >>= fun p => late O get s n tk mu i a u p.1 p.2
    | none => pure (none, s)
  | .askOff n ct c, s => match (s.book.mayOff n ct).filter fun _ => ¬ s.lost with
    | some _ => sample (abortLaw ρ) >>= fun b => if b then pure (some none, { s with book := s.book.stop n }) else
        (fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
          sample (tosses ρ.rate fun k => (c k).filter (admissible ρ.filt))
    | none => pure (none, s)
  | x, s => (common C' x s).via route
def waits : Game (Key × Mat) (Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) :=
  .on (spLaw W Cn) ((opening true (Both ρ) ⟨fun _ => .mute, fun _ => none⟩).via route) (waiting C' O get)
    fun o s => (s.ending (fun y => deep (.f y)) o).via route

theorem bool_ext {p q : PMF Bool} (h : p true = q true) : p = q := by
  have s (r : PMF Bool) : r false = 1 - r true := by
    have := r.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (r.apply_ne_top true) ((add_comm ..).trans this)
  ext b; cases b
  · rw [s, s, h]
  · exact h
theorem below_law (N m : ℕ) [NeZero N] (le : m ≤ N) : (unif (Fin N)).map (fun u => decide (u.val < m)) true = (m : ℝ≥0∞) / N := by
  rw [Lemmas.Sampler.Hop.map_unif_apply, Fintype.card_fin]
  simp only [decide_eq_true_eq, Fin.card_filter_val_lt, min_eq_right le]
theorem heads_law (h : 1 ≤ ρ.M) : (unif (Fin (2 ^ 128))).map (Ideal.heads ρ) = coin ρ.rate := by
  have le : ⌊2 ^ 128 / ρ.M⌋₊ ≤ 2 ^ 128 := Nat.floor_le_of_le (by rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith)
  have r : ρ.rate ≤ 1 := by rw [Row.rate, div_le_one (by positivity)]; exact_mod_cast le
  refine bool_ext ((below_law _ _ le).trans ?_)
  rw [show coin ρ.rate true = .ofReal ρ.rate from min_eq_left (ENNReal.ofReal_le_one.2 r),
    Row.rate, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  norm_num
end Rime.Mldsa87.Box.Join
