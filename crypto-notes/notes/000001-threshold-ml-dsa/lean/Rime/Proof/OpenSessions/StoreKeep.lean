import Rime.Proof.OpenSessions.Plan
import Rime.Proof.OpenSessions.StoreBase
noncomputable section
namespace Rime.Sess.Store
open Classical Finset Function Common Rime.Open
open Shared.Games Shared.GamesRime
variable {ℓ : Line} {W : World ℓ.n} {α β : Type}
attribute [local irreducible] gaussianSample
abbrev RM (ℓ : Line) (W : World ℓ.n) := M ℓ W (Dealt.Ora.Ans (T := Sig ℓ W))

def Grow (K K' : Kept ℓ W) : Prop := K.next ≤ K'.next ∧ ∀ n < K.next, K'.made n = K.made n
def Keep (K K' : Kept ℓ W) : Prop := K'.next = K.next ∧ K'.made = K.made
theorem Grow.refl (K : Kept ℓ W) : Grow K K := ⟨le_rfl, fun _ _ => rfl⟩
theorem Grow.trans {K K' K'' : Kept ℓ W} (h : Grow K K') (h' : Grow K' K'') : Grow K K'' :=
  ⟨h.1.trans h'.1, fun n l => (h'.2 n (l.trans_le h.1)).trans (h.2 n l)⟩
theorem Keep.grow {K K' : Kept ℓ W} (h : Keep K K') : Grow K K' := ⟨h.1.ge, fun _ _ => by rw [h.2]⟩
variable (g : Tab' ℓ W)
theorem fx_step {p : RM ℓ W α} {K K' : Kept ℓ W} {a : α} (e : fixed g (p K) = .pure (a, K')) (f : α → RM ℓ W β) :
    fixed g ((p >>= f) K) = fixed g (f a K') := by rw [run_bind, fx_bind, e, PMF.pure_bind]
theorem fx_look (x : Pt ℓ W) (K : Kept ℓ W) : ∃ K', fixed g (look real x K) = .pure (hv g x, K') ∧ Keep K K' :=
  ⟨(mark x (hv g x)).elim K (K.note (.inl x)), rfl, by cases mark x (hv g x) <;> exact ⟨rfl, rfl⟩⟩
theorem fx_show (st n v) (K : Kept ℓ W) : fixed g (real.show st n v K) = .pure (K.made n, K) := rfl
theorem fx_seedsM (gid i) (K : Kept ℓ W) : fixed g (real.seeds gid i K) =
    (unif Seed).bind fun f => .pure (seedsV g gid i f, K.note (.inl (.offer gid i f)) (hv g (.offer gid i f))) := rfl
theorem fx_coins (i tau) (K : Kept ℓ W) : fixed g ((up (real.coins i tau) : RM ℓ W _) K) =
    .pure ((ov g i (.dither tau), ov g i (.sd tau), ov g i (.rnd tau), ov g i (.coins tau)), K) := rfl

variable (gid : Dig) (A : Mat) (i : Parties ℓ)
structure OffRel (K : Kept ℓ W) (f : Seed) (u : Dig) (o : Off ℓ) : Prop where
  u : o.u = u
  cell : o.cell = cellV g gid i (seedsV g gid i f)
  seed : ∀ k : Index ℓ, K.made (o.no + 2 * k) = (seedsV g gid i f k).1 ∧ K.made (o.no + 2 * k + 1) = (seedsV g gid i f k).2
  below : o.no + 2 * (ℓ.K + 4) ≤ K.next
variable (C' : PieceSet (setting ℓ W))
structure TokRel (K : Kept ℓ W) (k : Open.Token ℓ W) (t : Tok ℓ W) : Prop where
  off : OffRel g gid i K k.f k.u t.o
  S : t.S = k.S
  x : t.x = fun j => ((valuesV g gid i k).nonce j).getD 0
  hv : t.hv = (valuesV g gid i k).high A
  dv : t.dv = (valuesV g gid i k).dv.getD 0
  rnd : t.rnd = ov g i (.rnd (valuesV g gid i k).tau)
  coins : t.coins = ov g i (.coins (valuesV g gid i k).tau)
  cm : t.cm = (valuesV g gid i k).cm
  sd : t.sd = (valuesV g gid i k).sd
  below : t.no < K.next
  made : Hidden C' i k.S → K.made t.no = t.sd
variable {g gid A i C'}
theorem OffRel.grow {K K' : Kept ℓ W} {f u o} (h : OffRel g gid i K f u o) (w : Grow K K') : OffRel g gid i K' f u o :=
  ⟨h.u, h.cell, fun k => by
    have := h.below; have := k.2
    rw [w.2 _ (by omega), w.2 _ (by omega)]; exact h.seed k, h.below.trans w.1⟩
theorem TokRel.grow {K K' : Kept ℓ W} {k t} (h : TokRel g gid A i C' K k t) (w : Grow K K') : TokRel g gid A i C' K' k t :=
  { h with off := h.off.grow w, below := h.below.trans_le w.1, made := fun x => (w.2 _ h.below).trans (h.made x) }

variable (g) (k : Parties ℓ → Key) (G : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem under_offer (K : Kept ℓ W) : Under (fixed (asks g a.i k) (Open.offer G a)) (fixed g (offer real G a K))
    fun r r' => OffRel g G.gid a.i r'.2 r.1 r.2 r'.1 ∧ Grow K r'.2 := by
  rw [fx_offer, offer, run_bind, fx_bind, fx_seedsM, PMF.bind_bind]
  refine (Under.same _).bind ?_
  rintro f _ rfl
  set s := seedsV g G.gid a.i f
  let I (j : ℕ) (L : Kept ℓ W) : Prop := L.next = K.next + 2 * (ℓ.K + 4) ∧ (∀ n < K.next, L.made n = K.made n) ∧
    ∀ n : Index ℓ, n.val < j → L.made (K.next + 2 * n) = (s n).1 ∧ L.made (K.next + 2 * n + 1) = (s n).2
  obtain ⟨L, e, hL⟩ := fx_loop g (v := cellV g G.gid a.i s) (f := fun n : Index ℓ => do
      pure (← real.close (.ns G.gid a.i n) (s n).1 (K.next + 2 * n), ← real.close (.cs G.gid a.i n) (s n).2 (K.next + 2 * n + 1)))
    I (fun n L h => ⟨_, rfl, h.1, fun x l => by
        show update (update L.made _ _) _ _ x = _
        rw [update_of_ne (by omega), update_of_ne (by omega)]; exact h.2.1 x l,
      fun x l => by
        show update (update L.made _ _) _ _ _ = _ ∧ update (update L.made _ _) _ _ _ = _
        by_cases c : x = n
        · subst c; rw [update_of_ne (by omega), update_self, update_self]; exact ⟨rfl, rfl⟩
        · have : x.val < n.val := by have := Fin.val_ne_of_ne c; omega
          rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
          exact h.2.2 x this⟩)
    (K := { K.note (.inl (.offer G.gid a.i f)) (hv g (.offer G.gid a.i f)) with next := K.next + 2 * (ℓ.K + 4) })
    ⟨rfl, fun _ _ => rfl, fun _ l => absurd l (Nat.not_lt_zero _)⟩
  obtain ⟨L', e', k'⟩ := fx_look g (.handle (digests (cellV g G.gid a.i s))) L
  rw [PMF.pure_bind, fx_step g (a := K.next) rfl]
  erw [fx_step g e, fx_step g e']
  refine Under.pure ⟨⟨rfl, rfl, fun n => ?_, ?_⟩, ?_, fun n l => ?_⟩
  · rw [k'.2]; exact hL.2.2 n n.2
  · exact (k'.1.trans hL.1).ge
  · rw [k'.1, hL.1]; omega
  · rw [k'.2]; exact hL.2.1 n l
theorem fx_commit (C' : PieceSet (setting ℓ W)) {K : Kept ℓ W} {f u o} (h : OffRel g G.gid a.i K f u o) (salt S) :
    let v := valuesV g G.gid a.i ⟨f, u, salt, S⟩
    ((∀ n, (v.nonce n).isSome) ∧ v.dv.isSome → ∃ t K', fixed g (commit real C' G a o salt S K) = .pure (some t, K') ∧ Grow K K' ∧
      TokRel g G.gid G.A a.i C' K' ⟨f, u, salt, S⟩ t ∧ t.sw = fun n => (v.high G.A n).wrap + v.pad n) ∧
    (¬ ((∀ n, (v.nonce n).isSome) ∧ v.dv.isSome) → ∃ K', fixed g (commit real C' G a o salt S K) = .pure (none, K') ∧ Grow K K') := by
  intro v
  obtain ⟨no, cell, u'⟩ := o
  obtain rfl : u' = u := h.u
  obtain rfl : cell = _ := h.cell
  obtain ⟨K₁, e₁, k₁⟩ := fx_look g (.tau G.gid a.i u' salt S) K
  obtain ⟨K₂, e₂, rfl⟩ := fx_loop g (v := fun n => hv g (.nonce v.tau n)) (f := fun n : Index ℓ => ask real (.nonce v.tau n))
    (fun _ L => L = K₁) (fun n L h => ⟨L, rfl, h⟩) rfl
  rw [commit, fx_step g e₁]
  erw [fx_step g e₂, fx_step g (fx_coins g ..)]
  dsimp only
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [if_pos (by exact c), fx_step g (a := K₂.next) rfl]
    by_cases x : Hidden C' a.i S
    · rw [if_pos x]
      have w : Grow K₂ { K₂.note (.inl (.cm G.gid a.i S v.sd)) v.cm with
        next := K₂.next + 1, made := update K₂.made K₂.next v.sd } := ⟨Nat.le_succ _, fun n l => update_of_ne l.ne ..⟩
      exact ⟨_, _, rfl, k₁.grow.trans w, ⟨h.grow (k₁.grow.trans w), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.lt_succ_self _, fun _ => update_self ..⟩, rfl⟩
    · rw [if_neg x]
      have w : Grow K₂ { K₂.note (.inl (.cm G.gid a.i S v.sd)) v.cm with next := K₂.next + 1 } := ⟨Nat.le_succ _, fun n l => rfl⟩
      exact ⟨_, _, rfl, k₁.grow.trans w, ⟨h.grow (k₁.grow.trans w), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.lt_succ_self _, fun y => absurd y x⟩, rfl⟩
  · rw [if_neg (by exact c)]; exact ⟨K₂, rfl, k₁.grow⟩
theorem fx_shows (C' : PieceSet (setting ℓ W)) {K : Kept ℓ W} {k t} (h : TokRel g G.gid G.A a.i C' K k t) (pick : Key) :
    fixed g (shows real C' G a t pick K) = .pure (((valuesV g G.gid a.i k).sd,
      ((List.finRange _).filter (· ∈ audited ℓ.K pick)).map fun j => ((valuesV g G.gid a.i k).seed j).1), K) := by
  have e := fx_mapM g ((List.finRange _).filter (· ∈ audited ℓ.K pick)) (K := K)
    (f := fun j => real.show (.ns G.gid a.i j) (t.o.no + 2 * j) ((t.o.cell j).1.1, xorPair (t.pair j) (t.mask j)))
    (v := fun j => ((valuesV g G.gid a.i k).seed j).1) fun j => by rw [fx_show, (h.off.seed j).1]; rfl
  rw [shows, ← h.sd]
  split_ifs with x
  · rw [fx_step g (fx_show ..), fx_step g e, h.made (h.S ▸ x)]; rfl
  · rw [fx_step g (a := t.sd) rfl, fx_step g e]; rfl
end Rime.Sess.Store
