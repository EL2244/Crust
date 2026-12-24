import Graupel.Keygen.Links.Proof.LaysBase
/-! # The tables of the real parts show the table of the random oracles -/
noncomputable section
namespace Graupel.Keygen.Links.Laying
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open Common.Channels (win Cp)
open scoped ENNReal
variable {Λ : Tools} (N : ℕ) (C : Finset Party)

abbrev Spot (Λ : Tools) := Public ⊕ Λ.Secret Λ.Name Λ.Hist
abbrev Big (Λ : Tools) := Tab (Two Public.Ans (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)))
def laws : (z : Spot Λ) → PMF (Two Public.Ans (Tools.Secret.Ans Λ) z) | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z
/-- The part that holds a point: the oracles, tags, pads, G at honest and at corrupt parties, the other streams, and the streams
of openings, which no part holds. -/
def kind : Spot Λ → ℕ
  | .inl (.inl _) => 0 | .inr (.inl (_, _, _, .tag ..)) => 1 | .inr (.inl (_, _, _, .pad ..)) => 2
  | .inl (.inr x) => if x.2.1 ∈ C then 4 else 3 | .inr (.inr (.opening ..)) => 6 | _ => 5
abbrev padAt (x : ℕ × Party × Party × Λ.KeyName × Λ.Hist) : Spot Λ :=
  .inr (.inl ((x.2.2.2.1, x.2.1, x.2.2.1), x.2.1, x.2.2.1, .pad x.1 x.2.2.2.2))
abbrev PadTable (Λ : Tools) := ℕ × Party × Party × Λ.KeyName × Λ.Hist → Option Padded
abbrev Hashes := Digest × Party × Digest → Option Vow
abbrev OnOracles (T : Big Λ) (o : Answers) := Shows (kind C) 0 (fun z => .inl (.inl z)) (fun _ => id) T o
abbrev OnTags (T : Big Λ) (t : Λ.Paired Λ.Name Λ.Hist → Option Key) :=
  Shows (W := fun _ => Key) (kind C) 1 (fun x => .inr (.inl x)) (fun _ (y : Lines) => y.2.2) T t
abbrev OnPads (T : Big Λ) (t : PadTable Λ) := Shows (W := fun _ => Padded) (kind C) 2 padAt (fun _ (y : Lines) => y.1) T t
abbrev OnHash (k : ℕ) (T : Big Λ) (t : Hashes) := Shows (W := fun _ => Vow) (kind C) k (fun x => .inl (.inr x)) (fun _ => id) T t
abbrev OnReads (T : Big Λ) (t : Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))) := Shows (kind C) 5 .inr (fun _ => id) T t
variable {C} {T : Big Λ}
theorem oracle_cp {o} (s : OnOracles C T o) (z) : Cp (fun r r' => r'.1 = r.1 ∧ OnOracles C r.2 r'.2 ∧ Off (kind C) 0 T r.2)
    (ro laws (.inl (.inl z)) T) (ro dist z o) :=
  s.ro (fun _ _ e => by simpa using e) laws dist z rfl (by cases z <;> exact PMF.map_id _)
theorem tag_cp {t} (s : OnTags C T t) (k i j e h) : Cp (fun r r' => r'.1 = r.1.2.2 ∧ OnTags C r.2 r'.2 ∧ Off (kind C) 1 T r.2)
    (ro laws (.inr (.inl (k, i, j, .tag e h))) T) (value (unif Key) t (k, i, j, .tag e h)) := by
  rw [value_eq]
  refine s.ro (fun _ _ e => by simpa using e) laws (fun _ => unif Key) _ rfl ?_
  exact (PMF.map_comp Prod.snd (unif Lines) Prod.snd).symm.trans (by rw [unif_snd, unif_snd])
theorem pad_cp {t} (s : OnPads C T t) (x) : Cp (fun r r' => r'.1 = r.1.1 ∧ OnPads C r.2 r'.2 ∧ Off (kind C) 2 T r.2)
    (ro laws (padAt x) T) (value (unif Padded) t x) := by
  rw [value_eq]
  refine s.ro (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => ?_) laws (fun _ => unif Padded) _ rfl (unif_fst ..)
  simp only [padAt, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Use.pad.injEq] at e ⊢
  exact ⟨e.2.2.2.1, e.2.1, e.2.2.1, e.1.1, e.2.2.2.2⟩
theorem hash_cp {k t} (s : OnHash C k T t) (x) (hx : (if x.2.1 ∈ C then 4 else 3) = k) :
    Cp (fun r r' => r'.1 = r.1 ∧ OnHash C k r.2 r'.2 ∧ Off (kind C) k T r.2) (ro laws (.inl (.inr x)) T) (value (unif Vow) t x) := by
  rw [value_eq]
  exact s.ro (fun _ _ e => by simpa using e) laws (fun _ => unif Vow) _ hx (PMF.map_id _)
theorem read_cp {t} (s : OnReads C T t) (c : Read Λ) (hc : kind C (.inr c.x) = 5) :
    Cp (fun r r' => r'.1 = r.1 ∧ OnReads C r.2 r'.2 ∧ Off (kind C) 5 T r.2) (ro laws (.inr c.x) T) (Plant.real c t) :=
  s.ro Sum.inr_injective laws (fun _ => unif _) c.x hc (by rcases c with ⟨x | x, _⟩ <;> exact PMF.map_id _)

/-! ## Zero-shares -/
variable (w : Ring Λ) (i : Party) (ι : ℕ) (h : Λ.Hist)
/-- The part of a zero-share that comes from the corrupt peer j. -/
def side (C : Finset Party) (j : Party) : Padded :=
  if j ∈ C ∧ Peer N i j then signed i j (Λ.pair (w.keys i j) (Λ.hashed (min i j, max i j, .pad ι h))).1 else 0
theorem share_cp : ∀ (n : ℕ) (g : Fin n → Party) {T : Big Λ} {t : PadTable Λ}, OnPads C T t →
    Cp (fun r r' => ∑ k, signed i (g k) (r.1 k) = ∑ k, side N w i ι h C (g k) + r'.1 ∧ OnPads C r.2 r'.2 ∧ Off (kind C) 2 T r.2)
      (lawWith (ro laws) (each n fun k => if Peer N i (g k) then (·.1) <$> w.stream C i (g k) (min i (g k), max i (g k), .pad ι h)
        else pure 0) T)
      (Named.share ι i (fun j => (w.names i j, h)) ((List.ofFn g).filter (· ∈ (honest N C).erase i)) t)
  | 0, g, T, t, s => Coupled.pure ⟨by simp, s, .refl⟩
  | n + 1, g, T, t, s => by
    have mem : g 0 ∈ (honest N C).erase i ↔ Peer N i (g 0) ∧ g 0 ∉ C := by simp only [honest, Peer, mem_erase, mem_filter_univ]; tauto
    have skip (y : Padded) (hy : signed i (g 0) y = side N w i ι h C (g 0)) (hg : g 0 ∉ (honest N C).erase i) :
        Cp (fun r r' => ∑ k, signed i (g k) (r.1 k) = ∑ k, side N w i ι h C (g k) + r'.1 ∧ OnPads C r.2 r'.2 ∧ Off (kind C) 2 T r.2)
        (lawWith (ro laws) (Fin.cons y <$> each n fun k => if Peer N i (g k.succ) then
          (·.1) <$> w.stream C i (g k.succ) (min i (g k.succ), max i (g k.succ), .pad ι h) else pure 0) T)
        (Named.share ι i (fun j => (w.names i j, h)) ((List.ofFn g).filter (· ∈ (honest N C).erase i)) t) := by
      rw [List.ofFn_succ, List.filter_cons_of_neg (by simpa using hg), lawWith_map, ← PMF.map_id (Named.share ..)]
      refine Coupled.map ((share_cp n (fun k => g k.succ) s).imp fun r r' e => ⟨?_, e.2⟩)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e.1, hy, id, add_assoc]
    rw [each_succ]
    by_cases p : Peer N i (g 0)
    swap
    · rw [if_neg p]; exact skip 0 (by simp [signed, side, p]) fun c => p (mem.1 c).1
    rw [if_pos p, Ring.stream]
    by_cases c : g 0 ∈ C
    · rw [if_pos c]; exact skip _ (by rw [side, if_pos ⟨c, p⟩]) fun c' => (mem.1 c').2 c
    rw [if_neg c, bind_map_left, lawWith_seq, List.ofFn_succ, List.filter_cons_of_pos (by simpa using mem.2 ⟨p, c⟩), Named.share]
    refine Cp.bind ((lawWith_call (ro laws) _ T).symm ▸ pad_cp s (ι, min i (g 0), max i (g 0), w.names i (g 0), h)) fun a b e => ?_
    rw [bind_pure_comp, lawWith_map]
    refine Coupled.map ((share_cp n (fun k => g k.succ) e.2.1).imp fun r r' e' => ⟨?_, e'.2.1, e.2.2.trans e'.2.2⟩)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e'.1, e.1, Prod.map_fst]
    rw [show side N w i ι h C (g 0) = 0 from if_neg fun c' => c c'.1, zero_add, add_left_comm]; rfl
theorem sort_eq {n : ℕ} (S : Finset (Fin n)) : S.sort (· ≤ ·) = (List.ofFn id).filter (· ∈ S) :=
  List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (pairwise_sort ..)
    ((List.pairwise_ofFn.2 fun _ _ e => e.le).filter _)
    ((List.perm_ext_iff_of_nodup (sort_nodup ..) ((List.nodup_ofFn.2 injective_id).filter _)).2 fun a => by simp)
/-- A zero-share is the sum of the known part and of the share on the table of pads. -/
theorem zeroShare_cp {l : Lay Λ} (hk : l.keys = w.keys) {t : PadTable Λ} (s : OnPads C T t) :
    Cp (fun r r' => r.1 = r'.1 + l.sides N C i ι h ∧ OnPads C r.2 r'.2 ∧ Off (kind C) 2 T r.2)
      (lawWith (ro laws) (w.zeroShare N C i ι h) T)
      (Named.share ι i (fun j => (w.names i j, h)) (((honest N C).erase i).sort (· ≤ ·)) t) := by
  have e : ∑ j, side N w i ι h C j = l.sides N C i ι h := by
    simp only [side, Lay.sides, Lay.known, hk]
    rw [← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [Ring.zeroShare, among, lawWith_map, sort_eq, ← PMF.map_id (Named.share ..), ← e]
  refine Coupled.map ((share_cp N w i ι h 128 id s).imp fun r r' e => ⟨?_, e.2⟩)
  have := e.1
  dsimp only [id] at this ⊢
  rw [add_comm, this]
end Graupel.Keygen.Links.Laying
