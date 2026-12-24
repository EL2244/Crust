import WordProgramProof.HashSignerUnforgeability
import WordProgramProof.TreeToText
import WordProgramProof.MaskDecoding
/-! The real public calls: nodes, cap, seeds, steps, least nonces under a cap. A released run is accepted on its own calls. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.SlotPrograms
open FamilyFormats PT ReferenceVerifier ReferenceVerifier.GeneratorTree
open TowerProofs.KeccakPrograms (e lo hi lanes HI rdz iop)
attribute [local irreducible] instFintypeQ
variable {π : Par} {α β : Type}
/-- lanes l, tag (kd, j, i) -/
def pt3 (l : List W) (kd j i : ℕ) : FamilyFormats.St := pnt l (kd + 256 * j) (i % 2 ^ 32)
def ask1 (z : FamilyFormats.St) : OP FamilyFormats.St (Ent π) (Cell0 π) := .ask z fun x => .ret (rdc x.2)
/-- nonces i .. i + n: the first answer with b zero bits, else the last -/
def srch (z : ℕ → FamilyFormats.St) (b : ℕ) : ℕ → ℕ → OP FamilyFormats.St (Ent π) (Cell0 π)
  | 0, i => ask1 (z i)
  | n + 1, i => (ask1 (z i)).bind fun c => if (c.1 20).toNat % 2 ^ b = 0 then .ret c else srch z b n (i + 1)
def stp (c : Cell0 π) (l : List W) (i z n : ℕ) : FamilyFormats.St := pt3 ((d4 c.1 0).l ++ (l.drop (16 * i)).take 16) 1 z n
/-- blocks i .. i + r of the lanes l, in steps z, z + 1, ..; the last is ground, 2^(b + 7) nonces at most -/
def absorb (l : List W) (b : ℕ) : ℕ → ℕ → ℕ → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π)
  | 0, i, z, c => srch (stp c l i z) b (2 ^ (b + 7) - 1) 0
  | r + 1, i, z, c => (ask1 (stp c l i z 0)).bind (absorb l b r (i + 1) (z + 1))
def nd (g : ℕ → Rows.D) (k i : ℕ) : FamilyFormats.St := pt3 ((List.range 4).flatMap fun a => (g (4 * i + a)).l) 3 k i
def lns (m : List Q) : List W := m.flatMap fun y => [KeccakPrograms.lo y, hi y]
def nb (h : List (List Q)) : ℕ := (h.map fun m => (2 * m.length + 15) / 16).sum
def askN (p : ℕ → FamilyFormats.St) : List ℕ → OP FamilyFormats.St (Ent π) (ℕ → Bn π)
  | [] => .ret 0
  | i :: l => .ask (p i) fun e => (askN p l).bind fun g => .ret (Function.update g i e.2.1)
theorem askN_eq (p) : ∀ l, askN (π := π) p l = askL p l
  | [] => rfl
  | _ :: l => by rw [askN, askL, askN_eq p l]; congr!
variable (s : Sh)
/-- the digests of level k -/
def lev (h : ℕ → Rows.D) : ℕ → OP FamilyFormats.St (Ent π) (ℕ → Rows.D)
  | 0 => .ret h
  | k + 1 => (lev h k).bind fun g => (askN (nd g (k + 1)) (List.range (s.t * 2 ^ (s.d - 2 * (k + 1))))).bind fun a => .ret fun i => d4 (a i 0) 0
/-- ground bits after message k -/
def Sh.bits (k : ℕ) : ℕ := if k = 32 + s.LR then s.gq else s.x + if k = 0 then 3 else if k = 31 + s.LR then 2 else if 24 ≤ k ∧ k < 31 then 0 else 1
/-- THE PUBLIC CALLS; u = the lanes s, c, c', rw; h = the answers of the columns -/
def coR (cid : Rows.D) (u : List W) (h : Fin (s.t * 2 ^ s.d) → Bn π) (v : List (List Q)) (c : Cell0 π) : OP FamilyFormats.St (Ent π) (Cell0 π) :=
  if v = [] then (lev s (fun i => if l : i < _ then d4 (h ⟨i, l⟩ 0) 0 else cid) (s.d / 2)).bind fun g => (absorb (u ++ (List.range (s.t * 2 ^ s.cf)).flatMap fun i => (g i).l) 0 (s.ncap - 1) 0 0 (fun i => cid.l.getD i 0, 0)).bind fun c =>
    (askN (seed π (d4 c.1 0)) (List.range ((s.r + 5) / 5))).bind fun _ => .ret c
  else if v.length % 2 = 1 then .ret c else let m := v.getD (v.length - 2) []; absorb (lns m) (s.bits (v.length / 2 - 1)) (s0.nblk (2 * m.length) - 1) 0 (s.ncap + nb (v.take (v.length - 2))) c
variable {s}
/-- all points that p may ask have φ; at most n on a branch -/
inductive Only (φ : FamilyFormats.St → Prop) : OP FamilyFormats.St (Ent π) α → ℕ → Prop
  | ret {a n} : Only φ (.ret a) n
  | ask {z k n} : φ z → (∀ x, Only φ (k x) n) → Only φ (.ask z k) (n + 1)
namespace Only
variable {φ ψ : FamilyFormats.St → Prop} {p : OP FamilyFormats.St (Ent π) α} {n m : ℕ}
theorem mono (h : Only φ p n) (i : ∀ z, φ z → ψ z) : ∀ {m}, n ≤ m → Only ψ p m := by
  induction h with
  | ret => exact fun _ => .ret
  | ask a _ ih => rintro (_ | _) l; omega; exact .ask (i _ a) fun x => ih x (by omega)
theorem bind {f : α → OP FamilyFormats.St (Ent π) β} (h : Only φ p n) (k : ∀ a, Only φ (f a) m) : Only φ (p.bind f) (m + n) := by
  induction h with
  | ret => exact (k _).mono (fun _ => id) (by omega)
  | ask a _ ih => exact .ask a ih
theorem pub (h : Only φ p n) (i : ∀ z, φ z → ¬ (kind π z = 2 ∨ kind π z = 5)) : Pub p := by induction h; exacts [.ret, .ask (i _ ‹_›) ‹_›]
theorem len (h : Only φ p n) (f) : (p.calls f).length ≤ n := by
  induction h with
  | ret => exact Nat.zero_le _
  | ask _ _ ih => exact Nat.succ_le_succ (ih _)
theorem log {f} (h : Only (kind π · = 1) p n) : ∀ D, ∀ x ∈ (ro π).log f p D, x ∈ D ∨ kind π x.1 ≠ 3 := by
  induction h with
  | ret => exact fun _ _ => .inl
  | @ask z _ _ a _ ih => exact fun D x m => (ih _ _ x m).elim (fun m => (mem_insert.1 m).symm.imp_right fun y => by rw [y, show ((ro π).ans f z).1 = z from congrArg (·.1) (own_plain π (by omega))]; omega) .inr
theorem askL {ι} {p : ι → FamilyFormats.St} : ∀ l, (∀ i ∈ l, φ (p i)) → Only φ (askL (π := π) p l) l.length
  | [], _ => .ret
  | _ :: l, h => .ask (h _ (.head _)) fun _ => ((askL l fun i m => h i (.tail _ m)).bind (m := 0) fun _ => .ret).mono (fun _ => id) (by omega)
theorem askN {p} (l) (h : ∀ i ∈ l, φ (p i)) : Only φ (askN (π := π) p l) l.length := askN_eq (π := π) p l ▸ askL l h
end Only
variable (kf : π.kf = false)
include kf
theorem pt3_tag (l) {kd} (a : kd < 256) (j i) : kind π (pt3 l kd j i) = kd ∧ (j < 2 ^ 16 → jj π (pt3 l kd j i) = j) ∧ ii π (pt3 l kd j i) = i % 2 ^ 32 := by
  simp only [kind, jj, ii, TL, kf, pt3, pnt, Bool.false_eq_true, if_false, show (20 : Fin 25).1 = 20 from rfl, if_true, BitVec.toNat_ofNat]; omega
theorem pt3_wf {l : List W} {kd} (a : 1 ≤ kd ∧ kd ≤ 3) (n : l.length ≤ 20) (j i) : Wf π (pt3 l kd j i) :=
  ⟨by rwa [(pt3_tag kf l (by omega) j i).1], fun _ => by have := fun i (h : 20 ≤ i) => List.getD_eq_default l 0 (n.trans h); exact congr (congr (congr (congrArg _ (this 21 (by omega))) (this 22 (by omega))) (this 23 (by omega))) (this 24 (by omega))⟩
theorem absorb_only (l b) : ∀ r i z (c : Cell0 π), Only (kind π · = 1) (absorb l b r i z c) (2 ^ (b + 7) + r)
  | 0, i, z, c => by
    have : ∀ n j, Only (π := π) (kind π · = 1) (srch (stp c l i z) b n j) (n + 1) := fun n => by
      induction n with
      | zero => exact fun _ => .ask (pt3_tag kf _ (by omega) ..).1 fun _ => .ret
      | succ n ih => exact fun _ => .ask (pt3_tag kf _ (by omega) ..).1 fun _ => by show Only _ (ite _ _ _) _; split; exacts [.ret, ih _]
    exact (this _ _).mono (fun _ => id) (by have := Nat.two_pow_pos (b + 7); omega)
  | r + 1, _, _, _ => .ask (pt3_tag kf _ (by omega) ..).1 fun _ => absorb_only l b r ..
theorem lev_only (h) : ∀ k, Only (kind π · = 3) (lev (π := π) s h k) (k * (s.t * 2 ^ s.d))
  | 0 => .ret
  | k + 1 => ((lev_only h k).bind fun _ => (Only.askN _ fun _ _ => (pt3_tag kf _ (by omega) ..).1).bind (m := 0) fun _ => .ret).mono (fun _ => id) (by
    have := Nat.mul_le_mul_left s.t (Nat.pow_le_pow_right two_pos (Nat.sub_le s.d (2 * (k + 1)))); rw [List.length_range, Nat.succ_mul k]; omega)
theorem co_nil (r : s.r < 16) (cid u h) (c : Cell0 π) : Only (kind π · ∈ [1, 3, 4]) (coR s cid u h [] c) (s.d / 2 * (s.t * 2 ^ s.d) + s.ncap + 132) :=
  (((lev_only kf _ _).mono (by simp +contextual) le_rfl).bind fun _ => ((absorb_only kf ..).mono (by simp +contextual) le_rfl).bind fun _ =>
    (Only.askN _ fun i m => by simp [(seed_spec π _ (show i < 2 ^ 16 by have := List.mem_range.1 m; omega)).1]).bind (m := 0) fun _ => .ret).mono (fun _ => id) (by rw [List.length_range]; omega)
theorem co_ne (cid u h) {v} (n : v ≠ []) (c : Cell0 π) : ∃ k, Only (kind π · = 1) (coR s cid u h v c) k := by rw [coR, if_neg n]; split; exacts [⟨0, .ret⟩, ⟨_, absorb_only kf ..⟩]
theorem co_calls (r : s.r < 16) (cid u) (h : _ → Bn π) : Calls (coR s cid u h) :=
  ⟨fun v c => if n : v = [] then n ▸ (co_nil kf r ..).pub (by simp; omega) else (co_ne kf _ _ _ n c).choose_spec.pub (by omega), fun _ _ n c D x m => ((co_ne kf _ _ _ n c).choose_spec.log D x m).imp_right .inl⟩
#print axioms co_calls
end TowerProofs.SlotPrograms
