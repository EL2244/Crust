import QuantumEngine.ReadingAnswerLists
import QuantumEngine.ClassicalReplay
/-! The chain of zid, Rd under its cap, and seals for any program followed by the replay. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {X Y Pt Val Pl Tab Lab : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Tab] {pl : X → Pl}
/-- A payment point holds the digest dg z of its statement, a call at the place xp.  The statement holds a height
and zid; link l has the place zp l and holds the digest of the link below. -/
structure Zid (X Y Pt Pl : Type) where
  dg : Pt → Y
  xp : Pl
  zp : ℕ → Pl
  inj : Function.Injective zp
  ne : ∀ l, zp l ≠ xp
  len : X → ℕ
  (zid prev : X → Y)
namespace Zid
variable (Z : Zid X Y Pt Pl)
def down : ℕ → Y → Tr Pl X Y (List X)
  | 0, _ => .ret []
  | l + 1, y => .ask (Z.zp l) y fun c => Option.elim c (.ret []) fun x => (down l (Z.prev x)).bind fun r => .ret (x :: r)
/-- Look up the statement, then the links below its anchor. -/
def rd (z : Pt) : Tr Pl X Y (Option X × List X) :=
  .ask Z.xp (Z.dg z) fun c => Option.elim c (.ret (none, [])) fun x => (Z.down (Z.len x) (Z.zid x)).bind fun r => .ret (some x, r)
variable (pl) in
def Chain (log : DB X Y) : Y → List X → Prop
  | _, [] => True
  | y, x :: r => pl x = Z.zp r.length ∧ log x = some y ∧ Chain log (Z.prev x) r
variable (pl) in
/-- The log holds the statement x of z and the chain xs under it. -/
def Logged (log : DB X Y) (z : Pt) (x : X) (xs : List X) : Prop :=
  pl x = Z.xp ∧ log x = some (Z.dg z) ∧ Z.len x = xs.length ∧ Z.Chain pl log (Z.zid x) xs
theorem down_count (f : Pl → Y → WithTop X) (π : Pl) : ∀ l y, (Z.down l y).count f π ≤ if ∃ j < l, Z.zp j = π then 1 else 0
  | 0, _ => Nat.zero_le _
  | l + 1, y => by
    have i : (Option.elim (f (Z.zp l) y) (Tr.ret []) fun x => (Z.down l (Z.prev x)).bind fun r => .ret (x :: r)).count f π
        ≤ if ∃ j < l, Z.zp j = π then 1 else 0 := by
      rcases f (Z.zp l) y with _ | x
      exacts [Nat.zero_le _, (Tr.count_bind _ _ _ _).trans_le (down_count f π l _)]
    rw [down, Tr.count]
    by_cases a : Z.zp l = π
    · rw [if_neg fun ⟨j, hj, c⟩ => hj.ne (Z.inj (c.trans a.symm))] at i
      rw [if_pos a, if_pos ⟨l, by omega, a⟩]; omega
    · rw [if_neg a, zero_add]
      refine i.trans ?_
      split_ifs with b c
      exacts [le_rfl, absurd (b.imp fun j hj => ⟨by omega, hj.2⟩) c, Nat.zero_le _, le_rfl]
theorem rd_count (f : Pl → Y → WithTop X) (π : Pl) (z : Pt) :
    (Z.rd z).count f π ≤ if Z.xp = π ∨ ∃ j, Z.zp j = π then 1 else 0 := by
  have i : (Option.elim (f Z.xp (Z.dg z)) (Tr.ret (none, [])) fun x => (Z.down (Z.len x) (Z.zid x)).bind
      fun r => .ret (some x, r)).count f π ≤ if ∃ j, Z.zp j = π then 1 else 0 := by
    rcases f Z.xp (Z.dg z) with _ | x
    · exact Nat.zero_le _
    refine (Tr.count_bind _ _ _ _).trans_le ((Z.down_count f π _ _).trans ?_)
    split_ifs with b c
    exacts [le_rfl, absurd (b.imp fun j hj => hj.2) c, Nat.zero_le _, le_rfl]
  rw [rd, Tr.count]
  by_cases a : Z.xp = π
  · rw [if_neg fun ⟨j, c⟩ => Z.ne j (c.trans a.symm)] at i
    rw [if_pos a, if_pos (Or.inl a)]; omega
  · simpa only [a, if_false, false_or, zero_add] using i
variable {Z} {log D : DB X Y}
theorem rd_log (c : Cons pl log D) {z x xs} (l : Z.Logged pl log z x xs) : (Z.rd z).eval (lk pl D) = (some x, xs) := by
  have d : ∀ xs y, Z.Chain pl log y xs → (Z.down xs.length y).eval (lk pl D) = xs := fun xs => by
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x r ih =>
      intro y h
      rw [List.length_cons, down, Tr.eval, ← h.1, c _ _ h.2.1]
      exact (Tr.eval_bind _ _ _).trans (congrArg _ (ih _ h.2.2))
  rw [rd, Tr.eval, ← l.1, c _ _ l.2.1]
  exact (Tr.eval_bind _ _ _).trans (congrArg _ (l.2.2.1 ▸ d _ _ l.2.2.2))
variable (Z pl) in
/-- With no block proof: a 1-reading of statement, chain and any cells of other points. -/
def Rd0 (pay : Pt → Prop) (v0 : Val) (l0 : Lab) (out : Option X × List X → (Pt → Val) → Lab) : Reading pl Y Pt Val Lab 1 where
  rd z g := if pay z then (Z.rd z).bind fun o => .ret (out o fun p => if pay p then v0 else g p) else .ret l0
  own z g v := by
    split_ifs with c
    · congr; funext o; congr; funext p; split_ifs with d
      exacts [rfl, Function.update_of_ne (fun e : p = z => d (e ▸ c)) _ _]
    · rfl
  few z g D π := by
    split_ifs
    · exact (Tr.count_bind _ _ _ _).trans_le ((Z.rd_count _ π z).trans (by split_ifs <;> simp))
    · exact Nat.zero_le _
theorem rd0_log (c : Cons pl log D) {pay : Pt → Prop} (v0 : Val) (l0 : Lab) (out : Option X × List X → (Pt → Val) → Lab)
    {z x xs} (p : pay z) (l : Z.Logged pl log z x xs) (g : Pt → Val) :
    ((Z.Rd0 pl pay v0 l0 out).rd z g).eval (lk pl D) = out (some x, xs) fun p => if pay p then v0 else g p := by
  simp only [Rd0, if_pos p, Tr.eval_bind, Tr.eval, rd_log c l]
end Zid

namespace Blk
variable {R Γ : ℕ} (B : Blk pl Y Pt Tab R Γ)
theorem pf_count (z : Pt) (g : Pt → Val) (D : DB X Y) {π : Pl} (o : ∀ T, B.owner T π = none) (s : ∀ j < B.st z, B.sp j ≠ π) :
    (B.pf z g).count (lk pl D) π = 0 := by
  obtain ⟨a, b⟩ := B.chain_spec (lk pl D) π _ z rfl
  rw [if_neg fun ⟨j, h, e⟩ => s j h e] at a
  rw [pf, Tr.count_bind]
  rcases e : (B.chain (B.st z) z).eval (lk pl D) with _ | zs
  · exact Nat.le_zero.1 a
  · have c := B.tabs_count D π zs _ (b zs e)
    rw [if_neg fun ⟨i, _, k⟩ => by rw [o] at k; exact nomatch k] at c
    simp only [Option.elim, Tr.count_bind, Tr.count, add_zero]; omega
variable {B}
/-- Reading the chain of zid, with the chain built and the cap shown idle.  link x is the last step and state of the proof in block x. -/
theorem rd_zid {log D : DB X Y} (c : Cons pl log D) (Z : Zid X Y Pt Pl)
    (ap : ∀ π, (Z.xp = π ∨ ∃ j, Z.zp j = π) → (∀ T, B.owner T π = none) ∧ ∀ k, B.sp k ≠ π) (link : X → ℕ × Y) {pay : Pt → Prop} (v0 : Val)
    {N : ℕ} (out : (Option X × List X) × List (Option (View Pt Tab Val R × Val)) → Lab) {z x xs} (p : pay z)
    (l : Z.Logged pl log z x xs) (N1 : 1 ≤ N) (hN : xs.length * Γ ≤ N) (zs : X → ℕ → Pt) (a : ∀ y ∈ xs,
      B.Logged log (zs y) (link y).1 ∧ log (B.call (zs y (link y).1)) = some (link y).2 ∧ ∀ i, ¬ pay (zs y i)) (g : Pt → Val) :
    ((B.Rd pay v0 Z.rd (fun o => o.2.map link) N out).rd z g).eval (lk pl D) = some (out ((some x, xs),
      xs.map fun y => some ((B.pf (zs y (link y).1) g).eval (lk pl D), g (zs y (link y).1)))) := by
  have hn : (xs.map link).length ≤ N := by
    rw [List.length_map]; exact (Nat.le_mul_of_pos_right _ B.one).trans hN
  simp only [Rd, if_pos p]
  rw [Tr.eval_cap _ _ _ _ fun π => ?_]
  · simp only [hist, Tr.eval_bind, Tr.eval, Tr.eval_all, Zid.rd_log c l, List.take_of_length_le hn, List.map_map]
    congr 3
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨a, b, d⟩ := a y hy
    exact (bd_log c a b _).trans (by simp only [pf_log c a _ le_rfl, if_neg (d _)])
  simp only [hist, Tr.count_bind, Tr.count, Tr.count_all, add_zero, Zid.rd_log c l, List.take_of_length_le hn, List.map_map]
  generalize (fun p => if pay p then v0 else g p) = g'
  have k : ∀ y ∈ xs, (B.bd g' (link y)).count (lk pl D) π ≤ if Z.xp = π ∨ ∃ j, Z.zp j = π then 0 else Γ := fun y hy => by
    obtain ⟨a, b, -⟩ := a y hy
    have e := c _ _ b
    have s := a.1 _ le_rfl
    rw [B.pl_call, s] at e
    rw [bd, Tr.count, e, show Option.bind (B.call (zs y (link y).1) : WithTop X) B.rnd = some _ from B.rnd_call _]
    simp only [Option.elim, Tr.count_bind, Tr.count, add_zero]
    split_ifs with u v v
    exacts [absurd u ((ap π v).2 _), by
      rw [B.pf_count _ _ _ (fun T => u ▸ B.owner_sp T _) fun j hj x => by have := B.sp_inj (x.trans u.symm); omega]; exact B.one,
      by rw [B.pf_count _ _ _ (ap π v).1 fun j _ => (ap π v).2 j], (zero_add _).trans_le ((B.Pf Val).few _ _ _ _)]
  have s := List.sum_le_card_nsmul (xs.map ((fun s => (B.bd g' s).count (lk pl D) π) ∘ link)) _ fun n hn => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn; exact k y hy
  have r := Z.rd_count (lk pl D) π z
  rw [List.length_map, smul_eq_mul] at s
  split_ifs at r s <;> omega
end Blk

variable {W K Rs : Type} {k : ℕ} [Fintype W] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] (V : Replay W X Y Pt (Vl K k Rs)) {𝒯 : Two W X Y Pt (Vl K k Rs)} {β : Bg} (f : 𝒯.Fl β.d)
variable (pl) in
/-- No block proof: Π is acceptance and Cons. -/
def Replay.native (acc : W × Tape Y (Vl K k Rs) V.m → (Pt → Vl K k Rs) → Prop) (v0 : Vl K k Rs) : Seal (V.after 𝒯) pl 0 β :=
  ⟨V.fl f, Unit, ⟨fun _ _ => .ret (), fun _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩, ∅, fun _ _ => False, fun _ => {v0},
    fun _ _ => ∅, V.log, acc, fun _ => True⟩
theorem Replay.native_ok (acc) (v0 : Vl K k Rs) (st : 𝒯.q + V.m ≤ β.Qn) (rb : 0 ≤ β.rb)
    (p : 1 ≤ β.p * Fintype.card (Vl K k Rs)) : (V.native pl f acc v0).Ok 0 :=
  ⟨le_rfl, st, ⟨fun _ h => absurd h (notMem_empty _), ⟨fun _ => 0, fun _ _ => by simp [native], by simp, fun _ _ _ _ => by simp⟩,
    fun _ _ _ _ => Nat.zero_le _⟩, fun _ => Nat.cast_zero.trans_le rb, fun _ => singleton_nonempty _,
    fun _ => by simpa [native] using p, fun _ _ => empty_subset _, fun _ _ => by simp [native],
    fun a => le_trans (by convert V.log_len a <;> rfl) (le_trans (Nat.le_add_left _ _) st), V.true' 𝒯, fun _ _ _ _ => trivial⟩
/-- An oracle-free block proof system, and what the output lists: at most n proofs. -/
structure Sys (pl : X → Pl) (A Y Pt Val Tab : Type) [Fintype Y] [DecidableEq Y] (R Γ n : ℕ) where
  B : Blk pl Y Pt Tab R Γ
  Op : Type
  𝒵 : Finset Pt
  ok0 : Finset Val
  Bad : View Pt Tab Val R → Finset Val
  Acc : (ℕ → Pt) → (ℕ → Val) → ℕ → Op → Prop
  In : Op → ℕ → Tab → Prop
  Good : View Pt Tab Val R → Val → Prop
  RB : ∀ zs T ρ r op, Acc zs ρ r op → (∀ i ≤ r, In op i (T i)) → (∀ k ≤ r, ρ k ∉ Bad (view R zs T ρ k)) →
    Good (view R zs T ρ r) (ρ r)
  /-- the openings are logged under the roots -/
  Opened : DB X Y → (ℕ → Pt) → Op → Prop
  opened : ∀ log D zs op i, Cons pl log D → Opened log zs op → In op i (B.tab (lk pl D) zs i)
  list : A → Fin n → Option ((ℕ → Pt) × Fin (R + 1) × Op)
namespace Sys
variable {R Γ n : ℕ} (S : Sys pl (W × Tape Y (Vl K k Rs) V.m) Y Pt (Vl K k Rs) Tab R Γ n)
/-- The validator's tests on the listed proofs. -/
def acc (a : W × Tape Y (Vl K k Rs) V.m) (g : Pt → Vl K k Rs) : Prop := ∀ j x, S.list a j = some x →
  S.Acc x.1 (fun i => g (x.1 i)) x.2.1 x.2.2 ∧ S.B.Logged (V.log a) x.1 x.2.1 ∧ (∀ i ≤ x.2.1.1, x.1 i ∈ S.𝒵) ∧
    S.Opened (V.log a) x.1 x.2.2
def sealOf (more : W × Tape Y (Vl K k Rs) V.m → (Pt → Vl K k Rs) → Prop) : Seal (V.after 𝒯) pl Γ β :=
  ⟨V.fl f, _, S.B.Pf _, S.𝒵, fun z a => ∃ j x, S.list a j = some x ∧ ∃ i ≤ x.2.1.1, x.1 i = z, fun _ => S.ok0,
    fun _ => S.Bad, V.log, fun a g => S.acc V a g ∧ more a g,
    fun b => ∀ j x, S.list b.1.1 j = some x → S.Good ((S.B.Pf _).val (x.1 x.2.1) b) (b.2 (x.1 x.2.1))⟩
theorem seal_ok (more) {ϵ : ℝ} {qc Q : ℕ} (ϵ0 : 0 ≤ ϵ) (st : 𝒯.q + V.m ≤ β.Qn) (bud : f.Bud S.𝒵 β.q qc Q)
    (e1 : β.qc = qc + V.m) (e2 : β.Q = Q + V.m) (rb : (n * (R + 1) : ℕ) ≤ β.rb) (ne : S.ok0.Nonempty)
    (p : (S.ok0.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)) (sub : ∀ l, S.Bad l ⊆ S.ok0)
    (dens : ∀ l, ((S.Bad l).card : ℝ) ≤ ϵ * Fintype.card (Vl K k Rs)) : (S.sealOf V f more).Ok ϵ := by
  refine ⟨ϵ0, st, e1 ▸ e2 ▸ V.bud bud, fun a => le_trans (Nat.cast_le.2 ?_) rb, fun _ => ne, fun _ => p, fun _ => sub,
    fun _ => dens, fun a => le_trans (by convert V.log_len a <;> rfl) (le_trans (Nat.le_add_left _ _) st), V.true' 𝒯,
    fun b a c h j x e => ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn some (t := univ.image fun y : Fin n × Fin (R + 1) =>
      (S.list a y.1).map fun x => x.1 y.2) (fun z hz => ?_) (Option.some_injective _).injOn) (card_image_le.trans (by simp))
    obtain ⟨j, x, e, i, hi, rfl⟩ := ((@mem_filter _ _ (_) _ _).1 hz).2
    exact mem_coe.2 (mem_image.2 ⟨(j, ⟨i, by omega⟩), mem_univ _, by simp [e]⟩)
  · exact listed_proofs_link S.B S.𝒵 _ V.log (S.acc V) S.Bad (fun a (y : Fin n × _) => S.list a y.1 = some y.2) (fun _ y => y.2.1)
      (fun _ y => y.2.2.1) (fun _ y => y.2.2.2) S.Acc S.In S.Good S.RB (fun w g y a e => ⟨(a _ _ e).1, (a _ _ e).2.1,
        fun i hi => ⟨(a _ _ e).2.2.1 i hi, _, _, e, i, hi, rfl⟩, fun D c i _ => S.opened _ _ _ _ i c (a _ _ e).2.2.2⟩)
      b a.1 c h (j, x) e
end Sys

end QueryEngine
