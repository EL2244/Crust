import Gyre.Records.Quantum.Proof.FollowLate
import Gyre.Records.Quantum.Proof.FollowMove
import Gyre.Records.Proof.Seeded
import Gyre.Keyed.Quantum.Proof.FollowParts
/-! # Follows: the move parts -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay sum_or Blocks.mono Blocks.last Blocks.join Blocks.find Blocks.spec Blocks.fold)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

/-- A set of members is hashed as the sorted list of its numbers. -/
theorem numbers_sort {c : Committee p} (ok : c.Ok) {G : Finset (Party p)} (hG : G ⊆ c.members) :
    numbers c G = (G.image (num c)).sort (· ≤ ·) := by
  have mem {l} : l ∈ roll c (fun i => if i ∈ G then some 0 else none) ↔ l ∈ G := mem_ranked.trans (by simp)
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) ?_ (pairwise_sort ..) ?_
  · unfold numbers roll
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total _ _) _).imp
      fun h => by simpa [num] using h
  · refine (List.perm_ext_iff_of_nodup ?_ (sort_nodup ..)).2 fun k => by simp [numbers, mem]
    exact (ranked_nodup c _).map_on fun a ha b hb e => ok.2.2.2.2.1 (hG (mem.1 ha)) (hG (mem.1 hb)) (ZMod.val_injective _ e)
theorem evalT_each (T : Table p π) [Inhabited α] {n : ℕ} {f : Fin n → Tabs p π α} (h : ∀ i, NoDraw (f i)) : evalT T (each n f) = fun i => evalT T (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [each_succ, evalT_bind T (h 0), evalT_bind T (noDraw_each fun i => h i.succ), ih fun i => h i.succ]
    exact Fin.cons_self_tail fun i => evalT T (f i)
theorem evalT_column (T : Table p π) (k sid d b) (i l : ℕ) : evalT T (column k sid d b i l) = fun c => T (.inl (.pad k sid d (b, c) i l)) :=
  evalT_each T fun _ => noDraw_call _
section Pads
attribute [local irreducible] column
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inl : Prop} {m : Mem p π} {sid d : Digest} {i l b : ℕ}
/-- The half of a pad key that a dealer gives to the member with the number `l`. -/
def Table.half (T : Table p π) (sid : Digest) (i l : ℕ) : Key := T (.inr (.inr (.inl (.half (T.keys (sid, i) l) sid i l))))
theorem rd_half_own (h : l ≤ p.T) (hd : m.Dealt sid i) : rd T z ν inl m (.half (T.keys (sid, i) l) sid i l) = T.half sid i l := by
  unfold rd look
  simp only [if_true, h, hd, and_self, drawn, side, priv, call, Prog.map_eq, Prog.bind_eq, Prog.bind, evalT]
  erw [if_pos rfl]; rfl
theorem rd_pad_open (h : ¬ (m.Dealt sid i ∧ m.Dealt sid l)) (hb : b < p.N + 1) (k) :
    rd T z ν inl m (.pad k sid i l d b) = fun c => T (.inl (.pad (some k) sid d (⟨b, hb⟩, c) i l)) := by
  unfold rd look
  simp only [if_true]
  rw [dif_neg fun e => h ⟨e.2.2.1.2, e.2.2.2.2⟩]
  unfold pub; dsimp only
  rw [dif_pos hb, evalT_column]
theorem rd_pad_shut (ne : i ≠ l) (hi : i ≤ p.T ∧ m.Dealt sid i) (hl : l ≤ p.T ∧ m.Dealt sid l) (hb : b < p.N + 1) :
    rd T z ν inl m (.pad (T.half sid i l + T.half sid l i) sid i l d b) = fun c => T (.inl (.pad none sid d (⟨b, hb⟩, c) i l)) := by
  unfold rd look
  simp only [if_true]
  rw [dif_pos ⟨hb, ne, ⟨hl.1, hi.2⟩, hi.1, hl.2⟩]
  simp only [drawn, side, priv, call, Prog.map_eq, Prog.bind_eq, Prog.bind, evalT]
  erw [if_pos rfl, evalT_column]
end Pads
variable [Inhabited π.kem.EK] {T : Table p π} {z : Seeds p.N π} {mat : Rho → Vec 6 Fq → List Fq}
theorem LQuiet.mapM {ι : Type} {f : ι → Late.Act (kinds p π) Empty (fun _ => Unit) α} {v : ι → α} (l : List ι) (h : ∀ i, LQuiet T z mat (f i) (v i)) :
    LQuiet T z mat (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (.pure _))
theorem LQuiet.foldlM {ι : Type} {f : α → ι → Late.Act (kinds p π) Empty (fun _ => Unit) α} {v : α → ι → α} (l : List ι)
    (h : ∀ a i, LQuiet T z mat (f a i) (v a i)) (a : α) : LQuiet T z mat (l.foldlM f a) (l.foldl v a) := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons i l ih => rw [List.foldlM_cons]; exact (h a i).bind (ih _)
variable (T) in
def partL (y : Late.Proc (kinds p π)) (sid V : Digest) (G : Finset (Party p)) (u : (kinds p π).Slot) (a : Fq) : Fq :=
  let c := y.job.com; let j := Late.num c y.party
  (G.erase y.party).toList.foldl (fun a i =>
    let e : Fq := T (.inl (.pad (if i ∈ p.C then some (y.pads i) else none) sid (T.hash (.group V ((G.image (Late.num c)).sort (· ≤ ·)))) u
      (min (Late.num c i) j) (max (Late.num c i) j)))
    if j < Late.num c i then a + e else a - e) (c.weight G y.party * a)
theorem lq_part (y sid V G u a) : LQuiet T z mat (Late.part y sid V G u a) (partL T y sid V G u a) :=
  (LQuiet.hash _).bind (.foldlM _ (fun _ _ => (LQuiet.look _).map _) _)
variable {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes} {m : Mem p π} {l : Log p π} {ν : ℕ → Digest}
/-- A pad that honest code reads is a column of pads of the late game. -/
theorem rd_column (S : Sound T z ν True enc m l) (hc : ¬ Clash l) {n : ℕ} {x b V i} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (hV : x.seen = some V) (hi : i ∈ V.D) (ne : i ≠ x.party) (d) {k : ℕ} (hk : k < p.N + 1) :
    rd T z ν True m (.pad (padKey T z ν True m x b.sid i) b.sid (min (x.num i) (x.num x.party)) (max (x.num i) (x.num x.party)) d k) = fun c =>
      T (.inl (.pad (if i ∈ p.C then some (padKey T z ν True m x b.sid i) else none) b.sid d (⟨k, hk⟩, c)
        (min (x.num i) (x.num x.party)) (max (x.num i) (x.num x.party)))) := by
  have F := S.procs n x hx
  have hxm := List.mem_of_getElem? hx
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.1 ((F.seen V hV i hi).resolve_left ne)
  have hM := F.dealers_listed hb hV hi
  have mem := F.within b hb i hM
  have ends : min (x.num i) (x.num x.party) = x.num i ∧ max (x.num i) (x.num x.party) = x.num x.party ∨
      min (x.num i) (x.num x.party) = x.num x.party ∧ max (x.num i) (x.num x.party) = x.num i :=
    (le_total _ _).imp (fun h => ⟨min_eq_left h, max_eq_right h⟩) fun h => ⟨min_eq_right h, max_eq_left h⟩
  by_cases c : i ∈ p.C
  · have no := S.not_dealt hc hxm hb mem c
    rw [if_pos c, rd_pad_open (by rcases ends with e | e <;> simp [e, no]) hk]
  obtain ⟨y, dy, e₁⟩ := F.keys b hb i c key hkey
  have di : x.num i ≤ p.T ∧ m.Dealt b.sid (x.num i) := ⟨F.num_le mem, (S.dealt_iff hc hxm hb mem).2 ⟨y, dy⟩⟩
  have dj : x.num x.party ≤ p.T ∧ m.Dealt b.sid (x.num x.party) := ⟨F.num_le F.member, S.dealt_own hxm hb⟩
  have nn : x.num i ≠ x.num x.party := fun e => ne (F.num_inj mem F.member e)
  have : padKey T z ν True m x b.sid i = T.half b.sid (x.num x.party) (x.num i) + T.half b.sid (x.num i) (x.num x.party) := by
    unfold padKey
    rw [hkey, Option.getD_some, ← e₁, (F.dealt b hb).1 i hM, S.key_at hc hxm hb dy (by rw [(F.listed b hb).2.1]; rfl),
      rd_half_own di.1 dj.2, rd_half_own dj.1 di.2]
  rw [if_neg c, this]
  rcases ends with e | e <;> rw [e.1, e.2]
  exacts [by rw [add_comm, rd_pad_shut nn di dj hk], rd_pad_shut nn.symm dj di hk]
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- The block number `k` of the values that a process of game 3 sends. -/
def blockV (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (m : Mem p π) (x : Proc p π) (sid : Digest) (V : Seen p)
    (g : ℕ → Option (Finset (Party p))) (v : List Fq) (k : ℕ) : List Fq :=
  let a := (v.take (start v.length #V.D (k + 1))).drop (start v.length #V.D k)
  match g k with
  | some G => if x.party ∈ G then partV T z ν True m x sid (((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V (numbers x.duty.who.com G))).getD k 0) G k a
      else a.map fun _ => 0
  | none => a.map fun _ => 0
theorem quiet_parts {keys : Public p.N π} {bk} {s : State p π} {n x b V} (g) (hx : s.procs[n]? = some x)
    (hb : x.batch = some b) (hh : x.halted = false) (hV : x.seen = some V) :
    Gives T z ν True m bk (drive enc mat Γ H E keys (.parts n g) s) (match (place Γ H E x).1 with
      | .sum v _ => if v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * x.duty.who.com.f + 1 then
          { values := ((List.range #V.D).map (blockV T z ν m x b.sid V g v)).flatten } else {}
      | _ => {}, s) ∅ := by
  simp only [drive, Move.proc, hx, hb, Option.elim, step, hh, hV]
  refine .next (Gives.mapM (a := fun k => (g k).elim 0 fun G => T.hash (.group V.V (numbers x.duty.who.com G))) (A := fun _ => ∅) _ fun k => ?_) ?_
  · cases g k; exacts [.pure _, (Gives.hash _).mono rfl (by simp)]
  cases (place Γ H E x).1 <;> try exact .done rfl (by simp)
  rename_i v _
  dsimp only
  by_cases q : v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * x.duty.who.com.f + 1
  swap; · rw [if_pos q, if_neg q]; exact .done rfl (by simp)
  rw [if_neg (not_not.2 q), if_pos q]
  refine .next (Gives.mapM (a := blockV T z ν m x b.sid V g v) (A := fun _ => ∅) _ fun k => ?_) (.done rfl (by simp))
  unfold blockV
  cases g k with
  | none => exact .pure _
  | some G =>
    dsimp only; split
    exacts [gives_part _ _ _ _ _ _, .pure _]
theorem lq_parts {s : Late.State (kinds p π)} {n y sid M W v k} (g) (hy : s.procs[n]? = some y) (hb : y.batch = some (sid, M))
    (hh : y.halted = false) (hW : y.seen = some W) (hp : (Late.place Γ H E s y).1 = .sum v k) 
    (h₁ : ∀ i < v.length, ∀ G ∈ g i, G ⊆ W.D ∧ #G = 2 * y.job.com.f + 1)
    (h₂ : Set.InjOn ((format mat z.public).slot v.length #W.D) (Set.Iio v.length)) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.parts n g) s ()) ((List.range v.length).map fun i => (g i).elim 0 fun G =>
      if y.party ∈ G then partL T y sid W.V G ((format mat z.public).slot v.length #W.D i) (v.getD i 0) else 0, s, ()) := by
  unfold Late.drive
  simp only [Late.Move.proc, hy, hb, Option.elim]
  unfold Late.step
  simp only [hh, hW, hp]
  rw [if_pos ⟨h₁, h₂⟩]
  refine (LQuiet.mapM _ fun i => ?_).map _
  cases g i with
  | none => exact .pure _
  | some G =>
    dsimp only; split
    exacts [lq_part _ _ _ _ _ _, .pure _]
theorem slot_inj {n m : ℕ} (hn : n ≤ 2 ^ 24) (hm : 0 < m) (hN : m ≤ p.N) : Set.InjOn ((format mat z.public).slot n m) (Set.Iio n) := by
  intro a ha b hb e
  obtain ⟨a₁, a₂⟩ := Blocks.spec hm ha; obtain ⟨b₁, b₂⟩ := Blocks.spec hm hb
  have ha : a < n := ha
  have hb : b < n := hb
  simp only [format, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  rw [e.1] at a₂ e; omega
theorem parts_values (S : Sound T z ν True enc m l) (hc : ¬ Clash l) {n : ℕ} {x b V} {y : Late.Proc (kinds p π)} (hx : m.state.procs[n]? = some x)
    (hb : x.batch = some b) (hV : x.seen = some V) (ey : y.party = x.party) (ec : y.job.com = x.duty.who.com)
    (pads : ∀ j ∈ V.D, j ∈ p.C → y.pads j = padKey T z ν True m x b.sid j)
    {g : ℕ → Option (Finset (Party p))} {w : List Fq} (hm : 0 < #V.D)
    (ok : w.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * x.duty.who.com.f + 1) :
    ((List.range #V.D).map (blockV T z ν m x b.sid V g w)).flatten = (List.range w.length).map fun i =>
      (if i < w.length then g (Keyed.Typed.Lifted.block w.length #V.D i) else none).elim 0 fun G =>
        if y.party ∈ G then partL T y b.sid V.V G ((format mat z.public).slot w.length #V.D i) (w.getD i 0) else 0 := by
  have hN : #V.D ≤ p.N := (card_le_univ _).trans (by simp)
  refine Blocks.join hm fun k hk => ?_
  have a₁ := Blocks.mono w.length #V.D k.le_succ
  have a₂ := (Blocks.mono w.length #V.D (show k + 1 ≤ #V.D from hk)).trans_eq (Blocks.last _ hm)
  refine List.ext_getElem (by unfold blockV partV; dsimp only; (repeat' split) <;> simp [Blocks.fold]) fun i h₁ h₂ => ?_
  simp only [List.length_mapIdx, List.length_drop, List.length_take] at h₂
  have bl : Keyed.Typed.Lifted.block w.length #V.D (start w.length #V.D k + i) = k := Blocks.find hk (by omega) (by omega)
  simp only [List.getElem_mapIdx, if_pos (show start w.length #V.D k + i < w.length by omega), bl, ey]
  obtain hg | ⟨A, hg⟩ : g k = none ∨ ∃ A, g k = some A := by cases g k <;> simp
  · simp [blockV, hg]
  by_cases hA : x.party ∈ A
  swap; · simp [blockV, hg, hA]
  simp only [blockV, hg, if_pos hA, Option.elim_some, partV, partL, Blocks.fold, List.getElem_mapIdx, List.getElem_map, List.getElem_drop,
    List.getElem_take, ey, ec]
  rw [List.getD_eq_getElem _ _ (show start w.length #V.D k + i < w.length by omega)]
  refine List.foldl_ext _ _ _ fun a j hj => ?_
  obtain ⟨ne, hj⟩ := mem_erase.1 (mem_toList.1 hj)
  have dg : ((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V (numbers x.duty.who.com G))).getD k 0 =
      T.hash (.group V.V ((A.image (num x.duty.who.com)).sort (· ≤ ·))) := by
    have F := S.procs n x hx
    rw [List.getD_eq_getElem _ _ (by simpa using hk), ← numbers_sort F.ok fun i hi => ?_]; · simp [hg]
    exact F.within b hb i (F.dealers_listed hb hV ((ok.2 k hk A hg).1 hi))
  have pd : (if j ∈ p.C then some (y.pads j) else none) = if j ∈ p.C then some (padKey T z ν True m x b.sid j) else none := by
    split
    · rw [pads j ((ok.2 k hk A hg).1 hj) ‹_›]
    · rfl
  have sl : (format mat z.public).slot w.length #V.D (start w.length #V.D k + i) = (⟨k, by omega⟩, ⟨i, by omega⟩) := by
    simp only [format, bl, Nat.add_sub_cancel_left, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  rw [dg, rd_column S hc hx hb hV ((ok.2 k hk A hg).1 hj) ne _ (show k < p.N + 1 by omega), pd, sl]
  simp only [nth, dif_pos (show i < 2 ^ 25 by omega)]
  rw [ec, ey]; rfl
theorem step_parts : Step.Parts := by
  intro p π _ T z ω enc mat Γ G H E _ _ hω n g u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  rw [moveAt_plain _ trivial]
  rw [eq_self (3 : Stage)] at S
  have rest {l'} (sub : u.2 ⊆ l') (lg) : Rel T z ω ({ u.1 with state := u.1.state, book := u.1.book }, l') (v.1, { v.2 with log := lg }) := by
    have := R.flags (bk := u.1.book) (l₂ := lg) sub
    rwa [show ({ v.1 with book := u.1.book } : Mem p π) = v.1 by rw [← R.book]] at this
  rcases hx : u.1.state.procs[n]? with _ | x
  · have hx' : v.1.state.procs[n]? = none := by
      rw [List.getElem?_eq_none_iff, ← R.shadows.length_eq]; exact List.getElem?_eq_none_iff.1 hx
    have e (s : State p π) (h : s.procs[n]? = none) : drive enc mat Γ H E z.public (.parts n g) s = pure ({}, s) := by
      simp only [drive, Move.proc, h]
    unfold mimic; simp only [Move.proc, hx']
    rw [shadowed_plain _ trivial _ _ _ [], e _ hx, e _ hx']
    exact Cp.pure fun _ => ⟨rfl, R⟩
  obtain ⟨s₁, mi, pt, hx'⟩ := R.shadow hx
  have F := S.procs n x hx
  unfold mimic; simp only [Move.proc, hx']
  by_cases q : x.halted = false ∧ x.seen.isSome
  swap
  · have e : drive enc mat Γ H E z.public (.parts n g) u.1.state = pure ({}, u.1.state) := by
      simp only [drive, Move.proc, hx]
      cases x.batch; · rfl
      cases hh : x.halted <;> cases hs : x.seen <;> simp only [step, hh, hs, Option.elim] <;> simp [hh, hs] at q
    rw [e]
    rcases hh : x.halted with _ | _
    · rcases hs : x.seen with _ | V
      · exact Cp.pure fun _ => ⟨rfl, R⟩
      · simp [hh, hs] at q
    · exact Cp.pure fun _ => ⟨rfl, R⟩
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 q.2
  obtain ⟨b, hb⟩ : ∃ b, x.batch = some b := by
    rcases hb : x.batch with _ | b
    · rw [(F.idle hb).2.1] at hV; cases hV
    · exact ⟨b, rfl⟩
  obtain ⟨l', e, sub, -⟩ := quiet_parts (T := T) (z := z) (ν := nth ω.2) (m := u.1) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E)
    (keys := z.public) (bk := u.1.book) g hx hb q.1 hV u.2
  rw [e, map_pure]
  have sh := (place_shadow G H E x s₁ mi pt).2
  generalize (place Γ H E { x with s1 := s₁, mine := mi, points := pt }).1 = c' at sh
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have pl := place_twin Γ H E tw fun _ => by rw [hb]; rfl
  simp only [q.1, hV]
  rcases sum_or sh with ⟨w, k, w', k', hpl, rfl, len⟩ | ⟨n₁, n₂⟩
  swap
  · split
    · exact (n₁ _ _ ‹_›).elim
    split
    · exact (n₂ _ _ rfl).elim
    · exact Cp.pure fun _ => ⟨rfl, rest sub.subset v.2.log⟩
  rw [hpl]
  dsimp only
  rw [len]
  by_cases ok : w.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * x.duty.who.com.f + 1
  swap; · rw [if_neg ok, if_neg fun a => ok a.2]; exact Cp.pure fun _ => ⟨rfl, rest sub.subset v.2.log⟩
  rw [if_pos ok]
  by_cases hm : 0 < #V.D
  swap
  · rw [if_neg fun a => hm a.1, Nat.eq_zero_of_not_pos hm]; exact Cp.pure fun _ => ⟨rfl, rest sub.subset v.2.log⟩
  have hs := tw.seen
  rw [hV] at hs
  obtain ⟨W, hW, e₁⟩ := Option.map_eq_some_iff.1 hs
  simp only [Prod.mk.injEq] at e₁
  have hN : #V.D ≤ p.N := (card_le_univ _).trans (by simp)
  obtain ⟨lg, e₂⟩ := lq_parts (T := T) (z := z) (mat := mat) (ω := ω) (fun c => if c < w.length then g (Keyed.Typed.Lifted.block w.length #V.D c) else none) hy
    (by rw [tw.batch, hb]; rfl) (tw.halted.trans q.1) hW ((congrArg Prod.fst pl).trans hpl) (fun i hi A hA => by
      rw [if_pos hi] at hA
      rw [e₁.1, tw.com]; exact ok.2 _ (Blocks.spec hm hi).1 A hA) (e₁.1 ▸ slot_inj ok.1 hm hN) v.2.log
  rw [if_pos ⟨hm, ok⟩, sim_map, sim_ideal, e₂]
  refine Cp.pure fun _ => ⟨congrArg (fun o => ({ values := o } : Sent p π)) ?_, rest sub.subset lg⟩
  rw [e₁.1, e₁.2.2]
  exact parts_values S hc hx hb hV tw.party tw.com (fun j hj hC => by rw [R.pads n x y hx hy b hb V hV j hj hC, eq_self (3 : Stage)]) hm ok
end Gyre.Records.Typed.Lifted
