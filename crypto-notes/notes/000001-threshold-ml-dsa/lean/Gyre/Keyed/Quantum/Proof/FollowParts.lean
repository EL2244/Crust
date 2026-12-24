import Gyre.Keyed.Quantum.Proof.FollowTestCore
import Gyre.Keyed.Quantum.Proof.FollowLate
import Gyre.Keyed.Quantum.Proof.FollowMove
import Gyre.Keyed.Quantum.Proof.ShiftLook
import Gyre.Keyed.Quantum.Proof.Count
/-! # Follows: the move parts -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

namespace Blocks
theorem mono (n m : ℕ) {a b : ℕ} (h : a ≤ b) : start n m a ≤ start n m b := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem last (n : ℕ) {m : ℕ} (h : 0 < m) : start n m m = n := Nat.mul_div_cancel_left n h
theorem join {v : List Fq} {m : ℕ} (hm : 0 < m) {φ : ℕ → List Fq} {ψ : ℕ → Fq} (h : ∀ b < m,
    φ b = ((v.take (start v.length m (b + 1))).drop (start v.length m b)).mapIdx fun c _ => ψ (start v.length m b + c)) :
    ((List.range m).map φ).flatten = (List.range v.length).map ψ := by
  have key : ∀ k ≤ m, ((List.range k).map φ).flatten = (List.range (start v.length m k)).map ψ := fun k hk => by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have a := mono v.length m k.le_succ
      have b := (mono v.length m hk).trans_eq (last _ hm)
      rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega), ← Nat.add_sub_cancel' a, List.range_add, List.map_append]
      congr 1; simp only [List.map_singleton, List.flatten_singleton, h k hk]
      exact List.ext_getElem (by simp; omega) fun _ _ _ => by simp
  rw [key m le_rfl, last _ hm]
theorem find {n m b c : ℕ} (hb : b < m) (h1 : start n m b ≤ c) (h2 : c < start n m (b + 1)) : block n m c = b := by
  unfold block
  rw [List.find?_range_eq_some.2 ⟨by simpa, by simpa, fun j hj => by have := mono n m (show j + 1 ≤ b from hj); simp; omega⟩]; rfl
theorem spec {n m c : ℕ} (hm : 0 < m) (hc : c < n) : block n m c < m ∧ start n m (block n m c) ≤ c := by
  have ex : ∃ b, c < start n m (b + 1) := ⟨m - 1, by rw [Nat.sub_add_cancel hm, last _ hm]; exact hc⟩
  have h₁ : Nat.find ex < m := (Nat.find_min' ex (m := m - 1) (by rw [Nat.sub_add_cancel hm, last _ hm]; exact hc)).trans_lt (by omega)
  have h₂ : start n m (Nat.find ex) ≤ c := by
    rcases e : Nat.find ex with _ | k
    · simp [start]
    · exact not_lt.1 (Nat.find_min ex (m := k) (by omega))
  rw [find h₁ h₂ (Nat.find_spec ex)]; exact ⟨h₁, h₂⟩
theorem fold {ι : Type} (l : List ι) (f : ι → ℕ → α → α) (a : List α) :
    l.foldl (fun a i => a.mapIdx (f i)) a = a.mapIdx fun c v => l.foldl (fun v i => f i c v) v := by
  induction l generalizing a with
  | nil => exact List.ext_getElem (by simp) fun _ _ _ => by simp
  | cons i l ih => rw [List.foldl_cons, ih]; exact List.ext_getElem (by simp) fun _ _ _ => by simp
end Blocks
theorem evalT_each (T : Table p π) [Inhabited α] {n : ℕ} {f : Fin n → Tabs p π α} (h : ∀ i, NoDraw (f i)) : evalT T (each n f) = fun i => evalT T (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [each_succ, evalT_bind T (h 0), evalT_bind T (noDraw_each fun i => h i.succ), ih fun i => h i.succ]
    exact Fin.cons_self_tail fun i => evalT T (f i)
theorem evalT_column (T : Table p π) (k sid d b) (i l : Party p) : evalT T (column k sid d b i l) = fun c => T (.inl (.pad k sid d (b, c) i l)) :=
  evalT_each T fun _ => noDraw_call _
variable {T : Table p π} {mat : Rho → Vec 6 Fq → List Fq}
theorem LQuiet.mapM {ι : Type} {f : ι → Late.Act (kinds p π) Empty (fun _ => Unit) α} {v : ι → α} (l : List ι) (h : ∀ i, LQuiet T mat (f i) (v i)) :
    LQuiet T mat (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (.pure _))
theorem LQuiet.foldlM {ι : Type} {f : α → ι → Late.Act (kinds p π) Empty (fun _ => Unit) α} {v : α → ι → α} (l : List ι)
    (h : ∀ a i, LQuiet T mat (f a i) (v a i)) (a : α) : LQuiet T mat (l.foldlM f a) (l.foldl v a) := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons i l ih => rw [List.foldlM_cons]; exact (h a i).bind (ih _)
variable (T) in
def partL (y : Late.Proc (kinds p π)) (sid V : Digest) (G : Finset (Party p)) (u : (kinds p π).Slot) (a : Fq) : Fq :=
  (G.erase y.party).toList.foldl (fun a i =>
    let e : Fq := T (.inl (.pad (if i ∈ p.C then some (y.pads i) else none) sid (T.hash (.group V G)) u (min i y.party) (max i y.party)))
    if y.party < i then a + e else a - e) (weight G y.party * a)
theorem lq_part (y sid V G u a) : LQuiet T mat (Late.part y sid V G u a) (partL T y sid V G u a) :=
  (LQuiet.hash _).bind (.foldlM _ (fun _ _ => (LQuiet.look _).map _) _)
variable {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes} {m : Mem p π} {l : Log p π} {ν : ℕ → Digest}
/-- A pad that honest code reads is a column of pads of the late game. -/
theorem rd_column (S : Sound T z ν True enc m l) (hc : ¬ Clash l) {n : ℕ} {x b V i} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (hV : x.seen = some V) (hi : i ∈ V.D) (ne : i ≠ x.party) (d) {k : ℕ} (hk : k < p.N + 1) :
    rd T z ν True m (.pad (padKey T z ν True m x b.sid i) b.sid (min i x.party) (max i x.party) d k) = fun c =>
      T (.inl (.pad (if i ∈ p.C then some (padKey T z ν True m x b.sid i) else none) b.sid d (⟨k, hk⟩, c) (min i x.party) (max i x.party))) := by
  have F := S.procs n x hx
  have ends : min i x.party = i ∧ max i x.party = x.party ∨ min i x.party = x.party ∧ max i x.party = i :=
    (le_total i x.party).imp (fun h => ⟨min_eq_left h, max_eq_right h⟩) fun h => ⟨min_eq_right h, max_eq_left h⟩
  rw [rd_pad]
  by_cases c : i ∈ p.C
  · rw [dif_neg (by rcases ends with e | e <;> simp [e, c]), if_pos c]
    unfold pub; dsimp only
    rw [dif_pos ⟨hk, by rcases ends with e | e <;> simp [e, c]⟩, evalT_column]
  · rw [dif_pos ⟨hk, by rcases ends with e | e <;> simp [e, c, ne, ne.symm, F.honest.1]⟩, if_neg c, if_pos, evalT_column]
    obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.1 ((F.seen V hV i hi).resolve_left ne)
    obtain ⟨y, dy, e₁⟩ := F.keys b hb i c key hkey
    obtain ⟨b', hb', e₂⟩ := Option.map_eq_some_iff.1 dy.2.2
    obtain ⟨_, -, F'⟩ := S.fine dy.1
    have k₁ : x.out = (T.keys (b.sid, x.party)).1 := congrArg Prod.fst (F.dealt b hb).1
    have k₂ : y.out = (T.keys (b.sid, i)).1 := by rw [← e₂, ← dy.2.1]; exact congrArg Prod.fst (F'.dealt b' hb').1
    have : padKey T z ν True m x b.sid i = T.padKey b.sid x.party i := by
      unfold padKey Table.padKey
      rw [hkey, Option.getD_some, ← e₁, k₁, k₂, rd_half, rd_half, if_pos ⟨F.honest.1, rfl⟩, if_pos ⟨c, rfl⟩]
    rw [this]
    rcases ends with e | e <;> rw [e.1, e.2]
    exact add_comm _ _
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- The block number `k` of the values that a process of game 3 sends. -/
def blockV (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (m : Mem p π) (x : Proc p π) (sid : Digest) (V : Seen p)
    (g : ℕ → Option (Finset (Party p))) (v : List Fq) (k : ℕ) : List Fq :=
  let a := (v.take (start v.length #V.D (k + 1))).drop (start v.length #V.D k)
  match g k with
  | some G => if x.party ∈ G then partV T z ν True m x sid (((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V G)).getD k 0) G k a
      else a.map fun _ => 0
  | none => a.map fun _ => 0
theorem Quiet.mapM {ι : Type} {i : Prop} {bk} {f : ι → Code p π α} {v : ι → α} (L : List ι) (h : ∀ a, Quiet T z ν i m bk (f a) (v a)) :
    Quiet T z ν i m bk (L.mapM f) (L.map v) := by
  induction L with
  | nil => exact .pure _
  | cons a L ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (.pure _))
theorem quiet_parts {keys : Public p.N π} {bk} {s : State p π} {n c x b V} (g) (hc : s.record = some c) (hx : s.procs[n]? = some x)
    (hb : x.batch = some b) (hh : x.halted = false) (hV : x.seen = some V) :
    Quiet T z ν True m bk (drive enc mat Γ H E keys (.parts n g) s) (match (place Γ H E x).1 with
      | .sum v _ => if v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1 then
          { values := ((List.range #V.D).map (blockV T z ν m x b.sid V g v)).flatten } else {}
      | _ => {}, s) := by
  simp only [drive, Move.proc, hc, hx, hb, Option.elim, step, hh, hV]
  refine (Quiet.mapM (v := fun k => (g k).elim 0 fun G => T.hash (.group V.V G)) _ fun k => ?_).bind ?_
  · cases g k; exacts [.pure _, .of_gives (.hash _)]
  cases (place Γ H E x).1 <;> try exact .pure _
  rename_i v _
  dsimp only
  by_cases q : v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1
  swap; · rw [if_pos q, if_neg q]; exact .pure _
  rw [if_neg (not_not.2 q), if_pos q]
  refine (Quiet.mapM (v := blockV T z ν m x b.sid V g v) _ fun k => ?_).bind (.pure _)
  unfold blockV
  cases g k with
  | none => exact .pure _
  | some G =>
    dsimp only; split
    exacts [.of_gives (gives_part _ _ _ _ _ _), .pure _]
theorem lq_parts {s : Late.State (kinds p π)} {n y sid M W v k} (g) (hy : s.procs[n]? = some y) (hb : y.batch = some (sid, M))
    (hh : y.halted = false) (hW : y.seen = some W) (hp : (Late.place Γ H E s y).1 = .sum v k) (h₁ : ∀ i < v.length, ∀ G ∈ g i, G ⊆ W.D ∧ #G = 2 * p.f + 1)
    (h₂ : Set.InjOn ((format (p := p) (π := π) mat).slot v.length #W.D) (Set.Iio v.length)) :
    LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω (.parts n g) s ()) ((List.range v.length).map fun i => (g i).elim 0 fun G =>
      if y.party ∈ G then partL T y sid W.V G ((format (p := p) (π := π) mat).slot v.length #W.D i) (v.getD i 0) else 0, s, ()) := by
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
theorem slot_inj {n m : ℕ} (hn : n ≤ 2 ^ 24) (hm : 0 < m) (hN : m ≤ p.N) : Set.InjOn ((format (p := p) (π := π) mat).slot n m) (Set.Iio n) := by
  intro a ha b hb e
  obtain ⟨a₁, a₂⟩ := Blocks.spec hm ha; obtain ⟨b₁, b₂⟩ := Blocks.spec hm hb
  have ha : a < n := ha
  have hb : b < n := hb
  simp only [format, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  rw [e.1] at a₂ e; omega
theorem sum_or {c c' : Plan Fq} (h : c'.map (fun _ => PUnit.unit) = c.map fun _ => PUnit.unit) :
    (∃ w k w' k', c = .sum w k ∧ c' = .sum w' k' ∧ w'.length = w.length) ∨ (∀ w k, c ≠ .sum w k) ∧ ∀ w k, c' ≠ .sum w k := by
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, by simpa using congrArg List.length (Plan.sum.inj h).1⟩
  all_goals exact .inr ⟨nofun, nofun⟩
theorem parts_values (S : Sound T z ν True enc m l) (hc : ¬ Clash l) {n : ℕ} {x b V} {y : Late.Proc (kinds p π)} (hx : m.state.procs[n]? = some x)
    (hb : x.batch = some b) (hV : x.seen = some V) (ey : y.party = x.party) (pads : ∀ j ∈ p.C, y.pads j = padKey T z ν True m x b.sid j)
    {g : ℕ → Option (Finset (Party p))} {w : List Fq} (hm : 0 < #V.D) (ok : w.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1) :
    ((List.range #V.D).map (blockV T z ν m x b.sid V g w)).flatten = (List.range w.length).map fun i =>
      (if i < w.length then g (block w.length #V.D i) else none).elim 0 fun G =>
        if y.party ∈ G then partL T y b.sid V.V G ((format (p := p) (π := π) mat).slot w.length #V.D i) (w.getD i 0) else 0 := by
  have hN := Busy.card_le V.D
  refine Blocks.join hm fun k hk => ?_
  have a₁ := Blocks.mono w.length #V.D k.le_succ
  have a₂ := (Blocks.mono w.length #V.D (show k + 1 ≤ #V.D from hk)).trans_eq (Blocks.last _ hm)
  refine List.ext_getElem (by unfold blockV partV; dsimp only; (repeat' split) <;> simp [Blocks.fold]) fun i h₁ h₂ => ?_
  simp only [List.length_mapIdx, List.length_drop, List.length_take] at h₂
  have bl : block w.length #V.D (start w.length #V.D k + i) = k := Blocks.find hk (by omega) (by omega)
  simp only [List.getElem_mapIdx, if_pos (show start w.length #V.D k + i < w.length by omega), bl, ey]
  obtain hg | ⟨A, hg⟩ : g k = none ∨ ∃ A, g k = some A := by cases g k <;> simp
  · simp [blockV, hg]
  by_cases hA : x.party ∈ A
  swap; · simp [blockV, hg, hA]
  simp only [blockV, hg, if_pos hA, Option.elim_some, partV, partL, Blocks.fold, List.getElem_mapIdx, List.getElem_map, List.getElem_drop, List.getElem_take, ey]
  rw [List.getD_eq_getElem _ _ (show start w.length #V.D k + i < w.length by omega)]
  refine List.foldl_ext _ _ _ fun a j hj => ?_
  obtain ⟨ne, hj⟩ := mem_erase.1 (mem_toList.1 hj)
  have dg : ((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V G)).getD k 0 = T.hash (.group V.V A) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp [hg]
  have pd : (if j ∈ p.C then some (y.pads j) else none) = if j ∈ p.C then some (padKey T z ν True m x b.sid j) else none := by
    split
    · rw [pads j ‹_›]
    · rfl
  have sl : (format (p := p) (π := π) mat).slot w.length #V.D (start w.length #V.D k + i) = (⟨k, by omega⟩, ⟨i, by omega⟩) := by
    simp only [format, bl, Nat.add_sub_cancel_left, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  rw [dg, rd_column S hc hx hb hV ((ok.2 k hk A hg).1 hj) ne _ (show k < p.N + 1 by omega), pd, sl]
  simp only [nth, dif_pos (show i < 2 ^ 25 by omega)]
  rw [ey]
theorem step_parts : Step.Parts := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hω n g u v hc S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ?_
  rw [moveAt_plain _ trivial]
  rw [eq_self (3 : Stage)] at S
  have rest {l'} (sub : u.2 ⊆ l') (lg) : Rel T z ω ({ u.1 with state := u.1.state, book := u.1.book }, l') (v.1, { v.2 with log := lg }) := by
    have := R.flags (f := u.1.state.forged) (bk := u.1.book) (l₂ := lg) sub
    rwa [show ({ v.1 with state := { v.1.state with forged := u.1.state.forged }, book := u.1.book } : Mem p π) = v.1 by
      rw [← R.book, show u.1.state.forged = v.1.state.forged by rw [R.state]]] at this
  rcases hx : u.1.state.procs[n]? with _ | x
  · have hx' : v.1.state.procs[n]? = none := by
      rw [List.getElem?_eq_none_iff, ← R.shadows.length_eq]; exact List.getElem?_eq_none_iff.1 hx
    have e (s : State p π) (h : s.procs[n]? = none) : drive enc mat Γ H E z.public (.parts n g) s = pure ({}, s) := by
      simp only [drive, Move.proc, h]; cases s.record <;> rfl
    unfold mimic; simp only [Move.proc, hx']
    rw [shadowed_plain _ trivial _ _ _ [], e _ hx, e _ hx']
    exact Cp.pure fun _ => ⟨rfl, R⟩
  obtain ⟨s₁, mi, pt, hx'⟩ := R.shadow hx
  have F := S.procs n x hx
  obtain ⟨c, hc', -⟩ := F.task
  have hc' : u.1.state.record = some c := hc'
  unfold mimic; simp only [Move.proc, hx']
  by_cases q : x.halted = false ∧ x.seen.isSome
  swap
  · have e : drive enc mat Γ H E z.public (.parts n g) u.1.state = pure ({}, u.1.state) := by
      simp only [drive, Move.proc, hc', hx]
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
    (keys := z.public) (bk := u.1.book) g hc' hx hb q.1 hV u.2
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
  by_cases ok : w.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1
  swap; · rw [if_neg ok, if_neg fun a => ok a.2]; exact Cp.pure fun _ => ⟨rfl, rest sub.subset v.2.log⟩
  rw [if_pos ok]
  by_cases hm : 0 < #V.D
  swap
  · rw [if_neg fun a => hm a.1, Nat.eq_zero_of_not_pos hm]; exact Cp.pure fun _ => ⟨rfl, rest sub.subset v.2.log⟩
  have hs := tw.seen
  rw [hV] at hs
  obtain ⟨W, hW, e₁⟩ := Option.map_eq_some_iff.1 hs
  simp only [Prod.mk.injEq] at e₁
  have hN := Busy.card_le V.D
  obtain ⟨lg, e₂⟩ := lq_parts (T := T) (mat := mat) (ω := ω) (fun c => if c < w.length then g (block w.length #V.D c) else none) hy
    (by rw [tw.batch, hb]; rfl) (tw.halted.trans q.1) hW ((congrArg Prod.fst pl).trans hpl) (fun i hi A hA => by
      rw [if_pos hi] at hA
      rw [e₁.1]; exact ok.2 _ (Blocks.spec hm hi).1 A hA) (e₁.1 ▸ slot_inj ok.1 hm hN) v.2.log
  rw [if_pos ⟨hm, ok⟩, sim_map, sim_ideal, e₂]
  refine Cp.pure fun _ => ⟨congrArg (fun o => ({ values := o } : Sent p π)) ?_, rest sub.subset lg⟩
  rw [e₁.1, e₁.2.2]
  exact parts_values S hc hx hb hV tw.party (fun j hj => by rw [R.pads n x y hx hy b hb q.2 j hj, eq_self (3 : Stage)]) hm ok
end Gyre.Keyed.Typed.Lifted
