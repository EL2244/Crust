import Refine.Glaze.Proof.Carried.StartGame
import Refine.Glaze.Proof.Game.Fair
import Refine.Glaze.Proof.Game.Join
import Refine.Glaze.Proof.Honest.Read
/-! # Pool1 in the text, on a table -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables}

theorem mapM_run {α β : Type} (f : α → Run β) (v : α → β) (P : α → Prop) (e : Abort) : ∀ l : List α,
    (∀ k ∈ l, (f k).run = some (if P k then .ok (v k) else .error e)) →
    (l.mapM f).run = some (if ∀ k ∈ l, P k then .ok (l.map v) else .error e)
  | [], _ => by rw [if_pos nofun]; rfl
  | a :: l, h => by
    rw [List.mapM_cons, ExceptT.run_bind, h a (by simp)]
    by_cases c : P a
    · rw [if_pos c]
      show ExceptT.run (l.mapM f >>= _) = _
      rw [ExceptT.run_bind, mapM_run f v P e l fun k hk => h k (by simp [hk])]
      by_cases d : ∀ k ∈ l, P k
      · rw [if_pos d, if_pos (by simpa [c] using d)]; rfl
      · rw [if_neg d, if_neg fun x => d fun k hk => x k (by simp [hk])]; rfl
    · rw [if_neg c, if_neg fun x => c (x a (by simp))]; rfl
theorem str_string (w : ℕ) (f : Flow) (i : ℕ) : str (string w f i) = read f i w := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun n _ _ => by simp [str, string, Mldsa.read]
theorem range_at {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (h : k < n) : ((List.range n).map f)[k]! = f k := by simp [h]
theorem other_stream (X : Outer) (d i S f) {l : String} (h : l ≠ "glaze/commit") :
    (programsFor (Y := Y) X d i S f).H l = X.H l := funext fun _ => funext fun _ => if_neg fun a => h a.1
theorem row_facts {ρ : Row} (h : ρ ∈ rows) : 2 ≤ ρ.K ∧ ρ.N < 2 ^ 16 ∧ 0 < ρ.D ∧ ρ.D < q := by
  revert ρ; decide

variable (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (s : Y.S.State) (id : B32) (S : Finset (Party Y.ρ)) (B : ℕ)
def fixedAt (n : ℕ) : Fixed := let e := entryAt i u s S n; ⟨.ofFn e.2, .ofFn e.1.a, e.1.j.val, e.1.j'.val⟩
theorem fixedAt_eq (n : ℕ) : fixedAt i u s S n = (let a := Sample.direction (List.ofFn fun t => (series Y.shape).normal ((u.fixing n).1 t))
    ⟨a, a.map (roundedUp · 68), (u.fixing n).2.1.val, (u.fixing n).2.2.val⟩) := by
  have l : (Sample.direction (List.ofFn fun t => (series Y.shape).normal ((u.fixing n).1 t))).length = 257 := by
    rw [Sample.direction, List.length_map, List.length_ofFn]
  show Fixed.mk (List.ofFn fun e : Fin 257 => (Sample.direction _)[e.val]!)
    (List.ofFn fun e : Fin 257 => round ((2 : ℝ) ^ 12 * (((Sample.direction _)[e.val]! : ℤ) / 2 ^ 80))) _ _ = _
  generalize Sample.direction _ = d at l ⊢
  congr 1
  · exact (ofFn_take _ _ l.ge).trans (List.take_of_length_le l.le)
  · refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, l]) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_map, getElem!_pos d _ (by rwa [List.length_map] at h2), ← round_up _ _ (by norm_num)]
    congr 1
    ring
/-- The pool that Pool1 makes. -/
def poolAt (w : ℕ → Glaze.Game.Coin) (f : ℕ → Front) (H : Hash) : Pool :=
  let m := madeOf g id i B (leafAt g i u s id S B w) (blockAt g i u s id S) f u.salts
  let set := across (G := Y.G) S (·.val)
  let digests := (List.range B).map fun b => str (widen (f b).digest)
  { id := str id, set, place := set.idxOf i.val, blocks := B
    coins := (List.range (B * Y.ρ.K)).map fun n => coin ((round₁ g i s id S B w).coins n)
    fixed := (List.range (B * Y.ρ.K)).map (fixedAt i u s S), seeds := (List.range B).map fun b => str (u.seeds b), digests
    salts := (List.range (B * Y.ρ.K)).map fun n => str (u.salts n)
    tree := levels H (digests ++ (List.range (B * Y.ρ.K)).map fun n =>
      str (widen (argued g (.entries (id, i, n / Y.ρ.K) (n % Y.ρ.K) (m.leaf n).1 (u.salts n)))))
    tossSecret := str (u.secrets 0), tossCommit := digest H "glaze/toss-commit" [str id, two i, str (u.secrets 0)]
    checkSecret := str (u.secrets 1), checkCommit := digest H "glaze/check-toss-commit" [str id, two i, str (u.secrets 1)]
    roots := [], tossCommits := [], checkCommits := [], link := .started, toss := none, state := .replicate B .fresh }

theorem kappa_take (κ : Fin 128 → ℤ) : (Vector.ofFn (selfAdjoint κ) : R).toList.take 128 = List.ofFn κ := by
  rw [Vector.toList_ofFn]
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun k h1 h2 => ?_
  have : k < 128 := by rwa [List.length_ofFn] at h2
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn, Glaze.Game.selfAdjoint, dif_pos this]

theorem make_text {X : Outer} {φ} (hX : ReadsAll X g φ B) (hρ : Y.ρ ∈ rows) (d : Public × Ledger Y.G × Vault Y.G)
    (hd : s.1.1.1.2.2.key = d.2.2.key) (short : Short (Y.Δ.shape (Y.Δ.rest d.2.2.key S i))) (seed : B32) (hu : u = supplied g i seed (.inr (.pool1 id S B))) (small : B * Y.ρ.K < 2 ^ 16)
    (w) {f : ℕ → Front} (hf : ∀ b, fixed (argued g) ((blockAt g i u s id S b).commit (Γ := Y.G) (id, i, b)) = .pure (f b)) (t : Flow) :
    let O := programsFor X d i S t; let p := poolAt (g := g) i u s id S B w f O.H
    (∀ n < B * Y.ρ.K, ∃ f a j, Sample.fix f a = some (fixedAt i u s S n, j)) ∧
    (Pool.make O (Y.numbers X d.1) (keyFor X d i S) p.id p.set p.place B p.coins (str seed)).run =
      some (if ∀ n < B * Y.ρ.K, (entryAt i u s S n).1.Fits then .ok p else .error .nobody) := by
  intro O p
  obtain ⟨j, hj⟩ := hX.gives (.inr (.pool seed id i B)) rfl (by
    have : 1 ≤ Y.ρ.K := by
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
    exact (Nat.le_mul_of_pos_right B this).trans_lt small)
  unfold pooled at hj
  obtain ⟨⟨x, a⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hj
  generalize hF : stream X.H "glaze/pool" [str seed, str id, two i] = F at h1 h2
  have hv := (congrArg Prod.fst h2).symm
  dsimp only at hv
  have xl : x.length = B * Y.ρ.K := draws_length h1
  have K := row_facts hρ
  have fx : draws (Sample.fix F) (B * Y.ρ.K) 0 = some (p.fixed, a) := by
    rw [show Sample.fix F = _ from funext (fixed_eq Y.shape F), draws_map (d := fixing F) fun y : Streams.Fixing =>
      let a := Sample.direction (List.ofFn fun t => (series Y.shape).normal (y.1 t)); (⟨a, a.map (roundedUp · 68), y.2.1.val, y.2.2.val⟩ : Fixed), h1, Option.map_some]
    refine congrArg (fun l => some (l, a)) (List.ext_getElem (by rw [List.length_map, xl]; exact ((List.length_map _).trans List.length_range).symm) fun n a b => ?_)
    have hn : n < B * Y.ρ.K := by rwa [List.length_map, xl] at a
    have : u.fixing n = x[n]'(xl ▸ hn) := by
      rw [hu]; show Streams.along _ n = _
      rw [Streams.along, dif_pos hn, hv]; simp [xl, hn]
    simp only [p, poolAt, List.getElem_map, List.getElem_range, fixedAt_eq, this]
  have sd : ((List.range B).map fun b => read F (a + 32 * b) 32) = p.seeds := List.map_congr_left fun b hb => by
    rw [hu]; show _ = str (Streams.along _ b)
    rw [Streams.along, dif_pos (List.mem_range.1 hb), hv]; exact (str_string ..).symm
  have sl : ((List.range (B * Y.ρ.K)).map fun k => read F (a + 32 * B + 24 * k) 24) = p.salts := List.map_congr_left fun b hb => by
    rw [hu]; show _ = str (Streams.along _ b)
    rw [Streams.along, dif_pos (List.mem_range.1 hb), hv]; exact (str_string ..).symm
  have s0 : read F (a + 32 * B + 24 * (B * Y.ρ.K)) 32 = str (u.secrets 0) := by
    rw [hu]; show _ = str (Streams.along (g (.inr (.pool seed id i B))).2.2.2 0)
    rw [Streams.along, dif_pos (by norm_num), hv]; exact (str_string ..).symm
  have s1 : read F (a + 32 * B + 24 * (B * Y.ρ.K) + 32) 32 = str (u.secrets 1) := by
    rw [hu]; show _ = str (Streams.along (g (.inr (.pool seed id i B))).2.2.2 1)
    rw [Streams.along, dif_pos (by norm_num), hv]; exact (str_string ..).symm
  have cl : p.coins.length = B * Y.ρ.K := by simp [p, poolAt]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨-, all⟩ := draws_all (P := fun x => ∃ f i j, Sample.fix f i = some (x, j)) (fun i x e => ⟨_, i, x.2, e⟩) fx
    exact all _ (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)
  have kap : (keyFor X d i S).kappa.toList.take 128 = List.ofFn (Y.Δ.shape (Y.Δ.rest s.1.1.1.2.2.key S i)) := by rw [hd]; exact kappa_take _
  have div (n) (h : n < B * Y.ρ.K) : n / Y.ρ.K < B := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h)
  have Bl : B < 2 ^ 16 := lt_of_le_of_lt (Nat.le_mul_of_pos_right B (by omega)) small
  unfold Pool.make
  have eF : stream O.H "glaze/pool" [str seed, p.id, two (keyFor X d i S).id] = F := by
    rw [← hF, stream, stream, other_stream X d i S t (by decide)]; rfl
  have ef : O.fix = Sample.fix := by simp only [O, programsFor]
  have eb : O.blockCommit = X.blockCommit ∧ O.leaf = X.leaf ∧ O.leafDigest = X.leafDigest := by simp only [O, programsFor, and_self]
  have cx (b) : context p.id (keyFor X d i S).id b = named (Y := Y) (id, i, b) := by simp only [p, poolAt, keyFor, named]
  rw [eF, cl, ef]
  dsimp only
  rw [fx]
  show ExceptT.run (List.mapM _ _ >>= _) = _
  rw [sd, ExceptT.run_bind, mapM_run _ (fun b => str (widen (f b).digest)) (fun _ => True) .nobody _ fun b hb => ?_, if_pos fun _ _ => trivial]
  swap
  · have hb := List.mem_range.1 hb
    rw [show p.seeds[b]! = _ from range_at _ hb, kap, eb.1, cx, hX.commits (id, i, b) (u.seeds b) _ (f b) (hd ▸ short) (hb.trans Bl) (hf b), if_pos trivial]
    rfl
  rw [Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [show (Y.numbers X d.1).salt = 24 from rfl, show (Y.numbers X d.1).perBlock = Y.ρ.K from rfl, sl, s0, s1, ExceptT.run_bind,
    mapM_run _ (fun n => str (widen (argued g (.entries (id, i, n / Y.ρ.K) (n % Y.ρ.K)
      ((madeOf g id i B (leafAt g i u s id S B w) (blockAt g i u s id S) f u.salts).leaf n).1 (u.salts n)))))
      (fun n => (entryAt i u s S n).1.Fits) .nobody _ fun n hn => ?_]
  · simp only [List.mem_range]
    split <;> rfl
  · have hn := List.mem_range.1 hn
    have lf : leafAt g i u s id S B w n = ((entryAt i u s S n).1, ((round₁ g i s id S B w).coins n).1, ((round₁ g i s id S B w).coins n).2.1) :=
      if_pos hn
    have be : (keyFor X d i S).before p.fixed[n]! p.coins[n]! = before (leafAt g i u s id S B w n) := by
      rw [show p.fixed[n]! = _ from range_at _ hn, show p.coins[n]! = _ from range_at _ hn, Key.before, kap, lf]
      simp only [fixedAt, before, coin, entryAt]
    rw [show p.seeds[n / Y.ρ.K]! = _ from range_at _ (div n hn), show p.salts[n]! = _ from range_at _ hn, be, ExceptT.run_bind, eb.2.1, eb.2.2, cx,
      hX.opens (id, i, n / Y.ρ.K) (u.seeds _) _ ((div n hn).trans Bl), lf]
    by_cases c : (entryAt i u s S n).1.Fits
    · rw [if_pos c, if_pos c]
      have := hX.gives (.inl (.inr (.inr (.entries (id, i, n / Y.ρ.K) (n % Y.ρ.K)
        ((madeOf g id i B (leafAt g i u s id S B w) (blockAt g i u s id S) f u.salts).leaf n).1 (u.salts n))))) ((div n hn).trans Bl)
        ((Nat.mod_le _ _).trans_lt (hn.trans small))
      refine congrArg (fun x => some (Except.ok x)) (Eq.trans ?_ this)
      simp only [madeOf, if_pos hn, lf]
      rfl
    · rw [if_neg c, if_neg c]; rfl

end Refine.Glaze.Play
