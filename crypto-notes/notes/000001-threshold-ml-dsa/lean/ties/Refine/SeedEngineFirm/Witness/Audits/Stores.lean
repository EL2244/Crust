import Refine.SeedEngineFirm.Witness.Plans.Audit
import Refine.SeedEngineFirm.Witness.Audits.Coins
import Refine.SeedEngine.Witness.Run
/-! # Stores for memories, and a party that opens a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Audits
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans
open Common (Bytes)

theorem exists_list {α : Type} {n : ℕ} (hn : n < 2 ^ 32) {p : ℕ → α → Prop} (h : ∀ i < n, ∃ a, p i a) :
    ∃ v : alloc.vec.Vec α, v.val.length = n ∧ ∀ i (h : i < v.val.length), p i v.val[i] := by
  choose f hf using h
  have e : (vec (List.ofFn fun i : Fin n => f i i.2)).val = List.ofFn fun i : Fin n => f i i.2 := vec_val (by simpa using hn)
  exact ⟨vec (List.ofFn fun i : Fin n => f i i.2), by simp [e], fun i hi => by simpa [e] using hf ..⟩
/-- A memory with no values and nothing handed in has a store, if its points and public vectors have words. -/
theorem exists_store {P : Plan} {m : Mem} (size : P.nodes.val.length < 2 ^ 32 ∧ P.publics.val.length < 2 ^ 32 ∧ P.steps.val.length < 2 ^ 32)
    (hp : ∀ w < P.nodes.val.length, ∃ d, IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d (m.points w))
    (hu : ∀ p < P.publics.val.length, ∃ d, IsPublic (deg P) (shown P p) d (m.publics p))
    (rest : m.values = noVecs ∧ m.handed = noVecs ∧ m.stars = []) (held : ∀ w h l, m.points w ≠ .two h l) : ∃ s, Stands P s m := by
  obtain ⟨a, ha⟩ := exists_list size.1 hp
  obtain ⟨b, hb⟩ := exists_list (p := fun w d => IsVec (deg P) 1 (node P w).ring (node P w).count.val d (m.values w)) size.1
    fun _ _ => ⟨.None, by rw [rest.1]; trivial⟩
  obtain ⟨c, hc⟩ := exists_list size.2.1 hu
  obtain ⟨d, hd⟩ := exists_list (p := fun p d => IsVec (deg P) 1 (step P p).ring (step P p).count.val d (m.handed p)) size.2.2
    fun _ _ => ⟨.None, by rw [rest.2.1]; trivial⟩
  exact ⟨⟨a, b, c, d, vec []⟩, ha, hb, hc, hd, by simp [rest.2.2], fun w _ h l e => absurd e (held w h l)⟩
/-- The first two vectors of a family are one, modulo q and modulo p. -/
def ones (w : ℕ) : Vec := if w = 0 then .q [1] else if w = 1 then .ten [1] else .none
theorem one_q (m a : ℕ) : IsVec m a .Residue 1 (.Residues (vec [1#u32])) (.q [1]) := by simp [IsVec, vec_val, Red, res, q]
theorem one_p (m a : ℕ) : IsVec m a .Short 1 (.Residues (vec [1#u32])) (.ten [1]) := by simp [IsVec, vec_val, RedS, resS]
theorem ones_typed {m a n : ℕ} {ring : ℕ → Ring} {count : ℕ → ℕ} (h : ring 0 = .Residue ∧ count 0 = 1 ∧ ring 1 = .Short ∧ count 1 = 1) :
    ∀ w < n, ∃ d, IsVec m a (ring w) (count w) d (ones w)
  | 0, _ => ⟨_, by rw [h.1, h.2.1]; exact one_q ..⟩
  | 1, _ => ⟨_, by rw [h.2.2.1, h.2.2.2]; exact one_p ..⟩
  | _ + 2, _ => ⟨.None, trivial⟩
theorem ones_narrow (w h l) : ones w ≠ .two h l := by unfold ones; split_ifs <;> simp
def zeros : Array U8 64#usize := Array.repeat 64#usize 0#u8
def oneName : Slice (Array U8 64#usize) := (Array.repeat 1#usize zeros).to_slice
theorem zeros_bytes : bytes zeros.val = nought := by simp [zeros, bytes, nought]; rfl
/-- Holder 0 opens a run among the first three holders, whose regions belong to attempt 0. -/
theorem opens (aes : Cipher) {k : keys.Keys} {P : Plan} (f : Fit k) (m : k.me.val = 0) (run : P.run = true) (t : P.terms = k.terms) (U : preparers P = 7)
    (s : P.seals = none) (names : ∀ G ∈ P.regions.val, G.«name».1.val = 0) (wait : ∀ n ∈ P.nodes.val, ¬ Local n.op) : ∃ x,
    Member.open aes k (bytes zeros.val) (oneName.val.map (bytes ·.val)) P (bytes zeros.val) = .ok x ∧ x.plan = P ∧ x.me = 0 ∧ x.On k ∧ x.stage = .Ready ∧
      x.phase = .Working ∧ x.done = 0 ∧ x.views = [nought] ∧ x.sent = [[]] ∧ x.names = [nought] ∧ x.tally = none ∧ x.works = [] ∧
      x.link = none ∧ x.coins = none ∧ x.claims = [] ∧ (∀ r : ℕ, x.waiting[r]! = []) ∧ x.mem.stars = [] ∧ x.mem.publics = noVecs ∧ x.crew = none ∧
      ∀ w, (node P w).op = .Given → x.mem.points w = .none := by
  have n : oneName.val.map (bytes ·.val) = [nought] := by simp [oneName, zeros_bytes]
  rw [n, zeros_bytes, Member.open, Online.start, if_pos ⟨by simp, run, t, by rw [U, m]; decide, by simp [GuardedAs, s, f.plain]⟩]
  simp only [Online.masks, Online.room]
  rw [if_neg]
  · refine ⟨_, rfl, rfl, m, ⟨rfl, rfl, t.symm, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r => ?_, by simp [Member.fresh, drawnOn],
      by ext; simp [Member.fresh, drawnOn, noVecs], rfl, fun w e => by simp [Member.fresh, drawnOn, e]⟩
    have (w) (h : w < P.nodes.val.length) : ¬ Local (node P w).op := wait _ (by rw [node, getElem!_pos _ w h]; exact List.getElem_mem h)
    simp only [Member.fresh, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases (List.range _)[r]? with
    | none => rfl
    | some a => simpa using fun w h l => absurd l (this w h)
  · rintro ⟨r, -, h1, h2⟩
    have := names (region P r) (by rw [region, getElem!_pos _ r h1]; exact List.getElem_mem h1)
    simp [this] at h2

end Refine.SeedEngineFirm.Met.Audits
