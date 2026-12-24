import Refine.OgiveGame.Proof.Commit.Draws
/-! # What Commit of the text gives on a table -/
noncomputable section
namespace Refine.Ogive.Play.Committing
open Classical Finset Function Common
open Common.Hop (eval)
open Rust (le)
open _root_.Ogive (Hash below padsOf sdOf drawn ownValues ownCell eval_sdOf whole_eq_some whole_eq_none)
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {b : Bytes} {n : ℕ}

theorem admits_all (h : K.admits b = .ok n) : K.pool (b.take 16) = .ok n ∧ 1 ≤ num b 18 1 ∧ num b 18 1 ≤ 64 ∧ K.pools[n]!.next ≤ num b 16 2 ∧
    num b 16 2 + num b 18 1 ≤ K.pools[n]!.J := by
  simp only [Keeper.admits, readHead, Single.bind_ok, Single.need_ok, Single.pure_ok] at h
  obtain ⟨-, -, m, h1, -, h2, rfl⟩ := h
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩

/-- The keeper after (B0), and the link string in the reply. -/
def moved (K : Keeper) (b : Bytes) (n : ℕ) : Keeper := { K with pools := K.pools.set n { K.pools[n]! with next := num b 16 2 + num b 18 1 } }
def linkBytes (φ : Fns) (K : Keeper) (x : Pool) : Bytes := xor (linkPad φ K.s x K.s.i) (x.links.head!.H φ "link" [le 2 x.mate] 32)
variable {pid : Hash} {P : Held Y} (hs : K.s.g = Y.group W.a W.t ∧ K.s.i = i + 1 ∧ K.s.key = keyName (i + 1) ∧ K.s.seed = seedName)
  (e : K.admits b = .ok n) (hx : PoolIs W i K.pools[n]! pid P)
include hs e hx
theorem commit_text : let φ := W.K.φ W.g 0; let a := num b 16 2; let c := num b 18 1; let cell := ownCell W.g i pid a c
    match padsOf c cell.2 with
    | none => K.commit φ b = (moved K b n, .error .nobody)
    | some pad => match ownValues W.g W.a.2 pid P a c with
      | none => K.commit φ b = ((moved K b n).forget (b.take 16), .error .nobody)
      | some v => ∃ ds : List (List Ogive.Drawn), ds.length = c ∧ (∀ m < c, DrawnIs W pid P (a + m) ds[m]!) ∧ K.commit φ b =
        ({ K with pools := K.pools.set n { K.pools[n]! with next := a + c }
                  blocks := K.blocks ++ [⟨b.take 16, a, c, bits (eval W.g (sdOf (f := f) i pid a c)), bits cell.1, ds, none⟩] },
          .ok (bits cell.1 ++ (first c (below c fun t => Y.Γ.ρ.part f (v t) P.p + pad t)).flatMap (Y.ρ.enc <| vals ·) ++
            if f = .three then [] else linkBytes φ K K.pools[n]!)) := by
  intro φ a c cell
  obtain ⟨-, c1, c2, -, c4⟩ := admits_all e
  have J := hx.counts
  have ha : a < 2 ^ 16 := by omega
  have sd : φ.F (K.s.key K.s.i) TAG 0 (φ.H K.s.g.τ.form "token" [K.s.g.gid, K.pools[n]!.pid, le 2 a, le 2 c, le 2 K.s.i]) 48 =
      bits (eval W.g (sdOf (f := f) i pid a c)) := by
    have t := (reads W 0).1 (.token pid a c i) ha (by omega)
    rw [hs.1, hs.2.2.1, hs.2.1, hx.names.2.2.1, eval_sdOf]
    exact (congrArg (φ.F _ TAG 0 · 48) t).trans ((reads W 0).2 (.tag i _))
  have cm : commitment φ K.s.g K.pools[n]!.pid a c K.s.i (bits (eval W.g (sdOf (f := f) i pid a c))) =
      (bits cell.1, (padsOf c cell.2).map fun x => (first c x).map vals) := by
    rw [hs.1, hs.2.1, hx.names.2.2.1]
    exact (reads W 0).1 (.commit pid a c i _) ha c2
  simp only [Keeper.commit, e, readHead]
  rw [sd, cm]
  rcases padsOf c cell.2 with _ | pad
  · rfl
  simp only [Option.map_some]
  have pads (m) (hm : m < c) : ((first c pad).map vals)[m]! = vals (pad ⟨m, by omega⟩) := by
    rw [getElem!_pos _ _ (by simp [first]; omega)]; simp [first, -List.ofFn_succ]
  rw [hs.1]
  rcases o : ownValues W.g W.a.2 pid P a c with _ | v
  · obtain ⟨t, o⟩ := whole_eq_none.1 o
    obtain ⟨u, o⟩ := whole_eq_none.1 o
    split at o
    swap; · cases o
    rename_i h
    rw [mapM_fail _ _ ⟨t.val, List.mem_range.2 h.1, attempt_none (x := { K.pools[n]! with next := a + c }) hx.links hx.names.2.2.2
      (by have := t.2; omega) _ ⟨u, h.2, o⟩⟩]
    rfl
  have o := fun t u => whole_eq_some.1 (whole_eq_some.1 o t) u
  obtain ⟨y, ey, r⟩ := mapM_all (fun m => attempt φ (Y.group W.a W.t) { K.pools[n]! with next := a + c } (a + m) ((first c pad).map vals)[m]!)
    (fun m d => ∃ h : m < 64, d.2 = Y.ρ.enc (vals (Y.Γ.ρ.part f (v ⟨m, h⟩) P.p + pad ⟨m, h⟩)) ∧ DrawnIs W pid P (a + m) d.1) (List.range c)
    fun m hm => by
      have hm := List.mem_range.1 hm
      obtain ⟨d, ed, hd⟩ := attempt_some (x := { K.pools[n]! with next := a + c }) (j := a + m) hx.links hx.names.2.2.2 hx.set.2.2.2.1 (by omega)
        (pad ⟨m, by omega⟩) (v ⟨m, by omega⟩) fun u hu => by have := o ⟨m, by omega⟩ u; rwa [if_pos ⟨hm, hu⟩] at this
      exact ⟨_, by rw [pads m hm]; exact ed, by omega, rfl, hd⟩
  have len : y.length = c := by simpa using r.length_eq
  have at' (m) (hm : m < c) := (List.forall₂_iff_get.1 r).2 m (by omega) (by simpa using hm)
  refine ⟨y.map (·.1), by simpa using len, fun m hm => ?_, ?_⟩
  · obtain ⟨_, -, d⟩ := at' m hm
    rw [getElem!_pos _ _ (by simpa [len] using hm)]
    simpa using d
  rw [ey]
  have bytes : y.flatMap (·.2) = (first c (below c fun t => Y.Γ.ρ.part f (v t) P.p + pad t)).flatMap (Y.ρ.enc <| vals ·) := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp [first, len]; omega) fun m h1 _ => ?_
    have hm : m < c := by simpa [len] using h1
    obtain ⟨_, d, -⟩ := at' m hm
    simpa [first, below, hm, -List.ofFn_succ] using d
  have form : (Y.group W.a W.t).τ.form = .three ↔ f = .three := three_iff
  simp only [bytes, form]
  rfl
end Refine.Ogive.Play.Committing
