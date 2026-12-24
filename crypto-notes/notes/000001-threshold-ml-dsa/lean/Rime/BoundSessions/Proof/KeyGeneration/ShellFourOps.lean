import Rime.BoundSessions.Proof.KeyGeneration.ShellFourBytes
import Rime.BoundSessions.Proof.KeyGeneration.ShellInvLeft
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunOps
import Rime.Proof.KeyGeneration.ShellFourOps
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' calls unmask)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.Four
export Rime.Keygen.Shell.Four (mem_led)
end Rime.BoundSessions.Keygen.Shell.Four
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open eo eo_bind eo_mapM eo_pure ev ev_ask ev_each ev_map ev_ret)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read xor)
end Rime.BoundSessions.Wide
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {b : Box' T}
theorem opening_some (e : Party G → List Seed) {j : Party G} (n : dealtBy j ≠ []) : ∃ si, openingOf e j = some si := ⟨_, if_neg n⟩
theorem unmask_eq {V₂ : Dig} {e₃ : Party G → ThirdEntry G} {mine} {e : Party G → List Seed} (t : Test₄ (plainly g) i V₂ e₃ mine e) :
    unmask (fun j => (e₃ j).images) (fun j => List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((openingOf e j).getD 0))).2) =
    some fun C => (imOf (plainly g) V₂ e₃ (openingOf e) C).getD 0 := by
  have k (C : PieceSet G) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((openingOf e j).getD 0))).2)[k]?))) =
      imOf (plainly g) V₂ e₃ (openingOf e) C := by
    unfold imOf
    cases h : dealer C with
    | none => rfl
    | some j =>
      have n : dealtBy j ≠ [] := List.ne_nil_of_mem (mem_led h)
      obtain ⟨si, hs⟩ := opening_some e n
      have : (padsOf (plainly g) V₂ (openingOf e))[j.val]? = some (List.ofFn (at' g (.image V₂ j si)).2) := by
        simp only [padsOf, parties, List.getElem?_map, List.getElem?_eq_getElem (show j.val < (List.finRange G.n).length by simp),
          List.getElem_finRange, Option.map_some, Fin.cast_mk, Fin.eta, hs]; rfl
      simp only [Option.bind_eq_bind, Option.bind_some, this, if_neg n]; rw [hs]; rfl
  simp only [unmask, k]; rw [if_pos t.2.2.1]
theorem op_opened {V₂ ims y} {e₃ : Party G → ThirdEntry G} {mine} {e : Party G → List Seed} (o : Open b) (t : Test₄ (plainly g) i V₂ e₃ mine e)
    (h1 : b.image = some (V₂, ims, y)) (h2 : b.listed = some fun j => (e₃ j).images) (h3 : b.si = some ((openingOf e ld).getD 0))
    (h4 : ∀ y ∈ b.img, y = fun C => (imOf (plainly g) V₂ e₃ (openingOf e) C).getD 0) :
    wr g C' ld (OptionT.mk (call (Op.opened fun j => (openingOf e j).getD 0))) b = some (fun C => (imOf (plainly g) V₂ e₃ (openingOf e) C).getD 0,
      { b with img := some fun C => (imOf (plainly g) V₂ e₃ (openingOf e) C).getD 0 }) := by
  refine wr_op o (.opened fun j => (openingOf e j).getD 0) ?_ rfl
  have v : ev g (each G.n fun j => (fun r : Dig × (Fin (dealtBy j).length → Wide) => (r.1, List.ofFn r.2)) <$>
      if dealtBy j = [] then pure 0 else read C' ld 0 b (.image V₂ j ((openingOf e j).getD 0))) = some fun j =>
      ((if dealtBy j = [] then 0 else at' g (.image V₂ j ((openingOf e j).getD 0))).1, List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((openingOf e j).getD 0))).2) :=
    ev_each g fun j => by rw [ev_map, On.read_zero]; split_ifs <;> rfl
  simp only [act, h1, h2, eo_bind, eo_got, Option.bind_some, eo_must g h3, eo_up, v, unmask_eq t, eo_must g h4]
  rw [eo_must]
  · rfl
  · intro j n
    obtain ⟨si, hs⟩ := opening_some e n
    rw [if_neg n, hs]; exact t.2.1 j si hs
theorem op_load {E E' : PieceSet G → Pair} {k x img c rho sid A} (o : Open b) (h1 : b.piece = some (some x)) (h2 : b.img = some img)
    (h3 : b.seen = some (c, rho, sid, A)) (h4 : Honest i ∧ b.shares i = none) (h5 : (if i ∈ C'.1 then E else update E C' x.2) = E')
    (h6 : (∀ C ∈ held i, Common.image A (E' C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E' i S)) :
    wr g C' ld (OptionT.mk (call (Op.load i E k))) b = some (true, { b with shares := update b.shares i (some (E', k)) }) := by
  refine wr_op o (.load i E k) ?_ rfl
  simp only [act, h1, h2, h3, eo_bind, eo_got, Option.bind_some, eo_must g h4, h5, eo_must g h6, eo_pure]
theorem op_close {ms : Party G → ℕ} {σ rs σ' rs' gid} {k : Party G → Key} {x v : PieceSet G → Key} {u : Party G → Key} (o : Open b) (s : b.star = some ms)
    (hi : Honest i) (hl : Honest ld) (a : Has g b (ms i) σ rs) (a' : Has g b (ms ld) σ' rs')
    (h1 : (i, gid) ∉ b.macs ∧ ∀ c ∈ b.closed, c.1 ≠ i)
    (h2 : G.pairs → ∀ j, j ≠ i → if Honest j then eo g (pairKeyOf 0 b (min i j) (max i j)) = some (u j) else k j = u j)
    (h3 : ∀ C ∈ held i, v C = if C = C' then at' g (.dealDraw rs' (.seed C')) else x C) {z : Bytes}
    (h4 : z = flat (at' g (.dealDraw rs .root) :: (if G.pairs then (others i).map u else []) ++ (held i).map v))
    (h5 : (i, (boxOf (reads g i) i 0 gid z).2) ∉ b.pads) :
    wr g C' ld (OptionT.mk (call (Op.close i gid k x))) b = some (boxOf (reads g i) i 0 gid z,
      { b with closed := (i, gid, (boxOf (reads g i) i 0 gid z).2) :: b.closed }) := by
  refine wr_op o (.close i gid k x) ?_ rfl
  have e1 (p : G.pairs) : eo g ((others i).mapM fun j => if Honest j then pairKeyOf 0 b (min i j) (max i j) else pure (k j)) = some ((others i).map u) :=
    eo_mapM g fun j hj => by have := h2 p j (by simpa [others] using hj); split_ifs at * <;> simp [this]
  have e2 : eo g ((held i).mapM fun C => if C = C' then dealOf 0 b (ms ld) (.seed C') else pure (x C)) = some ((held i).map v) :=
    eo_mapM g fun C hC => by rw [h3 C hC]; split_ifs; exacts [eo_dealOf a' _, rfl]
  have e3 : eo g (rootOf 0 b i) = some (at' g (.dealDraw rs .root)) := by simp [rootOf, eo_starOf a s hi, eo_dealOf a]
  have h5' : (i, g (.inr (.seed i (.mac gid (number i) z)))) ∉ b.pads := h5
  by_cases p : G.pairs = true <;> simp only [p, if_true, if_false, Bool.false_eq_true] at h4 <;> subst h4 <;>
    simp only [act, eo_starOf a' s hl, eo_bind, Option.bind_some, eo_must g (⟨hi, h1⟩ : _ ∧ _), Nat.reduceLeDiff, if_false, p, if_true, e1, e2, e3,
      eo_pure, eo_up, Bool.false_eq_true, cell, call, ev_ask, ev_ret] <;> (erw [eo_must g h5']; rfl)
end Rime.BoundSessions.Keygen.Shell.Four
