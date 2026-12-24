import RimeCapped.Keygen.Proof.ShellInvLeft
import RimeCapped.Keygen.Proof.ShellRunOps
open Common
noncomputable section
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common RimeCapped.Keygen.Hops.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {b : Box' T}
theorem mem_parts (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem mem_led {C : PieceSet G} {j : Party G} (h : dealer C = some j) : C ∈ dealtBy j := by simp [dealtBy, mem_parts, h]
theorem mem_sent {C : PieceSet G} {j : Party G} (h : dealer C = some j) (k : C ∈ held i) : C ∈ sent j i := by
  simp only [sent, List.mem_filter, mem_led h, true_and]; exact (List.mem_filter.1 k).2
theorem lead_le {C : PieceSet G} {j : Party G} (h : dealer C = some j) (k : C ∈ held i) : j ≤ i := by
  by_contra n
  obtain ⟨-, l, l', e, a⟩ := List.find?_eq_some_iff_append.1 h
  have s := List.pairwise_lt_finRange G.n
  have m := List.mem_finRange i
  rw [e] at s m
  rcases List.mem_append.1 m with m | m
  · simpa [(List.mem_filter.1 k).2] using a i m
  · rcases List.mem_cons.1 m with m | m
    · exact n m.ge
    · exact n (List.rel_of_pairwise_cons (List.pairwise_append.1 s).2.1 m).le
theorem unmask_eq {V₂ : Dig} {e₃ : Party G → ThirdEntry G} {mine} {e : Party G → Option Seed} (t : Test₄ (plainly g) i V₂ e₃ mine e) :
    unmask (fun j => (e₃ j).images) (fun j => List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((e j).getD 0))).2) =
    some fun C => (imOf (plainly g) V₂ e₃ e C).getD 0 := by
  have k (C : PieceSet G) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((e j).getD 0))).2)[k]?))) =
      imOf (plainly g) V₂ e₃ e C := by
    unfold imOf
    cases h : dealer C with
    | none => rfl
    | some j =>
      have n : dealtBy j ≠ [] := List.ne_nil_of_mem (mem_led h)
      obtain ⟨si, hs⟩ := Option.isSome_iff_exists.1 ((t.1.2 j).2 n)
      have : (padsOf (plainly g) V₂ e)[j.val]? = some (List.ofFn (at' g (.image V₂ j si)).2) := by
        simp only [padsOf, parties, List.getElem?_map, List.getElem?_eq_getElem (show j.val < (List.finRange G.n).length by simp),
          List.getElem_finRange, Option.map_some, Fin.cast_mk, Fin.eta, hs]; rfl
      simp only [Option.bind_eq_bind, Option.bind_some, this, if_neg n]; rw [hs]; rfl
  simp only [unmask, k]; rw [if_pos t.2.2.1]
theorem op_opened {V₂ ims y} {e₃ : Party G → ThirdEntry G} {mine} {e : Party G → Option Seed} (o : Open b) (t : Test₄ (plainly g) i V₂ e₃ mine e)
    (h1 : b.image = some (V₂, ims, y)) (h2 : b.listed = some fun j => (e₃ j).images) (h3 : b.si = some ((e ld).getD 0))
    (h4 : ∀ y ∈ b.img, y = fun C => (imOf (plainly g) V₂ e₃ e C).getD 0) :
    wr g C' ld (OptionT.mk (call (Op.opened fun j => (e j).getD 0))) b = some (fun C => (imOf (plainly g) V₂ e₃ e C).getD 0,
      { b with img := some fun C => (imOf (plainly g) V₂ e₃ e C).getD 0 }) := by
  refine wr_op o (.opened fun j => (e j).getD 0) ?_ rfl
  have v : ev g (each G.n fun j => (fun r : Dig × (Fin (dealtBy j).length → Wide) => (r.1, List.ofFn r.2)) <$>
      if dealtBy j = [] then pure 0 else read C' ld 0 b (.image V₂ j ((e j).getD 0))) = some fun j =>
      ((if dealtBy j = [] then 0 else at' g (.image V₂ j ((e j).getD 0))).1, List.ofFn (if dealtBy j = [] then 0 else at' g (.image V₂ j ((e j).getD 0))).2) :=
    ev_each g fun j => by rw [ev_map, On.read_zero]; split_ifs <;> rfl
  simp only [act, h1, h2, eo_bind, eo_got, Option.bind_some, eo_must g h3, eo_up, v, unmask_eq t, eo_must g h4]
  rw [eo_must]
  · rfl
  · intro j n
    obtain ⟨si, hs⟩ := Option.isSome_iff_exists.1 ((t.1.2 j).2 n)
    rw [if_neg n, hs]; exact t.2.1 j si hs
theorem op_load {E E' : PieceSet G → Pair} {k x img c rho sid A} (o : Open b) (h1 : b.piece = some (some x)) (h2 : b.img = some img)
    (h3 : b.seen = some (c, rho, sid, A)) (h4 : Honest i ∧ b.shares i = none) (h5 : (if i ∈ C'.1 then E else update E C' x.2) = E')
    (h6 : ∀ C ∈ held i, G.image A (E' C) = img C) :
    wr g C' ld (OptionT.mk (call (Op.load i E k))) b = some (true, { b with shares := update b.shares i (some (E', k)) }) := by
  refine wr_op o (.load i E k) ?_ rfl
  simp only [act, h1, h2, h3, eo_bind, eo_got, Option.bind_some, eo_must g h4, h5, eo_must g h6, eo_pure]
theorem op_close {ms : Party G → ℕ} {σ rs σ' rs' gid} {k : Party G → Key} {x v : PieceSet G → Key × Fin 64} {u : Party G → Key} {E}
    (o : Open b) (s : b.star = some ms) (h0 : b.piece = some (some E))
    (hi : Honest i) (hl : Honest ld) (a : Has g b (ms i) σ rs) (a' : Has g b (ms ld) σ' rs')
    (h1 : (i, gid) ∉ b.macs ∧ ∀ c ∈ b.closed, c.1 ≠ i)
    (h2 : G.pairs → ∀ j, j ≠ i → if Honest j then eo g (pairKeyOf 0 b (min i j) (max i j)) = some (u j) else k j = u j)
    (h3 : ∀ C ∈ held i, v C = if C = C' then (at' g (.dealDraw rs' (.seed C')), E.1.1) else x C) {z : Bytes}
    (h4 : z = packed (at' g (.dealDraw rs .root) :: (if G.pairs then (others i).map u else [])) ((held i).map v))
    (h5 : (i, (boxOf (reads g i) i 0 gid z).2) ∉ b.pads) :
    wr g C' ld (OptionT.mk (call (Op.close i gid k x))) b = some (boxOf (reads g i) i 0 gid z,
      { b with closed := (i, gid, (boxOf (reads g i) i 0 gid z).2) :: b.closed }) := by
  refine wr_op o (.close i gid k x) ?_ rfl
  have e1 (p : G.pairs) : eo g ((others i).mapM fun j => if Honest j then pairKeyOf 0 b (min i j) (max i j) else pure (k j)) = some ((others i).map u) :=
    eo_mapM g fun j hj => by have := h2 p j (by simpa [others] using hj); split_ifs at * <;> simp [this]
  have e2 : eo g ((held i).mapM fun C => if C = C' then (·, E.1.1) <$> dealOf 0 b (ms ld) (.seed C') else pure (x C)) = some ((held i).map v) :=
    eo_mapM g fun C hC => by rw [h3 C hC]; split_ifs; exacts [by rw [eo_map, eo_dealOf a' _]; rfl, rfl]
  have e3 : eo g (rootOf 0 b i) = some (at' g (.dealDraw rs .root)) := by simp [rootOf, eo_starOf a s hi, eo_dealOf a]
  have h5' : (i, g (.inr (.seed i (.mac gid (number i) z)))) ∉ b.pads := h5
  by_cases p : G.pairs = true <;> simp only [p, if_true, if_false, Bool.false_eq_true] at h4 <;> subst h4 <;>
    simp only [act, eo_starOf a' s hl, eo_bind, Option.bind_some, eo_must g (⟨hi, h1⟩ : _ ∧ _), Nat.reduceLeDiff, if_false, p, if_true, h0, eo_got, e1, e2, e3,
      eo_pure, eo_up, Bool.false_eq_true, cell, call, ev_ask, ev_ret] <;> (erw [eo_must g h5']; rfl)
end RimeCapped.Keygen.Hops.Shell.Four
