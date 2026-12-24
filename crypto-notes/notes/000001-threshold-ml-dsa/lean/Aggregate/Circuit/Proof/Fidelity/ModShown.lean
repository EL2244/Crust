import Aggregate.Circuit.Proof.Fidelity.ModShownFold
import Aggregate.Circuit.Proof.Fidelity.ModShownRead
import Aggregate.Inner.Proof.Events.Top
import Aggregate.Inner.Proof.Game.Fold
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown

open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.FoldGame hiding foldGame Miss doomedAfter g_congr linked_iff
open Aggregate.Iop.Events (Index Call digOf regDig Bundle Snd Five todo_length)
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok kindOf_eq head_eq Parsed parsed fold_ok fold_ok_game derived_of sizes_one Got got_all opening_eq FoldShown fold_shown spread lists_linked dig_called climb_up
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading foldGame foldTable Miss Serves)
open Aggregate.Iop.Mod.InnerGame.FoldProof (linked_iff g_congr)

namespace Aggregate.Iop.Mod.Fidelity

open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (Shown.System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}
  {s : sorts.Salt}

theorem dig_called {u} {a : ℕ → K} (h : ∀ i < 7, a i = wide s i) {dom : ℕ} (hd : dom < 2 ^ 24 ∧ dom ≠ 0x29)
    {w : List K} (hc : w.length < 2 ^ 24 ∧ Agrees (Shown.unit u) D (.hash s (label 0 dom) (input w))) :
    digOf (game ys d) D s (label 0 dom) (input w) = some fun i : Fin 7 => hashK (Shown.unit u) a dom w i := by
  obtain ⟨hl, v, hv, h2⟩ := hc
  rw [digOf, hv, Option.map_some]
  congr 1
  funext i
  have := h2 i
  simp only [label, input, dif_pos hl, Fin.val_ofNat, Nat.mod_eq_of_lt hd.1] at this
  exact this.trans (hash_zero h dom hd.2 w i)

theorem climb_up {u} {a top : ℕ → K} (h : ∀ i < 7, a i = wide s i) (com : index.Com) (t : ℕ) :
    ∀ (kids : List (List K)) (ss : List sorts.Dig) (cur : ℕ → K),
    Events.climb (game ys d) D s com t ss = some (fun i : Fin 7 => cur i) →
    (∀ w ∈ kids, w.length < 2 ^ 24 ∧ Agrees (Shown.unit u) D (.hash s (label 0 0x1e) (input w))) →
    Climbs (Shown.unit u) a top cur ((List.range' ss.length kids.length).map fun l =>
      if t.testBit l then 1 else 0) kids →
    ∃ free : List sorts.Dig, free.length = ss.length + kids.length ∧
      Events.climb (game ys d) D s com t free = some fun i : Fin 7 => top i
  | [], ss, cur, hc, _, hk => ⟨ss, rfl, by
      rw [hc]; congr 1; funext i; exact hk i i.2⟩
  | k :: ks, ss, cur, hc, hw, hk => by
    rw [List.length_cons, List.range'_succ, List.map_cons] at hk
    obtain ⟨h14, hcur, hk⟩ := hk
    have hd := dig_called (ys := ys) (d := d) h (by norm_num) (hw k List.mem_cons_self)
    have two : List.ofFn (digest k 0) ++ List.ofFn (digest k 1) = k := by
      refine List.ext_getElem (by simp [h14]) fun i h1 h2 => ?_
      by_cases hi : i < 7
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn, digest,
          List.getD_eq_getElem _ _ (by simpa using h2)]
        simp
      · rw [List.getElem_append_right (by simpa using hi), List.getElem_ofFn, digest,
          List.getD_eq_getElem _ _ (by simp; omega)]
        congr 1; simp; omega
    have nd : index.node (digest k 0) (digest k 1) = input k := by
      rw [input, dif_pos (by omega)]; exact Subtype.ext two
    obtain ⟨free, hl, hf⟩ := climb_up h com t ks
      ((if t.testBit ss.length then digest k 0 else digest k 1) :: ss) (hashK (Shown.unit u) a 0x1e k)
      (by
        rw [Events.climb, hc, Option.bind_some, ← hd, ← nd]
        by_cases hb : t.testBit ss.length
        · have : (fun i : Fin 7 => cur i) = digest k 1 := funext fun i => by
            simpa [hb, digest] using hcur i i.2
          rw [if_pos hb, if_pos hb, this]; rfl
        · have : (fun i : Fin 7 => cur i) = digest k 0 := funext fun i => by
            simpa [hb, digest] using hcur i i.2
          rw [if_neg hb, if_neg hb, this]; rfl)
      (fun w h' => hw w (List.mem_cons_of_mem _ h')) (by simpa using hk)
    exact ⟨free, by rw [hl]; simp; omega, hf⟩

theorem FoldShown.accepted {eA} (ok : Tested ys d) {p : Play β} {L} (hR : Ruled ys d eA D p)
    (hs : FoldShown ys d D p.toPlay L)
    (hacc : ClaimFold.Holds (foldTable (foldOf p.toPlay L) fun c => (p.msgList c).map Subtype.val)
      (Fold.acc (Shown.unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6))) :
    (foldReader ys).Admits p.fold.start (foldOf p.toPlay L) ∧ (foldGame (foldReader ys) (game ys d)).Accepted D
      ⟨p.fold, (List.range p.y.pinned.k).map p.msgList, p.call.word 0, fun _ => none⟩ := by
  have had : (foldReader ys).Admits p.fold.start (foldOf p.toPlay L) :=
    ⟨hs.tag, List.mem_map_of_mem hR.system.1, hs.opening, by simp⟩
  have hf : (foldReader ys).fold p.fold.start = some (foldOf p.toPlay L) :=
    fold_of_admits (fold_ok_game ok).keys had
  have hl := hs.other
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs.called
  obtain ⟨hQ, hlast⟩ := hs.last u hu
  have hptr : (foldGame (foldReader ys) (game ys d)).msgPtrs p.fold.start =
      (List.range p.y.pinned.k).map p.dg := by
    simp only [foldGame, FoldGame.foldGame, if_neg hl, hf, Option.elim]
  have hroom : (foldGame (foldReader ys) (game ys d)).room p.fold.start = 2 ^ p.y.pinned.ln - 64 := by
    simp only [foldGame, if_neg hl, hf, Option.elim]
  refine ⟨had, ⟨linked_iff.2 hs.linked, (if_neg hl).mpr ⟨_, hf, hs.round.le⟩, ⟨by simp [hptr], ?_⟩,
    fun h => (hl h).elim, fun _ _ h => by cases h⟩, u, hu, (if_neg hl).mpr ⟨_, had, ?_, _, hlast, ?_⟩⟩
  · intro i ρ hi
    have hik : i < p.y.pinned.k := by
      by_contra h
      rw [List.getElem?_eq_none (by simpa using h)] at hi
      cases hi
    obtain rfl : p.msgList i = ρ := by simpa [hik] using hi
    obtain ⟨-, -, h1, h2, hlen, hd⟩ := hR.entries i hik
    obtain ⟨v, hv, hdv⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨⟨hlen ▸ h1, by rw [hroom, hlen]; exact h2, fun h => (hl h).elim⟩, v, ?_, ?_⟩
    · rw [hs.salt]; exact hv
    · rw [hptr, List.getElem?_map, List.getElem?_range hik]; exact congrArg some hdv.symm
  · apply List.eq_nil_of_length_eq_zero
    rw [todo_length, hs.round, Nat.sub_self]
  · rw [g_congr (foldOf p.toPlay L) (R' := fun c => (p.msgList c).map Subtype.val) fun c hc => by
      simp only [named, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]; rfl,
      ← hQ]
    exact hacc

end Aggregate.Iop.Mod.Fidelity
