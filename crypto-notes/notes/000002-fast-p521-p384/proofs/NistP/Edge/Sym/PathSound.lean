import NistP.Edge.Sym.Path
import NistP.Edge.Sym.CheckSound
namespace NistP.Edge.Sym
open Isa (W Fn Stmt Calls)
open Isa.Sym NistP.Word
variable {P : Program} {X : Outside} {F : Calls} {σ : Nat → W}

theorem globsOf_has : ∀ {l : List (Nat × List Init)} {k g d o}, l[g]? = some d → globOf d = some o → (globsOf l k).get (k + g) = some o
  | _ :: _, k, 0, _, _, e, h => by cases e; simp [globsOf, h]
  | d :: l, k, g + 1, _, _, e, h => by
    have := globsOf_has (l := l) (k := k + 1) (g := g) e h
    rw [Nat.add_assoc, Nat.add_comm 1] at this
    unfold globsOf; split
    · rw [Trie.get_set, if_neg (by omega)]; exact this
    · exact this

theorem anyGlobs_get {l : List (Nat × List Init)} {g o} (e : (anyGlobs l).get g = some o) :
    (globsOf l 0).get g = some o ∨ ∃ d, l[g]? = some d ∧ o = ⟨0, 1, (d.2.flatMap Init.cells).length, false, .nil⟩ := by
  simp only [anyGlobs, globsFrom, Trie.ofList, Trie.get_setList, List.map_map] at e
  split at e
  case isFalse => cases e
  simp only [Nat.sub_zero, List.getElem?_map, Option.map_eq_some_iff, Function.comp] at e
  obtain ⟨d, h, rfl⟩ := e
  unfold datum; split
  · exact .inl (by simpa using globsOf_has (k := 0) h ‹_›)
  · exact .inr ⟨d, h, rfl⟩

theorem rawFrom_get : ∀ {l : List (Nat × List Init)} {k g x}, (rawFrom (l.map datum) k).get g = some x → ∃ i, k ≤ g ∧ l[g - k]? = some i ∧ x = (i.1, (i.2.flatMap Init.cells).toArray)
  | d :: l, k, g, x, e => by
    have next (e : (rawFrom (l.map datum) (k + 1)).get g = some x) : ∃ i, k ≤ g ∧ (d :: l)[g - k]? = some i ∧ x = (i.1, (i.2.flatMap Init.cells).toArray) :=
      let ⟨i, a, b, c⟩ := rawFrom_get e; ⟨i, by omega, by rw [show g - k = g - (k + 1) + 1 by omega]; exact b, c⟩
    simp only [List.map_cons, datum] at e
    split at e
    · exact next e
    · rw [rawFrom, Trie.get_set] at e
      split at e
      · cases e; subst g; exact ⟨d, Nat.le_refl _, by simp, rfl⟩
      · exact next e

theorem pathEnv_ok {rules sums u π} (t : ∀ i x, F.pre i x) (hr : ∀ r ∈ rules, r.Ok F) (hs : ∀ v ∈ sums, v.Holds P X F) : (pathEnv P rules sums u π).Ok P X F := by
  refine ⟨t, rfl, fun g o e Γ σ m h0 h => ?_, hs, hr, nofun, fun g d e => ?_⟩
  · rcases anyGlobs_get e with e | ⟨d, ed, rfl⟩
    · exact globsOf_ok e Γ σ m h0 h
    · have e0 := h0 g d ed
      have e1 := h g d ed
      refine ⟨⟨Nat.one_pos, (Array.getElem?_eq_some_iff.1 e1).1, ?_, ?_, rfl, (Array.getElem?_eq_some_iff.1 e0).1, rfl, ?_, ?_⟩, fun i a ea => by simp at ea⟩
      · simp [Ctx.blkOf, Ctx.offOf, Mem.extent, e1, -List.length_flatMap]
      · simp [Ctx.blkOf, Ctx.offOf, Mem.aligned, e1, Block.aligned, Nat.mod_one]
      · simp [Mem.opened, e1]
      · simp [Mem.extent, e1, -List.length_flatMap]
  · obtain ⟨i, -, a, b⟩ := rawFrom_get e
    exact ⟨i, a, b⟩

theorem strays_good : ∀ (l : List (SV × Bool)) (f : SV), Good F σ (strays l f) fun r => den σ f = 0 → (∀ x ∈ l, (den σ x.1 ≠ 0 ↔ x.2 = true)) → den σ r = 0
  | [], _ => .pure' fun h _ => h
  | x :: r, f => by
    have g : Good F σ (bif x.2 then op .eqz x.1 (cst 0) else pure x.1) fun a => (den σ x.1 ≠ 0 ↔ x.2 = true) → den σ a = 0 := by
      cases x.2
      · exact .pure' fun h => by simpa using h
      · exact (op_good _ _ _ _).mono fun r h z => by rw [h]; simp_all [Isa.Op.eval, W.ofBool]
    exact g.bind' fun a => (op_good _ _ _ _).bind' fun o => (strays_good r o).mono fun _ k eo ea z h =>
      k (by rw [eo, z, ea (h x (.head _))]; rfl) fun y hy => h y (.tail _ hy)

/-- What Sum.Holds says of a call, with the results y. -/
def Sum.Gives (u : Sum) (m : Mem) (args : List Val) (r : List W) (v : Val) (m' : Mem) : Prop :=
  m'.size = m.size ∧ Frame m m' (Outside' u args) ∧ ∃ y, r = y ++ (if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
    Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧ (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset)

/-- STATUS: if the tested words are as the path says, the call ends with the other results. -/
theorem pathFn_sound {rules sums u π fuel h} (t : ∀ i x, F.pre i x) (hr : ∀ r ∈ rules, r.Ok F) (hs : ∀ v ∈ sums, v.Holds P X F)
    (e : pathFn (pathEnv P rules sums u π) u fuel = some h) {m args x} (ld : P.Loaded m) (I : Ins m u.objs u.params args x) (pw : (u.params.zip args).Pairwise (PairOk u))
    (on : ∀ z ∈ (h.eval F x).zip π, (z.1 ≠ 0 ↔ z.2 = true)) : Call P X u.name args m (u.Gives m args ((h.eval F x).drop π.length)) := by
  simp only [pathFn, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨⟨ins, outs, s⟩, e1, _, c, _, -, _, -, ⟨_, b⟩, e2, rfl⟩ := e
  split at c
  case isFalse => cases c
  clear c; rename_i c
  replace c : s.tests.reverse.length = π.length := by simpa [pathEnv] using c
  replace e2 := bind_some e2; obtain ⟨f, b1, e3, e2⟩ := e2
  replace e2 := bind_some e2; obtain ⟨q, b2, e4, e2⟩ := e2
  replace e2 := bind_some e2; obtain ⟨_, b3, e5, e2⟩ := e2
  obtain ⟨rfl, rfl⟩ := check_some e5
  obtain ⟨l, fin, k⟩ := agrees_good (F := F) _ _ _ _ _ e2
  have g3 := fun σ => strays_good (F := F) (σ := σ) _ _ _ _ _ e3
  have g4 := fun σ => same_good (F := F) (σ := σ) _ _ _ _ _ e4
  obtain ⟨σ, hb, rfl, call⟩ := whole_sound (pathEnv_ok t hr hs) rfl rfl e1 (Bld.le_trans (g3 fun _ => 0).1 (Bld.le_trans (g4 fun _ => 0).1 l)) fin ld I pw
  have k := (k σ hb).1
  rw [← k, List.map_append] at on ⊢
  rw [List.drop_left' (by simpa using c)]
  refine call (((g4 σ).2 (hb.mono l) rfl).trans ((g3 σ).2 (hb.mono (Bld.le_trans (g4 σ).1 l)) rfl fun z hz => on (den σ z.1, z.2) ?_))
  rw [← List.append_nil π, List.zip_append (by simpa using c), List.zip_map_left]
  exact List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩)

end NistP.Edge.Sym
