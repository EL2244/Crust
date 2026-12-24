import Rime.Proof.OpenForm.Carry
import Rime.Proof.OpenForm.Load
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {τ : Full ℓ W} {α : Type}
theorem can_up (p : X (signer ℓ W) α) (b) : Can τ (up p) b ↔ Can (low τ) p b := can_via (fun _ _ => Iff.rfl) p b
structure Based (τ : Full ℓ W) (g : Group (setting ℓ W)) (l : Wire ℓ W) : Prop where
  group : l.g = groupOf (low τ) l.origin
  gid : l.g.gid = g.gid
  seat : l.a.i = l.i
  key : l.g.vs l.i = some (W.identity.gen l.a.ks).1
def Off (τ : Full ℓ W) (g : Group (setting ℓ W)) (l : Wire ℓ W) : Prop := Odd τ l ∨ l.g ≠ g
structure Later (l l' : Wire ℓ W) : Prop where
  (i : l'.i = l.i) (origin : l'.origin = l.origin) (g : l'.g = l.g) (a : l'.a = l.a) (out : l.out ⊆ l'.out)
  (drawn : l.drawn.Sublist l'.drawn)
theorem Later.based {l l' : Wire ℓ W} (h : Later l l') {g} (b : Based τ g l) : Based τ g l' :=
  ⟨by rw [h.g, h.origin]; exact b.group, by rw [h.g]; exact b.gid, by rw [h.a, h.i]; exact b.seat, by rw [h.g, h.a, h.i]; exact b.key⟩
theorem Later.off {l l' : Wire ℓ W} (h : Later l l') {g} (b : Off τ g l) : Off τ g l' := by
  rcases b with (⟨r, h1, r', h2, h3, h4⟩ | b) | b
  · exact .inl (.inl ⟨r, h.out h1, r', h.out h2, h3, by rw [h.g]; exact h4⟩)
  · refine .inl (.inr fun h' => b ?_)
    have e : l'.uOf τ = l.uOf τ := by funext f; unfold Wire.uOf Wire.t; rw [h.g, h.a]
    rw [e] at h'; exact h'.sublist (h.drawn.map _)
  · exact .inr (by rw [h.g]; exact b)
structure Inv (τ : Full ℓ W) (s : State ℓ W) : Prop where
  group : ∀ x, s.group = some x → x.2 = groupOf (low τ) x.1
  links : ∀ l ∈ s.links, ∃ x, s.group = some x ∧ Based τ x.2 l ∧ (Off τ x.2 l ∨ ∃ tok con, Good τ l tok con)
  guilty : s.guilty → ∃ l ∈ s.links, ∃ x, s.group = some x ∧ Off τ x.2 l
theorem Inv.put {s : State ℓ W} (h : Inv τ s) {n l l'} (e : s.links[n]? = some l) (hl : Later l l')
    (hg : ∀ x, s.group = some x → Based τ x.2 l → ∀ tok con, Good τ l tok con → Off τ x.2 l' ∨ ∃ tok con, Good τ l' tok con) :
    Inv τ (s.put n l') := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨h.group, fun y hy => ?_, fun hs => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact h.links y hy
    · obtain ⟨x, h1, h2, h3⟩ := h.links _ (List.getElem_mem hn)
      exact ⟨x, h1, hl.based h2, h3.elim (fun o => .inl (hl.off o)) fun ⟨tok, con, g⟩ => hg x h1 h2 tok con g⟩
  · obtain ⟨y, hy, x, h1, h2⟩ := h.guilty hs
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
    by_cases hmn : n = m
    · subst hmn; exact ⟨l', List.mem_set hn l', x, h1, hl.off h2⟩
    · exact ⟨_, List.mem_of_getElem? (i := m) ((List.getElem?_set_ne hmn).trans (List.getElem?_eq_getElem hm)), x, h1, h2⟩
theorem later_order {l l' : Wire ℓ W} {o r} (e : l.order o = some (r, l')) : Later l { l' with out := l.out ++ [r], opened := r } := by
  have : l'.i = l.i ∧ l'.origin = l.origin ∧ l'.g = l.g ∧ l'.a = l.a ∧ l'.drawn = l.drawn := by
    cases o <;> simp only [Wire.order, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    · cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, -, e⟩ := e; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, -, _, -, _, -, e⟩ := e; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, -, _, -, e⟩ := e; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, List.subset_append_left .., this.2.2.2.2 ▸ List.Sublist.refl _⟩
theorem later_keep (l : Wire ℓ W) (v) : Later l { l.keep v with opened := none } := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Sublist.refl _⟩
theorem inv_answer (hL : Correct W.identity) (x : Call ℓ W) (s : State ℓ W) (y) (h : Inv τ s) (hy : Can τ (answer none id x s) y) :
    Inv τ y.2 := by
  cases x with
  | ora z => obtain ⟨_, -, rfl⟩ := (can_map ..).1 hy; exact h
  | start p r =>
    obtain ⟨g, h1, rfl⟩ := (can_map ..).1 hy
    dsimp only
    split
    · rename_i e
      have no (l) (hl : l ∈ s.links) : False := by obtain ⟨x, h2, -⟩ := h.links l hl; rw [e] at h2; cases h2
      refine ⟨fun x hx => ?_, fun l hl => (no l hl).elim, fun hs => let ⟨l, hl, _⟩ := h.guilty hs; (no l hl).elim⟩
      obtain ⟨g, rfl, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact can_check ((can_up ..).1 h1)
    · exact h
  | link i p r secret other =>
    simp only [answer, reduceCtorEq, if_false] at hy
    obtain ⟨g', h1, hy1⟩ := (can_bind ..).1 hy
    obtain ⟨a, h2, hy2⟩ := (can_bind ..).1 hy1
    rw [(can_pure _ _).1 hy2]; dsimp only; clear hy hy1 hy2
    split
    · rename_i x g g' a e
      split
      · rename_i hg
        have h3 := can_check ((can_up ..).1 h1); have h4 := can_load ((can_up ..).1 h2)
        refine ⟨h.group, fun l hl => ?_, fun hs => ?_⟩
        · rcases List.mem_append.1 hl with hl | hl
          · exact h.links l hl
          · cases List.mem_singleton.1 hl
            exact ⟨_, e, ⟨h3, hg.resolve_left nofun, h4.1, by rw [h3]; exact h4.2⟩, .inr ⟨fun _ => none, fun _ => none,
              nofun, nofun, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩⟩
        · obtain ⟨l, hl, h5⟩ := h.guilty hs; exact ⟨l, List.mem_append_left _ hl, h5⟩
      · exact h
    · exact h
  | ask n o =>
    rw [(can_pure _ _).1 hy]; dsimp only
    split
    · rename_i l e
      split
      · rename_i e'; exact h.put e (later_order e') fun _ _ _ tok con g => .inr ⟨tok, con, good_ask g e'⟩
      · exact h
    · exact h
  | carry n k room =>
    simp only [answer] at hy
    split at hy
    · rename_i l e
      split at hy
      · rename_i r e'
        obtain ⟨z, h1, hy⟩ := (can_bind ..).1 hy
        obtain ⟨d, h2, hy⟩ := (can_bind ..).1 hy
        rw [can_up, can_via (can_answer (low τ) l.a)] at h1
        obtain rfl : d = τ (.inr (l.g.gid, r)) := h2
        rw [(can_pure _ _).1 hy]
        exact h.put e ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.sublist_append_right ..⟩ fun _ _ _ tok con g =>
          (good_carry hL g (List.mem_of_getElem? e') h1).imp_left .inl
      · rw [(can_pure _ _).1 hy]; exact h
    · rw [(can_pure _ _).1 hy]; exact h
  | bring n k =>
    simp only [answer] at hy
    split at hy
    · rename_i x g l e0 e
      split at hy
      · rename_i r d v e1 e2
        obtain ⟨d', h1, hy⟩ := (can_bind ..).1 hy
        obtain rfl : d' = τ (.inr (g.gid, r)) := h1
        split at hy
        · rename_i hd
          obtain ⟨ok, h2, hy⟩ := (can_bind ..).1 hy
          rw [can_up] at h2; rw [(can_pure _ _).1 hy]; dsimp only
          have key (tok con) (b : Based τ g l) (G : Good τ l tok con) :
              Off τ g l ∨ ok ∧ Good τ { l.keep v with opened := none } tok con := by
            by_cases hg : l.g = g
            · obtain ⟨r', h3, h4, h5⟩ := G.back d v (List.mem_of_getElem? e2)
              by_cases hr : r' = r
              · subst hr hg; exact .inr (good_bring G b.seat b.key e1 h5 h2)
              · exact .inl (.inl (.inl ⟨r', h3, r, (G.opened r e1).1, hr, by rw [← h4, hd.resolve_left nofun, hg]⟩))
            · exact .inl (.inr hg)
          split
          · refine h.put e (later_keep l v) fun x' e' b tok con G => ?_
            obtain rfl : x' = (x, g) := Option.some.inj (e'.symm.trans e0)
            exact (key tok con b G).imp (later_keep l v).off fun z => ⟨tok, con, z.2⟩
          · rename_i hok
            refine ⟨h.group, h.links, fun _ => ?_⟩
            obtain ⟨x', e', b, G⟩ := h.links l (List.mem_of_getElem? e)
            obtain rfl : x' = (x, g) := Option.some.inj (e'.symm.trans e0)
            exact ⟨l, List.mem_of_getElem? e, _, e0, G.elim id fun ⟨tok, con, G⟩ => (key tok con b G).elim id fun z => (hok z.1).elim⟩
        · rw [(can_pure _ _).1 hy]; exact h
      · rw [(can_pure _ _).1 hy]; exact h
    · rw [(can_pure _ _).1 hy]; exact h
  | close n =>
    rw [(can_pure _ _).1 hy]; dsimp only
    split
    · rename_i l e
      exact h.put e ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Sublist.refl _⟩ fun _ _ _ tok con g => .inr ⟨tok, con, good_close g⟩
    · exact h
  | drop n offer other =>
    rw [(can_pure _ _).1 hy]; dsimp only
    split
    · rename_i l e
      refine h.put e ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Sublist.refl _⟩ fun _ _ _ tok con g => .inr ⟨tok, con, ?_⟩
      simpa [Wire.after] using g.quiet (s := ⟨if offer then none else l.state.offer, if other then none else l.state.other⟩)
        (by cases offer <;> simp) (by cases other <;> simp)
    · exact h
end Rime.OpenForm.Blame
