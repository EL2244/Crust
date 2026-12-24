import Rime.Proof.OpenForm.Inv
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {τ : Full ℓ W} {s : State ℓ W} {l : Wire ℓ W}
theorem named_rec (hl : l ∈ s.links) {z} (hz : z ∈ ofRec τ l.origin) : z ∈ named τ s :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, List.mem_append_left _ (List.mem_append_left _ hz)⟩)
theorem named_out (hl : l ∈ s.links) {r} (hr : r ∈ l.out) : .inr (l.g.gid, r) ∈ named τ s :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))⟩)
theorem named_offer (hl : l ∈ s.links) {f z} (hf : f ∈ l.drawn) (hz : z ∈ ofOffer τ l f) : z ∈ named τ s :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hz⟩)⟩)
theorem clash_group {x} (e : s.group = some x) (hx : x.2 = groupOf (low τ) x.1) (hl : l ∈ s.links) (b : Based τ x.2 l)
    (h : l.g ≠ x.2) : Clash τ s := by
  have top {z} (hz : z ∈ ofRec τ x.1) : z ∈ named τ s :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨x, by rw [e]; simp, hz⟩)
  have gid := b.gid
  rw [b.group, hx] at gid h
  by_cases hp : l.origin.2.publicValues = x.1.2.publicValues
  · refine (h ?_).elim
    unfold groupOf at gid ⊢; dsimp only at gid; rw [gid, hp]
  · by_cases hq : τ (.inl (.h (.publicValues l.origin.2.publicValues))) = τ (.inl (.h (.publicValues x.1.2.publicValues)))
    · exact ⟨_, named_rec hl (List.mem_cons_self ..), _, top (List.mem_cons_self ..),
        fun e => hp (Point.publicValues.inj (Ora.h.inj (Sum.inl.inj e))), _, rfl, congrArg some hq.symm⟩
    · exact ⟨_, named_rec hl (List.mem_cons_of_mem _ (List.mem_cons_self ..)), _, top (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        fun e => hq (Point.group.inj (Ora.h.inj (Sum.inl.inj e))).2.2, _, rfl, congrArg some gid.symm⟩
theorem of_repeat (hl : l ∈ s.links) (hi : l.a.i = l.i) (h : ¬ (l.drawn.map (l.uOf τ)).Nodup) :
    Clash τ s ∨ Twice s ∨ Twin τ s := by
  by_cases hn : l.drawn.Nodup
  swap; · exact .inr (.inl ⟨l, hl, hn⟩)
  obtain ⟨f, hf, f', hf', hu, ne⟩ : ∃ f ∈ l.drawn, ∃ f' ∈ l.drawn, l.uOf τ f = l.uOf τ f' ∧ f ≠ f' := by
    by_contra hc; push Not at hc; exact h (hn.map_on hc)
  by_cases hb : label τ l f = label τ l f'
  · exact .inl ⟨_, named_offer hl hf (List.mem_cons_self ..), _, named_offer hl hf' (List.mem_cons_self ..),
      fun e => ne (Point.offer.inj (Ora.s.inj (Sum.inl.inj e))).2.2, _, rfl, congrArg some hb.symm⟩
  by_cases hs : seedsAt ℓ W.prf l.a.rootKey (label τ l f) = seedsAt ℓ W.prf l.a.rootKey (label τ l f')
  · exact .inr (.inr ⟨l, hl, f, hf, f', hf', hb, hs⟩)
  left
  let list (f : Seed) : Digests ℓ := fun k =>
    ((τ (.inl (.s (.ns l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey (label τ l f) k).1)))).1,
      (τ (.inl (.s (.cs l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey (label τ l f) k).2)))).1)
  have hv (f : Seed) : l.uOf τ f = τ (.inl (.s (.handle (list f)))) := by
    unfold Wire.uOf uOf digests cellsOf seedsOf; rw [hi]; rfl
  rw [hv, hv] at hu
  by_cases hd : list f = list f'
  · obtain ⟨k, hk⟩ := ne_iff.1 hs
    have hm {g : Index ℓ → Point ℓ W} : g k ∈ List.ofFn g := List.mem_ofFn.2 ⟨k, rfl⟩
    by_cases h1 : (seedsAt ℓ W.prf l.a.rootKey (label τ l f) k).1 = (seedsAt ℓ W.prf l.a.rootKey (label τ l f') k).1
    · exact ⟨_, named_offer hl hf (List.mem_append_right _ hm), _, named_offer hl hf' (List.mem_append_right _ hm),
        fun e => hk (Prod.ext h1 (Point.cs.inj (Ora.s.inj (Sum.inl.inj e))).2.2.2), _, rfl,
        congrArg some (congrArg Prod.snd (congrFun hd k)).symm⟩
    · have hm' {f z} : z ∈ List.ofFn (fun k : Index ℓ => (.inl (.s (.ns l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey (label τ l f) k).1)) :
          Point ℓ W)) → z ∈ ofOffer τ l f :=
        fun h => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      exact ⟨_, named_offer hl hf (hm' hm), _, named_offer hl hf' (hm' hm),
        fun e => h1 (Point.ns.inj (Ora.s.inj (Sum.inl.inj e))).2.2.2, _, rfl,
        congrArg some (congrArg Prod.fst (congrFun hd k)).symm⟩
  · exact ⟨_, named_offer hl hf (List.mem_cons_of_mem _ (List.mem_cons_self ..)), _,
      named_offer hl hf' (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun e => hd (Point.handle.inj (Ora.s.inj (Sum.inl.inj e))), _, rfl, congrArg some hu.symm⟩
theorem sure : Sure := fun ℓ W hL τ A s hs hg => by
  have h : Inv τ s := can_serve (inv_answer hL) (A ()) .empty _ ⟨nofun, nofun, nofun⟩ (can_of_mem hs)
  obtain ⟨l, hl, x, e, o⟩ := h.guilty hg
  obtain ⟨x', e', b, -⟩ := h.links l hl
  obtain rfl : x' = x := Option.some.inj (e'.symm.trans e)
  rcases o with (⟨r, h1, r', h2, h3, h4⟩ | o) | o
  · exact .inl ⟨_, named_out hl h1, _, named_out hl h2, fun e => h3 (Prod.mk.inj (Sum.inr.inj e)).2, _, rfl, congrArg some h4.symm⟩
  · exact of_repeat hl b.seat o
  · exact .inl (clash_group e (h.group _ e) hl b o)
end Rime.OpenForm.Blame
