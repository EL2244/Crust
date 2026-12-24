import Ogive.Proof.Three.TidyScore
/-! # Digests stay tidy -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {d₁ : Hash} {P : Pool Γ}
  {l : Listed (Ask .three Γ)}

theorem at_ext (g : Grows β e β' e') (h : β.at i d₁ = some (l, P)) : β'.at i d₁ = some (l, P) :=
  at_iff.2 ⟨g.lists _ _ (at_iff.1 h).1, seat_ext g.pools (at_iff.1 h).2⟩
theorem at_of (t : TidyLists v β e) (h : β.lists (i, d₁) = some l) : ∃ P, β.at i d₁ = some (l, P) := by
  obtain ⟨P₀, m, -⟩ := t.lists _ _ _ h
  obtain ⟨P, s⟩ := seat_of m i
  exact ⟨P, at_iff.2 ⟨h, s⟩⟩
theorem at_old (t : TidyLists v β e) (g : Grows β e β' e') (k : (β.lists (i, d₁)).isSome) (h : β'.at i d₁ = some (l, P)) : β.at i d₁ = some (l, P) := by
  obtain ⟨l₀, k⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨P₀, m⟩ := at_of t k
  rw [m, ← h, at_ext g m]
theorem at_seated (t : Tidy v β e) (h : β.at i d₁ = some (l, P)) : Seated .three P.S := by
  obtain ⟨P₀, m, S, -⟩ := seat_pool (at_iff.1 h).2
  exact S ▸ (t.blocks.pools _ _ m).1
theorem take_prefix {Y : Type} {l l' : List Y} (h : l <+: l') {t : ℕ} {y : Y} (k : l[t]? = some y) : l'.take (t + 1) = l.take (t + 1) := by
  obtain ⟨m, rfl⟩ := h; exact List.take_append_of_le_length (List.getElem?_eq_some_iff.1 k).1
theorem snoc_cases {X Y : Type} [DecidableEq X] {f : X → List Y} {x₁ x : X} {y z : Y} {t : ℕ} (h : (update f x₁ (f x₁ ++ [y]) x)[t]? = some z) :
    (f x)[t]? = some z ∨ x = x₁ ∧ t = (f x₁).length ∧ z = y := by
  by_cases k : x = x₁
  · subst k; rw [update_self] at h; exact (get_snoc h).imp_right fun h => ⟨rfl, h⟩
  · rw [update_of_ne k] at h; exact .inl h
/-- Calls that add pools or lists. -/
theorem digests_frame (t : Tidy v β e) (b : TidyDigests β e) (g : Grows β e β' e') (h₁ : β'.stages = β.stages) (h₂ : β'.gave = β.gave) (h₃ : β'.sealed = β.sealed)
    (h₄ : e'.digs = e.digs) (h₅ : e'.lbs = e.lbs) (h₆ : ∀ i d l, β'.lists (i, d) = some l → β.lists (i, d) = some l ∨ β.lists (i, d) = none ∧ i ≠ Γ.u ∧ ∃ q, l.more.S q = i) :
    TidyDigests β' e' := by
  refine ⟨?_, fun x u y z m m' => ?_, ?_, ?_, fun x y c l P m m' k => ?_, ?_, ?_, fun i d l k => ?_⟩ <;> simp only [h₁, h₂, h₃, h₄, h₅] at *
  · exact b.length
  · obtain ⟨u₁, u₂, u₃, u₄, u₅⟩ := b.dig x u y z m m'
    exact ⟨u₁, u₂, u₃, u₄, fun l P c n kit told k => u₅ l P c n kit told (at_old t.lists g (t.lists.listed (.inr (.inr fun o => by rw [o] at m; cases m))) k)⟩
  · exact b.stages
  · exact b.label
  · exact b.call x y c l P m m' (at_old t.lists g (t.lists.listed (.inl (by rw [m]; rfl))) k)
  · exact b.labels
  · exact b.pbs
  · rcases h₆ i d l k with k | ⟨k, hu, q, rfl⟩
    · exact b.sealed i d l k
    · obtain ⟨-, -, u₃, -, -, u₆, -⟩ := t.lists.empty _ k
      exact iff_of_false (by rw [u₃]; nofun) fun ⟨c, h⟩ => nomatch u₆.symm.trans (h q hu)
section
variable {n told pb z keys c lb} {y : Scored Γ}
theorem digests_release (b : TidyDigests β e) (pre : Pre β e (.release i d₁ n told)) (h : β.at i d₁ = some (l, P))
    (hc : c.1 = update y.st.o (P.p + 1) told) (same : SameCall β e i d₁ pb (c, n, lb)) {sealed gives}
    (h₁ : ∀ i' d l', β.lists (i', d) = some l' → ((sealed (i', d)).isSome ↔ ∃ c', ∀ q, l'.more.S q ≠ Γ.u →
      update e.lbs (i, d₁) (some (c, n, lb)) (l'.more.S q, d) = some c')) :
    TidyDigests { noteGave β i d₁ ⟨n, told, pb, z, keys⟩ with sealed := sealed } { e with gives := gives, lbs := update e.lbs (i, d₁) (some (c, n, lb)) } := by
  have nl := lbs_none b pre.2.1
  refine { b with label := fun x => ?_, call := fun x y' c' l' P' m m' k => ?_, labels := fun x x' c' c'' m m' k => ?_, pbs := fun i' d d' y y' m m' k => ?_, sealed := h₁ }
  · simp only [noteGave]
    by_cases k : x = (i, d₁)
    · subst k; simp
    · rw [update_of_ne k, update_of_ne k]; exact b.label x
  · rcases update_some m with ⟨rfl, rfl⟩ | ⟨ne, o⟩
    · obtain rfl : c' = (c, n, lb) := Option.some.inj (m'.symm.trans (update_self ..))
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans k))
      exact ⟨rfl, by dsimp only; rw [hc, update_self]⟩
    · exact b.call x y' c' l' P' o ((update_of_ne ne ..).symm.trans m') k
  · rcases update_some m with ⟨rfl, rfl⟩ | ⟨-, o⟩ <;> rcases update_some m' with ⟨rfl, rfl⟩ | ⟨-, o'⟩
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨u₁, -, u₃, u₄⟩ := same.1 x'.1 x'.2 c'' o' k.symm; exact ⟨u₁.symm, u₃.symm, u₄.symm⟩
    · obtain ⟨u₁, -, u₃, u₄⟩ := same.1 x.1 x.2 c' o k; exact ⟨u₁, u₃, u₄⟩
    · exact b.labels x x' c' c'' o o' k
  · rcases update_some m with ⟨u, rfl⟩ | ⟨-, o⟩ <;> rcases update_some m' with ⟨u', rfl⟩ | ⟨-, o'⟩
    · cases u; cases u'; rfl
    · cases u; exact (same.2 _ _ o' k.symm).elim
    · cases u'; exact (same.2 _ _ o k).elim
    · exact b.pbs _ _ _ _ _ o o' k
theorem lbs_other {c'} {S : Seats Γ} {d} (m : d ≠ d₁) : (∃ c, ∀ q, S q ≠ Γ.u → update e.lbs (i, d₁) c' (S q, d) = some c) ↔ ∃ c, ∀ q, S q ≠ Γ.u → e.lbs (S q, d) = some c := by
  simp only [fun q => update_of_ne (f := e.lbs) (show (S q, d) ≠ (i, d₁) from fun u => m (congrArg (·.2) u))]
end
theorem tidyDigests (t : Tidy v β e) (nm : ¬ v.named) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : TidyDigests β' e' := by
  have g := grows t pre h fine
  have b := t.digests nm
  cases h with
  | dead h => exact (h fine).elim
  | idle => exact b
  | toss => exact digests_frame t b g rfl rfl rfl rfl rfl fun _ _ _ k => .inl k
  | list _ _ _ _ _ _ same | opening _ _ _ _ _ _ _ same =>
    obtain ⟨P₀, m, sit, S, -⟩ := pre
    refine digests_frame t b g rfl rfl rfl rfl rfl fun _ _ _ k => ?_
    rcases update_some k with ⟨u, rfl⟩ | ⟨-, o⟩
    · cases u; exact .inr ⟨same.1, sit.1, S ▸ sit.2⟩
    · exact .inl o
  | @scoreDigest i d₁ rq l P done y told d _ _ _ h s tb same =>
    obtain ⟨_, -, gv, -, -, -, shape⟩ := pre
    have le {Y : Type} {l : List Y} {t : ℕ} {z} (k : l[t]? = some z) : t < l.length := (List.getElem?_eq_some_iff.1 k).1
    have len := b.length (i, d₁)
    refine { b with length := fun x => ?_, dig := fun x u y' z m m' => ?_, stages := fun x x' u u' z z' m m' k => ?_, labels := fun x x' c c' m m' k => ?_ }
    · simp only [noteStage]
      by_cases k : x = (i, d₁)
      · subst k; simp [len]
      · rw [update_of_ne k, update_of_ne k]; exact b.length x
    · rcases stage_cases m with o | ⟨rfl, o, rfl⟩ <;> rcases snoc_cases m' with o' | ⟨k, o', rfl⟩
      · exact b.dig x u y' z o o'
      · subst k; have := le o; omega
      · have := le o'; omega
      · refine ⟨rfl, by rw [s.same], rfl, ?_, fun l' P' c n kit x k hc hr => ?_⟩
        · cases rq with
          | first => rw [o, shape.1]; exact iff_of_true tb rfl
          | later =>
            obtain ⟨w, hw, -⟩ := shape
            have ne : β.stages (i, d₁) ≠ [] := fun u => by rw [u] at hw; cases hw
            obtain ⟨c, hc, -⟩ := tb w hw fun u => ne (List.length_eq_zero_iff.1 (by rw [← len, u]; rfl))
            exact iff_of_false (by dsimp only; rw [hc]; nofun) fun u => ne (List.length_eq_zero_iff.1 (o ▸ u))
          | release => exact shape.elim
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans k))
          rw [s.same] at hr; subst hr
          obtain ⟨w, hw, -⟩ := shape
          obtain ⟨c', hc', u⟩ := tb w hw fun u => by rw [List.length_eq_zero_iff.1 (show (β.stages (i, d₁)).length = 0 by rw [← len, u]; rfl)] at hw; cases hw
          obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
          rw [u, update_self]
    · have new : (update e.digs (i, d₁) (e.digs (i, d₁) ++ [⟨y.coin, told, rq.sizes.1, rq.sizes.2, y.st.places, d⟩]) (i, d₁)).take ((e.digs (i, d₁)).length + 1) =
          e.digs (i, d₁) ++ [⟨y.coin, told, rq.sizes.1, rq.sizes.2, y.st.places, d⟩] := by rw [update_self]; exact List.take_of_length_le (by simp)
      have size {x : Γ.Party × Hash} {u z w} (o : (e.digs x)[u]? = some z) (k : (e.digs x).take (u + 1) = e.digs (i, d₁) ++ [w]) : u = (e.digs (i, d₁)).length := by
        have := congrArg List.length k; have := le o; simp at *; omega
      have pf := prefix_update (f := e.digs) (i, d₁) [⟨y.coin, told, rq.sizes.1, rq.sizes.2, y.st.places, d⟩]
      dsimp only
      rcases snoc_cases m with o | ⟨rfl, rfl, rfl⟩ <;> rcases snoc_cases m' with o' | ⟨rfl, rfl, rfl⟩
      · obtain ⟨u₁, rfl, u₃⟩ := b.stages x x' u u' z z' o o' k
        exact ⟨u₁, rfl, by rw [take_prefix (pf x) o, take_prefix (pf x') o', u₃]⟩
      · obtain ⟨u₁, -, u₃⟩ := same x.1 x.2 u (by rw [o]; exact congrArg some k)
        exact ⟨u₁, size o u₃, by rw [take_prefix (pf x) o, u₃, size o u₃, new]⟩
      · obtain ⟨u₁, -, u₃⟩ := same x'.1 x'.2 u' (by rw [o']; exact congrArg some k.symm)
        exact ⟨u₁.symm, (size o' u₃).symm, by rw [new, ← size o' u₃, take_prefix (pf x') o', u₃]⟩
      · exact ⟨rfl, rfl, rfl⟩
    · have ne {x c} (m : e.lbs x = some c) : x ≠ (i, d₁) := fun u => by rw [u, lbs_none b gv] at m; cases m
      dsimp only
      rw [update_of_ne (ne m), update_of_ne (ne m')]; exact b.labels x x' c c' m m' k
  | scoreName _ _ _ _ k | close _ _ _ _ _ _ k | releaseName _ _ _ k | releaseEvent _ _ _ _ _ k => exact (nm k).elim
  | @releaseDigest i d₁ n told l P pb z keys c lb y _ h _ hc same no =>
    refine digests_release b pre h hc same fun i' d l' k => ?_
    by_cases m : d = d₁
    · subst m
      obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
      obtain rfl := t.lists.same _ _ _ _ _ li k
      refine iff_of_false (by rw [sealed_none t.lists h pre.2.1]; nofun) fun ⟨c', all⟩ => no fun q hq hu' => ?_
      rw [S] at all
      have own := all P.p (p ▸ hu)
      rw [p, update_self] at own; cases own
      have := all q hu'
      rw [update_of_ne fun u => hq (seated_inj (at_seated t h) ((congrArg (·.1) u).trans p.symm))] at this
      rw [this]; rfl
    · rw [lbs_other m]; exact b.sealed i' d l' k
  | @releaseLast i d₁ n told l P pb z keys c lb y sealed _ h _ hc same last =>
    refine digests_release b pre h hc same fun i' d l' k => ?_
    by_cases m : d = d₁
    · subst m
      obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
      obtain rfl := t.lists.same _ _ _ _ _ li k
      obtain ⟨P', -, ⟨hu', q, rfl⟩, -, S', -⟩ := t.lists.lists _ _ _ k
      rw [← S', S] at hu' ⊢
      refine iff_of_true (unsealed_some hu') ⟨(c, n, lb), fun q hq => ?_⟩
      by_cases u : P.S q = i
      · rw [u, update_self]
      · rw [update_of_ne fun u' => u (congrArg (·.1) u')]
        obtain ⟨c', o, u'⟩ := Option.map_eq_some_iff.1 (last q (fun u' => u (u' ▸ p)) hq)
        rw [o, (same.1 _ _ c' o u').2.2.2]
    · rw [lbs_other m]
      exact (iff_of_eq (congrArg (·.isSome = true) (unsealed_at (P := P) (sealed := sealed) (y := (i', d)) (.inl m)))).trans (b.sealed i' d l' k)
  | _ => exact { b with }
end Ogive.Three.Proof
