import Rime.Mldsa87.Proof.BoxJoinEasy
import Rime.Mldsa87.Proof.BoxJoinFacts
import Rime.Mldsa87.Proof.BoxJoinMoreBase
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
theorem activate_given (b : Book ρ W) (tk total lists) : ({ b with given := [] } : Book ρ W).activate tk total lists =
    ((b.activate tk total lists).1, { (b.activate tk total lists).2 with given := [] }) := by
  rcases e : b.toks tk with _ | ⟨i, S⟩ <;> simp only [Book.activate, e]
  split_ifs <;> rfl
theorem ih_refused {k : Relay ρ W} {tk total lists} (e : k.book.activate tk total lists = (false, k.book)) :
    ih C' O (.activate tk total lists) k = pure (false, k) := by
  dsimp only [ih, toIdeal]; rw [e]
theorem ih_active {k : Relay ρ W} {tk total lists b i S a} (e : k.book.activate tk total lists = (true, b))
    (ht : b.toks tk = some (i, S)) (hs : b.slots tk = some a) : ih C' O (.activate tk total lists) k =
    (fun _ => (true, { k with book := b })) <$> below (.plant tk ⟨(a.full k.x tk).isSome, honest a.S, i, total,
      (a.full k.x tk).getD 0, fun j => a.sum fun n => (k.x n).images j,
      ∑ j ∈ honest a.S, shareOf (update ((k.shares j).getD 0) C' 0) j a.S⟩) := by
  dsimp only [ih, toIdeal]; rw [e]; dsimp only; rw [ht, hs]
theorem ans_plant {t : Ideal.State ρ W.qC} {tk : Fin W.qC} {a : Ideal.Slot ρ} {d} (hd : t.dealt = some d)
    (c : t.slots tk = none ∧ (a.fits → a.lead ∈ a.H ∧ #a.H ≤ ρ.t ∧ ∀ k, O.serves (a.d k))) : RH C' O g (.inl (.plant tk a)) t =
    PMF.pure (true, { t with slots := update t.slots tk (some ⟨t.A, d.1, a⟩) }) := by
  rw [RH_box]; simp only [Ideal.answer, hd]; rw [if_pos c]; rfl
theorem step_activate (hf : Facts C' O) (tk : Fin W.qC) (total : Parts ρ) (lists : Fin ρ.n → Option (Fin W.qC)) :
    StepOk C' O g (.activate tk total lists) := by
  intro s u F F' h _ le
  have key := activate_given s.book tk total lists
  rw [← h.book] at key
  rw [mean_left_pure C' O g _ s F (s.book.activate tk total lists).1 { s with book := (s.book.activate tk total lists).2 } rfl,
    mean_rightHost]
  cases c : (s.book.activate tk total lists).1
  · rw [Book.activate_false c, c, ← h.book] at key
    rw [ih_refused C' O key, law_pure, Book.activate_false c]
    exact le _ _ _ h
  have ok := h.ok.activate tk total lists
  obtain ⟨i, S, ht, hl, hs, e⟩ := Book.activate_true c
  generalize ha : (⟨S, total, fun j => if j = i then some tk else (lists j).filter (s.book.toks · = some (j, S))⟩ : Slot ρ W) = a at e
  obtain ⟨rfl, rfl, lead⟩ : S = a.S ∧ total = a.total ∧ a.mates i = some tk := by subst ha; exact ⟨rfl, rfl, if_pos rfl⟩
  rw [c, e] at key
  rw [e] at ok ⊢
  obtain ⟨im, hi⟩ : ∃ im, s.img = some im := Option.ne_none_iff_exists'.1 fun z => by
    have := h.loaded ht i (mem_sdiff.1 hl.1).2
    rw [h.had z] at this; cases this
  have other {m c f} (p : s.book.said m = some (.inl c, f)) : c.1 ≠ tk := fun k => by
    obtain ⟨_, _, q, _⟩ := h.ok.onto m c.1 c.2 f p
    rw [k, hs] at q; cases q
  rw [ih_active C' O key ht (update_self ..), law_below C' O g _ _ (ans_plant C' O g (h.dealt.trans (congrArg _ hi))
    ⟨h.noslot tk hs, fun fits => ⟨hl.1, (Book.card_honest a.S).2.trans (min_le_left ..), fun k => ?_⟩⟩), mean_pure]
  swap
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 fits
    have cells := (Option.filter_eq_some_iff.1 hd).1
    show O.serves ((a.full u.1.x tk).getD 0 k)
    rw [hd, Option.getD_some]
    rw [h.img] at cells
    rcases p : s.x.img tk with _ | ⟨R, d'⟩ | _ <;> rw [p] at cells <;> cases cells
    exact h.served tk R d p k
  refine le _ _ _ { h with
    book := rfl
    ok := ok
    slots := fun t a' p => ?_
    noslot := fun t p => ?_
    used := fun t j => (h.used t j).trans ?_
    plans := fun c q p => (h.plans c q p).keep rfl (fun a' p' =>
      ⟨(update_of_ne (fun k => by rw [k, hs] at p'; cases p') ..).trans p', rfl, fun _ _ _ => rfl⟩) fun _ _ => id
    leadAsked := fun m j S' p q r => ?_
    said := fun m c f p a' q => h.said m c f p a' ((update_of_ne (other p) ..).symm.trans q) }
  · by_cases k : t = tk
    · subst k
      obtain rfl : a = a' := Option.some.inj ((update_self t (some a) s.book.slots).symm.trans p)
      refine ⟨i, a.S, ht, (update_self ..).trans (congrArg some ?_)⟩
      rw [h.A, h.img]; rfl
    · obtain ⟨j, S', q, r⟩ := h.slots t a' ((update_of_ne k ..).symm.trans p)
      exact ⟨j, S', q, (update_of_ne k ..).trans r⟩
  · have k : t ≠ tk := fun k => by subst k; cases (update_self t (some a) s.book.slots).symm.trans p
    exact (update_of_ne k ..).trans (h.noslot t ((update_of_ne k ..).symm.trans p))
  · by_cases k : t = tk
    swap
    · simp only [usedOf, update_of_ne k]
    subst k
    simp only [usedOf, hs, update_self]
    rcases p : a.mates j with _ | m
    · simp only [ite_self]
    have q := ok.mate t a j m (update_self ..) p
    by_cases r : m ∈ s.book.asked
    swap
    · simp only [if_neg r, ite_self]
    have no : ¬ Leads j a.S := fun l => by
      have := h.leadAsked m j a.S q l r
      cases l.unique hl
      cases lead.symm.trans p
      rw [hs] at this; cases this
    rcases w : s.book.said m with _ | ⟨c | c, f⟩
    · simp only [w, if_neg no, ite_self]
    · simp only [w, if_neg (other w), ite_self]
    · simp only [w, if_neg no, ite_self]
  · have := h.leadAsked m j S' p q r
    by_cases k : m = tk
    · subst k; rw [hs] at this; cases this
    · exact (congrArg Option.isSome (update_of_ne k ..)).trans this
end Rime.Mldsa87.Box.Join
