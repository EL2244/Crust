import Graupel.Keygen.Links.Proof.LaysTables
/-! # The relation between the real store and the layer over the real parts -/
noncomputable section
namespace Graupel.Keygen.Links.Laying
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open Common.Channels (win Cp)
open scoped ENNReal
variable {Λ : Tools} (N : ℕ) (C : Finset Party)

abbrev Reals (Λ : Tools) := Six Λ (Named.Real Party (Λ.KeyName × Λ.Hist) Padded) Hashes
  (Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)))
abbrev reals : Hosting (Piece.Ans Λ) (Reals Λ) := parts true true (Named.real (honest N C)) Prints.real Plant.real
/-- The streams of openings are unread at parties that have not committed. -/
def Unread (w : Ring Λ) (T : Big Λ) : Prop := ∀ s i h x, w.vowed i = none → T (.inr (.inr (.opening s i h x))) = none
theorem Unread.off {C k} {w : Ring Λ} {T T'} (u : Unread w T) (f : Off (kind C) k T T') (ne : 6 ≠ k := by decide) : Unread w T' :=
  fun s i h x e => (f (.inr (.inr (.opening s i h x))) ne).trans (u s i h x e)
/-- The six tables show the large one, padded messages lie in rounds of S or in commitments, and the commitments agree. -/
structure Inv (S : Set (Party × ℕ)) (w : Ring Λ) (T : Big Λ) (l : Lay Λ) (p : Reals Λ) : Prop where
  names : l.names = w.names
  keys : l.keys = w.keys
  oracles : OnOracles C T p.1
  tags : OnTags C T p.2.1
  pads : OnPads C T p.2.2.1.1
  com : OnHash C 3 T p.2.2.2.1.1
  prints : OnHash C 4 T p.2.2.2.2.1
  reads : OnReads C T p.2.2.2.2.2
  unread : Unread w T
  sent : ∀ ι i, p.2.2.1.2 ι i ≠ none → if ι = 31 then w.vowed i ≠ none else (i, ι) ∈ S
  vowed : ∀ i, w.vowed i = none ∧ l.vowed i = none ∧ p.2.2.2.1.2 i = none ∨
    ∃ c r z s x, w.vowed i = some (c, r) ∧ l.vowed i = some z ∧ p.2.2.2.1.2 i = some (s, c, x, some r)
variable {C} {S : Set (Party × ℕ)} {w : Ring Λ} {T T' : Big Λ} {l : Lay Λ} {o : Answers} {t : Λ.Paired Λ.Name Λ.Hist → Option Key}
  {a : PadTable Λ} {m : ℕ → Party → Option Padded} {g : Hashes} {u : Party → Option (Digest × Vow × Option Bits × Option Digest)}
  {b : Hashes} {c : Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))} (I : Inv C S w T l (o, t, (a, m), (g, u), b, c))
namespace Inv
include I
theorem setOracles {o'} (s : OnOracles C T' o') (f : Off (kind C) 0 T T') : Inv C S w T' l (o', t, (a, m), (g, u), b, c) :=
  ⟨I.names, I.keys, s, I.tags.off f, I.pads.off f, I.com.off f, I.prints.off f, I.reads.off f, I.unread.off f, I.sent, I.vowed⟩
theorem setTags {t'} (s : OnTags C T' t') (f : Off (kind C) 1 T T') : Inv C S w T' l (o, t', (a, m), (g, u), b, c) :=
  ⟨I.names, I.keys, I.oracles.off f, s, I.pads.off f, I.com.off f, I.prints.off f, I.reads.off f, I.unread.off f, I.sent, I.vowed⟩
theorem setPads {a'} (s : OnPads C T' a') (f : Off (kind C) 2 T T') : Inv C S w T' l (o, t, (a', m), (g, u), b, c) :=
  ⟨I.names, I.keys, I.oracles.off f, I.tags.off f, s, I.com.off f, I.prints.off f, I.reads.off f, I.unread.off f, I.sent, I.vowed⟩
theorem setCom {g'} (s : OnHash C 3 T' g') (f : Off (kind C) 3 T T') : Inv C S w T' l (o, t, (a, m), (g', u), b, c) :=
  ⟨I.names, I.keys, I.oracles.off f, I.tags.off f, I.pads.off f, s, I.prints.off f, I.reads.off f, I.unread.off f, I.sent, I.vowed⟩
theorem setPrints {b'} (s : OnHash C 4 T' b') (f : Off (kind C) 4 T T') : Inv C S w T' l (o, t, (a, m), (g, u), b', c) :=
  ⟨I.names, I.keys, I.oracles.off f, I.tags.off f, I.pads.off f, I.com.off f, s, I.reads.off f, I.unread.off f, I.sent, I.vowed⟩
theorem setReads {c'} (s : OnReads C T' c') (f : Off (kind C) 5 T T') : Inv C S w T' l (o, t, (a, m), (g, u), b, c') :=
  ⟨I.names, I.keys, I.oracles.off f, I.tags.off f, I.pads.off f, I.com.off f, I.prints.off f, s, I.unread.off f, I.sent, I.vowed⟩
/-- The state after a padded message. -/
theorem padded {i ι} (hι : ι ≠ 31) (y) :
    Inv C (insert (i, ι) S) w T l (o, t, (a, update m ι (update (m ι) i (some y))), (g, u), b, c) := by
  refine { I with sent := fun ι' j hj => ?_ }
  by_cases e : ι' = ι ∧ j = i
  · rw [e.1, e.2, if_neg hι]; exact Set.mem_insert ..
  have : m ι' j ≠ none := by
    by_cases e' : ι' = ι
    · subst e'; simpa [update_of_ne fun c : j = i => e ⟨rfl, c⟩] using hj
    · simpa [update_of_ne e'] using hj
  have := I.sent ι' j this
  split_ifs at this ⊢
  exacts [this, Set.mem_insert_of_mem _ this]
/-- The state after a commitment of party i, whose stream of the opening is read between T and T₁. -/
theorem committed {i T₁ g' u'} (f : Off (kind C) 6 T T₁) (hf : ∀ s j h x, j ≠ i →
      T₁ (.inr (.inr (.opening s j h x))) = T (.inr (.inr (.opening s j h x))))
    (sh : OnHash C 3 T' g') (f' : Off (kind C) 3 T₁ T') {y k r z s x} (hu : u' i = some (s, k, x, some r)) (hu' : ∀ j, j ≠ i → u' j = u j) :
    Inv C S { w with vowed := update w.vowed i (some (k, r)) } T' { l with vowed := update l.vowed i (some z) }
      (o, t, (a, update m 31 (update (m 31) i (some y))), (g', u'), b, c) := by
  refine ⟨I.names, I.keys, (I.oracles.off f).off f', (I.tags.off f).off f', (I.pads.off f).off f', sh, (I.prints.off f).off f',
    (I.reads.off f).off f', fun s j h x e => ?_, fun ι j hj => ?_, fun j => ?_⟩
  · have ne : j ≠ i := by rintro rfl; simp at e
    exact (f' (.inr (.inr (.opening s j h x))) (show 6 ≠ 3 by decide)).trans ((hf s j h x ne).trans (I.unread s j h x (by simpa [update_of_ne ne] using e)))
  · by_cases e : ι = 31
    · subst e
      by_cases e : j = i
      · subst e; simp
      · simpa [update_of_ne e] using I.sent 31 j (by simpa [update_of_ne e] using hj)
    · simpa [e] using I.sent ι j (by simpa [update_of_ne e] using hj)
  · by_cases e : j = i
    · subst e; exact .inr ⟨k, r, z, s, x, by simp, by simp, hu⟩
    · simpa only [update_of_ne e, hu' j e] using I.vowed j
end Inv
theorem Cp.fmap {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Hosting R σ} {h' : Hosting R' σ'}
    {Rel : α × σ → β × σ' → Prop} {Rel' : α' × σ → β' × σ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' β} {s s'}
    (k : Cp Rel (lawWith h p s) (lawWith h' p' s')) (f : α → α') (f' : β → β')
    (e : ∀ r r', Rel r r' → Rel' (f r.1, r.2) (f' r'.1, r'.2)) : Cp Rel' (lawWith h (f <$> p) s) (lawWith h' (f' <$> p') s') := by
  rw [lawWith_map, lawWith_map]; exact Coupled.map (k.imp e)
/-- Equal answers, and the relation on the tables. -/
abbrev Level (C : Finset Party) (S : Set (Party × ℕ)) (w : Ring Λ) (l : Lay Λ) {α : Type} (r : α × Big Λ) (r' : α × Reals Λ) : Prop := r.1 = r'.1 ∧ Inv C S w r.2 l r'.2
include I
theorem reading_cp (x : Read Λ) (hx : kind C (.inr x.x) = 5) : Cp (Level C S w l) (lawWith (ro laws) (.ask (.inr x.x) .ret) T)
    (lawWith (reals N C) (readingAt x) (o, t, (a, m), (g, u), b, c)) := by
  rw [law_reading, show lawWith (ro laws) (.ask (.inr x.x) .ret) T = _ from lawWith_call .., ← PMF.map_id (ro ..)]
  exact Coupled.map ((read_cp I.reads x hx).imp fun r r' e => ⟨e.1.symm, I.setReads e.2.1 e.2.2⟩)
theorem stream_cp (i j x n) (hx : kind C (.inr (.inl ((w.names i j, min i j, max i j), x)) : Spot Λ) = 5) : Cp (Level C S w l)
    (lawWith (ro laws) (w.stream C i j x) T) (lawWith (reals N C) (l.stream C i j x n) (o, t, (a, m), (g, u), b, c)) := by
  unfold Ring.stream Lay.stream Lay.known Lay.at'
  rw [I.names, I.keys]
  split_ifs
  exacts [Coupled.pure ⟨rfl, I⟩, reading_cp N I ⟨.inl _, n⟩ hx]
theorem hashing_cp (x) : Cp (Level C S w l) (lawWith (ro laws) (Ring.hash x) T)
    (lawWith (reals N C) (if x.2.1 ∈ C then printing (.G x) else vowing (.G x)) (o, t, (a, m), (g, u), b, c)) := by
  rw [show lawWith (ro laws) (Ring.hash x) T = _ from lawWith_call .., ← PMF.map_id (ro ..)]
  split_ifs with k
  · exact law_printing _ _ _ _ _ _ _ _ _ _ _ (.G x) ▸ Coupled.map ((hash_cp I.prints x (if_pos k)).imp fun r r' e =>
      ⟨e.1.symm, I.setPrints e.2.1 e.2.2⟩)
  · rw [show lawWith (reals N C) (vowing (.G x)) _ = _ from (law_vowing _ _ _ _ _ _ _ _ _ _ _ (.G x)).trans (PMF.map_comp ..)]
    exact Coupled.map ((hash_cp I.com x (if_neg k)).imp fun r r' e => ⟨e.1.symm, I.setCom e.2.1 e.2.2⟩)
/-- A zero-share, beside the call that fixes a padded message. -/
theorem fix_cp {i ι} (h x) (hi : i ∈ honest N C) (hm : m ι i = none) :
    Cp (fun r r' => ∃ y a', x + r.1 = y + l.sides N C i ι h ∧ Inv C S w r.2 l (o, t, (a', m), (g, u), b, c) ∧
        r'.2 = (o, t, (a', update m ι (update (m ι) i (some y))), (g, u), b, c))
      (lawWith (ro laws) (w.zeroShare N C i ι h) T)
      (lawWith (reals N C) (padding (.fix ι i (fun j => (l.names i j, h)) x)) (o, t, (a, m), (g, u), b, c)) := by
  rw [law_padding, Named.real, if_pos ⟨hi, hm⟩, PMF.map_comp, I.names, ← PMF.map_id (lawWith ..)]
  exact Coupled.map ((zeroShare_cp N w i ι h I.keys I.pads).imp fun r r' e =>
    ⟨x + r'.1, r'.2, by rw [id, e.1, add_assoc], I.setPads e.2.1 e.2.2, rfl⟩)
end Graupel.Keygen.Links.Laying
