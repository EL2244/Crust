import Graupel.Keygen.Links.Proof.Sim.Ready
/-! # The store: the keys that a party reads, and the secrets of the ideal run -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

theorem pair_inj {i j k : Party} (a : min i k = min i j) (b : max i k = max i j) : k = j :=
  add_left_cancel (a := i) (by rw [← min_add_max i k, ← min_add_max i j, a, b])
/-- The input of the stored key of i with j, and the value of this key. -/
def keyAt (t : Tables Λ) (i j : Party) (s : Λ.Name) : Λ.Secret Λ.Name Λ.Hist := .inl (t.at i j (min i j, max i j, .stored s))
def keyFor (N : ℕ) (C : Finset Party) (v : Early) (t : Tables Λ) (i : Party) (s : Λ.Name) (j : Party) : Key :=
  if Peer N i j then if j ∈ C then (t.known i j (min i j, max i j, .stored s)).2.2 else (v (.stored (min i j) (max i j))).2.2 else 0
/-- The stream of a stored key has its drawn value, or it is new. -/
def Open' (v : Early) (m : Mid Λ) (i j : Party) (s : Λ.Name) : Prop := m.read (keyAt m.t i j s) = some (v (.stored (min i j) (max i j))) ∨
  m.read (keyAt m.t i j s) = none ∧ ¬ m.used (.stored (min i j) (max i j))
theorem stored_keys (o : Answers) (m : Mid Λ) (i : Party) (s : Λ.Name) (pre : ∀ j, Peer N i j → j ∉ C → Open' v m i j s) :
    ∀ r ∈ (lawWith (lower N C v) (among (Peer N i) fun j => prim (.stored i j s)) (o, m)).support,
      r.2.1 = o ∧ Mid.Drew i 32 m r.2.2 ∧ (∀ x, r.2.2.read (.inr x) = m.read (.inr x)) ∧ r.2.2.used (.coin i) = m.used (.coin i) ∧
      r.1 = keyFor N C v m.t i s ∧ ∀ j, Peer N i j → j ∉ C → r.2.2.read (keyAt m.t i j s) = some (v (.stored (min i j) (max i j))) := by
  intro r hr
  unfold among at hr
  refine And.elim (fun ⟨a, b, c, d⟩ e => ⟨a, b, c, d, funext fun j => (e j).1, fun j => (e j).2⟩) (each_post (Le := fun u u' : Answers × Mid Λ => u'.1 = u.1 ∧ Mid.Drew i 32 u.2 u'.2 ∧
      (∀ x, u'.2.read (.inr x) = u.2.read (.inr x)) ∧ u'.2.used (.coin i) = u.2.used (.coin i))
    (Pre := fun j u => u.2.t = m.t ∧ (Peer N i j → j ∉ C → Open' v u.2 i j s))
    (Post := fun j y u => y = keyFor N C v m.t i s j ∧
      (Peer N i j → j ∉ C → u.2.read (keyAt m.t i j s) = some (v (.stored (min i j) (max i j)))))
    (fun _ => ⟨rfl, .refl .., fun _ => rfl, rfl⟩)
    (fun a b => ⟨b.1.trans a.1, a.2.1.trans b.2.1, fun x => (b.2.2.1 x).trans (a.2.2.1 x), b.2.2.2.trans a.2.2.2⟩)
    (fun _ _ _ _ l p => ⟨p.1, fun x y => l.2.1.read _ _ (p.2 x y)⟩) (fun j u p r hr => ?_) (fun j => ⟨rfl, pre j⟩) r hr)
  obtain ⟨t, p⟩ := p
  obtain ⟨o, u⟩ := u
  dsimp only at t p hr ⊢
  split_ifs at hr with peer
  swap
  · rw [mem_lawWith_pure.1 hr]
    exact ⟨⟨rfl, .refl .., fun _ => rfl, rfl⟩, ⟨(if_neg peer).symm, fun q => (peer q).elim⟩, fun _ _ => id⟩
  rw [lower_prim, Mid.answer, Mid.stream, PMF.map_comp] at hr
  split_ifs at hr with bad
  · rw [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨⟨rfl, .refl .., fun _ => rfl, rfl⟩, ⟨by rw [keyFor, if_pos peer, if_pos bad, ← t]; rfl, fun _ q => (q bad).elim⟩, fun _ _ => id⟩
  rcases p peer bad with old | ⟨new, free⟩
  · erw [Mid.draw_old (c := ⟨keyAt u.t i j s, _⟩) old, PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨⟨rfl, .refl .., fun _ => rfl, rfl⟩, ⟨by rw [keyFor, if_pos peer, if_neg bad]; rfl, fun _ _ => t ▸ old⟩, fun _ _ => id⟩
  erw [Mid.draw_new (x := keyAt u.t i j s) new free, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  refine ⟨⟨rfl, Mid.drew_new new ⟨min_choice i j |>.imp id fun e => ?_, rfl⟩ ⟨min_choice i j |>.imp id fun e => ?_, rfl⟩,
      fun x => by dsimp only [comp]; rw [update_of_ne]; exact Sum.inr_ne_inl,
      by dsimp only [comp]; rw [update_of_ne]; nofun⟩,
    ⟨by rw [keyFor, if_pos peer, if_neg bad]; rfl, fun _ _ => by dsimp only [comp]; rw [← t, update_self]; rfl⟩, fun k n q => ⟨q.1, fun x y => ?_⟩⟩
  iterate 2 exact max_eq_left (min_eq_right_iff.1 e)
  have a : keyAt u.t i k s ≠ keyAt u.t i j s := fun e => by
    simp only [keyAt, Tables.at, Sum.inl.injEq, Prod.mk.injEq] at e; exact n (pair_inj e.2.1 e.2.2.1)
  have b : Class.stored (min i k) (max i k) ≠ .stored (min i j) (max i j) := fun e => by
    rw [Class.stored.injEq] at e; exact n (pair_inj e.1 e.2)
  exact (q.2 x y).imp (fun e => by dsimp only [comp]; rwa [update_of_ne]; exact a) fun e =>
    ⟨by dsimp only [comp]; rw [update_of_ne]; exacts [e.1, a], by dsimp only [comp]; rw [update_of_ne]; exacts [e.2, b]⟩

namespace World
variable {W : World Λ} {i j k : Party}
/-- Two parties that have stored hold one name of the group key. -/
theorem Core.group (c : W.Core T N C v) (e : (W.a j).round = 32) (e' : (W.a k).round = 32) : (W.a j).group = (W.a k).group := by
  obtain ⟨⟨r, a₁, a₂, a₃, a₄⟩, a₅, -⟩ := c.stored j e
  obtain ⟨⟨r', b₁, b₂, b₃, b₄⟩, b₅, -⟩ := c.stored k e'
  have hj := (c.now j).mem e; have hk := (c.now k).mem e'
  have back : (W.a j).hist.back = (W.a k).hist.back := Option.some.inj ((a₃ j hj).1.symm.trans (b₃ j hj).1)
  have name : (W.a j).hist.1 = (W.a k).hist.1 := congrArg (·.1) back
  have vows := c.vows (a₃ j hj).1 (a₃ k hk).1
  obtain rfl : r = r' := funext fun x => by
    by_cases n : N ≤ x.val
    · rw [a₂ x n, b₂ x n]
    by_cases m : x ∈ C
    · exact c.prints _ x _ _ _ (a₄ x m (by omega)) (by rw [name, vows]; exact b₄ x m (by omega))
    · have := mem_honest.2 ⟨not_le.1 n, m⟩; rw [(a₃ x this).2, (b₃ x this).2]
  have hist : (W.a j).hist = (W.a k).hist := Prod.ext name (by
    rw [← List.cons_head?_tail a₁, ← List.cons_head?_tail b₁]; exact congrArg _ (congrArg (·.2) back))
  rw [hist] at a₅
  rw [Seat.group, Seat.group, hist, (a₅.unique b₅).2]
/-- The streams of the stored keys and of the coin key are ready. -/
theorem Core.open' (c : W.Core T N C v) (r : (W.a i).round = 31) {y} (heard : W.Heard N C i (.openings y)) (peer : Peer N i j) (hj : j ∉ C)
    (hi : i ∈ honest N C) : Open' v W.m i j (W.a i).hist.1 := by
  have hj := mem_honest.2 ⟨peer.1, hj⟩
  have other : (W.a (min i j)).round = 32 ∨ (W.a (max i j)).round = 32 → (W.a j).round = 32 := fun e => by
    rcases le_total i j with l | l <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, l] at e <;> omega
  by_cases e : (W.a j).round = 32
  · have := (c.stored j e).keys i (mem_erase.2 ⟨peer.2.symm, hi⟩)
    obtain ⟨g, q⟩ := Option.isSome_iff_exists.1 (c.logged (j := i) (ι := 29) (by omega) (by omega) (by omega))
    have name : (W.a j).hist.1 = (W.a i).hist.1 := (c.sent _ _ _ ((heard.openings y rfl).1 j hj).1).name.symm
    rw [Tables.at, (((c.sent _ _ _ q).weights rfl) j hj).2 peer.2, name, min_comm, max_comm] at this
    exact .inl this
  · exact .inr ⟨by_contra fun n => e (other (c.due _ n)), fun n => e (other (c.spent _ n))⟩
end World
end Graupel.Keygen.Links
