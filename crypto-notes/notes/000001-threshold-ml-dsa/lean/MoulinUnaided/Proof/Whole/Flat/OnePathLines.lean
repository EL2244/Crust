import MoulinUnaided.Proof.Whole.Committees.OnePathKeys
import MoulinUnaided.Proof.Whole.Committees.OnePathLines
import MoulinUnaided.Proof.Whole.Committees.OnePathNet
import MoulinUnaided.Proof.Whole.Committees.Stay
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on chain_on aim_on deed_on note_on wide widen apart apart_old apart_new)
variable {G : Setup} {It Pad Share Long σ₀ σ₁ Q α α' : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {U : Lines.Reach B σ₁} {Y : Says G It} {nb : ℕ}
  {P : Finset (Party G)}

variable {N : Hosts G} {A : Public N → Codes G It Pad Share Long} {route : ℕ → ℕ → Option (Fin (n + 1))}
  {Λ : Many n R α} {Λ' : Many n R α'} (S : ∀ x, Lines.Reach B (Λ.σ x)) (S' : ∀ x, Lines.Reach (on B U) (Λ'.σ x)) {keep' : Bool}
  (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (O' : (y : Empty ⊕ Λ'.Z) → Two Nothing Λ'.V y)
  (L : ∀ x, Λ.σ x → Λ'.σ x → Prop)
abbrev Old (Λ : Many n R α) := Public N × Lines.Stay.All G It Λ
def Rel (z : Old (N := N) (It := It) Λ) (z' : New (N := N) (It := It) Λ') : Prop := z'.1 = z.1 ∧ z'.2.born = z.2.born ∧
  z'.2.ended = ∅ ∧ ∀ x, (z'.2.lines x).1.1 = (z.2.lines x).1 ∧ L x (z.2.lines x).2 (z'.2.lines x).2
variable (P) in
def Quiet (z : Old (N := N) (It := It) Λ) : Prop := ∀ x, Calm P (z.2.lines x).1
variable {S S' O O' L} {z z₁ : Old (N := N) (It := It) Λ} {z' : New (N := N) (It := It) Λ'}
theorem Rel.set (h : Rel L z z') (x) {b xs s s' born} (l : L x s s') :
    Rel L (z.1, ⟨born, Function.update z.2.lines x (b, s)⟩) (z'.1, ⟨born, z'.2.ended, Function.update z'.2.lines x ((b, xs), s')⟩) := by
  refine ⟨h.1, rfl, h.2.2.1, fun y => ?_⟩
  by_cases e : y = x
  · subst e; simp only [Function.update_self]; exact ⟨trivial, l⟩
  · simp only [Function.update_of_ne e]; exact h.2.2.2 y
theorem Quiet.set {x b s born} (h : Quiet P (z.1, ⟨born, Function.update z.2.lines x (b, s)⟩))
    (e : Calm P b → Calm P (z.2.lines x).1) : Quiet P z := by
  intro y
  have := h y
  by_cases e' : y = x
  · subst e'; simp only [Function.update_self] at this; exact e this
  · simpa only [Function.update_of_ne e'] using this
theorem host_back {c r} (w₀ : Walk O ((Lines.Stay.game B A nb route Λ).host c z) (r, z₁)) (q : Quiet P z₁) :
    Quiet P z := by
  obtain ⟨a, w, e⟩ := walk_map.1 w₀
  clear w₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear e
  cases c with
  | pass x y off =>
    simp only [Lines.Stay.host] at w
    split at w
    · replace w := walk_map.1 w
      obtain ⟨_, w, rfl⟩ := w
      replace w := walk_map.1 w
      obtain ⟨⟨⟨_, _⟩, _⟩, w, rfl⟩ := w
      exact q.set (pass_back w)
    · cases w; exact q
  | book x =>
    replace w := walk_map.1 w
    obtain ⟨⟨⟨_, _⟩, _⟩, w, rfl⟩ := w
    replace w := under_cmap.1 w
    obtain ⟨v, -, e⟩ := w
    exact q.set fun c => (Prod.mk.inj e).2 ▸ c
  | free y =>
    replace w := walk_map.1 w
    obtain ⟨⟨⟨_, _⟩, _⟩, w, rfl⟩ := w
    refine q.set fun c => ?_
    simp only [DigestLayer.layer] at w
    split at w
    · obtain ⟨v, -, e⟩ := under_cmap.1 w; exact (Prod.mk.inj e).2 ▸ c
    · exact (Prod.mk.inj (under_cpure.1 w).1).2 ▸ c
theorem refit_back {x t k π r} (q : Quiet P ((Lines.Stay.sight B A Λ S).refit x t k π (r, z)).2) : Quiet P z := by
  obtain ⟨x, y⟩ := x
  refine Quiet.set (x := x) (born := z.2.born) q fun c => ?_
  revert c
  simp only [DigestLayer.sight]
  split <;> exact id
variable (pr : Pair S S' O O' L) (l : Rel L z z')
include pr l
theorem book_up (q : Quiet P z) {x r} (w₀ : Walk O ((Lines.Stay.game B A nb route Λ).host (.book x) z) (r, z₁)) :
    ∃ xs z₁', Walk O' ((Handed.game (on B U) A Y nb route Λ' keep').host (.book x) z') (((r.1, xs), r.2), z₁') ∧ Rel L z₁ z₁' ∧
      Quiet P z₁ ∧ Calm P r.1 := by
  obtain ⟨a, w, e⟩ := walk_map.1 w₀
  clear w₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear e
  have no : x ∉ z'.2.ended := l.2.2.1 ▸ notMem_empty x
  simp only [Lines.Stay.host] at w
  replace w := walk_map.1 w
  obtain ⟨⟨⟨_, _⟩, s⟩, w, rfl⟩ := w
  replace w := under_cmap.1 w
  obtain ⟨v, w, e⟩ := w
  cases e
  obtain ⟨s', p, l'⟩ := w.beside (pr.host x) (l.2.2.2 x).2
  refine ⟨(z'.2.lines x).1.2, _, Walk.map (a := (_, ⟨z'.2.born, z'.2.ended, Function.update z'.2.lines x
    (((z.2.lines x).1, (z'.2.lines x).1.2), s')⟩)) _ ?_, ?_, fun y => ?_, q x⟩
  · simp only [Handed.host, if_neg no, ← (l.2.2.2 x).1]
    exact Walk.map _ (p.cmap _)
  · rw [l.2.1]; exact l.set x l'
  · by_cases e : y = x
    · subst e; simpa only [Function.update_self] using q y
    · simpa only [Function.update_of_ne e] using q y
theorem free_up {y r} (w₀ : Walk O ((Lines.Stay.game B A nb route Λ).host (.free y) z) (r, z₁)) :
    ∃ z₁', Walk O' ((Handed.game (on B U) A Y nb route Λ' keep').host (.free y) z') (r, z₁') ∧ Rel L z₁ z₁' := by
  obtain ⟨a, w, e⟩ := walk_map.1 w₀
  clear w₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear e
  replace w := walk_map.1 w
  obtain ⟨⟨⟨o, b⟩, s⟩, w, rfl⟩ := w
  obtain ⟨s', p, rfl, l'⟩ : ∃ s', Engine.Witness.Walk.Under O' (Λ'.host 0) (ofCoins (layer (A z'.1) (on B U) Y nb (.free y) (z'.2.lines 0).1))
      (z'.2.lines 0).2 (o, (z'.2.lines 0).1) s' ∧ b = (z.2.lines 0).1 ∧ L 0 s s' := by
    simp only [DigestLayer.layer, layer] at w ⊢
    split at w
    · replace w := under_cmap.1 w
      obtain ⟨v, w, e⟩ := w
      cases e
      obtain ⟨s', p, l'⟩ := w.beside (pr.host 0) (l.2.2.2 0).2
      exact ⟨s', by rw [if_pos ‹_›]; exact p.cmap _, rfl, l'⟩
    · obtain ⟨e, rfl⟩ := under_cpure.1 w
      cases e
      exact ⟨_, by rw [if_neg ‹_›]; exact .pure _, rfl, (l.2.2.2 0).2⟩
  refine ⟨_, Walk.map _ (Walk.map _ p), ?_⟩
  have := l.set 0 (b := (z.2.lines 0).1) (xs := (z'.2.lines 0).1.2) (born := z.2.born) l'
  rwa [← (l.2.2.2 0).1, ← l.2.1] at this ⊢
theorem pass_lines (q : Quiet P z) {x y off r} (w₀ : Walk O ((Lines.Stay.game B A nb route Λ).host (.pass x y off) z) (r, z₁)) :
    ∃ xs z₁', Walk O' ((Handed.game (on B U) A Y nb route Λ' keep').host (.pass x (up y) off) z') (((r.1.1, r.1.2, xs), r.2), z₁') ∧
      Rel L z₁ z₁' := by
  obtain ⟨a, w, e⟩ := walk_map.1 w₀
  clear w₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear e
  have ad : Handed.Admits (on B U) A route Λ' z'.1 z'.2 x (up y) ↔ Lines.Stay.Admits B A route Λ z.1 z.2 x y := by
    cases y <;> simp only [Handed.Admits, Lines.Stay.Admits, up, l.1, l.2.1, l.2.2.1, fun x => (l.2.2.2 x).1, Lines.Holds, chain_on,
      notMem_empty, not_false_eq_true, true_and]
    split <;> split <;> simp_all
  simp only [Lines.Stay.host] at w
  split at w
  · replace w := walk_map.1 w
    obtain ⟨_, w, rfl⟩ := w
    replace w := walk_map.1 w
    obtain ⟨⟨⟨r, b⟩, s⟩, w, rfl⟩ := w
    obtain ⟨xs, s', p, l'⟩ := pass_up (U := U) (Y := Y) (xs := (z'.2.lines x).1.2) (pr.host x) (q x) (l.2.2.2 x).2 w
    refine ⟨xs, _, Walk.map (a := (_, ⟨Lines.Stay.births B z.2.born y r.2, z'.2.ended, Function.update z'.2.lines x ((b, xs), s')⟩)) _ ?_,
      l.set x l'⟩
    rw [← (l.2.2.2 x).1, ← l.1] at p
    have e : Lines.Stay.births B z.2.born y r.2 = Handed.births (on B U) z'.2.born (up y) r.2 := by
      rw [l.2.1]
      rcases y with ⟨_, ⟨_ | _ | _⟩, _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases r.2 <;> rfl
    simp only [Handed.host, if_pos (ad.2 ‹_›), e]
    exact Walk.map _ (Walk.map _ p)
  · cases w
    refine ⟨(z'.2.lines x).1.2, z', Walk.map (a := (_, z'.2)) _ ?_, l⟩
    simp only [Handed.host, if_neg (mt ad.1 ‹_›), ← (l.2.2.2 x).1]
    exact .pure _
theorem reads_up (m) : (Handed.sight (on B U) A Y Λ' S').logged (m, z') = (Lines.Stay.sight B A Λ S).logged (m, z) ∧
    (Handed.sight (on B U) A Y Λ' S').sealed z' = (Lines.Stay.sight B A Λ S).sealed z := by
  refine ⟨?_, ?_⟩
  · funext i k d y
    simp only [Handed.sight, Lines.Stay.sight, Lines.sight, sight, DigestLayer.sight, chain_on, l.1, fun x => (l.2.2.2 x).1]
  · funext d i j
    simp only [Handed.sight, Lines.Stay.sight, Lines.sight, sight, DigestLayer.sight, chain_on, l.1, fun x => (l.2.2.2 x).1,
      fun x => (pr.reads x _ _ (l.2.2.2 x).2).1]
theorem refit_up (x y t k π) (r : Option B.Out × Book G It) :
    ((Lines.Stay.sight B A Λ S).refit (x, y) t k π ((r.1, r.2.1), z)).1 =
      (fun r : Option B.Out × Book G It => (r.1, r.2.1)) ((Handed.sight (on B U) A Y Λ' S').refit (x, some (up y)) t k π (r, z')).1 ∧
    Rel L ((Lines.Stay.sight B A Λ S).refit (x, y) t k π ((r.1, r.2.1), z)).2
      ((Handed.sight (on B U) A Y Λ' S').refit (x, some (up y)) t k π (r, z')).2 := by
  obtain ⟨e, a⟩ := l.2.2.2 x
  have fin {s s'} (h : L x s s') : Rel L (z.1, ⟨z.2.born, Function.update z.2.lines x ((z.2.lines x).1, s)⟩)
      (z'.1, ⟨z'.2.born, z'.2.ended, Function.update z'.2.lines x ((z'.2.lines x).1, s')⟩) := by
    have := l.set x (b := (z.2.lines x).1) (xs := (z'.2.lines x).1.2) (born := z.2.born) h
    rwa [← e, ← l.2.1] at this ⊢
  rcases k with _ | k
  · have := pr.regate x _ _ t.old (merge t π (Classical.arbitrary _)) a
    exact ⟨congrArg (fun o => (some o, r.2.1)) this.1.symm, fin this.2⟩
  simp only [Handed.sight, Lines.Stay.sight, Lines.sight, sight, DigestLayer.sight, e]
  rcases (z.2.lines x).1.step with _ | ⟨j, g, m⟩
  · exact ⟨rfl, fin a⟩
  · have := pr.repad x _ _ g m j (merge t π (((S x).pads (z.2.lines x).2 g m).getD (Classical.arbitrary _))) a
    simp only [(pr.reads x _ _ a).2]
    exact ⟨congrArg (fun o => (some o, r.2.1)) this.1.symm, fin this.2⟩
omit pr l in
theorem carries {Z : Type} {V : Z → Type} {ν f h e} {Ω : (y : Empty ⊕ (Lines.Stay.game B A nb route Λ).Z ⊕ Ora N _) → _}
    {Ω' : (y : Empty ⊕ Z ⊕ Ora N _) → _} (pr : Pair S S' (Carry.down (Λ := Lines.Stay.game B A nb route Λ) Ω) O' L)
    (hc : ∀ c z r, (∀ q, c ≠ .free q) → Walk O' ((Handed.game (on B U) A Y nb route Λ' keep').host c z) r →
      Walk (Carry.down (Λ := ⟨New (It := It) Λ', Z, V, ν, f, h, e⟩) Ω') (h c z) r)
    (x y) (hy : ∀ j t name, y = .start j t name → t.old ∪ t.new ⊆ P) :
    Pairwise.OnHosts.Carry.Carries (B := Lines.net (n := n) B A) (B' := Handed.net (on B U) A Y Λ') (Λ := Lines.Stay.game B A nb route Λ)
      (Λ' := (⟨New (It := It) Λ', Z, V, ν, f, h, e⟩ : Layer _ _ α' _ _ _)) (x, y) (x, some (up y)) (fun r => (r.1, r.2.1)) Ω Ω'
      (Lines.Stay.sight B A Λ S) (Handed.sight (on B U) A Y Λ' S') id (Rel L) (fun _ => Quiet P) fun a => a.task.old ∪ a.task.new ⊆ P where
  aim m z z' r z₁ l q w := by
    replace w := under_cmap.1 w
    obtain ⟨a, w, rfl⟩ := w
    obtain ⟨xs, z₁', p, l', q', c⟩ := book_up (Y := Y) (keep' := keep') pr l q (under_ccall.1 w)
    refine ⟨z₁', ?_, l', q', fun b hb => ?_⟩
    · rw [← aim_up (U := U) (Y := Y) (xs := xs) c]
      exact (under_ccall.2 (hc _ _ _ (fun _ e => by cases e) p)).cmap _
    · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      simpa only [apart_old, apart_new] using aim_task c hb' hy
  go o m z z' r z₁ l q w := by
    replace w := under_cmap.1 w
    obtain ⟨a, w, rfl⟩ := w
    obtain ⟨xs, z₁', p, l'⟩ := pass_lines (Y := Y) (keep' := keep') pr l q (under_ccall.1 w)
    exact ⟨_, z₁', (under_ccall.2 (hc _ _ _ (fun _ e => by cases e) p)).cmap _, rfl, l'⟩
  reads m z z' l := reads_up pr l m
  refit t k π r z z' l := refit_up pr l x y t k π r
end MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even
