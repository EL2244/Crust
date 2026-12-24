import ExactSeeds.Robust.Proof.Join.TidyBase
import ExactSeeds.Robust.Proof.Join.RelRules
/-! # The facts on the world with true values last -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SlotBatch.Joined.Proof (Safe ForAsk ForAdv safe_rest)
open SeedEngine.Setting (User)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {c : J.extra.Call}
  {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {want : Option J.E.Dg} {α : Type}

namespace Tidying
theorem Fine.trans {d d' d'' : J.Desk h} {S S'} (a : Fine c d d' S) (b : Fine c d' d'' S') : Fine c d d'' S' :=
  ⟨b.1, fun r k => b.2.1 r (a.2.1 r k), fun n => (a.2.2 n).trans (b.2.2 n)⟩
theorem EndsOk.grow {d d' : J.Desk h} (e : EndsOk ends d) (g : Grow d d') : EndsOk ends d' := fun T r x y z k => g _ (e T r x y z k)

/-- Marks stay set. -/
theorem marks_stay (p : Prog _ (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans) α) (d : J.Desk h × Flags J) :
    Safe (fun _ => True) (fun r => (d.2.clash → r.2.2.clash) ∧ (d.2.missed → r.2.2.missed)) (p.serve (marked ends want) d) :=
  ((Safe.trivial p).serve (I := fun r : J.Desk h × Flags J => (d.2.clash → r.2.clash) ∧ (d.2.missed → r.2.missed))
    (fun _ _ _ k => Safe.map ((Safe.trivial _).weaken fun _ _ => ⟨fun a => Or.inl (k.1 a), fun a => Or.inl (k.2 a)⟩))
    ⟨id, id⟩).weaken fun _ k => k.2
theorem good_serve {post : α → Prop} {p : Prog _ (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans) α} (hp : Safe (ForLow c) post p) {d₀ : J.Desk h}
    (e : EndsOk ends d₀) {d : J.Desk h × Flags J} (hd : Good c d₀ d) :
    Safe (fun _ => True) (fun r => post r.1 ∧ Good c d₀ r.2) (p.serve (marked ends want) d) := by
  refine hp.serve (fun x d hx hd => ?_) hd
  rcases hd with a | a | a
  · exact Safe.map ((Safe.trivial _).weaken fun _ _ => Or.inl (Or.inl a))
  · exact Safe.map ((Safe.trivial _).weaken fun _ _ => Or.inr (Or.inl (Or.inl a)))
  · exact (safe_marked a.1 (e.grow a.2.1) x hx).weaken fun _ k => k.imp_right (Or.imp_right a.trans)

/-- Names with a page have been joined by all. -/
def PagesOk (pages : J.Pages h) (d : J.Desk h) : Prop := ∀ rid, pages rid ≠ none → ∃ B ∈ d.state.1.records rid, B.Joined

theorem good_simulator {d : J.Desk h} {φ : Flags J} (t : Core d φ.salts) (e : EndsOk ends d) {pages : J.Pages h}
    (hp : PagesOk pages d) (x : J.E.Adv) (hx : ForAdv (asOld c) x) :
    Safe (fun _ => True) (fun r => r.2.2.clash ∨ r.2.2.missed ∨ (Fine c d r.2.1 r.2.2.salts ∧ PagesOk r.1.2 r.2.1))
      (((SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching x pages).via fun y =>
        call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).serve (marked ends want) (d, φ)) := by
  have start : Good c d (d, φ) := Or.inr (Or.inr ⟨t, fun _ k => k, fun _ => Mv.refl ..⟩)
  have up (y : SlotBatch.Prep.Ask J.E (J.ρ h)) (k : ForAsk (asOld c) y) : Safe (ForLow c) (fun _ => True)
      (call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)) := ⟨forPrep_of k, fun _ => trivial⟩
  rcases safe_rest (J.link h) J.π.reading J.D.A J.matching x pages hx with ⟨y, hy, k, q, hk⟩ | ⟨f, q, hf⟩ <;> rw [q]
  · have : Safe (ForAsk (asOld c)) (fun r => r.2 = pages) (Prog.ask y k) := ⟨hy, fun r => by obtain ⟨a, z⟩ := hk r; rw [z]; rfl⟩
    refine (good_serve (this.via up) e start).weaken fun r z => z.2.imp_right (Or.imp_right fun a => ⟨a, fun rid b => ?_⟩)
    exact a.2.1 rid (hp rid (z.1 ▸ b))
  · obtain ⟨⟨s, v⟩, T, o, w⟩ := d
    refine (good_serve ((hf (SlotBatch.Prep.bare s)).via up) e (d := (⟨(s, v), T, o, w⟩, φ.low want (.inr .look) ⟨(s, v), T, o, w⟩
      (SlotBatch.Prep.bare s) ⟨(s, v), T, o, w⟩)) (good_of rfl (Or.inr ⟨t, fun _ k => k, fun _ => Mv.refl ..⟩))).weaken fun r z =>
        z.2.imp_right (Or.imp_right fun a => ⟨a, fun rid b => a.2.1 rid ?_⟩)
    rcases z.1 with z | ⟨rid', R, y, z₁, z₂, z⟩ <;> rw [z] at b
    · exact hp rid b
    · by_cases k : rid = rid'
      · subst k
        obtain ⟨B, z₃, rfl⟩ := Option.map_eq_some_iff.1 z₁
        exact ⟨B, z₃, fun j j₁ j₂ => by simpa [SlotBatch.Prep.blank] using z₂ j j₁ j₂⟩
      · rw [update_of_ne k] at b; exact hp rid b

theorem top_keeps (φ : Flags J) (c : J.extra.Call) (w w' : J.Inner' h) :
    (φ.top c w w').clash = φ.clash ∧ (φ.top c w w').missed = φ.missed ∧ (φ.top c w w').salts = φ.salts := by
  unfold Flags.top
  split
  · split
    · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem endsOk_of {w : J.Inner' h} {φ : Flags J} (t : Tidy w φ) : EndsOk (Ends w.desk.state.1 w.pages) w.desk :=
  fun _ _ _ _ y ⟨_, k, _⟩ => t.pages y.rid (by rw [show _ = _ from k]; simp)

theorem good_layers {w : J.Inner' h} {φ : Flags J} (t : Tidy w φ) (c : J.extra.Call) :
    Safe (fun _ => True) (fun r => r.2.2.clash ∨ r.2.2.missed ∨ (Fine c w.desk r.2.1 r.2.2.salts ∧ PagesOk r.1.2.1 r.2.1))
      ((layers c w).serve (marked (Ends w.desk.state.1 w.pages) (wanted w.sim.2 c)) (w.desk, φ)) := by
  refine ((safe_front J.X J.matching c w.sim).serve₂ (I := fun (x : J.Pages h × (J.extra.Hash → Option J.E.Dg)) (r : J.Desk h × Flags J) =>
    r.2.clash ∨ r.2.missed ∨ (Fine c w.desk r.1 r.2.salts ∧ PagesOk x.1 r.1)) (fun x pages d hx hd => ?_)
    (s := (w.pages, w.tape)) (t := (w.desk, φ)) (Or.inr (Or.inr ⟨⟨core_of t, fun _ k => k, fun _ => Mv.refl ..⟩, t.pages⟩))).weaken fun _ k => k.2
  rcases hd with a | a | ⟨a, b⟩
  · exact (marks_stay _ d).weaken fun _ k => Or.inl (k.1 a)
  · exact (marks_stay _ d).weaken fun _ k => Or.inr (Or.inl (k.2 a))
  · have e := (endsOk_of t).grow a.2.1
    have plain {β : Type} {p : Prog _ (Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (β × J.Pages h × (J.extra.Hash → Option J.E.Dg))}
        (hp : Safe (ForLow c) (fun r => r.2.1 = pages.1) p) :
        Safe (fun _ => True) (fun r => r.2.2.clash ∨ r.2.2.missed ∨ (Fine c w.desk r.2.1 r.2.2.salts ∧ PagesOk r.1.2.1 r.2.1))
          (p.serve (marked (Ends w.desk.state.1 w.pages) (wanted w.sim.2 c)) d) :=
      (good_serve hp e (d := d) (Or.inr (Or.inr ⟨a.1, fun _ k => k, fun _ => Mv.refl ..⟩))).weaken fun r z =>
        z.2.imp_right (Or.imp_right fun y => ⟨a.trans y, fun rid q => y.2.1 rid (b rid (z.1 ▸ q))⟩)
    rcases x with (x | x) | x
    · exact plain ⟨hx, fun _ => rfl⟩
    · dsimp only
      rw [serve_map]
      exact Safe.map ((good_simulator a.1 e b x hx).weaken fun r z => z.imp_right (Or.imp_right fun y => ⟨a.trans y.1, y.2⟩))
    · refine plain (Safe.map ?_)
      simp only [keeps]
      split
      · trivial
      · exact fun _ _ => trivial

theorem watch_marks (c : J.extra.Call) (w : J.Inner' h × Flags J) :
    Safe (fun _ => True) (fun r => (w.2.clash → r.2.2.clash) ∧ (w.2.missed → r.2.2.missed)) (watch c w) := by
  unfold watch
  refine Safe.map ((marks_stay (layers c w.1) (w.1.desk, w.2)).weaken fun y k => ?_)
  dsimp only; rw [(top_keeps ..).1, (top_keeps ..).2.1]; exact k
theorem watch_tidy (c : J.extra.Call) {w : J.Inner' h × Flags J} (t : Tidy w.1 w.2) :
    Safe (fun _ => True) (fun r => r.2.2.clash ∨ r.2.2.missed ∨ (Tidy r.2.1 r.2.2 ∧ (NotStart c → Mv c w.1.desk r.2.1.desk)))
      (watch c w) := by
  unfold watch
  refine Safe.map ((good_layers t c).weaken fun y k => ?_)
  dsimp only
  rw [(top_keeps ..).1, (top_keeps ..).2.1]
  exact k.imp_right (Or.imp_right fun k => ⟨Core.tidy (by rw [(top_keeps ..).2.2]; exact k.1.1) k.2, k.1.2.2⟩)
end Tidying

open Tidying in
theorem tidyStays : TidyStays := fun _ _ _ _ _ _ c w r hr =>
  ⟨((watch_marks c w).law r hr).1, ((watch_marks c w).law r hr).2, fun t =>
    ((watch_tidy c t).law r hr).imp_right (Or.imp_right fun k => ⟨k.1, fun n => (k.2 n).moves⟩)⟩
end ExactSeeds.Robust.Join.Proof
