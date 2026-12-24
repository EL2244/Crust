import Rime.Estimates.Repair.Proof.MoveKemStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem couple_of {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false) (p : Mid T (x.Reply × Over G)) (e : lastAct x s = up p) (hp : act 1 x s = p)
    (core : LC law3 law5 (p.serve down t) A ((p.serve down t).via emb) B fun r A₁ r' B₁ => r = r' ∧
      (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) ∧ (r.1.2.lost = false → Good r.1.2 b.1 A₁ B₁)) :
    Couple c x ((s, t), A) (((s, t), b), B) := by
  unfold Couple; dsimp only
  erw [host_live hl, hostL_live true c hl, e, serve_up, Functor.map_map, hp]
  exact core.map fun r A₁ r' B₁ ⟨e1, ho, hg⟩ => by subst e1; exact ⟨rfl, rfl, ho, hg⟩
omit M in
theorem shaped_mend_gid (h : Home G) (gid : Dig) (y : Mend G) : Shaped (.mend h gid y) = none ∨ Shaped (.mend h gid y) = some gid := by
  cases y <;> simp only [Shaped] <;> split <;> simp
omit M in
theorem shaped_mend_seat (h : Home G) (gid : Dig) (y : Mend G) (hy : ∀ j : Party G, Honest j → number j ≠ y.place) :
    Shaped (.mend h gid y) = none := by
  cases y with
  | kem p => simp only [Shaped]; rw [if_neg]; rintro ⟨q, hq, e⟩; exact hy q hq e
  | coin i p ek => simp only [Shaped]; rw [if_neg]; rintro ⟨⟨a, ha, e⟩, -⟩; exact hy a ha e
def onSpot (mark : Spot G → Bool) : Z3 T → Bool | .inl sp => mark sp | .inr _ => false
omit M in
theorem calls_labour (lv : ℕ) (s : Over G) (h : Home G) (gid : Dig) (y : Work G) (mark : Spot G → Bool)
    (hm : ∀ sp, Shaped sp = none → mark sp = false) (hmend : ∀ y', y = .mend y' → mark (.mend h gid y') = false) :
    Law.Calls (fun y : Still.Call T ⊕ Spot G => match y with | .inl _ => false | .inr sp => mark sp) (labour lv s h gid y) 0 := by
  have fr : ∀ k (u : Still.Keygen.SeedUse), mark (.fresh k u) = false := fun k u => hm _ rfl
  cases y with
  | mend y' => exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [hmend y' rfl])) fun _ => trivial
  | shut j secret =>
    refine calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [fr])) fun _ =>
      calls_add (n := 0) (m := 0) (calls_call _ (by simp [fr])) fun _ => trivial
  | unshut j b tail =>
    refine calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    unfold unshut; split
    · trivial
    · refine calls_add (n := 0) (m := 0) (calls_call _ (by simp [fr])) fun _ => ?_
      split
      · trivial
      · exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [fr])) fun _ => trivial
omit M in
theorem leaves_labour (s : Over G) (h : Home G) (gid : Dig) (y : Work G) :
    Leaves (fun r => r.2.lost = s.lost ∧ Calm s r.2) (labour (T := T) 1 s h gid y) := by
  cases y with
  | mend y' => exact leaves_map _ fun _ => ⟨rfl, Calm.refl s⟩
  | shut j secret =>
    refine leaves_bind (P := fun r : (Dig × B (32 * G.width)) × Over G => r.2.lost = s.lost ∧ Calm s r.2) ?_ fun _ h => h
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
    exact ⟨by simp, rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩
  | unshut j b tail => exact leaves_map _ fun _ => ⟨rfl, Calm.refl s⟩
theorem labour_core {s : Over G} {b : Bk G × Unit} {A A₁ : Tab (V3 T)} {B B₁ : Tab (V5 T)} (g : Good s b.1 A B)
    (ha : ∀ z, markShaped z = false → A₁ z = B₁ (.inl z)) (hb : ∀ z, markShaped z = true → A₁ z = A z ∧ B₁ (.inl z) = B (.inl z))
    (hw : ∀ w, B₁ (.inr w) = B (.inr w)) (aw : List (Description G)) (f' : List Dig)
    (hf : ∀ g' ∈ s.far, g' ∈ f') (hnf : ∀ g' ∈ s.near.map (·.1), g' ∈ f' → g' ∈ s.far) (h : Home G) (gid : Dig) (y : Work G)
    (t₁ : Still.State T) (mark : Spot G → Bool)
    (hm : ∀ sp, Shaped sp = none → mark sp = false) (hmend : ∀ y', y = .mend y' → mark (.mend h gid y') = false)
    (hmark : ∀ sp g', Shaped sp = some g' → g' ∉ f' → mark sp = true) (hmoved : ∀ sp, Moved s sp → mark sp = true) :
    LC law3 law5 ((labour 1 { s with away := aw, far := f' } h gid y).serve down t₁) A₁
      (((labour 1 { s with away := aw, far := f' } h gid y).serve down t₁).via emb) B₁ fun r A₂ r' B₂ => r = r' ∧
      (∀ o, A₂ (.inr o) = B₂ (.inl (.inr o))) ∧ (r.1.2.lost = false → Good r.1.2 b.1 A₂ B₂) := by
  have calls := calls_serve_down mark (calls_labour 1 { s with away := aw, far := f' } h gid y mark hm hmend) t₁
  have lv := leaves_serve (H := down) (leaves_labour (T := T) { s with away := aw, far := f' } h gid y) t₁
  refine ((LC.left (μ := Lasting.law) (onSpot mark) _ A₁ B₁ calls fun z hz => ?_).leaves lv).mono
    fun r A₂ r' B₂ ⟨⟨e, ha₂, hb₂, hw₂⟩, hs₁, hs₂⟩ => ⟨e, fun o => ha₂ (.inr o) rfl, fun _ => ?_⟩
  · rcases z with sp | o
    · exact (show A₁ (.inl sp) = B₁ (.inl (.inl sp)) from by
        cases e : markShaped (.inl sp : Z3 T) with
        | false => exact ha _ e
        | true =>
          rw [(hb _ e).1, (hb _ e).2]
          exact g.same sp fun hmv => by simp [onSpot, hmoved sp hmv] at hz)
    · exact ha (.inr o) rfl
  · obtain ⟨kp, kg, ks, kf, kn, kx, knf⟩ := hs₂
    refine g.calm ⟨kp, kg, ks, fun g' h' => kf g' (hf g' h'), kn, kx, fun g' h' h'' => ⟨(knf g' h' h'').1,
      hnf g' (knf g' h' h'').1 (knf g' h' h'').2⟩⟩ (fun sp g' e hn => ?_) (fun sp hmv => ?_)
      (fun sp hmv => ?_) fun w => (hw₂ w).trans (hw w)
    · have m1 : mark sp = true := hmark sp g' e fun h' => hn (kf g' h')
      have m2 : markShaped (.inl sp : Z3 T) = true := by simp [markShaped, e]
      exact ⟨(hb₂ (.inl sp) m1).1.trans (hb _ m2).1, (hb₂ (.inl sp) m1).2.trans (hb _ m2).2⟩
    · obtain ⟨g', e, -⟩ := g.moved hmv
      have m2 : markShaped (.inl sp : Z3 T) = true := by simp [markShaped, e]
      exact (hb₂ (.inl sp) (hmoved sp hmv)).1.trans (hb _ m2).1
    · cases e : mark sp with
      | false => exact ha₂ (.inl sp) e
      | true =>
        show A₂ (.inl sp) = B₂ (.inl (.inl sp))
        rw [(hb₂ (.inl sp) e).1, (hb₂ (.inl sp) e).2]
        cases e' : markShaped (.inl sp : Z3 T) with
        | false => exact ha _ e'
        | true => rw [(hb _ e').1, (hb _ e').2]; exact g.same sp hmv
theorem couple_other (h : Home G) (w : Abroad G) (y : Work G) {s : Over G} (t : Still.State T) (b : Bk G × Unit)
    (A : Tab (V3 T)) (B : Tab (V5 T)) (hl : s.lost = false) (g : Good s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    Couple c (.other h w y) ((s, t), A) (((s, t), b), B) := by
  refine couple_of c t b A B hl _ (lastAct_up s (fun _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
    (fun _ _ _ _ e => nomatch e)) rfl ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A (((if _ then _ else _ : Mid T _).serve down t).via emb) B _
  split_ifs with hP
  · rw [Keygen.serve_bind', Hop.via_bind]
    refine (LC.left (μ := Lasting.law) markShaped _ A B (calls_serve_down (fun sp => (Shaped sp).isSome)
      (calls_text h (calls_gid w)) t) fun z hz => ?_).bind fun r A₁ r' B₁ ⟨e, ha, hb, hw⟩ => ?_
    · rcases z with sp | o
      · exact g.same sp fun hm => by obtain ⟨gid, e, -⟩ := g.moved hm; simp [markShaped, e] at hz
      · exact ag o
    · subst e
      dsimp only
      split_ifs with hL hF
      · exact .pure ⟨rfl, fun o => ha (.inr o) rfl, fun h => by simp at h⟩
      · have hn : r.1.getD 0 ∉ s.near.map (·.1) := fun h' => hL ⟨le_rfl, hF, h'⟩
        refine labour_core g ha hb hw _ _ (fun g' h' => List.mem_cons_of_mem _ h') (fun g' h' h'' => by
            rcases List.mem_cons.1 h'' with e | e
            · exact absurd (e ▸ h') hn
            · exact e) h _ y r.2
          (fun sp => decide (∃ g', Shaped sp = some g' ∧ g' ≠ r.1.getD 0)) (fun sp e => by simp [e])
          (fun y' _ => ?_) (fun sp g' e hn' => ?_) (fun sp hmv => ?_)
        · rcases shaped_mend_gid h (r.1.getD 0) y' with e | e <;> simp [e]
        · exact decide_eq_true ⟨g', e, fun h' => hn' (h' ▸ List.mem_cons_self ..)⟩
        · obtain ⟨g', e, hg'⟩ := g.moved hmv
          exact decide_eq_true ⟨g', e, fun h' => hn (h' ▸ hg')⟩
      · have hs' : ∀ j : Party G, Honest j → number j ≠ y.place := by
          rcases w with ⟨z, V, pub⟩ | gid₀
          · exact absurd rfl hF
          · exact hP.2.2.2 rfl
        refine labour_core g ha hb hw _ _ (fun _ h' => h') (fun _ _ h'' => h'') h _ y r.2 (fun sp => (Shaped sp).isSome) (fun sp e => by simp [e])
          (fun y' e => ?_) (fun sp g' e _ => by simp [e]) (fun sp hmv => ?_)
        · subst e; simp [shaped_mend_seat h _ y' hs']
        · obtain ⟨g', e, -⟩ := g.moved hmv; simp [e]
  · exact .pure ⟨rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
