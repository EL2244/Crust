import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: names of lists, the coin and showings -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Lists
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {α γ : Type} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s : St Γ} {a : Rho × Mat}

theorem via_elim (o : Option γ) (p : C Γ α) (f : γ → C Γ α) : (o.elim p f).via tr = o.elim (p.via tr) fun b => (f b).via tr := by cases o <;> rfl
/-- The calls that give μ and d₁ were made. -/
def Named (G : Tb Γ) (s : St Γ) (pk : PK) (r : Ask .three Γ) (places : List Attempt) (y : Bytes × Hash) : Prop :=
  Has G s (atH (.list r.pid r.S r.approvers r.w y.1 (places.map fun x => (x.j, x.ct)))) y.2 ∧
    ∃ o, Has G s (atY (Common.take 64 (G.pub (atY pk.encode)) ++ r.msg)) o ∧ Common.take 64 o = y.1
theorem run_naming (g : Guard G β e s) (bl : Blocks β e) (pk : PK) (r : Ask .three Γ) (places : List Attempt) :
    Run G ((open' (naming pk r places)).via tr) s fun y s' => Guard G β e s' ∧ Mild s s' ∧ Named G s' pk r places y := by
  refine (run_open g bl (only_naming (fun _ => ⟨trivial, nofun⟩) fun _ _ => ⟨trivial, nofun⟩)).mono ?_
  rintro y s' - - ⟨hy, g', m, k⟩
  generalize ho : G.pub (atY (Common.take 64 (G.pub (atY pk.encode)) ++ r.msg)) = o
  have e₁ : Hop.eval (outer G) (naming pk r places) = (Common.take 64 o, G.pub (atH (.list r.pid r.S r.approvers r.w (Common.take 64 o) (places.map fun x => (x.j, x.ct))))) := by
    subst ho; rfl
  have e₂ : Hop.asked (outer G) (naming pk r places) = [pt (.list r.pid r.S r.approvers r.w (Common.take 64 o) (places.map fun x => (x.j, x.ct))),
      .inl (Common.take 64 (G.pub (atY pk.encode)) ++ r.msg), .inl pk.encode] := by subst ho; rfl
  rw [e₂] at k; rw [hy, e₁]
  exact ⟨g', m, ⟨k _ (by simp), rfl⟩, o, ⟨k _ (by simp), ho⟩, rfl⟩
theorem keeps_name (x₀ r places) (f : e.Fine) (t : Tidy late β e) (i : Inv G β e s a) :
    Run G ((step late a x₀ (.name r places) β e).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  simp only [step, Common.via_map, via_elim]
  exact run_map (run_elim (fun _ => run_pure fun _ _ => ⟨f.1, fun _ => i⟩) fun _ _ =>
    (run_naming i.guard (blocks_of t.blocks) _ _ _).mono fun _ _ _ _ k => ⟨f.1, fun _ => i.mild k.1 k.2.1⟩)

/-! ## Places -/
theorem seated_at (t : Tidy late β e) {i d l P} (h : β.at i d = some (l, P)) : Seated .three P.S := by
  obtain ⟨P₀, m, S, -⟩ := seat_pool (at_iff.1 h).2
  exact S ▸ (t.blocks.pools _ _ m).1
/-- Two honest places share a hidden group. -/
theorem shared {S : Seats Γ} {p q : Fin 3} (hp : S p ≠ Γ.u) (hq : S q ≠ Γ.u) (ne : q ≠ p) : ∃ g, g ≠ p + 1 ∧ Hidden S g ∧ (q = g ∨ q = g + 1) := by
  rcases (by decide : ∀ p q : Fin 3, q ≠ p → q = p + 1 ∨ q = p + 2) p q ne with rfl | rfl
  · exact ⟨p, (by decide : ∀ p : Fin 3, p ≠ p + 1) p, (hidden_iff ..).2 ⟨hp, hq⟩, .inr rfl⟩
  · exact ⟨p + 2, (by decide : ∀ p : Fin 3, p + 2 ≠ p + 1) p, (hidden_iff ..).2 ⟨hq, ((by decide : ∀ p : Fin 3, p + 2 + 1 = p) p).symm ▸ hp⟩, .inl rfl⟩
/-- An honest place lies in a hidden group. -/
theorem own_hidden {S : Seats Γ} (h : Seated .three S) {p : Fin 3} (hp : S p ≠ Γ.u) : ∃ g, Hidden S g ∧ (p = g ∨ p = g + 1) := by
  by_cases c : S (p + 1) = Γ.u
  · have e : p + 2 + 1 = p := (by decide : ∀ p : Fin 3, p + 2 + 1 = p) p
    refine ⟨p + 2, (hidden_iff ..).2 ⟨fun k => ?_, e.symm ▸ hp⟩, .inr e.symm⟩
    exact (by decide : ∀ p : Fin 3, p + 2 ≠ p + 1) p (seated_inj h (k.trans c.symm))
  · exact ⟨p, (hidden_iff ..).2 ⟨hp, c⟩, .inl rfl⟩
/-- The half of a place may be read if its party is corrupt or has answered List. -/
theorem open_half {pid : Hash} {S : Seats Γ} {d₁ : Hash} {g l : Fin 3} (m : l = g ∨ l = g + 1) (h : S l ≠ Γ.u → (β.lists (S l, d₁)).isSome) :
    Open β e (.half pid S d₁ g l) := by
  by_cases c : S l = Γ.u
  · exact .inl ((mem_group S g _).2 (by rcases m with rfl | rfl; exacts [.inl c, .inr c]))
  · exact .inr (h c)
theorem may_half {pid : Hash} {S : Seats Γ} {d₁ : Hash} {g l : Fin 3} (h : Open β e (.half pid S d₁ g l)) : Only (May β e) (halfOf (f := .three) pid S d₁ g l) :=
  only_halfOf ⟨trivial, fun _ => .inr h⟩
theorem may_halves {pid : Hash} {S : Seats Γ} {d₁ : Hash} (h : β.Opens S d₁) (g : Fin 3) : Only (May β e) (halves (f := .three) pid S d₁ g) :=
  only_map _ (only_each fun l => only_ite (fun m => may_half (open_half m (h l))) fun _ => trivial)

/-! ## The coin -/
theorem keeps_coin (x₀ i d₁ c) (f : e.Fine) (t : Tidy late β e) (n : Inv G β e s a) :
    Run G ((step late a x₀ (.coin i d₁ c) β e).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  simp only [step, via_elim]
  refine run_elim (fun _ => run_pure fun _ _ => ⟨f.1, fun _ => n⟩) ?_
  rintro ⟨l, P⟩ h
  obtain ⟨hl, hS, hp, hu⟩ := at_facts t.lists h
  simp only [Proof.coin, Common.via_ite, Common.via_map, Common.via_bind, Common.via_pure]
  refine run_ite (fun live => run_map ?_) fun live => ?_
  · obtain ⟨i', l', h', o⟩ := (t.lists.live d₁).1 live
    obtain rfl := t.lists.same _ _ _ _ _ hl h'
    refine (run_run (A := a.2) n.guard (blocks_of t.blocks) (only_own fun g _ => may_halves (hS ▸ o) g)).mono fun y s' _ _ k => ?_
    have n' := n.mild k.2.1 k.2.2
    split_ifs
    · exact ⟨f.1, fun _ => ⟨n'.guard.more .of_eq, fun h m => More.filed .of_eq (n'.filed h m), n'.blocks.congr, n'.lists.congr⟩⟩
    · exact ⟨f.1, fun _ => n'⟩
  · obtain ⟨q, hq, miss⟩ : ∃ q, P.S q ≠ Γ.u ∧ β.lists (P.S q, d₁) = none := by
      by_contra k; push Not at k
      exact live ((t.lists.live d₁).2 ⟨i, l, hl, hS ▸ fun q m => Option.isSome_iff_ne_none.2 (k q m)⟩)
    obtain ⟨g, ng, hg, gq⟩ := shared (hp ▸ hu) hq fun m => by rw [m, hp, hl] at miss; cases miss
    have test : Run G (tr (.coin l.pid P.S P.p d₁ c)) s fun y s' => y = false ∧ Inv G β e s' a := by
      simp only [tr]
      refine run_bind (run_halves n.guard l.pid P.S d₁) fun _ s₁ _ _ ⟨g₁, m₁, x₁⟩ => (run_test (t := .coin l.pid P.S P.p d₁ c) g₁.core
        (fun h m => (x₁.made h).2 (.inr (List.mem_append_right _ m))) (price_coin (pid := l.pid) g₁.facts (seated_at t h) hg gq miss (c g) fun v k => ?_)).mono
          fun _ _ _ _ k => ⟨k.1, n.mild (g₁.still k.2.1 k.2.2) (m₁.trans k.2.2.mild)⟩
      simpa only [update_of_ne ng] using (congrFun k g).symm
    refine run_bind ((via_sec _).symm ▸ test) ?_
    rintro _ s' - - ⟨rfl, n'⟩
    exact run_pure fun _ _ => ⟨f.1, fun _ => n'⟩

/-! ## Showings -/
theorem keeps_shows (x₀ i d₁ value) (f : e.Fine) (t : Tidy late β e) (p : Pre β e (.shows i d₁ value)) (n : Inv G β e s a) :
    Run G ((step late a x₀ (.shows i d₁ value) β e).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  have frame {s' : St Γ} (n : Inv G β e s' a) {e' : Extra Γ} (h₁ : e'.plan = e.plan) (h₂ : e'.lbs = e.lbs) (h₃ : e'.digs = e.digs) : Inv G β e' s' a :=
    have m : More β e β e' := .of_eq (h₆ := h₁) (h₇ := h₂)
    ⟨n.guard.more m h₁ h₂, fun h x => m.filed (n.filed h x), n.blocks.congr (h₅ := h₁), n.lists.congr (h₆ := h₃) (h₇ := h₂)⟩
  simp only [step, via_elim]
  refine run_elim (fun _ => run_pure fun _ _ => ⟨f.1, fun _ => n⟩) ?_
  rintro ⟨l, P⟩ h
  obtain ⟨hl, hS, hp, hu⟩ := at_facts t.lists h
  simp only [Proof.shows, Common.via_ite, Common.via_bind, Common.via_pure]
  refine run_ite (fun _ => run_pure fun _ _ => ?_) fun shut => ?_
  · split_ifs <;> exact ⟨f.1, fun _ => frame n rfl rfl rfl⟩
  have d := t.digests nofun
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((d.label _).2 p.1)
  obtain ⟨q, hq, miss⟩ : ∃ q, P.S q ≠ Γ.u ∧ e.lbs (P.S q, d₁) ≠ some c := by
    by_contra k; push Not at k
    exact shut ((d.sealed i d₁ l hl).2 ⟨c, hS ▸ k⟩)
  have ns : ¬ Sent e (P.S q) c.2.2 := fun ⟨d', c', x, y⟩ => by
    obtain ⟨u, -, rfl⟩ := d.labels _ _ _ _ x hc y
    cases u; exact miss x
  have test : Run G (tr (.guess P.S P.p c.2.2 value)) s fun y s' => y = false ∧ Inv G β e s' a := by
    simp only [tr]
    exact run_bind (run_light (l := Hd.keys P.S P.p c.2.2) n.guard (by simp [Hd.keys, good_seal, Hd.Light, Hid]) (by simp [Hd.keys, Ordered, Hd.needs]))
      fun _ s₁ _ _ ⟨g₁, m₁, x₁⟩ => (run_test (t := .guess P.S P.p c.2.2 value) g₁.core (fun h m => (x₁.made h).2 (.inr m))
        (price_seal g₁.facts (seated_at t h) (hp ▸ hu) (fun m => miss (by rw [m, hp, hc])) hq ns value fun v k => k.symm)).mono
          fun _ _ _ _ k => ⟨k.1, n.mild (g₁.still k.2.1 k.2.2) (m₁.trans k.2.2.mild)⟩
  rw [hc]
  refine run_bind ((via_sec (.guess P.S P.p c.2.2 value)).symm ▸ test :) ?_
  rintro _ s' - - ⟨rfl, n'⟩
  exact run_pure fun _ _ => ⟨f.1, fun _ => frame n' rfl rfl rfl⟩
end Ogive.Three.Proof.Hide.Lists
