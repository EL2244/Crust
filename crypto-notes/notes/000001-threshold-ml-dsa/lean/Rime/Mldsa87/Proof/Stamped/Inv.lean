import Rime.Mldsa87.Proof.Stamped.InvSound
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))
variable {g : Table ρ W} {act named : Bool} {G : Group (Gs ρ W)} {s : State ρ W}
theorem pickAt_congr {f f' : Bytes → Out} {filt x} (h : f x = f' x) (h' : ∀ y, y.length = 64 → f y = f' y) :
    pickAt f filt x = pickAt f' filt x := by rw [pickAt, pickAt, h, h' _ (length_take _)]
theorem picked_eq {b : Book ρ W} {c : Batch ρ} {e : Content ρ} (h : ∀ y, b.over (e.mu.bytes ++ y) = none) :
    picked g act named G.A b c.total e.D e.mu (digitsOf g act b e) = picksOf g act G b c e :=
  by
  funext j
  simp only [picked, picksOf, picksAt, Stamped.pointAt]
  exact pickAt_congr (hashAt_none g act named (h _)) fun _ q => hashAt_none g act named (over_short b (by omega))
theorem Sound.deed (l : Live g act named s) (hG : G ∈ s.base.group) {i k notes K' L}
    (d : Deed g act named G i (s.links (i, k)) s.kept notes K')
    (u' : Under G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, L, K'⟩) (gd : K'.Good) :
    Sound g act named G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, L, K'⟩ := by
  have so := l.sound G hG
  have u := l.und hG
  cases d with
  | mild _ _ t no =>
    refine so.told t (fun _ => .inl) fun j ct pts m => (List.mem_append.1 m).resolve_left fun m => ?_
    obtain ⟨x, m, q⟩ := List.mem_map.1 m
    exact no ct pts ((Prod.mk.inj q).2 ▸ m)
  | commit n _ t => exact (so.made i n).told t (fun _ => .inl) fun j ct pts m => by simpa using m
  | bind a c b x _ bn bS => exact Sound.bind l hG rfl x bn bS rfl rfl u' gd
  | sign a c sd e K₁ _ _ x t₁ pd lg st tr t₂ hn =>
    obtain ⟨kb, -, -, ko, -⟩ := t₁.lasts.fields
    have s₁ : Sound g act named G { s with kept := { K₁ with signed := (i, a, c, e) :: K₁.signed } } := by
      refine so.grow (more := [(i, a, c, e)]) t₁ rfl (fun _ q => .inr ⟨_, List.mem_cons_self .., q⟩) (fun i' a' c' e' m => ?_) fun _ _ _ => id
      obtain ⟨rfl, rfl, rfl, rfl⟩ : i' = i ∧ a' = a ∧ c' = c ∧ e' = e := by simpa using m
      refine ⟨fun j hj => ?_, ?_, tr⟩
      · have p := pd j
        simp only [padsAt, if_pos hj, readAt_cm] at p
        cases q : s.kept.book.cells ((G.gid, j), sd j) with
        | some v =>
          obtain ⟨i₁, a₁, c₁, a1, a2, rfl⟩ := u.cells _ v q
          obtain rfl : j = i₁ := congrArg (·.1.2) a2
          rw [q] at p
          exact .inl ⟨a₁, c₁, ko ▸ a1, (Prod.mk.inj p).1, (Prod.mk.inj p).2.symm⟩
        | none =>
          rw [q] at p
          exact .inr ⟨sd j, lg j hj q, (Prod.mk.inj p).1 ▸ (Prod.mk.inj p).2.symm⟩
      · show (∃ P ∈ K₁.book.plans, P.point G.gid K₁.book.pads = _ ∧ _) ∨ _ ∧ ∀ P ∈ K₁.book.plans, P.point G.gid K₁.book.pads ≠ _
        rw [kb]
        exact st.imp (u.stamps _ _) fun ⟨q, m⟩ => ⟨m, fun P hP z => by simpa [q] using u.due P hP _ z⟩
    have m : (i, a, c, e) ∈ K'.signed := t₂.lasts.fields.2.2.2.2 ▸ List.mem_cons_self ..
    have s₂ : Sound g act named G { s with kept := K' } := s₁.told t₂ (fun _ q => .inr ⟨_, m, q⟩) fun _ _ _ => id
    refine ⟨s₂.true, s₂.led, s₂.slot, s₂.signed, s₂.asked, s₂.read, fun j ct pts y => ?_⟩
    refine (List.mem_append.1 y).elim (fun y => ?_) (s₂.give j ct pts)
    rcases hn with rfl | ⟨z, rfl⟩
    · cases y
    have b : K'.book = s.kept.book := t₂.lasts.fields.1.trans kb
    rw [← b, picked_eq (s₂.over gd (fun P h => (u'.plans P h).2.1) m)] at y
    obtain ⟨rfl, rfl, rfl⟩ : j = i ∧ ct = e.ct ∧ pts = given (picksOf g act G K'.book c e) z := by simpa using y
    refine ⟨a, c, e, m, rfl, fun y hy => ?_⟩
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨k, p, hp, rfl⟩
theorem live_begin : ∀ r ∈ (fixed g (begin (ρ := ρ) (W := W))).support, Live g act named r.2 := by
  intro r hr
  obtain ⟨e, q⟩ : r.2.kept = .empty ∧ r.2.base.group = none := Lv.fixed (P := fun r : _ × State ρ W => r.2.kept = .empty ∧
    r.2.base.group = none) (fun _ _ _ => ⟨rfl, rfl⟩) r hr
  exact ⟨e ▸ ⟨nofun, nofun, rfl⟩, Lv.fixed tidy_begin r hr, by simp [q]⟩
theorem live_answer {μ : Masking ρ W} (h : Keeps μ) (x) (l : Live g act named s) :
    ∀ r ∈ (fixed g (answer C' (phase μ act named) x s)).support, r.2.kept.Good → Live g act named r.2 := by
  intro r hr gd
  have t := Lv.fixed (tidy_answer C' (tame_phase h act named) x l.tidy) r hr
  refine ⟨gd, t, fun G hG => ?_⟩
  rcases is_request x with hx | ⟨i, k, f, y, rfl⟩
  · obtain ⟨⟨q1, -, -, -, -, -, q⟩, e⟩ := Lv.fixed (other_quiet C' _ x hx s) r hr
    rcases q with q | ⟨q, -⟩
    · exact (l.sound G (q ▸ hG)).told (T := Mild) (e ▸ .refl _) (fun _ => .inl) fun _ _ _ m => q1 ▸ m
    · obtain ⟨f1, f2, -⟩ := l.tidy.fresh q
      have : r.2.kept = .empty := e ▸ f2
      constructor <;> simp [this, q1, f1, Kept.empty, Book.empty]
  · rcases eg : s.base.group with _ | G' <;> rcases es : s.base.shares i with _ | ⟨E, ks⟩ <;> simp only [answer, eg, es] at hr
    iterate 3 obtain rfl := mem_one rfl hr; exact l.sound G hG
    rw [Hop.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    obtain rfl : G' = G := Option.some.inj hG
    have := Sound.deed l eg (step_deed h E ks _ _ y w hw) (L := update s.links (i, k) w.1.2.1)
    simp only [eg] at this
    exact this (t.named _ rfl).2.2.2.2 gd
end Rime.Mldsa87.Share
