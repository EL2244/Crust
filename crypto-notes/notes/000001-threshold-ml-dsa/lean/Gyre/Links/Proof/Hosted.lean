import Gyre.Links.Proof.Shape
/-! # Honest code under the service and the tables -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {α : Type}

abbrev Tables (p : Setup) (π : Primitives) := Tab (Z := In p π ⊕ In p π) (Two In.Out In.Out)
def laws : (x : In p π ⊕ In p π) → PMF (Two In.Out In.Out x) | .inl x => x.law | .inr x => x.law
/-- A run on the two tables. -/
abbrev runs (c : Tabs p π α) (T : Tables p π) : PMF (α × Tables p π) := lawWith (ro laws) c T
variable {enc : Text p π → Bytes} {S : Party p × Bytes → Prop} {z : Seeds p.N π} {keys : ℕ → Party p → Key}
theorem path_service (x : Service p.N π) (b : Book p.N π) (hb : ∀ a ∈ b.signed, S a) (hx : ∀ i m, x = .sign i m → S (i, m)) :
    Path (fun _ => False) (fun _ _ => True) (fun r => Ans S (.inl x) r.1 ∧ ∀ a ∈ r.2.signed, S a)
      (service p.C True True z x b : Tabs p π _) := by
  unfold service serveWith
  split
  · exact ⟨trivial, by dsimp only; split <;> exact hb⟩
  · split
    · exact ⟨trivial, hb⟩
    · exact (Path.closed _).map fun _ _ => ⟨trivial, fun a h => (List.mem_cons.1 h).elim (fun e => e ▸ hx _ _ rfl) (hb a)⟩
  · refine ⟨fun r => ?_, hb⟩
    dsimp only at r; split at r
    · left; assumption
    · exact .inr (hb _ (r.2 trivial))
  · split
    · exact ⟨trivial, hb⟩
    split
    · exact ⟨trivial, hb⟩
    cases b.enrolled _ with
    | none => exact ⟨trivial, hb⟩
    | some k =>
      dsimp only [Option.elim]; split
      · exact ⟨trivial, hb⟩
      · exact (Path.closed _).map fun _ _ => ⟨trivial, hb⟩
  · split
    · exact ⟨trivial, hb⟩
    · cases uniformKey p.C True z _ _ <;> exact ⟨trivial, hb⟩
def serving (g : Stage) (z : Seeds p.N π) (keys : ℕ → Party p → Key) (m : Mem p π) :
    (x : Service p.N π ⊕ In p π) → Book p.N π → Tabs p π (Two Service.Reply In.Out x × Book p.N π)
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> look g z keys True m x
theorem inside_eq (g : Stage) (m : Mem p π) (c : Code p π α) : inside g z keys m c = c.serve (serving g z keys m) m.book := by
  unfold inside; congr 1
variable {ok : Service p.N π ⊕ In p π → Prop} {post : α → Prop} {c : Code p π α} {g g' : Stage} {m m' : Mem p π}
theorem inside_couples {RT : Tables p π → Tables p π → Prop} (hc : Path ok (Ans S) post c)
    (hs : ∀ i a, ok (.inl (.sign i a)) → S (i, a)) (hb : ∀ a ∈ m.book.signed, S a) (e : m.book = m'.book)
    (hl : ∀ x T T', ok (.inr x) → RT T T' → Coupled (fun r r' => r.1 = r'.1 ∧ RT r.2 r'.2) 1 0
      (runs (look g z keys True m x) T) (runs (look g' z keys True m' x) T')) {T T' : Tables p π} (hT : RT T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ post r.1.1 ∧ (∀ a ∈ r.1.2.signed, S a) ∧ RT r.2 r'.2) 1 0
      (runs (inside g z keys m c) T) (runs (inside g' z keys m' c) T') := by
  rw [inside_eq, inside_eq, runs, runs, lawWith_serve_eq, lawWith_serve_eq]
  refine Coupled.map ((Path.couples (Rel := fun u u' : Book p.N π × Tables p π =>
    u.1 = u'.1 ∧ (∀ a ∈ u.1.signed, S a) ∧ RT u.2 u'.2) ?_ hc (s := (m.book, T)) (t := (m'.book, T')) ⟨e, hb, hT⟩).mono ?_ le_rfl le_rfl)
  · rintro x ⟨b, U⟩ ⟨b', U'⟩ hx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3; subst h1
    unfold under
    refine Coupled.map ?_
    cases x with
    | inl x =>
      refine (Path.couples (Rel := fun a a' => a = U ∧ a' = U') (fun _ _ _ h => h.elim)
        (path_service (z := z) x b h2 fun i a e => hs i a (e ▸ hx)) ⟨rfl, rfl⟩).mono ?_ le_rfl le_rfl
      rintro r r' ⟨e1, ⟨e2, e3⟩, e4, e5⟩
      exact ⟨by rw [e1], e2, by rw [e1], e3, by rw [e4, e5]; exact h3⟩
    | inr x =>
      simp only [serving, lawWith_map]
      refine Coupled.map ((hl x U U' hx h3).mono ?_ le_rfl le_rfl)
      rintro r r' ⟨e1, e2⟩
      exact ⟨e1, trivial, rfl, h2, e2⟩
  · rintro r r' ⟨e1, e2, e3, e4, e5⟩
    exact ⟨Prod.ext e1 e3, e2, e4, e5⟩
theorem inside_holds {I : Tables p π → Prop} (hc : Path ok (Ans S) post c)
    (hs : ∀ i a, ok (.inl (.sign i a)) → S (i, a)) (hb : ∀ a ∈ m.book.signed, S a)
    (hl : ∀ x T, ok (.inr x) → I T → ∀ r ∈ (runs (look g z keys True m x) T).support, I r.2) {T : Tables p π} (hT : I T) :
    ∀ r ∈ (runs (inside g z keys m c) T).support, post r.1.1 ∧ (∀ a ∈ r.1.2.signed, S a) ∧ I r.2 := by
  rw [inside_eq, runs, lawWith_serve_eq]
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine Path.holds (Inv := fun u : Book p.N π × Tables p π => (∀ a ∈ u.1.signed, S a) ∧ I u.2) ?_ hc (s := (m.book, T)) ⟨hb, hT⟩ y hy
  rintro x ⟨b, U⟩ hx ⟨h2, h3⟩ r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x =>
    obtain ⟨⟨e2, e3⟩, e4⟩ := Path.holds (Inv := (· = U)) (fun _ _ h => h.elim)
      (path_service (z := z) x b h2 fun i a e => hs i a (e ▸ hx)) rfl y hy
    exact ⟨e2, e3, e4 ▸ h3⟩
  | inr x =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨trivial, h2, hl x U hx h3 w hw⟩

variable (enc S) in
/-- The calls of a move other than a dealing. -/
def Allowed (s : State p π) (mv : Move p π) (Y : Claim p π → Prop) : Service p.N π ⊕ In p π → Prop
  | .inl (.sign _ m) => ∃ t, m = enc t ∧ ∀ a h, t ≠ .head a h
  | .inr (.tag k a i l y) => ∃ x, s.procs[mv.proc]? = some x ∧ ∃ M ∈ x.members, a = (x.job, M.1) ∧
      (l = x.party ∧ x.keys i = some k ∧ Y y ∨ i = x.party ∧ k = x.out l ∧ Tested x mv l y)
  | .inr (.stream _ a i _) => i ∈ p.C ∨ ∃ h, S (i, enc (.head a h))
  | _ => True
structure Moved (keys : ℕ → Party p → Key) (s : State p π) (n : ℕ) (Y : Claim p π → Prop) (s' : State p π) : Prop where
  grows : Grows s s'
  fine : Fine keys s'
  said : ∀ y, Y y → ∃ x, s'.procs[n]? = some x ∧ y ∈ x.said
  old : ∀ sid i w, s'.dealer sid i = some w → ∃ x, s.dealer sid i = some (w.1, x)
theorem Moved.same {s : State p π} (f : Fine keys s) (n : ℕ) : Moved keys s n (fun _ => False) s :=
  ⟨.refl s, f, fun _ => False.elim, fun _ _ w h => ⟨w.2, h⟩⟩
theorem After.moved {s s' : State p π} {n : ℕ} {x : Proc p π} {Y} (f : Fine keys s) (hx : s.procs[n]? = some x)
    (h : After s n x Y s') : Moved keys s n Y s' := by
  obtain ⟨y, e, k, hy⟩ := h
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨f1, f2, f3, f4⟩ := f n x hx
  refine ⟨grows_set hx k.toKeeps e, fine_set f ⟨k.party ▸ f1, f2, by rw [k.members, k.party, k.out]; exact f3, k.keys f4⟩ e,
    fun c hc => ⟨y, by rw [e, List.getElem?_set_self lt], hy c hc⟩, fun sid i w hw => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := dealer_iff.1 hw
  rw [e] at h2
  by_cases h : n = w.1
  · subst h; rw [List.getElem?_set_self lt] at h2; cases h2
    exact ⟨x, dealer_iff.2 ⟨h1, hx, k.party ▸ h3, k.job ▸ h4, k.members ▸ h5⟩⟩
  · rw [List.getElem?_set_ne h] at h2; exact ⟨w.2, dealer_iff.2 ⟨h1, h2, h3, h4, h5⟩⟩
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem path_drive {s : State p π} (f : Fine keys s) (mv : Move p π)
    (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none) :
    ∃ Y, Path (Allowed enc S s mv Y) (Ans S) (fun r => Moved keys s mv.proc Y r.2) (drive enc Γ H E mv s) := by
  have same := Moved.same f mv.proc
  unfold drive
  split
  · exact ⟨_, (path_use trivial).map fun _ _ => same⟩
  · refine ⟨fun _ => False, ?_⟩
    dsimp only
    split_ifs with hc
    swap
    · exact same
    refine (Path.closed _).bind fun e _ => (path_use ⟨_, rfl, fun _ _ e => by cases e⟩).bind fun _ _ => ?_
    have new : ∀ (y : Proc p π) (n : ℕ) w, (s.procs ++ [y])[n]? = some w → s.procs[n]? = some w ∨ n = s.procs.length ∧ w = y :=
      fun y n w h => by
        rcases lt_trichotomy n s.procs.length with l | l | l
        · rw [List.getElem?_append_left l] at h; exact .inl h
        · subst l; simp at h; exact .inr ⟨rfl, h.symm⟩
        · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    refine ⟨fun n x h => ⟨x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, .refl x⟩,
      fun n x h => ?_, fun _ => False.elim, fun sid i w hw => ?_⟩
    · rcases new _ n x h with h | ⟨rfl, rfl⟩
      · exact f n x h
      · exact ⟨hc.1, hc.2.1, by simp, by simp⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := dealer_iff.1 hw
      rcases new _ _ _ h2 with h | ⟨-, h⟩
      · exact ⟨w.2, dealer_iff.2 ⟨h1, h, h3, h4, h5⟩⟩
      · rw [h] at h5; cases h5
  · next h => exact absurd ((hm _ _ _ _ _ rfl).symm.trans h) (by simp)
  · exact ⟨_, same⟩
  · rename_i x _ _ _ _ hx
    cases hM : x.members with
    | none => exact ⟨_, same⟩
    | some M =>
      obtain ⟨Y, h⟩ := path_step (enc := enc) (S := S) (sid := (x.job, M.1)) (Γ := Γ) (H := H) (E := E) hx M.2 _
      refine ⟨Y, h.mono (fun y hy => ?_) fun r hr => hr.moved f hx⟩
      match y, hy with
      | .inl (.sign ..), hy => exact hy
      | .inr (.tag ..), hy => exact ⟨x, hx, M, hM, hy⟩
      | .inr (.stream ..), hy => exact hy.1 ▸ hy.2
      | .inl (.enrol ..), _ | .inl (.verify ..), _ | .inl (.link ..), _ | .inl (.decaps ..), _ | .inr (.mask ..), _
      | .inr (.kappa ..), _ | .inr (.half ..), _ | .inr (.pad ..), _ | .inr (.deal ..), _ | .inr (.coin ..), _ => trivial
  · exact ⟨_, same⟩
end Gyre.Links.Shape
