import Gyre.Keyed.Proof.TypedMoveATools
/-! # The moves outside a batch -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem Fine.public (F : Fine Γ z z' enc enc₀) : z'.public = z.public := funext fun i => by simp only [Seeds.public, F.id, F.kem]
theorem mirrors_link (F : Fine Γ z z' enc enc₀) (i u) : Mirrors mat Γ H E g z z' enc enc₀ (.link i u) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, h.desk.1, F.public]
  by_cases hc : i ∉ p.C ∧ i ∉ s.linked
  · rw [if_pos hc, if_neg (not_not.2 hc), ← bind_pure_comp, signOn, own_bind, bind_assoc, bind_assoc]
    refine hash_bind F h _ fun v r' d' lv L h' q => sign_bind F hc.1 fun σ => ?_
    have k := h'.rebook (h'.books.sign (i := i) (m := (.link, v)) (fun _ e => e) ⟨u, lv⟩)
    exact alike_pure fun _ => ⟨rfl, k.core, k.good, k.books, k.length, k.procs, k.asked, k.disk, k.first,
      ⟨congrArg (insert i) k.desk.1, k.desk.2⟩, k.sound⟩
  · rw [if_neg hc, if_pos hc]; exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_certify (F : Fine Γ z z' enc enc₀) (i e) : Mirrors mat Γ H E g z z' enc enc₀ (.certify i e) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive]
  rw [← bind_pure_comp, ← bind_pure_comp]
  by_cases hi : i ∈ p.C
  · exact unsigned_bind hi (alike_pure fun _ => ⟨rfl, h⟩)
  · exact sign_bind F hi fun σ => alike_pure fun _ =>
      ⟨rfl, h.rebook (h.books.sign (i := i) (m := (.certificate, e)) (fun _ e => e) trivial)⟩
theorem mirrors_endorse (F : Fine Γ z z' enc enc₀) (i name m) : Mirrors mat Γ H E g z z' enc enc₀ (.endorse i name m) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, names_stored h, h.desk.2.1]
  rcases s.stored i name with _ | k
  · exact alike_pure fun _ => ⟨rfl, h⟩
  simp only [Option.map_some, Option.elim_some, signOn, own_bind, bind_assoc]
  rw [← bind_pure_comp, bind_assoc]
  refine hash_bind F h _ fun v r₁ d₁ lv _ h₁ _ => ?_
  rw [bind_assoc]
  refine hash_bind F h₁ _ fun a r₂ d₂ la L h₂ _ => ?_
  have h₃ := h₂.approve (i, (k.rho, k.t), m)
  by_cases hi : i ∈ p.C
  · exact unsigned_bind hi (alike_pure fun _ => ⟨rfl, h₃⟩)
  · exact sign_bind F hi fun σ => alike_pure fun _ => ⟨rfl, h₃.rebook (h₃.books.sign (i := i) (m := (.approval, a)) (fun _ e => e)
      ⟨v, m, _, _, ⟨_, la⟩, get_key h₂.good (lv.mono L), List.mem_cons_self⟩)⟩
theorem mirrors_status (n) : Mirrors mat Γ H E g z z' enc enc₀ (.status n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    rcases hc : s.record with _ | c <;> simp only [drive, Move.proc, hx, hf, h.desk.2.1, hc] <;> exact alike_pure fun _ => ⟨rfl, h⟩
  obtain ⟨y, f, hy, hf, T, -⟩ := h.procs _ _ hx
  simp only [drive, Move.proc, hx, hf]
  rw [law2_bind, law2_status hy, PMF.pure_bind]
  refine alike_pure fun _ => ⟨?_, h⟩
  have e : y.script.map (fun W => (W.rest, f.V)) = x.seen.map fun V => (V.rest, V.V) := by
    rcases hb : x.batch with _ | B
    · obtain ⟨-, -, a, e, -⟩ := T.idle hb; rw [a, e]; rfl
    · obtain ⟨a, J⟩ := T.joined _ hb
      rcases J.seen with ⟨e, e'⟩ | ⟨V, W, e, e', -, -, k₁, k₂, -⟩ <;> rw [e, e']
      · rfl
      · simp [k₁, k₂]
  rw [e, T.same.2.2.2.2.2.2.2, h.desk.2.2, T.face.1, List.filter_map, List.map_map]; rfl
theorem mirrors_approve (F : Fine Γ z z' enc enc₀) (n m) : Mirrors mat Γ H E g z z' enc enc₀ (.approve n m) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    rcases hc : s.record with _ | c <;> simp only [drive, Move.proc, hx, hf, h.desk.2.1, hc] <;> exact alike_pure fun _ => ⟨rfl, h⟩
  obtain ⟨y, f, hy, hf, T, q⟩ := h.procs _ _ hx
  simp only [drive, Move.proc, hx, hf, T.face.2.1]
  rcases hj : x.job with _ | ⟨name, w, B⟩
  · exact alike_pure fun _ => ⟨rfl, h⟩
  dsimp only
  rw [← bind_pure_comp, ← hj]
  refine hash_bind F h _ fun v r' d' lv L h' e => ?_
  rw [law2_bind, law2_setFace, PMF.pure_bind]
  refine alike_pure fun _ => ⟨rfl, ?_⟩
  have T := T.mono (ap' := (x.party, (x.key.1, x.key.2.1), m) :: s.approved) L fun _ => List.mem_cons_of_mem _
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, -⟩ := T.face
  have := (h'.approve (x.party, (x.key.1, x.key.2.1), m)).set (n := n) (x := { x with approved := some v }) (y := y)
    (f := { f with job := x.job, approved := some v }) ⟨T.1, T.2, T.job, T.key, T.nonce, ⟨f₁, rfl, f₃, f₄, f₅, f₆, f₇, rfl⟩, T.same, T.objected,
      fun _ k => by cases k; exact ⟨m, lv, List.mem_cons_self⟩, T.idle, fun B' k => (T.joined B' k).imp fun _ J =>
        ⟨J.listing, J.job, J.members, J.listed, J.own, J.seen, J.said⟩⟩ q
  rwa [set_same hy] at this
/-- One enrolment on the three sides. -/
theorem enrol_coupled (F : Fine Γ z z' enc enc₀) {c₀ ap} (B : Books g z enc enc₀ c₀ ap r b d.book b₀) (i vk ek) :
    Coupled (fun a a' => ∃ b₁ b₂ b₃, a.2 = (b₁, r) ∧ a'.1.2 = { d with book := b₂ } ∧ a'.2 = (t, b₃) ∧ Books g z enc enc₀ c₀ ap r b₁ b₂ b₃) 1 0
      (law1 mat Γ H E g z (use (.enrol i vk ek)) (b, r)) (law2 Γ H E g z enc₀ (do own z' mat Γ H E (use (.enrol i vk ek)); move (.enrol i () ek)) d (t, b₀)) := by
  have e₂ : (i ∈ p.C ∧ d.book.enrolled i = none ∧ ∀ j ∉ p.C, (z'.kem j).1 ≠ ek) ↔
      (i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek) := by simp only [B.enrolled, F.kem]
  have e₃ : (i ∈ p.C ∧ b₀.enrolled i = none ∧ ∀ j ∉ p.C, ((lower z).kem j).1 ≠ ek) ↔
      (i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek) := by
    refine and_congr_right fun _ => and_congr ?_ Iff.rfl
    rw [B.below]
    cases b.enrolled i
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨nofun, nofun⟩
  rw [law2_bind, show law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.enrol i vk ek))) d (t, b₀) = .pure (((), if i ∈ p.C ∧ d.book.enrolled i = none ∧
      ∀ j ∉ p.C, (z'.kem j).1 ≠ ek then { d with book := { d.book with enrolled := Function.update d.book.enrolled i (some (vk, ek)) } } else d),
      t, b₀) from rfl, PMF.pure_bind, law2_move]
  simp only [Keyed.drive, lawWith_map, use, Keyed.use, lawWith_call, host1, fixedly, svc, service, serveWith]
  by_cases e : i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek
  · rw [if_pos e, if_pos (e₂.2 e), if_pos (e₃.2 e), fixed_map', fixed_map', PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine ((Coupled.refl _).mono (fun u _ k => k ▸ ⟨_, _, _, rfl, rfl, rfl, ?_⟩) le_rfl le_rfl).map
    refine ⟨by dsimp only; rw [B.enrolled], B.signed, congrArg (Function.update · i (some u)) B.links, fun j => ?_, B.texts⟩
    dsimp only
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, B.below]
  · rw [if_neg e, if_neg (mt e₂.1 e), if_neg (mt e₃.1 e), KeyOnly.fixed_pure, KeyOnly.fixed_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨_, _, _, rfl, rfl, rfl, B⟩
theorem enrols_coupled (F : Fine Γ z z' enc enc₀) {c₀ ap n} (ι : Fin n → Party p) (keys : Public p.N π) (B : Books g z enc enc₀ c₀ ap r b d.book b₀) :
    Coupled (fun a a' => ∃ b₁ b₂ b₃, a.2 = (b₁, r) ∧ a'.1.2 = { d with book := b₂ } ∧ a'.2 = (t, b₃) ∧ Books g z enc enc₀ c₀ ap r b₁ b₂ b₃) 1 0
      (law1 mat Γ H E g z (each n fun i => use (.enrol (ι i) (keys (ι i)).1 (keys (ι i)).2)) (b, r))
      (law2 Γ H E g z enc₀ (each n fun i => do own z' mat Γ H E (use (.enrol (ι i) (keys (ι i)).1 (keys (ι i)).2)); move (.enrol (ι i) () (keys (ι i)).2)) d (t, b₀)) := by
  induction n generalizing b d b₀ with
  | zero => exact Coupled.pure ⟨_, _, _, rfl, rfl, rfl, B⟩
  | succ n ih =>
    rw [each_succ, each_succ, law1_bind, law2_bind]
    refine ((enrol_coupled F B _ _ _).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
    rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ ⟨b₁, b₂, b₃, rfl, rfl, rfl, B'⟩
    rw [law1_bind, law2_bind]
    refine ((ih (fun i => ι i.succ) (d := { d with book := b₂ }) B').bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
    rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ ⟨b₁, b₂, b₃, rfl, rfl, rfl, B''⟩
    exact Coupled.pure ⟨_, _, _, rfl, rfl, rfl, B''⟩
theorem mirrors_record (F : Fine Γ z z' enc enc₀) (c) : Mirrors mat Γ H E g z z' enc enc₀ (.record c) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hc : s.record with _ | c₀
  · simp only [drive, h.desk.2.1, hc, F.public]
    by_cases ok : ∀ i ∉ p.C, (c.keys i).1 = (z.public i).1
    swap
    · rw [if_neg ok, if_pos ok]; exact alike_pure fun _ => ⟨rfl, h⟩
    rw [if_pos ok, if_neg (not_not.2 ok), ← bind_pure_comp, law1_bind, law2_bind]
    refine ((enrols_coupled F id c.keys h.books).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
    rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ ⟨b₁, b₂, b₃, rfl, rfl, rfl, B⟩
    exact alike_pure fun _ => ⟨rfl, h.core, h.good, ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ k =>
      ⟨k.1, k.2.mono (.refl _) (fun _ e => e) (fun _ e => e) (by rw [hc]; nofun)⟩⟩, h.length, h.procs, h.asked, h.disk, h.first,
      ⟨h.desk.1, rfl, h.desk.2.2⟩, ⟨h.sound.1.1, nofun⟩, fun _ _ e => absurd (h.sound.1.2 hc) e⟩
  rcases hx : s.procs[0]? with _ | x
  · have hf : d.faces[0]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf, h.desk.2.1, hc]; exact alike_pure fun _ => ⟨rfl, h⟩
  obtain ⟨y, f, hy, hf, T, -⟩ := h.procs _ _ hx
  simp only [drive, Move.proc, hx, hf, h.desk.2.1, hc, T.face.2.2.2.2.2.1]
  rcases x.batch with _ | B
  · exact alike_pure fun _ => ⟨rfl, h⟩
  simp only [Option.elim_some, act, step]
  rw [law2_bind, law2_status hy, PMF.pure_bind, law2_bind, law2_get, PMF.pure_bind]
  split <;> split <;> exact alike_pure fun _ => ⟨rfl, h⟩
end Gyre.Keyed.Typed
