import Gyre.Records.Proof.TypedMoveATools
/-! # The moves outside a batch -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem calm_purposeOf {o} (label origin old f T ids) : Calm o (purposeOf (p := p) (π := π) label origin old f T ids) :=
  (Calm.elim (.pure _) fun _ => calm_hash _).bind fun _ => calm_hash _
/-- The meaning of a new purpose. -/
theorem purposeOf_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {label origin old f T ids u}
    (he : ev mat Γ H E g z b (purposeOf label origin old f T ids) r = (u, r')) (nb : ¬ r'.2.bad) :
    ∃ u₀, r'.1.purpose u = some u₀ ∧ u₀.2.2 = seats z.public f T ids ∧ (∀ e ∈ old.map (·.1), e ∈ r'.2.named) ∧
      (old.map (·.1)).bind r'.1.purpose = u₀.1.map Label.purpose := by
  obtain ⟨a, r₁, e₁, n₁, g₁, -, L, e₂⟩ := ev_step F good he nb
  obtain ⟨g₂, lu⟩ := hash_post F g₁ e₂ nb
  obtain ⟨k, q⟩ := get_purpose g₂ lu
  have h₀ : (r'.1.sized k).get 0 = none := by
    rcases e : r'.1.get 0 with _ | m
    · exact e
    · exact absurd rfl (get_ne g₂ e)
  refine ⟨_, q, aim_com .., ?_⟩
  rcases old with _ | ⟨e, keys⟩
  · cases e₁
    exact ⟨nofun, by rw [aim_old h₀ (by rw [Core.record, h₀]; nofun), behindRecord, Core.record, Core.stray, h₀]; rfl⟩
  · have la := (hash_post F good e₁ n₁).2.mono L
    refine ⟨fun _ h => ?_, ?_⟩
    · cases h
      obtain ⟨_, la⟩ := la
      exact (g₂.wf.lt _ _ _ la).2.2.2 (mem_singleton_self _)
    · rw [aim_old h₀ (record_of g₂ la).2]
      exact (record_of g₂ la).1.symm
theorem law1_key (a) : law1 mat Γ H E g z (use (.key a)) (b, r) = .pure ((z.kem a).1, { b with shown := a :: b.shown }, r) :=
  (lawWith_call _ _ _).trans (PMF.pure_map _ _)
theorem lawR_key (a : Slot π.bare) : lawR g z (Records.use (.key a)) b₀ = .pure (((lower z).kem a).1, { b₀ with shown := a :: b₀.shown }) :=
  lawWith_call ..
theorem lawR_draw {i u₀} (a : Slot π) (ha : a.val = t.seeds.length) (hi : i ∉ p.C) (new : ∀ x ∈ t.seeds, ¬ (x.1 = i ∧ x.2.1 = u₀)) :
    lawR g z (Records.drive enc₀ Γ H E (.draw i u₀) t) b₀ = .pure (({ ek := some (z.kem a).1, sigs := fun _ => some () },
      { t with seeds := t.seeds ++ ([(i, u₀, (z.kem a).1)] : Records.Drawn p π.bare) }),
      { b₀ with shown := a :: b₀.shown, signed := (i, enc₀ (.link u₀ (z.kem a).1)) :: b₀.signed }) := by
  obtain ⟨a, lt⟩ := a
  cases ha
  simp only [Records.drive]
  rw [dif_pos ⟨hi, new, lt⟩, lawR_then, lawR_key, PMF.pure_bind, lawR_then, lawR_sign hi, PMF.pure_bind]; rfl
theorem mirrors_draw (F : Fine Γ z z' enc enc₀) (i label origin old f T ids) :
    Mirrors mat Γ H E g z z' enc enc₀ (.draw i label origin old f T ids) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, h.desk.1, F.pub]
  refine public_bind F h (calm_purposeOf ..) fun u r₁ d₁ he nb L h₁ _ => ?_
  obtain ⟨u₀, hu, hc, hn, ho⟩ := purposeOf_post F h.good he nb
  by_cases c : (i ∉ p.C ∧ i ∈ (seats z.public f T ids).members) ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) ∧ s.seeds.length < π.slots
  swap
  · rw [dif_neg c, if_pos c]; exact alike_pure fun _ => ⟨rfl, h₁⟩
  have new : ∀ x ∈ t.seeds, ¬ (x.1 = i ∧ x.2.1 = u₀) := fun x hx e => by
    obtain ⟨a, ha, k⟩ := twin_left h₁.seeds hx
    exact c.2.1 a ha ⟨k.1.symm.trans e.1, h₁.good.wf.inj _ _ (.purpose u₀) trivial (e.2 ▸ purpose_get.1 k.2.1) (purpose_get.1 hu)⟩
  rw [dif_pos c, if_neg (not_not.2 c), law2_bind, law2_get, PMF.pure_bind]
  simp only [show d₁.core = r₁.1 from h₁.core, hu]
  rw [law2_bind, law2_move, lawR_draw ⟨_, c.2.2⟩ h.seeds.length_eq c.1.1 new, PMF.pure_map, PMF.pure_bind, law1_bind, law1_key, PMF.pure_bind]
  dsimp only
  rw [signOn, own_bind, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, law1_step (o := false) (calm_hash _), ev_hash, law2_bind,
    law2_hash F h₁.books h₁.core, PMF.pure_bind]
  refine sign_bind F c.1.1 fun σ => alike_pure fun nb₂ => ⟨rfl, ?_⟩
  have h₂ := h₁.hash F _ nb₂
  have L₂ := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r₁ (.hash (.link u (z.kem ⟨_, c.2.2⟩).1))
  have h₃ := h₂.seed (o := old.map (·.1)) (L₂.grows.purpose hu) c.1.1 (hc ▸ c.1.2) (fun e he => L₂.named (hn e he)) ?_ ⟨c.2.2, rfl⟩ c.2.1
  · have B := (h₃.books.relink (⟨_, c.2.2⟩ :: b.shown) b.wraps).sign (i := i) (m := (.link, _)) (fun _ => List.mem_cons_of_mem _)
      ⟨u, _, u₀, hash_logged F h₁.good _ nb₂, ⟨_, List.mem_concat_self⟩, L₂.grows.purpose hu, List.mem_cons_self⟩
    rw [h.books.links.1, h.books.links.2]
    exact h₃.rebook B
  rw [← ho]
  exact Option.bind_congr fun e he => congrArg (Option.bind · _) (L₂.still nb₂ e (hn e he))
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
theorem mirrors_endorse (F : Fine Γ z z' enc enc₀) (i e k m) : Mirrors mat Γ H E g z z' enc enc₀ (.endorse i e k m) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive]
  split <;> rename_i hi
  · exact alike_pure fun _ => ⟨rfl, h⟩
  simp only [signOn, own_bind, LawfulMonad.bind_assoc]
  rw [← bind_pure_comp, LawfulMonad.bind_assoc]
  refine hash_bind F h _ fun v r₁ d₁ lv _ h₁ _ => ?_
  rw [LawfulMonad.bind_assoc]
  refine hash_bind F h₁ _ fun a r₂ d₂ la L h₂ _ => ?_
  have h₃ := h₂.approve (i, e, k, m)
  exact sign_bind F hi fun σ => alike_pure fun _ => ⟨rfl, h₃.rebook (h₃.books.sign (i := i) (m := (.approval, a)) (fun _ e => e)
    ⟨_, v, m, _, _, la, get_key h₂.good (lv.mono L), List.mem_cons_self⟩)⟩
theorem mirrors_status (n) : Mirrors mat Γ H E g z z' enc enc₀ (.status n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf]; exact alike_pure fun _ => ⟨rfl, h⟩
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
  rw [e, T.same.2.2.2.2.2.2.2, h.desk.2, T.face.1, List.filter_map, List.map_map]; rfl
theorem mirrors_approve (F : Fine Γ z z' enc enc₀) (n m) : Mirrors mat Γ H E g z z' enc enc₀ (.approve n m) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf]; exact alike_pure fun _ => ⟨rfl, h⟩
  obtain ⟨y, f, hy, hf, T, q⟩ := h.procs _ _ hx
  simp only [drive, Move.proc, hx, hf, T.face.2.1]
  rcases x.duty.job with _ | ⟨name, w, B⟩ | name
  · exact alike_pure fun _ => ⟨rfl, h⟩
  swap
  · exact alike_pure fun _ => ⟨rfl, h⟩
  dsimp only
  rw [← bind_pure_comp]
  refine hash_bind F h _ fun v r' d' lv L h' e => ?_
  rw [law2_bind, law2_setFace, PMF.pure_bind]
  refine alike_pure fun _ => ⟨rfl, ?_⟩
  have T := T.mono (ap' := (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m) :: s.approved) L fun _ => List.mem_cons_of_mem _
  obtain ⟨f₁, f₂, f₃, f₄, f₅, -⟩ := T.face
  have := (h'.approve (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m)).set (n := n) (x := { x with approved := some v }) (y := y)
    (f := { f with duty := x.duty, approved := some v }) { T with
      face := ⟨f₁, rfl, f₃, f₄, f₅, rfl⟩
      approved := fun _ k => by cases k; exact ⟨m, lv, List.mem_cons_self⟩
      joined := fun B' k => (T.joined B' k).imp fun _ J => { J with } } q
  rwa [set_same hy] at this
end Gyre.Records.Typed
