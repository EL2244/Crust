import Gyre.Keyed.Proof.TypedTail
/-! # The moves release and take -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem get_label {c : Core p π} {e a} : c.label e = some a ↔ c.get e = some (.label a) := by
  unfold Core.label; cases c.get e with
  | none => simp
  | some m => cases m <;> simp
theorem Means.inj {c : Core p π} {G} (W : Wf mat Γ H E c G) {j j' j₀} (h : Means c j j₀) (h' : Means c j' j₀) : j = j' := by
  rcases j with _ | ⟨a, w, B⟩ <;> rcases j' with _ | ⟨a', w', B'⟩
  · rfl
  · obtain ⟨_, -, e⟩ := h'; cases h.symm.trans e
  · obtain ⟨_, -, e⟩ := h; cases h'.symm.trans e
  · obtain ⟨l, q, e⟩ := h; obtain ⟨l', q', e'⟩ := h'
    cases e.symm.trans e'
    rw [W.inj _ _ (.label l) trivial (get_label.1 q) (get_label.1 q')]
/-- The first release of an opening is recorded alike on both sides. -/
theorem Rel.mark (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {job sid V a W} (hj : Means r.1 job a.1)
    (hb : r.1.batch sid = some a) (hV : r.1.script V = some (a, W)) (l : Prop) [Decidable l] (k : ℕ) :
    Rel mat Γ H E g z enc enc₀ (if l ∧ ¬ ∃ k, (job, sid, V, k) ∈ s.first then { s with first := (job, sid, V, k) :: s.first } else s) (b, r) d
      (if l ∧ ¬ ∃ k, (a, W, k) ∈ t.first then { t with first := (a, W, k) :: t.first } else t) b₀ := by
  have e : (∃ k, (job, sid, V, k) ∈ s.first) ↔ ∃ k, (a, W, k) ∈ t.first := by
    refine exists_congr fun k => ?_
    have := h.first
    generalize s.first = u, t.first = u₀ at this
    induction this with
    | nil => simp
    | @cons x y _ _ q _ ih =>
      simp only [List.mem_cons, ih]
      refine or_congr_left ⟨?_, ?_⟩
      · rintro rfl
        obtain ⟨-, q₁, q₂, q₃⟩ := q
        rw [hV] at q₂
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj q₂)
        exact Prod.ext e₁ (Prod.ext e₂ q₃.symm)
      · rintro rfl
        obtain ⟨q₀, q₁, q₂, q₃⟩ := q
        exact Prod.ext (hj.inj h.good.wf q₀) (Prod.ext (h.good.wf.batch _ _ _ hb q₁)
          (Prod.ext (h.good.wf.inj _ _ (.script a W) trivial (script_get.1 hV) (script_get.1 q₂)) q₃))
  simp only [← e]
  split_ifs
  · exact ⟨h.core, h.good, h.books, h.length, h.procs, h.asked, h.disk, .cons ⟨hj, hb, hV, rfl⟩ h.first, h.desk, h.sound⟩
  · exact h
theorem mirrors_release (F : Fine Γ z z' enc enc₀) (n) : Mirrors mat Γ H E g z z' enc enc₀ (.release n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.release n) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  have sh := A.shape
  generalize opens _ _ = k₀ at sh ⊢
  generalize place Γ H E _ = c at hd sh ⊢
  obtain ⟨c, l⟩ := c
  have hn := (List.getElem?_eq_some_iff.1 A.hy).1
  have L := fun v => (ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps F.ok (sharing l k₀ B.sid V.V v) (r := r)).1
  have hw := fun v => ev_sharing (b := b) F h.good A.joined.batch A.script sh v
  have h' := fun v => h.ev F (calm_sharing (o := false) l k₀ B.sid V.V v)
  rw [law1_step (o := false) (calm_sharing ..)]
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    have hR := congrArg (lawR g z · b₀) hd
    simp only [if_true, lawR_calm (o := false) ((calm_tagsOnR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure] at hR
    rw [law2_moved hR, law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind, law2_bind,
      law2_follow (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r).2) F (by exact h.books) rfl
        (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl, none_after, PMF.pure_bind]
    specialize L v; specialize hw v; specialize h' v
    generalize ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r = u at *
    by_cases nb : u.2.2.bad
    · exact bad_alike F nb _ _
    rw [law1_step (o := false) (calm_tagsOn ..), ev_tagsOn (b₀ := b₀) (A.twins.mono L) (L.grows.batch A.joined.batch) (hw nb)]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := ((h' nb).set ((A.twins.mono L).say A.batch (A.joined.mono L.grows) (hw nb) (by simp)) A.share).mark
      (a := (job', M₀)) (A.twins.job.1.mono L.grows) (L.grows.batch A.joined.batch) (L.grows.script A.script) (l = true) note.length
    rwa [set_same A.hf] at this
  case tell v k =>
    dsimp only at hd ⊢
    have hR := congrArg (lawR g z · b₀) hd
    simp only [Bool.false_eq_true, if_false, pure_bind] at hR
    rw [law2_moved hR, law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind, law2_bind,
      law2_follow (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r).2) F (by exact h.books) rfl
        (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl, PMF.pure_bind, apply_ite Keyed.State.disk, ite_self,
      law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => .pure _)]
    specialize L v; specialize hw v; specialize h' v
    generalize ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r = u at *
    simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, Script.push, List.getElem?_concat_length, none_after, Option.elim_none]
    refine alike_pure fun nb₂ => ⟨rfl, ?_⟩
    have L₂ := next_later (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps F.ok u.2 (.hash (.next V.V .told))
    have nb := fun q => nb₂ (L₂.bad q)
    have L' := L.trans L₂
    have h₂ := (h' nb).hash F _ nb₂
    have hw₂ := L₂.grows.get _ _ (hw nb)
    exact (h₂.set (((A.twins.mono L').say A.batch (A.joined.mono L'.grows) hw₂ (by simp)).push A.batch
        ((A.joined.mono L'.grows).say hw₂ (by simp)) rfl rfl
        (get_next h₂.good (L'.grows.script A.script) (hash_logged F (h' nb).good _ nb₂)) (by simp)) A.share).mark (a := (job', M₀))
      (A.twins.job.1.mono L'.grows) (L'.grows.batch A.joined.batch) (L'.grows.script A.script) (l = true) 0
  all_goals
    dsimp only at hd ⊢
    rw [law2_moved (o := {}) (t' := t) (b₁ := b₀) (by rw [hd]; rfl), law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind,
      law2_bind, law2_follow (n := n) (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V []) r).2) F (by exact h.books) rfl A.hy rfl rfl, none_after,
      PMF.pure_bind]
    exact alike_pure fun nb => ⟨rfl, h' [] nb⟩
theorem shareOf_append {y : Keyed.Proc p π.bare} {v a} (q : shareOf t y = some v) : shareOf { t with disk := t.disk ++ a } y = some v := by
  unfold shareOf at q ⊢
  split at q
  · obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 q
    exact Option.map_eq_some_iff.2 ⟨k, by rw [List.find?_append, hk]; rfl, e⟩
  · exact q
theorem mirrors_take (F : Fine Γ z z' enc enc₀) (n P τ) : Mirrors mat Γ H E g z z' enc enc₀ (.take n P τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  have sh := A.shape
  generalize opens _ _ = k₀ at sh ⊢
  refine public_bind F h (.each fun _ => calm_sharing ..) fun e r' d' ee nb L h' hf => ?_
  have A' := A.mono L hf
  have hw := ev_each_post (mat := mat) (g := g) (z := z) b F.keeps F.ok
    (f := fun i : Party p => sharing _ k₀ B.sid V.V (P.map fun c : Poly p => c.at i))
    (I := fun r => r.1.batch B.sid = some (job', M₀) ∧ r.1.script V.V = some ((job', M₀), W))
    (P := fun i e r => r.1.get e = some (.claim (job', M₀) (.shares W (P.map fun c : Poly p => c.at i))))
    (fun _ _ q L => ⟨L.grows.batch q.1, L.grows.script q.2⟩) (fun _ _ _ _ q L => L.grows.get _ _ q)
    (fun i r hr q nb => ev_sharing F hr q.1 q.2 sh _ nb) h.good ⟨A.joined.batch, A.script⟩ (by rw [ee]; exact nb)
  rw [ee] at hw
  dsimp only at hw
  clear ee h A L nb sh
  replace hd := hd (.take n P (passed z enc b e τ)) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  rw [law2_bind, law2_own F (calm_proofs ..) h'.books h'.core, ev_proofs, PMF.pure_bind, h'.same]
  generalize hpl : place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    rw [law1_step (o := false) (calm_valid ..), ev_valid F h'.books A'.twins A'.joined hw]
    have hR := congrArg (lawR g z · b₀) hd
    have hs : e j ∈ said ↔ Claim.shares W (P.map (·.at j)) ∈ said' := said_iff h'.good.wf A'.joined (hw j)
    simp only [lawR_calm (o := false) ((calm_validR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure, ← hs] at hR
    dsimp only
    split_ifs at hR ⊢
    swap
    · exact stays F h' A' _ hR
    rcases hk : k (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho, tt, s1'⟩ | _ <;> simp only [hk] at hR ⊢
    case store =>
      obtain rfl : job = .keygen := store_keygen (congrArg Prod.fst hpl) hk
      obtain rfl : job' = .keygen := A'.twins.job.1
      rw [law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => (calm_hash _).bind fun _ => (calm_hash _).bind fun _ => .pure _),
        law2_moved hR, law2_bind,
        law2_follow F h'.books h'.core (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A'.hy).1) rfl rfl, PMF.pure_bind]
      simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, Script.push, List.getElem?_concat_length, List.filter_append, List.map_append,
        List.filter_cons, decide_true, if_true, List.filter_nil, List.map_cons, List.map_nil, Option.elim_some]
      refine alike_pure fun nb₃ => ⟨rfl, ?_⟩
      generalize he : Event.shown (p := p) (P.map (· 0)) = ε at *
      have nx := @next_later p π _ mat Γ H E g F.keeps F.ok
      have L₁ := nx r' (.hash (.next V.V ε))
      have L₂ := nx (r'.next mat Γ H E g (.hash (.next V.V ε))) (.hash (.key rho tt))
      have L₃ := nx ((r'.next mat Γ H E g (.hash (.next V.V ε))).next mat Γ H E g (.hash (.key rho tt)))
        (.hash (.name B.sid (g.2 (.hash (.next V.V ε))) (g.2 (.hash (.key rho tt)))))
      have nb₂ := fun q => nb₃ (L₃.bad q)
      have nb₁ := fun q => nb₂ (L₂.bad q)
      have h₁ := h'.hash F _ nb₁
      have h₂ := h₁.hash F _ nb₂
      have h₃ := h₂.hash F _ nb₃
      have L' := L₁.trans (L₂.trans L₃)
      have e₁ := get_next h₃.good (L'.grows.script A'.script) ((hash_logged F h'.good _ nb₁).mono (L₂.trans L₃))
      have e₂ := get_name h₃.good (L'.grows.batch A'.joined.batch) rfl e₁ (get_key h₃.good ((hash_logged F h₁.good _ nb₂).mono L₃))
        (hash_logged F h₂.good _ nb₃)
      have h₄ := h₃.set ((A'.twins.mono L').push A'.batch (A'.joined.mono L'.grows) rfl rfl e₁ (by subst he; simp)) A'.share
      refine ⟨h₄.core, h₄.good, h₄.books, h₄.length, fun m a ha => ?_, h₄.asked,
        List.rel_append h₄.disk (.cons ⟨rfl, e₂, rfl, rfl, rfl⟩ .nil), h₄.first, ⟨h₄.desk.1, h₄.desk.2.1, ?_⟩, h₄.sound⟩
      · obtain ⟨y, f, q₁, q₂, q₃, q₄⟩ := h₄.procs m a ha
        exact ⟨y, f, q₁, q₂, q₃, shareOf_append q₄⟩
      · show d'.names ++ _ = _
        rw [List.map_append, h'.desk.2.2]; rfl
    all_goals
      rw [bind_map_left, law1_step (o := false) (calm_hash _)]
      exact goes F h' A' _ (.inl rfl) (by simp) hR
  all_goals exact stays F h' A' _ (by rw [hd]; rfl)
end Gyre.Keyed.Typed
