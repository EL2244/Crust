import Gyre.Links.Proof.HashTail
import Common.KeyOnly.Proof.Fixed
/-! # The moves enrol, start, answer, attest, vote, disclose, parts and vouch -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

section Tools
variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}
theorem law2_plain {mv o t' b₀'} (hc : lawR g z (Links.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t'), b₀')) :
    law2 g z enc₀ Γ H E (plain <$> move mv) d (t, b₀) = .pure ((plain o, d), t', b₀') := by
  rw [law2_map, law2_move, hc, PMF.pure_map, PMF.pure_bind]
/-- One process changes on both sides, and its face stays. -/
theorem Rel.put (h : Rel g z enc enc₀ s (b, r) d t b₀) {n x₀ x y f} (h₀ : s.procs[n]? = some x₀) (hf : d.faces[n]? = some f)
    (T : Twins g r.1 n x y f) (e₀ : x.party = x₀.party ∧ x.job = x₀.job := by exact ⟨rfl, rfl⟩) :
    Rel g z enc enc₀ { s with procs := s.procs.set n x } (b, r) d { t with procs := t.procs.set n y } b₀ := by
  have := h.set h₀ T e₀
  rwa [set_same hf] at this
theorem Twins.touch {c : Core p π} {n x y f sid M a} (T : Twins g c n x y f) (hb : x.batch = some (sid, M))
    (J : Joined g c x y f sid M a) {hl hl₀ fr fr₀ sd sd₀} (e₁ : hl₀ = hl) (e₂ : fr₀ = fr)
    (e₃ : List.Forall₂ (fun u u₀ => c.claim a u.1 = some u₀ ∧ ∀ W, u₀ = .vouch W → W.rest = u.2) sd sd₀) :
    Twins g c n { x with halted := hl, fresh := fr, said := sd } { y with halted := hl₀, fresh := fr₀, said := sd₀ } f :=
  ⟨T.1, T.2, T.job, T.nonce, T.face, ⟨T.same.1, T.same.2.1, e₂, T.same.2.2.2.1, T.same.2.2.2.2.1, T.same.2.2.2.2.2.1, e₁⟩,
    T.objected, fun h => by simp [hb] at h, fun s' M' h => by
      cases hb.symm.trans h; exact ⟨a, J.batch, J.job, J.members, J.listed, J.own, J.seen, e₃⟩⟩
theorem Rel.desk (h : Rel g z enc enc₀ s (b, r) d t b₀) : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
theorem ev_foldlM {γ : Type} {k : α → γ → Code p π α} {k₀ : α → γ → Links.Code p π.bare α}
    (h : ∀ a i, ev g z b (k a i) r = (evR g z b₀ (k₀ a i), r)) (l : List γ) (a : α) :
    ev g z b (l.foldlM k a) r = (evR g z b₀ (l.foldlM k₀ a), r) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, List.foldlM_cons, ev_bind, evR_bind, h, ih]
theorem ev_mapM {γ : Type} {k : γ → Code p π α} {k₀ : γ → Links.Code p π.bare α}
    (h : ∀ i, ev g z b (k i) r = (evR g z b₀ (k₀ i), r)) (l : List γ) :
    ev g z b (l.mapM k) r = (evR g z b₀ (l.mapM k₀), r) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons, ev_bind, evR_bind, h, ev_bind, evR_bind, ih]; rfl
theorem calm_part {o} (x : Proc p π) (sid V G v a) : Calm o (part x sid V G v a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.pure _
theorem calm_partR {o} (x : Links.Proc p π.bare) (sid V G v a) : Calm o (Links.part x sid V G v a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.pure _
theorem ev_part {n x y f sid V a W} (hs : r.1.entries.length < 2 ^ 300) (T : Twins g r.1 n x y f) (hb : r.1.batch sid = some a)
    (hV : r.1.script V = some (a, W)) (G v u) :
    ev g z b (part x sid V G v u) r = (evR g z b₀ (Links.part y a W G v u), r) := by
  have h₁ (k i l) : ev g z b (ask (.half k sid i l)) r = (g.1 (.half k a i l), r) := by rw [ev_quiet b hs rfl, val_half hb]
  have h₂ (k G v i l) : ev g z b (ask (.pad k sid V G v i l)) r = (g.1 (.pad k a W G v i l), r) := by
    rw [ev_quiet b hs rfl, val_pad hb hV]
  unfold part Links.part
  dsimp only
  rw [← T.party, ← T.same.2.1, ← T.same.2.2.2.2.1]
  refine ev_foldlM (fun u i => ?_) _ _
  rw [ev_bind, h₁, ev_bind, h₁, ev_bind, h₂]; rfl
theorem alike_bind {γ : Type} (l : PMF γ) {k : γ → PMF ((α × State p π) × Book p.N π × Rec p π)} {k'}
    (h : ∀ a, Coupled (Alike g z enc enc₀) 1 0 (k a) (k' a)) : Coupled (Alike g z enc enc₀) 1 0 (l.bind k) (l.bind k') := by
  simpa using (Coupled.refl l).bind (Rel₂ := Alike g z enc enc₀) (f := k) (f' := k') fun a _ e => e ▸ h a
theorem law1_bind (c : Code p π α) (k : α → Code p π β) (u) :
    law1 g z (c >>= k) u = (law1 g z c u).bind fun r => law1 g z (k r.1) r.2 := lawWith_seq ..
theorem lawR_bind (c : Links.Code p π.bare α) (k : α → Links.Code p π.bare β) (u) :
    lawR g z (c >>= k) u = (lawR g z c u).bind fun r => lawR g z (k r.1) r.2 := lawWith_seq ..
theorem law1_map (k : α → β) (c : Code p π α) (u) : law1 g z (k <$> c) u = (law1 g z c u).map fun r => (k r.1, r.2) := lawWith_map ..
theorem lawR_map (k : α → β) (c : Links.Code p π.bare α) (u) : lawR g z (k <$> c) u = (lawR g z c u).map fun r => (k r.1, r.2) :=
  lawWith_map ..
theorem law1_closed (c : Prog Empty Nil α) (k : α → Code p π β) (u) :
    law1 g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => law1 g z (k a) u := by
  rw [law1_bind, law1, closed_law, PMF.bind_map]; rfl
theorem lawR_closed (c : Prog Empty Nil α) (k : α → Links.Code p π.bare β) (u) :
    lawR g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => lawR g z (k a) u := by
  rw [lawR_bind, lawR, closed_law, PMF.bind_map]; rfl
theorem said_claim {c : Core p π} {x y f sid M a w} (J : Joined g c x y f sid M a) (hw : w ∈ x.said.map (·.1)) :
    (c.claim a w).isSome := by
  have := J.said
  generalize x.said = l, y.said = l₀ at this hw
  induction this with
  | nil => cases hw
  | cons h _ ih =>
    rcases List.mem_cons.1 hw with rfl | hw
    · rw [h.1]; rfl
    · exact ih hw
theorem law1_masked {sid a} (hs : r.1.entries.length < 2 ^ 300) (hb : r.1.batch sid = some a) (o e i l κ k) :
    law1 g z (masked o e sid i l κ k) (b, r) = .pure (k + g.1 (.mask o e.2 e.1 a i l κ), b, r) := by
  have e₁ : ev g z b (ask (.mask o e.2 e.1 sid i l κ)) r = (g.1 (.mask o e.2 e.1 a i l κ), r) :=
    (ev_quiet b hs rfl).trans (congrArg (·, r) (val_mask hb ..))
  have e₂ : ev g z b (masked o e sid i l κ k) r = (k + g.1 (.mask o e.2 e.1 a i l κ), r) :=
    (ev_map b _ _ r).trans (congrArg (fun u : Key × Rec p π => (k + u.1, u.2)) e₁)
  exact (law1_calm (o := false) (c := masked o e sid i l κ k) (.map _ calm_ask) b r).trans (by rw [e₂])
theorem lawR_masked (o e a i l κ k) :
    lawR g z (Links.masked o e a i l κ k) b₀ = .pure (k + g.1 (.mask o e.2 e.1 a i l κ), b₀) := by
  exact lawR_calm (o := false) (c := Links.masked o e a i l κ k) (.map _ (calm_askR _)) b₀
end Tools

theorem mirrors_enrol (F : Fine z z' enc enc₀) (i : Party p) (vk : π.sig.PK) (ek : π.kem.EK) :
    Mirrors g z z' enc enc₀ Γ H E (.enrol i vk ek) := by
  intro s u d t b₀ h
  obtain ⟨b, r⟩ := u
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, law1, lawWith_map, use, lawWith_call, host1, svc, service, serveWith, KeyOnly.fixed_pure, PMF.pure_map]
  rw [law2_bind]
  simp only [law2, own, serve_call, service, serveWith, lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  rw [← law2, law2_map, law2_move]
  simp only [Links.drive, lawR, lawWith_map, Links.use, lawWith_call, fixedly, svc, service, serveWith,
    KeyOnly.fixed_pure, PMF.pure_map, PMF.pure_bind]
  refine Coupled.pure (.inr ⟨rfl, h.rebook ?_⟩)
  have B := h.books
  have e₂ : (i ∈ p.C ∧ d.book.enrolled i = none ∧ ∀ j ∉ p.C, (z'.kem j).1 ≠ ek) ↔
      (i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek) := by simp only [B.enrolled, F.kem]
  have e₃ : (i ∈ p.C ∧ b₀.enrolled i = none ∧ ∀ j ∉ p.C, ((lower z).kem j).1 ≠ ek) ↔
      (i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek) := by
    refine and_congr_right fun _ => and_congr ?_ Iff.rfl
    rw [B.below]
    cases b.enrolled i
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨nofun, nofun⟩
  dsimp only
  by_cases e : i ∈ p.C ∧ b.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek
  · rw [if_pos e, if_pos (e₂.2 e), if_pos (e₃.2 e)]
    refine ⟨by dsimp only; rw [B.enrolled], B.signed, B.links, fun j => ?_, B.texts⟩
    dsimp only
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, B.below]
  · rw [if_neg e, if_neg (mt e₂.1 e), if_neg (mt e₃.1 e)]; exact B

section Start
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}
theorem law2_ask (e : d.core = r.1) (x : In p π) (w) : law2 g z enc₀ Γ H E (own z' (ask x)) d w =
    .pure ((val g (r.1.before x) x, { d with core := (r.next g x).1 }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  rw [lawWith_map, e, law2_note, PMF.pure_map, PMF.pure_bind]; rfl
theorem law1_ask (x : In p π) : law1 g z (ask x) (b, r) = .pure (val g (r.1.before x) x, b, r.next g x) := lawWith_call ..
theorem meaning_nonce {c : Core p π} {γ x n i j e} (h : c.meaning γ x = some (.nonce n i j e)) : x = .nonce n i j e := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _
  case nonce =>
    simp only [Core.meaning] at h
    split_ifs at h
    cases h; rfl
  case hash =>
    rcases x with _ | _ | _ | _ | _ | _ <;> simp only [Core.meaning, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h
    all_goals
      obtain ⟨_, -, h⟩ := h
      split_ifs at h
      all_goals simp [Option.bind_eq_some_iff] at h
  all_goals cases h
/-- The nonce of a new process gets its meaning. -/
theorem nonce_get (h : Rel g z enc enc₀ s (b, r) d t b₀) (i job ek) (nb : ¬ (r.next g (.nonce s.procs.length i job ek)).2.bad) :
    (r.next g (.nonce s.procs.length i job ek)).1.get (g.2 (.nonce s.procs.length i job ek)) = some (.nonce s.procs.length i job ek) := by
  have W := h.good.wf
  have new (i job ek) : In.nonce s.procs.length i job ek ∉ r.1.seen := fun e => lt_irrefl _ (h.asked _ _ _ _ e)
  have free : ∀ y ∈ r.1.means, ∀ i job ek, y.2 ≠ .nonce s.procs.length i job ek := by
    intro y hy i job ek e
    obtain ⟨hg, x, k, hx⟩ := W.source y hy
    have seen := (W.seen x).2 ⟨_, _, hx⟩
    rcases W.spec _ _ _ hx with ⟨γ, hm⟩ | ⟨n, i', job', ek', rfl, hm⟩
    · rw [hg, e] at hm
      exact new _ _ _ (meaning_nonce hm.symm ▸ seen)
    · have := hm _ hg
      rw [e] at this; cases this; exact new _ _ _ seen
  have fresh : r.1.means.find? (·.1 = g.2 (.nonce s.procs.length i job ek)) = none := by
    refine List.find?_eq_none.2 fun y hy e => nb ?_
    obtain ⟨-, x, k, hx⟩ := W.source y hy
    have := (W.lt _ _ _ hx).2.1
    rw [of_decide_eq_true e] at this
    simp only [Rec.next, Ghost.step, In.digest, new, if_false, In.loud, if_true]
    exact .inr (.inr (mem_union_left _ this))
  have hm (γ) : r.1.meaning γ (.nonce s.procs.length i job ek) = some (.nonce s.procs.length i job ek) := if_pos free
  simp only [Rec.next, Core.after, Core.before, In.digest, new, if_false, Core.get, hm, List.find?_append]
  erw [fresh]
  simp [val, Core.route]
/-- A new process on all sides. -/
theorem Rel.born (h : Rel g z enc enc₀ s (b, r) d t b₀) (G : Grows r.1 r'.1) (good : Good g r')
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n ≤ s.procs.length) {a a' a₀} (B : Books g z enc enc₀ r'.1 a a' a₀) {x y f}
    (T : Twins g r'.1 s.procs.length x y f) (hx : ∀ name w B, x.job = .sign name w B → (s.stored x.party name).isSome) :
    Rel g z enc enc₀ { s with procs := s.procs ++ [x] } (a, r') ⟨r'.1, a', d.faces ++ [f]⟩ { t with procs := t.procs ++ [y] } a₀ :=
  ⟨rfl, good, B, by simpa using h.length, fun n u hu => by
    rcases lt_or_ge n s.procs.length with e | e
    · rw [List.getElem?_append_left e] at hu
      obtain ⟨v, w, hv, hw, U⟩ := h.procs n u hu
      exact ⟨v, w, by rw [List.getElem?_append_left (h.length.1 ▸ e), hv], by rw [List.getElem?_append_left (h.length.2 ▸ e), hw],
        U.mono G⟩
    · rw [List.getElem?_append_right e, List.getElem?_singleton] at hu
      split_ifs at hu with e'
      cases hu
      obtain rfl : n = s.procs.length := by omega
      exact ⟨y, f, by rw [← h.length.1]; exact List.getElem?_concat_length, by rw [← h.length.2]; exact List.getElem?_concat_length, T⟩,
    fun u hu => by
      rcases List.mem_append.1 hu with hu | hu
      · exact h.holds u hu
      · cases List.mem_singleton.1 hu; exact hx,
    fun n i j e hm => by simpa [Nat.lt_succ_iff] using hn n i j e hm,
    h.disk.imp fun _ _ k => ⟨k.1, G.label k.2.1, k.2.2⟩, h.first.imp fun _ _ k => ⟨G.job k.1, G.batch k.2.1, G.script k.2.2.1, k.2.2.2⟩⟩
end Start
theorem mirrors_start (F : Fine z z' enc enc₀) (i job) : Mirrors g z z' enc enc₀ Γ H E (.start i job) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive]
  rw [show d.core = r.1 from h.core]
  rcases hj : r.1.job job with _ | job₀
  · rw [if_neg]
    · exact alike_pure fun _ => ⟨rfl, h⟩
    · rintro ⟨-, -, hh⟩
      cases job with
      | keygen => cases hj
      | sign name w B =>
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hh
        have hn : k.name = name := by have := List.find?_some hk; exact (of_decide_eq_true this).2
        have hm := List.mem_of_find?_eq_some hk
        have := h.disk
        generalize s.disk = l, t.disk = l₀ at this hm
        induction this with
        | nil => cases hm
        | cons e _ ih =>
          rcases List.mem_cons.1 hm with rfl | hm
          · simp [Core.job, ← hn, e.2.1] at hj
          · exact ih hm
  dsimp only
  rw [law2_bind, law2_move]
  simp only [Links.drive, h.length.1]
  split_ifs with hc hc₀ hc₀
  · rw [law1_closed, lawR_closed, PMF.map_bind, PMF.bind_bind]
    refine alike_bind _ fun e => ?_
    rw [lawR_bind, lawR_sign hc.1, PMF.pure_bind, lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [law2_bind, law2_ask (r := r) h.core, PMF.pure_bind, h.length.2]
    dsimp only
    rw [law2_bind, law2_sign F hc.1, PMF.bind_map]
    rw [law1_bind, law1_ask, PMF.pure_bind]
    dsimp only
    rw [law1_bind, law1_sign hc.1, PMF.bind_map]
    refine alike_bind _ fun σ => ?_
    dsimp only [Function.comp]
    rw [law2_bind, law2_modify, PMF.pure_bind]
    refine alike_pure fun nb => ⟨rfl, ?_⟩
    have G := next_grows (g := g) F.keeps r (.nonce s.procs.length i job e.1)
    have hv := nonce_get h i job e.1 nb
    refine h.born G (next_good F.keeps h.good _ nb) (fun n i' j e' hm => ?_) ((h.books.grow G).sign (m := .hello job _ e.1)
      ⟨_, job₀, hv, G.job hj, h.length.1 ▸ List.mem_cons_self⟩) ⟨hc.1, rfl, G.job hj, hv, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩ fun name w B ej => ?_
    · rcases seen_next hm with ej | hm
      · cases ej; rfl
      · exact (h.asked _ _ _ _ hm).le
    · cases ej; exact hc.2.2
  · refine absurd ⟨hc.1, hc.2.1, ?_⟩ hc₀
    cases job with
    | keygen => cases hj; trivial
    | sign name w B =>
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hj
      show (t.stored i l).isSome = true
      rw [(stored_eq F h hl i).1, Option.isSome_map]; exact hc.2.2
  · refine absurd ⟨hc₀.1, hc₀.2.1, ?_⟩ hc
    cases job with
    | keygen => trivial
    | sign name w B =>
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hj
      have : (t.stored i l).isSome = true := hc₀.2.2
      rwa [(stored_eq F h hl i).1, Option.isSome_map] at this
  · rw [lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_attest (F : Fine z z' enc enc₀) (n w) : Mirrors g z z' enc enc₀ Γ H E (.attest n w) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h (by simp) (by simp) (by simp) fun x y f sid M a hx hy hf T hb J => ?_
  obtain ⟨sp, hs, -⟩ := J.members
  obtain ⟨j, M₀⟩ := a
  obtain rfl : j = y.job := J.job
  simp only [step, act, Move.proc, T.face.1]
  rw [law2_bind, law2_get, PMF.pure_bind]
  dsimp only
  rw [show d.core = r.1 from h.core, J.batch, Option.bind_some]
  rcases hw : r.1.claim (y.job, M₀) w with _ | w₀
  · rw [if_neg]
    · exact alike_pure fun _ => ⟨rfl, h⟩
    · intro hm
      have := said_claim J hm
      rw [hw] at this; cases this
  · have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .attest n w₀) hy hs
    simp only [Links.step, ← said_iff F h.good.wf J hw] at hd
    rw [T.party] at hd
    dsimp only
    rw [law2_bind, law2_move, hd]
    split_ifs
    · rw [lawR_map, lawR_sign T.honest, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
      dsimp only
      rw [if_pos (by rfl), T.face.1, law2_map, law2_sign F T.honest, law1_map, law1_sign T.honest, PMF.map_comp, PMF.bind_map]
      exact alike_bind _ fun σ => alike_pure fun _ => ⟨rfl, h.rebook (h.books.sign (m := .claim sid w)
        ⟨_, w₀, J.batch, hw, List.mem_cons_self⟩)⟩
    · rw [lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_answer (F : Fine z z' enc enc₀) (n l σ) : Mirrors g z z' enc enc₀ Γ H E (.answer n l σ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h (by simp) (by simp) (by simp) fun x y f sid M a hx hy hf T hb J => ?_
  obtain ⟨sp, hs, hsp⟩ := J.members
  obtain ⟨k, w, ho, ho₀, -, hM⟩ := J.own
  obtain ⟨j, M₀⟩ := a
  obtain rfl : j = y.job := J.job
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .answer n l ()) hy hs
  simp only [Links.step, ho₀, Option.bind_some, Links.Move.proc] at hd
  simp only [step, act, Move.proc, ho, Option.bind_some, T.face.1]
  rw [law2_bind, law2_own F (calm_signedBy ..) h.books h.core, ev_signedBy, PMF.pure_bind, h.desk]
  dsimp only
  rcases hw : w l with _ | u
  · simp only [hw, Option.elim_none] at hd
    dsimp only
    split_ifs
    · rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h⟩
    · exact alike_pure fun _ => ⟨rfl, h⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hM l (by simp [hw]))
    simp only [hw, Option.elim_some] at hd
    simp only [hm]
    rw [law1_bind, law1_calm (o := false) (calm_signedBy ..), ev_signedBy, PMF.pure_bind]
    dsimp only
    split_ifs with hv
    · obtain ⟨_, ⟨⟩, hv⟩ := hv
      have hv₀ : evR g z b₀ (Links.signedBy enc₀ l (.objection y.party) (some ())) :=
        (evR_signedBy (g := g) l (.objection y.party) (some ())).mpr
          ⟨rfl, h.books.passes hv fun hi => T.party ▸ (h.books.honest F.inj hi hv).2⟩
      rw [law2_map, law2_move, hd, lawR_bind, lawR_calm (o := false) (calm_signedByR ..), PMF.pure_bind]
      dsimp only
      rw [if_neg (not_not.2 hv₀), hsp l m hm, lawR_closed, law1_closed, PMF.map_bind, PMF.bind_bind]
      refine alike_bind _ fun e => ?_
      rw [law1_bind, law1_masked h.short J.batch, lawR_bind, PMF.pure_bind]
      erw [lawR_masked]
      rw [PMF.pure_bind, lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      refine alike_pure fun _ => ⟨?_, ?_⟩
      · rw [← T.party, ← T.same.2.1]; rfl
      · have := h.put hx hf (T.touch hb J T.same.2.2.2.2.2.2 (congrArg (e.2 :: ·) T.same.2.2.1) J.said)
        rw [ho, ho₀] at this
        exact this
    · exact alike_pure fun _ => ⟨rfl, h⟩

theorem mirrors_vote (F : Fine z z' enc enc₀) (n) : Mirrors g z z' enc enc₀ Γ H E (.vote n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h (by simp) (by simp) (by simp) fun x y f sid M a hx hy hf T hb J => ?_
  obtain ⟨sp, hs, -⟩ := J.members
  obtain ⟨j, M₀⟩ := a
  obtain rfl : j = y.job := J.job
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h hx T
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .vote n) hy hs
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc]
  generalize place Γ H E s x = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases l
  · simp only [Bool.false_eq_true, if_false] at hd ⊢
    rw [law1_calm (o := false) (.map _ (calm_tagsOn ..)), ev_map, ev_tagsOn (b₀ := b₀) h.short T J.batch (w₀ := .vote) rfl,
      law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (calm_tagsOnR ..)), evR_map])]
    exact alike_pure fun _ => ⟨rfl, h.put hx hf (T.touch hb J rfl T.same.2.2.1 (.cons ⟨rfl, nofun⟩ J.said))⟩
  · simp only [if_true] at hd ⊢
    rw [law2_plain (by rw [hd]; rfl)]
    exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_disclose (F : Fine z z' enc enc₀) (n τ) : Mirrors g z z' enc enc₀ Γ H E (.disclose n τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h (by simp) (by simp) (by simp) fun x y f sid M a hx hy hf T hb J => ?_
  obtain ⟨sp, hs, -⟩ := J.members
  obtain ⟨j, M₀⟩ := a
  obtain rfl : j = y.job := J.job
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .disclose n (passed z enc b sid (fun _ => .vote) τ)) hy hs
  simp only [Links.step] at hd
  simp only [step, act, Move.proc]
  have hw : r.1.claim (y.job, M₀) .vote = some .vote := rfl
  rw [law2_bind, law2_own F (calm_proofs ..) h.books h.core, ev_proofs, PMF.pure_bind, h.desk,
    law1_calm (o := false) (.map _ (calm_valid ..)), ev_map, ev_valid F h.short h.books T J (fun _ => hw)]
  have hR := congrArg (lawR g z · b₀) hd
  simp only [lawR_calm (o := false) (Calm.map _ (calm_validR ..)), evR_map, T.party, ← said_iff F h.good.wf J hw, T.same.2.1,
    T.same.2.2.1] at hR
  dsimp only
  split_ifs at hR ⊢
  all_goals rw [law2_plain hR]; exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_vouch (F : Fine z z' enc enc₀) (n) : Mirrors g z z' enc enc₀ Γ H E (.vouch n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .vouch n) A.hy A.members
  simp only [Links.step, hp, A.live.2, A.seen.2, Links.Move.proc] at hd
  simp only [step, act, A.live.1, A.seen.1, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s x = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case echo k =>
    dsimp only at hd ⊢
    have hw : r.1.claim (y.job, M₀) (.vouch V.V) = some (.vouch W) := by simp [Core.claim, within_eq A.script]
    rw [law1_calm (o := false) (.map _ (calm_tagsOn ..)), ev_map, ev_tagsOn (b₀ := b₀) h.short A.twins A.joined.batch hw,
      law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (calm_tagsOnR ..)), evR_map])]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := h.put A.hx A.hf (A.twins.say A.batch A.joined hw (l := V.rest) fun W' e => by cases e; exact A.same.2.1)
    simp only [A.live.1, A.live.2, A.seen.1, A.seen.2] at this
    exact this
  all_goals rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_parts (F : Fine z z' enc enc₀) (n G) : Mirrors g z z' enc enc₀ Γ H E (.parts n G) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .parts n G) A.hy A.members
  simp only [Links.step, hp, A.live.2, A.seen.2, Links.Move.proc, A.same.1] at hd
  simp only [step, act, A.live.1, A.seen.1, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s x = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case sum v k =>
    dsimp only at hd ⊢
    split_ifs at hd ⊢
    · rw [law1_calm (o := false) (.map _ (.mapM (fun i => ?_) _)), ev_map, ev_mapM (b₀ := b₀) (fun i => ?_),
        law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (.mapM (fun i => by
          split; exacts [.ite (calm_partR ..) trivial, trivial]) _)), evR_map])]
      · exact alike_pure fun _ => ⟨rfl, h⟩
      · cases G i
        · rfl
        · dsimp only
          rw [A.twins.party]
          split_ifs
          exacts [ev_part h.short A.twins A.joined.batch A.script .., rfl]
      · split; exacts [.ite (calm_part ..) trivial, trivial]
    · rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h⟩
  all_goals rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h⟩
end Gyre.Links.Hashed
