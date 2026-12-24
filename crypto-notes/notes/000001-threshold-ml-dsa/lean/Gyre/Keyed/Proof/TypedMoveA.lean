import Gyre.Keyed.Proof.TypedMoveATools
/-! # The moves of a process in a batch that leave its transcript as it is -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem mirrors_vote (F : Fine Γ z z' enc enc₀) (n) : Mirrors mat Γ H E g z z' enc enc₀ (.vote n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h trivial fun c₀ x y f B M₀ sp _ A => ?_
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .vote n) A.hy A.members.1
  simp only [Keyed.step, place_eq (Γ := Γ) (H := H) (E := E) A.twins A.share, Keyed.Move.proc] at hd
  simp only [step, act, Move.proc]
  generalize place Γ H E x = c at hd ⊢
  obtain ⟨c, l⟩ := c
  refine hash_bind F h _ fun v r' d' lv L h' q => ?_
  have A := A.mono L q
  have hv := get_vote h'.good A.joined.batch lv
  cases l
  · simp only [Bool.false_eq_true, if_false] at hd ⊢
    rw [law1_calm (o := false) (.map _ (calm_tagsOn ..)), ev_map, ev_tagsOn (b₀ := b₀) A.twins A.joined.batch hv,
      law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (calm_tagsOnR ..)), evR_map])]
    have T := A.twins.say A.batch A.joined hv nofun
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, -⟩ := T.same
    exact alike_pure fun _ => ⟨rfl, h'.put A.hf ⟨T.1, T.2, T.job, T.key, T.nonce, T.face, ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, rfl⟩, T.objected,
      T.approved, fun e => absurd (A.batch.symm.trans e) nofun, fun B' e => (T.joined B' e).imp fun _ J =>
        ⟨J.listing, J.job, J.members, J.listed, J.own, J.seen, J.said⟩⟩ A.share⟩
  · simp only [if_true] at hd ⊢
    rw [law2_plain (by rw [hd]; rfl)]
    exact alike_pure fun _ => ⟨rfl, h'⟩
theorem mirrors_disclose (F : Fine Γ z z' enc enc₀) (n τ) : Mirrors mat Γ H E g z z' enc enc₀ (.disclose n τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h trivial fun c₀ x y f B M₀ sp _ A => ?_
  simp only [step, act, Move.proc]
  refine hash_bind F h _ fun v r' d' lv L h' q => ?_
  have A := A.mono L q
  have hv := get_vote h'.good A.joined.batch lv
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .disclose n (passed z enc b (fun _ => v) τ)) A.hy A.members.1
  simp only [Keyed.step] at hd
  rw [law2_bind, law2_own F (calm_proofs ..) h'.books h'.core, ev_proofs, PMF.pure_bind, h'.same,
    law1_step (o := false) (calm_valid ..), ev_valid F h'.books A.twins A.joined fun _ => hv]
  have hR := congrArg (lawR g z · b₀) hd
  simp only [lawR_calm (o := false) (Calm.map _ (calm_validR ..)), evR_map, A.twins.party, ← said_iff h'.good.wf A.joined hv,
    A.twins.same.2.1, A.twins.same.2.2.1] at hR
  dsimp only
  split_ifs at hR ⊢
  all_goals rw [law2_plain hR]; exact alike_pure fun _ => ⟨rfl, h'⟩
theorem mirrors_vouch (F : Fine Γ z z' enc enc₀) (n) : Mirrors mat Γ H E g z z' enc enc₀ (.vouch n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .vouch n) A.hy A.members.1
  simp only [Keyed.step, A.place, A.live.2, A.seen.2, Keyed.Move.proc] at hd
  have hs := A.shape
  simp only [step, running, A.live.1, A.seen.1, Move.proc, A.same.2.2]
  generalize place Γ H E x = c at hd hs ⊢
  obtain ⟨c, l⟩ := c
  refine hash_bind F h _ fun v r' d' lv L h' q => ?_
  have A := A.mono L q
  have hv := get_vouch h'.good A.joined.batch A.script (by rw [hs]; exact lv)
  cases c
  case echo k =>
    dsimp only at hd ⊢
    rw [law1_calm (o := false) (.map _ (calm_tagsOn ..)), ev_map, ev_tagsOn (b₀ := b₀) A.twins A.joined.batch hv,
      law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (calm_tagsOnR ..)), evR_map])]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := h'.put A.hf (A.twins.say A.batch A.joined hv fun W' m e => A.backed W' m (by cases e; rfl)) A.share
    simp only [A.live.1, A.live.2, A.seen.1, A.seen.2] at this
    exact this
  all_goals rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h'⟩
theorem mirrors_parts (F : Fine Γ z z' enc enc₀) (n G) : Mirrors mat Γ H E g z z' enc enc₀ (.parts n G) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .parts n G) A.hy A.members.1
  simp only [Keyed.step, A.place, A.live.2, A.seen.2, Keyed.Move.proc, A.same.1] at hd
  simp only [step, running, A.live.1, A.seen.1, Move.proc, A.same.2.2]
  generalize place Γ H E x = c at hd ⊢
  obtain ⟨c, l⟩ := c
  refine public_bind F h (.mapM (fun _ => .elim (.pure _) fun _ => calm_hash _) _) fun e r' d' he nb L h' q => ?_
  have P := ev_mapM_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps F.ok
    (f := fun k => (G k).elim (pure 0) fun G => hash (.group V.V G))
    (P := fun k a r => ∀ S ∈ G k, r.1.get a = some (.group (y.job, M₀) W S)) (I := fun r => r.1.script V.V = some ((y.job, M₀), W))
    (fun _ _ k L => L.grows.script k) (fun _ _ _ _ k L S hS => L.grows.get _ _ (k S hS))
    (fun k r good hV nb S hS => by
      rw [Option.mem_def.1 hS] at nb ⊢
      exact get_group (next_good F.keeps F.ok good _ nb) ((next_later F.keeps F.ok _ _).grows.script hV) (hash_logged F good _ nb))
    (List.range #V.D) h.good A.script (by rw [he]; exact nb)
  rw [he] at P
  have A := A.mono L q
  cases c
  case sum v k =>
    dsimp only at hd P ⊢
    by_cases ok : v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ S ∈ G i, S ⊆ V.D ∧ #S = 2 * p.f + 1
    · rw [if_pos ok] at hd
      rw [if_neg (not_not.2 ok), law1_step (o := false) (.mapM (fun i => ?_) _), ev_mapM (b₀ := b₀) _ (fun i hi => ?_),
        law2_plain (by rw [hd, lawR_calm (o := false) (.map _ (.mapM (fun i => by
          split; exacts [.ite (calm_partR ..) trivial, trivial]) _)), evR_map])]
      · exact alike_pure fun _ => ⟨rfl, h'⟩
      · rcases hG : G i with _ | S
        · rfl
        · dsimp only
          rw [A.twins.party]
          split_ifs
          · have lt := List.mem_range.1 hi
            have := P.get (i := i) (by simpa using lt) (by rw [← P.length_eq]; simpa using lt)
            rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range] at this
            rw [List.getD_eq_getElem _ _ (by rw [← P.length_eq]; simpa using lt)]
            exact ev_part A.twins A.joined.batch (this S hG) ..
          · rfl
      · split; exacts [.ite (calm_part ..) trivial, trivial]
    · rw [if_neg ok] at hd
      rw [if_pos ok, law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h'⟩
  all_goals rw [law2_plain (by rw [hd]; rfl)]; exact alike_pure fun _ => ⟨rfl, h'⟩
theorem mirrors_attest (F : Fine Γ z z' enc enc₀) (n w) : Mirrors mat Γ H E g z z' enc enc₀ (.attest n w) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h trivial fun c₀ x y f B M₀ sp _ A => ?_
  simp only [step, act, Move.proc]
  rw [law2_bind, law2_get, PMF.pure_bind]
  dsimp only
  rw [show d.core = r.1 from h.core, A.joined.batch, Option.bind_some]
  rcases hw : r.1.claim (y.job, M₀) w with _ | w₀
  · rw [if_neg]
    · exact alike_pure fun _ => ⟨rfl, h⟩
    · intro hm
      have := A.joined.said
      generalize x.said = l, y.said = l₀ at this hm
      induction this with
      | nil => cases hm
      | cons k _ ih =>
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [claim_get.2 k.1] at hw; cases hw
        · exact ih hm
  · have hw := claim_get.1 hw
    have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .attest n w₀) A.hy A.members.1
    simp only [Keyed.step, ← said_iff h.good.wf A.joined hw] at hd
    rw [A.twins.party] at hd
    dsimp only
    rw [law2_bind, law2_move, hd]
    split_ifs
    · rw [lawR_map, lawR_sign A.twins.honest, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
      dsimp only
      rw [if_pos (by rfl), A.twins.face.1, ← bind_pure_comp, ← bind_pure_comp]
      exact sign_bind F A.twins.honest fun σ => alike_pure fun _ => ⟨rfl, h.rebook (h.books.sign (m := (.statement, w))
        (fun _ => List.mem_cons_of_mem _) ⟨_, w₀, hw, List.mem_cons_self⟩)⟩
    · rw [lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      exact alike_pure fun _ => ⟨rfl, h⟩
theorem mirrors_answer (F : Fine Γ z z' enc enc₀) (n l σ) : Mirrors mat Γ H E g z z' enc enc₀ (.answer n l σ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine enter h trivial fun c₀ x y f B M₀ sp hc A => ?_
  obtain ⟨k, w, w₀, ho, ho₀, -, hκ, hM⟩ := A.joined.own
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .answer n l ()) A.hy A.members.1
  simp only [Keyed.step, ho₀, Option.bind_some] at hd
  simp only [step, act, Move.proc, ho, Option.bind_some, A.twins.face.1]
  rcases hw : w l with _ | u
  · rw [if_pos fun q => by simpa [hw] using (hM l).2 q]
    exact alike_pure fun _ => ⟨rfl, h⟩
  have hl := (hM l).1 (by rw [hw]; rfl)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hl.1
  obtain ⟨u₀, hu₀, eκ⟩ : ∃ u₀, w₀ l = some u₀ ∧ u₀.kappa = u.kappa := by
    have := hκ l; rw [hw] at this; exact Option.map_eq_some_iff.1 this
  simp only [hu₀, Option.elim_some] at hd
  rw [if_neg (not_not.2 hl)]
  simp only [hm]
  refine public_bind F h (calm_signedBy ..) fun v r' d' he nb L h' q => ?_
  rw [ev_signedBy] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have A := A.mono L q
  split_ifs with hv
  · obtain ⟨_, ⟨⟩, hv⟩ := hv
    have hv₀ : evR g z b₀ (Keyed.signedBy enc₀ l (.objection y.party) (some ())) :=
      (evR_signedBy (g := g) l (.objection y.party) (some ())).mpr ⟨rfl, h'.books.passes hv fun hi => by
        obtain ⟨c, e, j, -, lg, mem⟩ := h'.books.honest F.inj hi hv
        cases hc.symm.trans e
        have := (Node.objection.inj (lg.eq h'.good.wf (hash_logged F h.good _ nb))).2
        rwa [A.twins.party, ← h.sound.2 c₀ hc (List.ne_nil_of_mem (List.mem_of_getElem? A.hx)) this]⟩
    rw [law2_map, law2_move, hd, lawR_then, lawR_calm (o := false) (calm_signedByR ..), PMF.pure_bind]
    dsimp only
    rw [if_neg (not_not.2 hv₀), A.members.2 l m hm, law1_bind, law1_masked A.joined.batch, lawR_then, PMF.pure_bind]
    erw [lawR_masked]
    rw [PMF.pure_bind, lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    refine alike_pure fun _ => ⟨?_, h'⟩
    rw [eκ, ← A.twins.party, ← A.twins.same.2.1, ← A.twins.same.2.2.1]; rfl
  · exact alike_pure fun _ => ⟨rfl, h'⟩
end Gyre.Keyed.Typed
