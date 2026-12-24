import Gyre.Links.Proof.HashTail
/-! # The moves release and take -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

theorem batch_get {c : Core p π} {d a} : c.batch d = some a ↔ c.get d = some (.batch a) := by
  unfold Core.batch; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
/-- The first release of an opening is recorded alike on both sides. -/
theorem Rel.mark (F : Fine z z' enc enc₀) (h : Rel g z enc enc₀ s (b, r) d t b₀) {job sid V a W} (hj : r.1.job job = some a.1)
    (hb : r.1.batch sid = some a) (hV : r.1.script V = some (a, W)) (l : Prop) [Decidable l] (k : ℕ) :
    Rel g z enc enc₀ (if l ∧ ¬ ∃ k, (job, sid, V, k) ∈ s.first then { s with first := (job, sid, V, k) :: s.first } else s) (b, r) d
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
        exact Prod.ext ((F.one p π _ _ h.good.wf).2.2.1 _ _ _ hj q₀) (Prod.ext (h.good.wf.inj _ _ _ (batch_get.1 hb) (batch_get.1 q₁))
          (Prod.ext (h.good.wf.inj _ _ _ (script_get.1 hV) (script_get.1 q₂)) q₃))
  simp only [← e]
  split_ifs
  · exact ⟨h.core, h.good, h.books, h.length, h.procs, h.holds, h.asked, h.disk, .cons ⟨hj, hb, hV, rfl⟩ h.first⟩
  · exact h
theorem claim_shares {c : Core p π} {V a W e v} (hV : c.script V = some (a, W)) (he : c.body e = some v) :
    c.claim a (.shares V e) = some (.shares W v) := by simp [Core.claim, within_eq hV, he]
theorem mirrors_release (F : Fine z z' enc enc₀) (n) : Mirrors g z z' enc enc₀ Γ H E (.release n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .release n) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  have hn := (List.getElem?_eq_some_iff.1 A.hy).1
  have grow := fun v nb => h.hash F.keeps (.body v) nb
  have G := fun v => next_grows (g := g) F.keeps r (.hash (.body v))
  rw [law1, lawWith_seq, ← law1, law1_calm (o := false) (calm_hash _), ev_hash, PMF.pure_bind, ← law1]
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    have hR := congrArg (lawR g z · b₀) hd
    simp only [if_true, lawR_calm (o := false) ((calm_tagsOnR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure] at hR
    rw [law1_calm (o := false) ((calm_tagsOn ..).bind fun _ => .pure _),
      law2_follow F h.books h.core hR (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl, none_after]
    simp only [ev_bind, ev_pure, tail, if_true]
    by_cases nb : (r.next g (.hash (.body v))).2.bad
    · exact Coupled.pure (.inl ((ev_good b F.keeps _).2.2.1 nb))
    have hw := claim_shares ((G v).script A.script) (hash_body F.keeps h.good v nb)
    rw [ev_tagsOn (b₀ := b₀) (grow v nb).short (A.twins.mono (G v)) ((G v).batch A.joined.batch) hw]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := (((grow v nb).set A.hx ((A.twins.mono (G v)).say A.batch (A.joined.mono (G v)) hw (l := V.rest) (by simp))).mark F
      ((G v).job A.twins.job) ((G v).batch A.joined.batch) ((G v).script A.script) (l = true) note.length)
    rwa [set_same A.hf] at this
  case tell v k =>
    dsimp only at hd ⊢
    have hR := congrArg (lawR g z · b₀) hd
    simp only [Bool.false_eq_true, if_false, pure_bind] at hR
    rw [law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => .pure _),
      law2_follow F h.books h.core hR (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl]
    rw [apply_ite Links.State.disk, ite_self]
    simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, if_true, Links.Script.push, List.getElem?_concat_length, none_after, Option.elim_none]
    rw [A.same.2.2]
    refine alike_pure fun nb₂ => ⟨rfl, ?_⟩
    have nb := fun q => nb₂ (next_bad F.keeps _ _ q)
    have hw := claim_shares ((G v).script A.script) (hash_body F.keeps h.good v nb)
    have G₂ := next_grows (g := g) F.keeps (r.next g (.hash (.body v))) (.hash (.next V.V .told))
    have G' := (G v).trans G₂
    exact (((grow v nb).hash F.keeps (.next V.V .told) nb₂).set A.hx
      (((A.twins.mono G').say A.batch (A.joined.mono G') (G₂.claim hw) (l := V.rest) (by simp)).push A.batch
        ((A.joined.mono G').say (G₂.claim hw) (by simp)) rfl rfl
        (hash_next F.keeps (grow v nb).good ((G v).script A.script) .told nb₂))).mark F
      (G'.job A.twins.job) (G'.batch A.joined.batch) (G'.script A.script) (l = true) 0
  all_goals
    dsimp only at hd ⊢
    rw [law2_follow (n := n) (o := {}) (t' := t) F h.books h.core (by rw [hd]; rfl) A.hy rfl rfl, none_after]
    exact alike_pure fun nb => ⟨rfl, grow [] nb⟩
theorem calm_bodies {o} (P : List (Poly p)) : Calm o (each p.N fun i => hash (p := p) (π := π) (.body (P.map (·.at i)))) :=
  .each fun _ => calm_hash _
theorem mirrors_take (F : Fine z z' enc enc₀) (n P τ) : Mirrors g z z' enc enc₀ Γ H E (.take n P τ) := by
  rintro s ⟨b, r₀⟩ d₀ t b₀ h₀
  refine active h₀ trivial fun x y f sid M M₀ sp V W A₀ => ?_
  simp only [step, act, Move.proc, A₀.live.1, A₀.seen.1, Bool.false_eq_true, Option.isNone_some, or_self, if_false, A₀.same.2.2]
  rw [law1, lawWith_seq, ← law1, law1_calm (o := false) (calm_bodies P), PMF.pure_bind, ← law1, law2_bind,
    law2_own F (calm_bodies P) h₀.books h₀.core, PMF.pure_bind]
  have post := ev_each_post (g := g) (z := z) b F.keeps (f := fun i : Party p => hash (.body (P.map fun c : Poly p => c.at i))) (I := fun _ => True)
    (P := fun i e r => r.1.body e = some (P.map (·.at i))) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ e G _ => G.body e)
    (fun i r hr _ nb => hash_body F.keeps hr (P.map fun c : Poly p => c.at i) nb) h₀.good trivial
  have hh := h₀.ev F.keeps (calm_bodies (o := false) P)
  have G := (ev_good (g := g) (z := z) b F.keeps (each p.N fun i => hash (.body (P.map (·.at i)))) (r := r₀)).1
  generalize ev g z b (each p.N fun i => hash (.body (P.map (·.at i)))) r₀ = u at post hh G ⊢
  obtain ⟨e, r⟩ := u
  dsimp only at post hh G ⊢
  by_cases nb : r.2.bad
  · exact bad_alike F.keeps nb _ _
  have h := hh nb
  have A : Active g r s { d₀ with core := r.1 } t n x y f sid M M₀ sp V W := ⟨A₀.hx, A₀.hy, A₀.hf, A₀.twins.mono G, A₀.batch,
    A₀.joined.mono G, A₀.members, A₀.live, A₀.seen, G.script A₀.script, A₀.same⟩
  have hw : ∀ i, r.1.claim (y.job, M₀) (.shares V.V (e i)) = some (.shares W (P.map (·.at i))) := fun i => claim_shares A.script (post nb i)
  clear hh A₀ h₀ G post
  generalize hd' : ({ d₀ with core := r.1 } : Desk p π) = d at h A ⊢
  have hc : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
  rw [law2_bind, law2_own F (calm_proofs ..) h.books h.core, ev_proofs, PMF.pure_bind, hc]
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E)
    (mv := .take n P (passed z enc b sid (fun i => .shares V.V (e i)) τ)) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  generalize hpl : place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    rw [law1, lawWith_seq, ← law1, law1_calm (o := false) (calm_valid ..), ev_valid F h.short h.books A.twins A.joined hw, PMF.pure_bind, ← law1]
    have hR := congrArg (lawR g z · b₀) hd
    have hs : Claim.shares V.V (e j) ∈ said.map (·.1) ↔ Links.Claim.shares W (P.map (·.at j)) ∈ said' := said_iff F h.good.wf A.joined (hw j)
    simp only [lawR_calm (o := false) ((calm_validR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure, ← hs] at hR
    dsimp only
    split_ifs at hR ⊢
    swap
    · exact stays F h A hR
    rcases hk : k (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho, tt, s1⟩ | _ <;> simp only [hk] at hR ⊢
    case store =>
      obtain rfl : job = .keygen := store_keygen (congrArg Prod.fst hpl) hk
      obtain rfl : job' = .keygen := (Option.some.inj A.twins.job).symm
      rw [law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => (calm_hash _).bind fun _ => .pure _),
        law2_follow F h.books h.core hR (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.hy).1) rfl rfl]
      simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, Links.Script.push, List.getElem?_concat_length, List.filter_append, List.map_append,
        List.filter_cons, decide_true, if_true, List.filter_nil, List.map_cons, List.map_nil, Option.elim_some, Bool.false_eq_true, if_false]
      rw [A.same.2.2]
      refine alike_pure fun nb₂ => ⟨rfl, ?_⟩
      have nb₁ := fun q => nb₂ (next_bad F.keeps _ _ q)
      have G₁ := next_grows (g := g) F.keeps r (.hash (.next V.V (.shown (P.map (· 0)))))
      have h₁ := h.hash F.keeps _ nb₁
      have e₁ := hash_next F.keeps h.good A.script _ nb₁
      have e₂ := hash_name F.keeps h₁.good (G₁.batch A.joined.batch) rfl e₁ rho tt nb₂
      have G₂ := next_grows (g := g) F.keeps (r.next g (.hash (.next V.V (.shown (P.map (· 0))))))
        (.hash (.name sid (g.2 (.hash (.next V.V (.shown (P.map (· 0)))))) rho tt))
      have h₂ := (h₁.hash F.keeps _ nb₂).set A.hx ((A.twins.mono (G₁.trans G₂)).push A.batch (A.joined.mono (G₁.trans G₂)) rfl rfl (G₂.script e₁))
      refine ⟨h₂.core, h₂.good, h₂.books, h₂.length, h₂.procs, fun a ha nm w B hj => ?_, h₂.asked,
        List.rel_append h₂.disk (.cons ⟨rfl, e₂, rfl, rfl, rfl⟩ .nil), h₂.first⟩
      have := h₂.holds a ha nm w B hj
      simp only [State.stored, List.find?_append, Option.isSome_or, Bool.or_eq_true] at this ⊢
      exact .inl this
    all_goals
      rw [bind_map_left, law1, lawWith_seq, ← law1, law1_calm (o := false) (calm_hash _), PMF.pure_bind]
      exact goes F h A hR
  all_goals exact stays F h A (by rw [hd]; rfl)
end Gyre.Links.Hashed
