import Nunatak.Whole.Late.Proof.Hosts
/-! # One delivery to the simulated run before round 2 -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)
open Nunatak.Engine.Keygen (PProg PState Outbox kem need answer inboxOf)
open Nunatak.Engine.Keygen.Sound (Post Frame post_step)
open Nunatak.Engine.Keygen.Bind (ans act sends_plain leaves_post post_early third_facts)

/-- The program has one result under the real answers and under the simulator's, with no call and no draw. -/
def Twice (r : Keygen.Run G κ (Both L L')) (i : Party) {β : Type} (p : PProg G κ β) : Prop :=
  ∃ o, p.run.via (ans prf (r.coins i)) = pure o ∧
    ∀ T, p.run.serve (answer (X := Keygen.IAsk) (RX := Keygen.IAsk.Reply) prf c .sim r i) T = pure (o, T)
section Twice
variable {c prf} {r : Keygen.Run G κ (Both L L')} {i : Party} {β γ : Type}
theorem Twice.pure (a : β) : Twice c prf r i (pure a) := ⟨some a, rfl, fun _ => rfl⟩
theorem Twice.fail : Twice c prf r i (failure : PProg G κ β) := ⟨none, rfl, fun _ => rfl⟩
theorem Twice.bind {p : PProg G κ β} {f : β → PProg G κ γ} (hp : Twice c prf r i p) (hf : ∀ a, Twice c prf r i (f a)) :
    Twice c prf r i (p >>= f) := by
  obtain ⟨_ | x, a, b⟩ := hp
  · refine ⟨none, ?_, fun T => ?_⟩ <;> simp only [OptionT.run_bind, Option.elimM, via_bind, serve_seq, a, b, pure_bind] <;> rfl
  · obtain ⟨o, a', b'⟩ := hf x
    refine ⟨o, ?_, fun T => ?_⟩ <;> simp only [OptionT.run_bind, Option.elimM, via_bind, serve_seq, a, b, pure_bind]
    exacts [a', b' T]
theorem Twice.need (b : Prop) : Twice c prf r i (need b) := by
  unfold Keygen.need; split
  exacts [.pure _, .fail]
theorem Twice.mapM {f : β → PProg G κ γ} (h : ∀ a, Twice c prf r i (f a)) (l : List β) : Twice c prf r i (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem Twice.encaps (j ek) : Twice c prf r i (kem (.encaps j ek) >>= fun y => Pure.pure y.1) :=
  ⟨some (κ.encaps ek (r.coins i j)).1, rfl, fun T => by
    show (fun y => (some y.1.1, y.2)) <$> answer (X := Keygen.IAsk) (RX := Keygen.IAsk.Reply) prf c .sim r i (.encaps j ek) T = _
    simp only [answer, Keygen.Mode.sim]
    split <;> rfl⟩
theorem twice_step (st : PState G κ) (ib : Outbox G κ) (h : st.stage ≤ 1) : Twice c prf r i (st.step (fun _ => none) expandA ib) := by
  unfold PState.step
  split
  · exact (Twice.mapM (fun j => ⟨some _, rfl, fun _ => rfl⟩) _).bind fun _ => .pure _
  · refine (Twice.need _).bind fun _ => (Twice.need _).bind fun _ => (Twice.mapM (fun j => ?_) _).bind fun _ => .pure _
    split
    exacts [.encaps .., .fail]
  all_goals first | omega | exact .fail
end Twice
theorem post_need (b : Prop) : Post (fun _ => b) (need b : PProg G κ Unit) := by
  unfold need; split
  exacts [Post.pure ‹_›, Post.fail]
theorem post_shape (st : PState G κ) (ib : Outbox G κ) (h : st.stage ≤ 1) (hc : st.me ≠ c) : Post (fun o =>
    (∀ j, o.1 j = if j = st.me then none else o.1 (third st.me c)) ∧ (st.stage = 1 → Keygen.Wire.bodyOf (ib c) = none))
    (st.step (fun _ => none) expandA ib) := by
  have ne := (third_facts st.me c hc).2.1
  unfold PState.step
  split
  · exact Post.bind fun _ => Post.pure ⟨fun j => by simp only [if_neg ne], fun e => by omega⟩
  · refine Post.bind fun _ => Post.bind' _ (post_need _) fun _ ok =>
      Post.bind fun _ => Post.pure ⟨fun j => by simp only [if_neg ne], fun _ => ?_⟩
    obtain ⟨x, e, -⟩ := ok c
    simp only [if_neg hc.symm] at e
    generalize ib c = m at e
    rcases m with _ | _ | _ | _ <;> first | rfl | cases e
  all_goals first | omega | exact Post.fail

variable (w : Draws κ)
/-- A delivery in round 0 or 1, or an empty one in round 2, has one result in the byte game and in the simulated run. -/
theorem lower_deliver {W : Keygen.Run G κ (Both L L')} (hp : Plain c w W) {i : Party} (hi : i ≠ c) (live : ¬ (W.party i).stopped)
    (bad honest xs) (h : (W.party i).stage = 0 ∧ bad = none ∨ (W.party i).stage = 1 ∨ (W.party i).stage = 2 ∧ bad = none ∧ honest = false) :
    ∃ o, act c D nm Mac prf expandA (W.coins i) (W.party i) i (some (inboxOf c W i bad honest)) = pure (o.map (plain c i ·.1), o) ∧
      Plain c w (W.after i (W.party i).stage o) ∧ ∃ (β : Type) (l : PMF β),
        lower c D nm Mac prf expandA pk (.inr (.deliver 0 i bad honest xs)) (simulated c W) =
          (sample l >>= fun _ => pure (o.map (plain c i ·.1), simulated c (W.after i (W.party i).stage o))) ∨
        lower c D nm Mac prf expandA pk (.inr (.deliver 0 i bad honest xs)) (simulated c W) =
          pure (o.map (plain c i ·.1), simulated c (W.after i (W.party i).stage o)) := by
  obtain ⟨m₁, m₂, m₃⟩ := third_facts i c hi
  obtain ⟨o, a, b, spec⟩ : ∃ o, ((W.party i).step (fun _ => none) expandA (inboxOf c W i bad honest)).run.via (ans prf (W.coins i)) = pure o ∧
      (∀ T, ((W.party i).step (fun _ => none) expandA (inboxOf c W i bad honest)).run.serve
        (answer (X := Keygen.IAsk) (RX := Keygen.IAsk.Reply) prf c .sim W i) T = pure (o, T)) ∧ ∀ x, o = some x →
      (W.party i).stage ≤ 1 ∧ Frame (W.party i) x.2 ∧ x.2.kept = none ∧ (∀ j, Keygen.Wire.bodyOf (x.1 j) = none) ∧
        (∀ j, x.1 j = if j = i then none else x.1 (third i c)) ∧ Keygen.Wire.bodyOf bad = none := by
    by_cases l : (W.party i).stage ≤ 1
    · obtain ⟨o, a, b⟩ := twice_step (c := c) (prf := prf) (r := W) (i := i) expandA (W.party i) (inboxOf c W i bad honest) l
      refine ⟨o, a, b, fun x hx => ?_⟩
      have := leaves_via (leaves_post fun τ o e => And.intro (post_step (W.party i) _ expandA (inboxOf c W i bad honest) τ o e)
        (And.intro (post_early expandA _ _ l τ o e) (post_shape c expandA _ _ l ((hp.me i).symm ▸ hi) τ o e))) (ans prf (W.coins i))
      rw [a] at this
      obtain ⟨f, ⟨k₁, k₂⟩, s₁, s₂⟩ := this x hx
      rw [hp.me] at s₁
      refine ⟨l, f, k₁.trans (hp.unkept i), k₂, s₁, ?_⟩
      rcases h with ⟨-, rfl⟩ | h | ⟨h, -⟩
      · rfl
      · simpa only [inboxOf, if_true] using s₂ h
      · omega
    · obtain ⟨two, rfl, rfl⟩ : (W.party i).stage = 2 ∧ bad = none ∧ honest = false := by
        rcases h with h | h | h
        exacts [by omega, by omega, h]
      have e : ((W.party i).step (fun _ => none) expandA (inboxOf c W i none false)).run = pure none := by
        rw [PState.step, two]
        show OptionT.run ((W.party i).round₂ _) = _
        rw [PState.round₂, PState.expect, need, if_neg]
        · rfl
        · intro a
          have n : (W.party i).me + 1 ≠ (W.party i).me := (by decide : ∀ i : Party, i + 1 ≠ i) _
          simpa [PState.others, n, inboxOf] using a _ n
      exact ⟨none, by rw [e]; rfl, fun T => by rw [e]; rfl, nofun⟩
  have st₂ := hp.early i
  have sim : (Keygen.simDeliver prf c expandA 0 i bad honest ⟨W, fun _ => none, false⟩ : Keygen.SProg G κ _) =
      pure (o.map fun x => Keygen.showAll c x.1, ⟨W.after i (W.party i).stage o, fun _ => none, false⟩) := by
    have nd : ¬ (i = c ∨ (W.party i).done) := by
      rintro (x | x | x)
      exacts [hi x, live x, by omega]
    have n5 : ¬ (5 ≤ (W.party i).stage ∧ ¬ false = true) := fun x => absurd x.1 (by omega)
    simp only [Keygen.simDeliver, if_neg nd, if_neg n5, pure_bind, Keygen.runStep, b, map_pure]
    rw [if_neg]
    rcases o with _ | x
    · nofun
    · simp [(spec x rfl).2.2.1]
  have top : lower c D nm Mac prf expandA pk (.inr (.deliver 0 i bad honest xs)) (simulated c W) =
      (fun r => (r.1.1, ((simulated c W).1.1, r.1.2), r.2)) <$> (Keygen.Wire.layer D nm Mac prf c (.inr (.deliver 0 i bad honest xs))
        (simulated c W).1.2).serve (plantedHost c prf expandA pk 0) (simulated c W).2 := by
    simp only [lower, Bytes.front, Bytes.others, if_true, Bytes.askByte, serve_map, serve_call, Functor.map_map]
  have ask : plantedHost c prf expandA pk 0 (.inr (.deliver 0 i bad honest)) (simulated c W).2 =
      pure (o.map fun x => Keygen.showAll c x.1, (simulated c (W.after i (W.party i).stage o)).2) := by
    simp only [plantedHost, simulated, List.getElem?_cons_zero, sim, serve_pure, pure_bind, List.set_cons_zero]
  rw [top]
  simp only [Keygen.Wire.layer, simulated, List.getElem?_cons_zero] at ask ⊢
  rw [if_neg (by rintro (x | x | x); exacts [hi x, live x, by omega])]
  simp only [Keygen.Wire.input, if_pos st₂, pure_bind, Keygen.Wire.askReal, serve_seq, serve_call, ask]
  rcases o with _ | ⟨out, st⟩
  · refine ⟨none, by simp only [act, Option.elim, a, pure_bind]; rfl, ?_, Unit, PMF.pure (), .inr ?_⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := hp
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, a₅, a₆, a₇, a₈⟩
      iterate 3
        by_cases x : j = i
        · subst x; simp only [Keygen.Run.after, update_self, PState.stop, a₁, a₂, a₃]
        · simp only [Keygen.Run.after, update_of_ne x, a₁, a₂, a₃]
      simpa only [Keygen.Run.after, update_of_ne hi.symm] using a₄
    · simp only [Option.map_none, serve_pure, map_pure, List.set_cons_zero, Keygen.Run.after]
      congr 6
      all_goals
        funext j
        by_cases x : j = i
        · subst x; simp only [update_self, PState.stop]
        · simp only [update_of_ne x]
  obtain ⟨l, f, kp, bd, sh, bb⟩ := spec _ rfl
  dsimp only at f kp bd sh
  refine ⟨some (out, st), ?_, ?_, _, unif (Fin (D.len W.roles (W.party i).stage i (third i c) + 32) → Fin 256), .inl ?_⟩
  · simp only [act, Option.elim, a, pure_bind, sends_plain c D nm Mac prf _ st i _ bd]; rfl
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := hp
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, a₅, a₆, a₇, fun m j j' => ?_⟩
    · by_cases x : j = i
      · subst x; simp only [Keygen.Run.after, update_self]; exact f.1.1.trans (a₁ j)
      · simp only [Keygen.Run.after, update_of_ne x, a₁]
    · by_cases x : j = i
      · subst x; simp only [Keygen.Run.after, update_self, f.2.1]; omega
      · simp only [Keygen.Run.after, update_of_ne x, a₂]
    · by_cases x : j = i
      · subst x; simp only [Keygen.Run.after, update_self, kp]
      · simp only [Keygen.Run.after, update_of_ne x, a₃]
    · simpa only [Keygen.Run.after, update_of_ne hi.symm] using a₄
    · simp only [Keygen.Run.after]
      by_cases x : m = (W.party i).stage
      · subst x
        rw [update_self]
        by_cases y : j = i
        · subst y
          rw [update_self, sh j', if_pos l]
          simp only [hi, false_or]
        · rw [update_of_ne y]; exact a₈ ..
      · rw [update_of_ne x]; exact a₈ ..
  · have vc : Keygen.Wire.whole (Keygen.showAll c out c) = out c := by
      rw [Keygen.showAll]
      cases out c
      · rfl
      · unfold Keygen.shown; simp only [Option.map_some, if_true]; rfl
    have tr (s) : Keygen.Wire.travel D nm s (out c) = pure ((out c).map .inl) := by
      have := bd c
      generalize out c = m at this
      rcases m with _ | _ | _ | _ <;> first | rfl | cases this
    have vh (g : Keygen.Shown G κ → Keygen.Msg G κ ⊕ Bytes) (hg : ∀ m, g (.msg m) = .inl m) :
        (Keygen.showAll c out (third i c)).map g = (out (third i c)).map .inl := by
      have := bd (third i c)
      rw [Keygen.showAll]
      generalize out (third i c) = m at this
      rcases m with _ | _ | _ | _
      · rfl
      iterate 2
        · unfold Keygen.shown; simp only [Option.map_some, if_neg m₁]; exact congrArg _ (hg _)
      · cases this
    simp only [Option.map_some, serve_seq, serve_call, plantedHost, Keygen.idealHost, pure_bind, vc, tr, via_pure, serve_pure, serve_map,
      serve_sample, bind_map_left, map_bind, map_pure, bb, List.set_cons_zero, Keygen.Run.after]
    refine congrArg _ (funext fun x => ?_)
    rw [vh _ ?_]
    swap
    · exact fun _ => rfl
    congr 6
    · funext j
      by_cases y : j = i
      · subst y; simp only [update_self, f.2.1]
      · simp only [update_of_ne y]
    · funext j
      by_cases y : j = i
      · subst y; simp only [update_self, f.1.2.2.2]
      · simp only [update_of_ne y]
    · funext m j
      by_cases x : m = (W.party i).stage
      · subst x
        by_cases y : j = i
        · subst y; simp only [update_self]
        · simp only [update_self, update_of_ne y]
      · simp only [update_of_ne x]
    · simp only [update_eq_self]
    · cases out (third i c) <;> simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, Sum.getRight?, update_eq_self]
end Nunatak.Whole.Late
