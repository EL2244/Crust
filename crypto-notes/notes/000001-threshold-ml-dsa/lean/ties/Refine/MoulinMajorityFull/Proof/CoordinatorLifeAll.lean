import Refine.MoulinMajorityFull.Proof.CoordinatorLifeNote
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Life
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {X : Tables} {k : Kit G}

theorem call_pure {α β γ : Type} {log} {f : γ → Host G α} {q : ByteBlame.Coordinator G β} {Q c} (u : Trk X log (f c) q Q) :
    Trk X log (ofModel (pure c) >>= f) q Q := Trk.call (runs_pure c) u
def Lives (ρ : ℕ) (_ : List Point) (x : Lifetime G) (y : Selector G × List (List (Party G) × Finding G) × List Bytes) : Prop :=
  x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.Is (G.f ρ) a.1 b.2) x.2.1 y.2.1
theorem batch_tracks {β : Type} {log i C a files S K n} {q : ByteBlame.Coordinator G β} {Q} (h : Trk X log (batchBody ofModel i C a files S K n) q Q) :
    Trk X log (batch ofModel i C a files S K n) q Q := by
  unfold batch; dsimp only
  split
  exacts [trk_off, h]
theorem life_tracks (B : Batched) (ok : k.Ok) (a : ByteBlame.CorruptReply G) (files) (fi : Filed k.K.key a files (X.hashed "cohort" [files.1]))
    {K : ℕ} (hK : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K) (rest) : ∀ n (p : Selector G) S₀ log, Paired p →
    Trk X log (lifetime ofModel (model k.K a.key) rest a files n (p, K, S₀)) (lifetimeOn a K n p) (Lives a.key.committee)
  | 0, _, _, _, _ => trk_pure ⟨rfl, rfl, .nil⟩
  | n + 1, p, S₀, log, hp => by
    erw [lifetime]
    rw [lifetimeOn]
    refine (trk_game _).bind fun l₁ a' _ _ e => e ▸ ?_
    unfold round
    refine call_pure ?_
    have gives : (p.pick a.key.committee a'.search).1 = (p.pick a.key.committee a'.search).1 ∧
        ((p.pick a.key.committee a'.search).2.map fun S => (S.map G.point, if (p.pick a.key.committee a'.search).1.failed then 4 else K)).map (·.1) =
        (p.pick a.key.committee a'.search).2.map (·.map G.point) := ⟨rfl, by rw [Option.map_map]; rfl⟩
    simp only [model, Bool.false_eq_true, if_false]
    rw [if_neg (not_not.2 ⟨a'.search, gives⟩), if_neg (not_not.2 ⟨trivial, gives.2⟩)]
    have hp' := hp.pick (ρ := a.key.committee) a'.search
    have size := @Paired.size G a.key.committee p
    have sorted := @Road.pick_sorted G p a.key.committee a'.search
    obtain ⟨p₁, o, e⟩ : ∃ p₁ o, p.pick a.key.committee a'.search = (p₁, o) := ⟨_, _, rfl⟩
    simp only [e]
    rcases o with _ | _ | ⟨i, S⟩
    · exact trk_pure ⟨rfl, rfl, .nil⟩
    · exact trk_pure ⟨rfl, rfl, .nil⟩
    have e2 : (p.pick a.key.committee a'.search).2 = some (i :: S) := by rw [e]
    rw [e] at hp'
    obtain ⟨on, many⟩ := size hp e2
    simp only [Option.map_some, Option.getD_some]
    refine call_pure ?_
    rw [if_neg (not_not.2 rfl)]
    have tok : (Task.batch (i :: S).toFinset a.key ((if p₁.failed then 4 else K : ℕ) : Size)).Ok :=
      ⟨on, ⟨i, by simp [Task.parties]⟩, many, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hK.1, hK.2.1, hK.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    obtain ⟨okw, keep, -⟩ := Bound.widen_task e2 tok
    obtain ⟨hA, nd, upA, -⟩ := Bound.pick_prefix e2
    obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := a.key.committee) (p.pick a.key.committee a'.search).1 hA
    rw [e] at okw keep hA nd upA hWS hSA
    have wd (q : Selector G) (u : q.allowed = p₁.allowed) : q.widen a.key.committee (i :: S) = p₁.widen a.key.committee (i :: S) := by unfold Selector.widen; rw [u]
    generalize p₁.widen a.key.committee (i :: S) = sw at okw keep hWS hSA wd ⊢
    obtain ⟨V, k₁, w₁⟩ := sw
    dsimp only at okw keep hWS hSA ⊢
    set t : MoulinMajority.Task G := .batch V.toFinset a.key ⟨if p₁.failed then 4 else K, k₁, w₁⟩ with ht
    have olds : t.partyList = V := (List.toFinset_sort _ (nd.sublist hSA.sublist)).2 (upA.sublist hSA.sublist)
    have kept : t.afterCommit.partyList = i :: S := by rw [Task.partyList, t.after_old, keep]; exact (sorted e2).symm
    have st : Sited k t i := ⟨ok, ⟨okw, rfl⟩, by rw [olds]; obtain ⟨_, rfl⟩ := hWS; rfl⟩
    have inj : Set.InjOn G.point V.toFinset := (ok.1.2 a.key.committee).1.injOn.mono okw.1
    refine Trk.bind (batch_tracks (B G k X a files V i _ n l₁ st olds fi)) fun l₂ ⟨y, signed, r⟩ ⟨z, signed', r'⟩ _ ⟨al, e⟩ => ?_
    cases e
    replace al : Option.Rel (fun y z => Told.As y (G.f a.key.committee) (if z.misfit.isSome then i :: S else V) z) y z := by
      rw [← olds, ← kept]; exact al
    have go (q : Selector G) (hq : Paired q) (eq : q.allowed = p₁.allowed) : Trk X l₂ (do
        let p ← y.elim (pure (q, K, i :: S)) fun y => ofModel ((model k.K a.key).note (q, K, i :: S) y)
        let x ← lifetime ofModel (model k.K a.key) rest a files n p
        pure (x.1, (y.map fun y => (if y.misfit.isSome then i :: S else V, y)).toList ++ x.2.1, r ++ x.2.2))
        (do let x ← lifetimeOn a K n (z.elim q (q.note a.key.committee (i :: S)))
            pure (x.1, (z.map fun y => (if y.misfit.isSome then i :: S else V, y)).toList ++ x.2.1, r ++ x.2.2)) (Lives a.key.committee) := by
      cases al with
      | none =>
        rw [Option.elim_none, pure_bind]
        exact (life_tracks B ok a files fi hK rest n q _ l₂ hq).bind fun _ _ _ _ u => trk_pure ⟨u.1, congrArg _ u.2.1, u.2.2⟩
      | @some y z ha =>
        have is := ha.is
        have same : y.misfit.isSome = z.misfit.isSome := by
          have := is.misfit
          rcases e : y.misfit with _ | ⟨_, _, _⟩ <;> rcases e' : z.misfit with _ | _ <;> rw [e, e'] at this <;> first | rfl | exact this.elim
        have sub : (if z.misfit.isSome then i :: S else V) ⊆ V := by split_ifs; exacts [hWS.subset, List.Subset.refl _]
        rw [Option.elim_some, show (model k.K a.key).note (q, K, i :: S) _ = pure (q.note a.key.committee (i :: S) (y.found V), K, i :: S) by
          have e1 := congrArg Prod.fst (wd q eq)
          exact (if_pos (e1 ▸ fine_on inj hWS rfl ha)).trans (by rw [e1])]
        refine call_pure ?_
        rw [Option.elim_some, ← note_on (ρ := a.key.committee) (p := q) inj hWS rfl is]
        exact (life_tracks B ok a files fi hK rest n _ _ l₂ (note_on (ρ := a.key.committee) (p := q) inj hWS rfl is ▸ hq.note
          (pairs_two (inj.mono fun _ u => by simpa using sub (by simpa using u)) is))).bind
          fun _ _ _ _ u => trk_pure ⟨u.1, congrArg _ u.2.1, .cons ⟨by dsimp only; rw [same], by dsimp only; rw [same]; exact is⟩ u.2.2⟩
    cases signed
    · exact go p₁ hp' rfl
    · exact call_pure (go { p₁ with failed := false } hp' rfl)
theorem _root_.Refine.MoulinMajorityFull.Coordinator.modelled_of (B : Batched) : Modelled := fun G k X n ok => by
  have : Trk X [] (drive ofModel (model k.K) (fun _ _ _ _ _ _ => throw Quit.broke) k.K.key n) (coordinatorOn (G := G) n) fun _ r y =>
      r.1 = y.1 ∧ r.2.1 = y.2.1 ∧ r.2.2.2 = y.2.2.2 ∧ List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.Is (G.f r.1.committee) a.1 b.2) r.2.2.1 y.2.2.1 := by
    rw [drive, coordinatorOn]
    refine (trk_game _).bind fun l₁ a _ _ e => e ▸ ?_
    split
    · refine Trk.own (evals_hashAt _ _) fun l₂ _ => ?_
      split_ifs with fi
      any_goals exact trk_off
      all_goals
        refine call_pure ?_
        rw [map_eq_pure_bind]
        refine (life_tracks B ok a _ fi ?_ _ n {} [] l₂ nofun).bind fun _ _ _ _ u => trk_pure ⟨rfl, u.1, u.2.1, u.2.2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega
      · omega
    · exact trk_off
  exact (this ([], ∅)).tracks
end Refine.MoulinMajorityFull.Coordinator.Life
