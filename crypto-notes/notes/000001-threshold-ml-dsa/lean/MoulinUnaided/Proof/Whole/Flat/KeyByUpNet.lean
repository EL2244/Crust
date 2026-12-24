import MoulinUnaided.Proof.Whole.Flat.KeyByUpTwin
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {O : (z : Ora) → z.Ans} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {g : Passed G} {z z' : State G}
  {t : Bool → State G} {u : Run G} {j : Party G}

def Left (gs : Gates G) (x : Lanes) (t : Bool → State G) (s : Bool) (r : ℕ) (relay : Bool) (n : Option ℕ) (z : State G) (m : Msg)
    (a b : State G) : Prop := Seven gs x a (update t s b) ∧ Grew gs r relay (∃ σ, m = .opening σ) z a ∧ Waved r n z a
theorem Gates.run_sent (ls : Lines) : ls.sent j (gs.run r u) = ls.sent j u := by cases u <;> rfl
theorem Gates.run_hand {P key ρ rid} (e : gs.run r u = .reshare P key ρ rid) : ∃ k, u = .reshare P k ρ rid := by
  cases u <;> cases e; exact ⟨_, rfl⟩
variable (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (hg : gs[r]? = some g) (hu : Ran gs g u)
include h hp hg hu
theorem twin_after {L : Seen G} {y yq k} (hk : Then.At g.makes 4 L k) :
    Twin O (z.after r j u L y yq k) (z'.after r' j (gs.run r u) L y yq k) (Left gs x t s r false none z) := by
  have hd := h.own.held _ _ hp
  cases k with
  | rho dq db tie tee =>
    refine twin_bind (sure_call _) fun A => ?_
    rw [Gates.run_rid]
    refine twin_bind (sure_call _) fun w => ?_
    simp only [Gates.run_sent, hd]
    exact twin_some ⟨h.put hp hg j (a := ⟨L, .sums _ _ _⟩) hk, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  | tee rho w dq yq' =>
    refine twin_test (by rw [h.own.moved hp]) fun _ => ⟨?_, grew_store hg rfl rfl rfl (.inr hk), waved_none rfl rfl⟩
    have e : (⟨r', (gs.run r u).of, (gs.run r u).home, rho, reduced (teeOf y), 0, dq⟩ : StoredShare) =
        gs.record ⟨r, u.of, u.home, rho, reduced (teeOf y), 0, dq⟩ := by
      simp [Gates.record, hg, hu.1, h.1.run_of hg hu, (Gates.pick_iff.1 hp).2.2]
    rw [e]
    exact h.store hp hg j L rfl ⟨g, hg, hu.1.symm⟩
  | serve d dw pool => exact twin_some ⟨h.put hp hg j (a := ⟨L, .serving _ _ _⟩) hk, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  | weights d dq db tie =>
    simp only [State.after]
    rw [Gates.run_rid]
    refine twin_bind (sure_call _) fun w => ?_
    simp only [Gates.run_sent]
    exact twin_some ⟨h.echo hp hg j (a := ⟨L, .sums _ _ (.tie _ _)⟩) hk _, grew_tag hg rfl rfl (absurd · hk), waved_none rfl rfl⟩
  | tie w dq =>
    exact twin_test (h.own.moved hp ..) fun _ =>
      ⟨h.echo hp hg j (a := ⟨L, .done⟩) trivial _, grew_tag hg rfl rfl (absurd · hk), waved_none rfl rfl⟩
theorem twin_begin {P key L d dw pool ts m} (e : u = .batch P key) (cap : ¬ ∃ n ∈ gs.tries r j (.request ts m), G.N < z.met + n) :
    Twin O (z.begin r j u key L d dw pool ts m) (z'.begin r' j (gs.run r u) (gs.record key) L d dw pool ts m)
      (Left gs x t s r false (gs.tries r j (.request ts m)) z) := by
  have hm : ¬ g.makes := by subst e; exact hu.2.2.1
  have n : gs.tries r j (.request ts m) = some (if lead u.parties = some j then #ts else 0) := by simp [Gates.tries, hg, hu.2.1]
  rw [n] at cap ⊢
  have c := h.own.caps.2.2
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', not_lt] at cap
  simp only [State.begin, Gates.run_seats]
  refine twin_if ⟨fun k => ⟨k.1, k.2.1, cap⟩, fun k => ⟨k.1, k.2.1, by omega⟩⟩ fun _ => twin_bind (sure_digest ..) fun mu => twin_some ⟨?_, ?_, ?_⟩
  · exact ((h.put hp hg j (a := ⟨L, .serving _ _ _⟩) hm).tag hp j _ none).opened hp hg hm (a := ⟨j, r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) rfl _
  · exact grew_tag hg rfl rfl (absurd · hm)
  · exact ⟨by simp, rfl⟩
theorem twin_step {y : Item G} (cap : ¬ ∃ n ∈ gs.tries r j y, G.N < z.met + n) :
    Twin O (z.step r j u y) (z'.step r' j (gs.run r u) y) (Left gs x t s r false (gs.tries r j y) z) := by
  have hs := h.1.shaped r g hg j
  have hm := congrFun (h.own.member _ _ hp) j
  unfold State.step
  rw [hm]
  generalize z.place r j = a at hs
  obtain ⟨L, st⟩ := a
  have tg := h.own.tagged hp
  cases y <;> cases st <;> try exact twin_none
  case sums.made =>
    simp only [Gates.member, Gates.run_sent]
    exact twin_some ⟨h.put hp hg j (a := ⟨_, .sums _ _ _⟩) ⟨hs.1, by rw [show L = [] from hs.2]; rfl⟩, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  case sums.entered => exact twin_some ⟨h.echo hp hg j (a := ⟨_, .coms _ _ _⟩) hs _, grew_tag hg rfl rfl (absurd · hs), waved_none rfl rfl⟩
  case sums.resharing =>
    simp only [Gates.member, Gates.run_sent]
    exact twin_some ⟨h.put hp hg j (a := ⟨_, .sums _ _ _⟩) hs, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  case opened.sums y yq ls σ k =>
    refine twin_some ⟨h.echo hp hg j (a := ⟨_, .coms _ _ _⟩) ?_ _, grew_tag hg rfl rfl ?_, waved_none rfl rfl⟩ <;>
      cases k <;> simp_all [Shaped, Then.At, Then.took]
  case coms.coms l y σ k =>
    refine twin_test (by rw [Gates.run_seats]; exact tg ..) fun _ =>
      ⟨h.echo hp hg j (a := ⟨_, .opens _ _ _⟩) ?_ _, grew_tag hg rfl rfl ?_, waved_none rfl rfl⟩ <;>
      cases k <;> simp_all [Shaped, Then.At]
  case opens.opens l yq y c k =>
    refine twin_if (by rw [Gates.run_seats]; exact and_congr_left' (tg ..)) fun _ => twin_after h hp hg hu ?_
    cases k <;> simp_all [Shaped, Then.At]
  case echo.stored key =>
    exact twin_test (by rw [Gates.run_home]; exact tg ..) fun _ =>
      ⟨(h.put hp hg j (a := ⟨_, .done⟩) trivial).report hp j hs.1 hs.2, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  case request.serving ts m d dw pool =>
    cases u
    exacts [twin_none, twin_begin h hp hg hu rfl cap, twin_none]
  case shift.entered => exact twin_some ⟨h.put hp hg j (a := ⟨_, .entered _ _⟩) hs, grew_none rfl rfl nofun, waved_none rfl rfl⟩
theorem twin_follow {L : Seen G} :
    Twin O (z.follow r j u L) (z'.follow r' j (gs.run r u) L) (Left gs x t s r true none z) := by
  have hs := h.1.shaped r g hg j
  have hm := congrFun (h.own.member _ _ hp) j
  have hd := h.own.held _ _ hp
  have tg := h.own.tagged hp
  unfold State.follow
  rw [hm]
  generalize z.place r j = a at hs
  obtain ⟨L', st⟩ := a
  split
  · next e =>
    cases e
    refine twin_if (by rw [Gates.run_seats]; exact tg ..) fun _ => ?_
    rw [Gates.run_rid, hd]
    exact twin_bind (sure_call _) fun w =>
      twin_some ⟨h.put hp hg j (a := ⟨_, .listed _ _ _⟩) hs, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  · next yq _ y _ old w d dq P key ρ rid e =>
    cases e
    simp only [Gates.member, Gates.run]
    refine twin_test (and_congr_right' (and_congr (tg ..) (h.own.moved hp j (.reshare P key ρ rid) ..))) fun _ =>
      ⟨?_, grew_store hg rfl rfl rfl (.inl rfl), waved_none rfl rfl⟩
    have e : ({ gs.record key with run := r', home := ρ, d := d, dq := dq } : StoredShare) =
        gs.record { key with run := r, home := ρ, d := d, dq := dq } := by
      have := h.1.run_of hg hu
      have e : key.of = g.key := hu.1
      simp only [Gates.run, Run.of] at this
      rw [Gates.record, Gates.record] at *
      simp_all [(Gates.pick_iff.1 hp).2.2]
    rw [e]
    exact h.store hp hg j _ rfl ⟨g, hg, hu.1.symm⟩
  · next n₁ n₂ =>
    split
    · next e => exact (n₁ _ _ _ _ _ _ _ _ rfl (by cases st <;> first | rfl | cases e)).elim
    · next e e' => exact (Gates.run_hand e').elim fun _ q => (n₂ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (by cases st <;> first | exact e | cases e) q).elim
    · exact twin_none
omit h hp hg hu
theorem Seven.past (h : Seven gs x z t) (e : gs.length ≤ r) : z.runs[r]? = none ∧ (t (gs.side r)).runs[gs.rank r]? = none := by
  rw [Gates.side_past e, Gates.rank_past e, List.getElem?_eq_none (h.1.length ▸ e), List.getElem?_eq_none ((h.2 false).length h.1).le]
  exact ⟨rfl, rfl⟩
theorem in_run (h : Seven gs x z t) {relay n} {f f' : Run G → X (Option (Msg × State G))}
    (k : ∀ g u, gs[r]? = some g → Ran gs g u → gs.pick (gs.side r) r = some (gs.rank r) →
      Twin O (f u) (f' (gs.run r u)) (Left gs x t (gs.side r) r relay n z)) :
    ∃ o z₁ z₂, fixed O (z.inRun r f) = .pure (o, z₁) ∧ fixed O ((t (gs.side r)).inRun (gs.rank r) f') = .pure (o, z₂) ∧
      Seven gs x z₁ (update t (gs.side r) z₂) ∧ Grew gs r relay (∃ σ, o = some (.opening σ)) z z₁ ∧
      Waved r (if o.isSome then n else none) z z₁ := by
  have tw : Twin O (z.runs[r]?.elim (pure none) f) ((t (gs.side r)).runs[gs.rank r]?.elim (pure none) f')
      (Left gs x t (gs.side r) r relay n z) := by
    by_cases lt : r < gs.length
    · obtain ⟨u, e, hu⟩ := h.1.ran (List.getElem?_eq_getElem lt)
      rw [(h.2 _).run h.1 (Gates.pick_side lt), e]
      exact k _ u (List.getElem?_eq_getElem lt) hu (Gates.pick_side lt)
    · rw [(h.past (not_lt.1 lt)).1, (h.past (not_lt.1 lt)).2]; exact twin_none
  rcases tw.tried z (t (gs.side r)) with ⟨e, e'⟩ | ⟨m, a, b, e, e', k⟩
  · exact ⟨none, z, _, e, e', h.start _, grew_none rfl rfl nofun, waved_none rfl rfl⟩
  · exact ⟨some m, a, b, e, e', k.1, by simpa using k.2.1, k.2.2⟩
theorem upNet : UpNet := fun G O gs x z t h r j y => by
  refine ⟨fun ⟨n, e, lt⟩ => ?_, fun cap => in_run h fun g u hg hu hp => twin_step (h.start _) hp hg hu cap⟩
  cases y <;> cases e
  show fixed O (z.tried (z.runs[r]?.elim (pure none) _)) = _
  have nil {p} (e : p = pure none) : fixed O (z.tried p) = .pure (none, z) := e ▸ rfl
  refine nil ?_
  by_cases lr : r < gs.length
  swap; · rw [(h.past (not_lt.1 lr)).1]; rfl
  obtain ⟨u, e, hu⟩ := h.1.ran (List.getElem?_eq_getElem lr)
  simp only [List.getElem?_eq_getElem lr, Option.mem_def, Option.some.injEq, exists_eq_left', ← hu.2.1] at lt
  rw [e]
  simp only [Option.elim, State.step]
  generalize z.place r j = a
  obtain ⟨L, st⟩ := a
  cases st <;> try rfl
  cases u <;> try rfl
  exact if_neg fun k => absurd k.2.2 (not_le.2 lt)
theorem upRelay : UpRelay := fun G O gs x z t h r j L => by
  obtain ⟨o, z₁, z₂, a, b, c, ⟨new, d, _, d'⟩, e⟩ := in_run (O := O) h (relay := true) (n := none)
    (f := fun u => z.follow r j u L) (f' := fun u => (t (gs.side r)).follow (gs.rank r) j u L)
    fun g u hg hu hp => twin_follow (h.start _) hp hg hu
  exact ⟨o, z₁, z₂, a, b, c, ⟨new, d, nofun, d'⟩, by simpa using e⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
