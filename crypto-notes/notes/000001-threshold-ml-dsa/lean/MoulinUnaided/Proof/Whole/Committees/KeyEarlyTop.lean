import MoulinUnaided.Proof.Whole.Committees.KeyEarlyFirst
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset

variable {G : Moulin.Engine.Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {H : Bytes → Out} {K : Kem} {f : Prf G T}
  {sk : Host N → Bytes} {tab : Slot N → Bytes} {text seals : Bool} {u : Notes N T}
theorem keepsEarly : KeepsEarly := by
  intro G T N I₀ Q₀ R₀ B _ g H K nb f sk pk tab hL text seals x a e u w hs h hA hA'
  change OnGround H K f sk tab seals _ w fun (o : _ × Notes N T) w' => Safe g text o.2 w'
  have lost {β : Type} {p : Lay B N (β × Notes N T)} {w' : Ground B N} (hl : g.lost w'.1.2) :
      OnGround H K f sk tab seals p w' fun o w'' => Safe g text o.2 w'' := (lost_stays hL _ hl).mono fun _ _ h => .inl h
  have plain {w' : Ground B N} (e : w'.2 = w.2) (hw : g.Went w.1 (some a) .nothing w'.1) : Safe g text u w' := by
    refine .inr ?_
    rw [e]
    refine h.still (hw.still fun b hb d y e => ?_)
    cases hb; rw [e] at hs; cases hs
  unfold moves
  cases hstep : a.step with
  | test => rw [hstep] at hs; cases hs
  | other => rw [hstep] at hs; cases hs
  | start =>
    refine .ite (fun hc => Ends'.bind' (on_go x 0 w) ?_) fun _ => .pure (.inr h)
    rintro ⟨r, done⟩ w' ⟨e', hsup⟩
    obtain hl | hw := hL.go x 0 w.1 _ h.good hA _ hsup
    · exact lost hl
    cases done with
    | nothing => exact .pure (plain e' hw)
    | echo n d y => obtain ⟨b, hb, h1, -⟩ := hw.echo n d y rfl; cases hb; exact (h1 hstep).elim
    | gated no => obtain ⟨b, hb, ⟨d, y, h1⟩, -⟩ := hw.gated no rfl; cases hb; rw [hstep] at h1; cases h1
    | wave n d => obtain ⟨b, hb, h1, -⟩ := hw.wave n d rfl; cases hb; rw [hstep] at h1; cases h1
    | started =>
      refine .pure (.inr ?_)
      rw [e']
      have slot {i s} (hs : u.slot a.task a.seat i = some s) : s.sender = a.seat ∧ s.receiver = i ∧ u.host i = some s.slot.1 := by
        obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
        dsimp only at hs
        split_ifs at hs
        cases hs; exact ⟨rfl, rfl, hb⟩
      refine h.started hw (fun i hi => if_pos hi) (fun i hi hk => ?_) hc.2.2 fun i s hs => ?_
      · have h1 := hc.2.1 i hk
        rw [if_neg hi] at h1
        rw [if_neg (not_not.2 hk), if_neg hi]
        obtain ⟨s, hs, -⟩ := h1
        exact ⟨s, by rw [show u.slot a.task a.seat i = some s from hs]; rfl, (slot hs).1, (slot hs).2.1⟩
      · split_ifs at hs
        · cases hs
        obtain ⟨s', hs', e⟩ := Option.map_eq_some_iff.1 hs
        cases e
        obtain ⟨h1, h2, h3⟩ := slot hs'
        exact ⟨h2 ▸ h3, h1 ▸ hc.1⟩
  | first rid label =>
    refine .ite (fun _ => .pure (.inr (h.dropped _))) fun _ => Ends'.bind' (on_go x 0 w) ?_
    rintro ⟨r, done⟩ w' ⟨e', hsup⟩
    obtain hl | hw := hL.go x 0 w.1 _ h.good hA _ hsup
    · exact lost hl
    cases done with
    | nothing => exact .ite (fun _ => .pure (plain e' hw)) fun hc => (hc nofun).elim
    | started => obtain ⟨b, hb, h1, -⟩ := hw.started rfl; cases hb; rw [hstep] at h1; cases h1
    | gated no => obtain ⟨b, hb, ⟨d, y, h1⟩, -⟩ := hw.gated no rfl; cases hb; rw [hstep] at h1; cases h1
    | wave n d => obtain ⟨b, hb, h1, -⟩ := hw.wave n d rfl; cases hb; rw [hstep] at h1; cases h1
    | echo n d y =>
      have hb := hA'.born (by rw [hstep]; nofun)
      have h' : Inv g text u w.1 w'.2.1 w'.2.2 := by rw [e']; exact h
      refine .ite (fun hc => (hc rfl).elim) fun _ => Ends'.bind' (on_ring e.ct hb h') ?_
      rintro ring w2 ⟨z2, h2, hr⟩
      obtain ⟨h3, -, h4, -⟩ := hw.first a rfl rid label hstep n d y rfl
      obtain ⟨b, hb', -, r', hr', hroot, hlog, hmet, -⟩ := hw.echo n d y rfl
      cases hb'
      obtain rfl : rid = r' := Option.some.inj (h4.symm.trans hr')
      exact keepsEcho G T N B g H K nb f sk pk tab hL text seals x a e _ w2 r n d y rid (z2 ▸ h2.first hA' hstep hw hr)
        (z2 ▸ ⟨hw.born_eq nofun ▸ hb, h4⟩) (z2 ▸ hroot) (z2 ▸ hlog) fun hn => (hn h3).elim
theorem keeps (early : KeepsEarly) (late : KeepsLate) : Keeps := by
  intro G T N I₀ Q₀ R₀ B _ g H K nb f sk pk tab hL text seals x u w hw
  change OnGround H K f sk tab seals _ w fun (o : _ × Notes N T) w' => Safe g text o.2 w'
  have lost {β : Type} {p : Lay B N (β × Notes N T)} {w' : Ground B N} (hl : g.lost w'.1.2) :
      OnGround H K f sk tab seals p w' fun o w'' => Safe g text o.2 w'' := (lost_stays hL _ hl).mono fun _ _ h => .inl h
  obtain hl | h := id hw
  · exact lost hl
  cases x with
  | ora x =>
    refine .ite (fun hx => .map ((on_ora x w).mono fun r w' ⟨e1, e2, hsup⟩ => ?_)) fun _ => .pure hw
    refine (hL.ora x w.1 h.good hx _ hsup).imp id fun hS => ?_
    rw [e1, show w'.1 = (w.1.1, w'.1.2) from Prod.ext e2 rfl]
    exact h.still hS
  | seat k =>
    refine .map ((on_svc _ w).mono fun r w' ⟨hz, hv, hF⟩ => .inr ?_)
    rw [hz, hv, hF]; exact h.seated k
  | key o j i =>
    refine .map ((on_svc _ w).mono fun r w' ⟨hz, _, hv, hF⟩ => .inr ?_)
    rw [hz, hv, hF]; exact h
  | outside a ct y =>
    refine .ite (fun _ => .map ((on_svc _ w).mono fun r w' ⟨hz, hv, hF⟩ => .inr ?_)) fun _ => .pure hw
    rw [hz, hv]; exact h.opens hF
  | aside j i own label ct =>
    refine .ite (fun _ => Ends'.bind' (on_svc _ w) fun n w1 ⟨z1, ⟨k, hk⟩, hF⟩ =>
      .map ((on_svc _ w1).mono fun r w' ⟨hz, _, hv, hF'⟩ => .inr ?_)) fun _ => .pure hw
    rw [hz, hv, hF', z1, show w1.2.1 = _ from congrArg Prod.snd hk]
    exact (h.add _ _).opens hF
  | go x e =>
    refine Ends'.bind' (on_aim x w) ?_
    rintro a w1 ⟨e1, e2, hsup⟩
    obtain hl | ⟨hS, hA, hA'⟩ := hL.aim x w.1 h.good _ hsup
    · exact lost hl
    have ez : (w.1.1, w1.1.2) = w1.1 := by rw [← e2]
    dsimp only at hS hA hA'
    rw [ez] at hS hA hA'
    have h1 : Inv g text u w1.1 w1.2.1 w1.2.2 := by rw [e1]; exact h.still hS
    cases a with
    | some a =>
      refine .ite (fun _ => .pure (.inr h1)) fun _ => ?_
      cases hs : a.step with
      | start | first => exact early G T N B g H K nb f sk pk tab hL text seals x a e u w1 (by rw [hs]) h1 hA (hA' a rfl)
      | test | other => exact late G T N B g H K nb f sk pk tab hL text seals x a e u w1 (by rw [hs]) h1 hA (hA' a rfl)
    | none =>
      refine .map ((on_go x 0 w1).mono ?_)
      rintro ⟨r, done⟩ w2 ⟨e3, hsup⟩
      refine (hL.go x 0 w1.1 _ h1.good hA _ hsup).imp id fun hw => ?_
      cases done with
      | nothing => rw [e3]; exact h1.still (hw.still nofun)
      | started => obtain ⟨b, hb, -⟩ := hw.started rfl; cases hb
      | echo n d y => obtain ⟨b, hb, -⟩ := hw.echo n d y rfl; cases hb
      | gated no => obtain ⟨b, hb, -⟩ := hw.gated no rfl; cases hb
      | wave n d => obtain ⟨b, hb, -⟩ := hw.wave n d rfl; cases hb
end MoulinUnaided.Whole.Pairwise.OnHosts
