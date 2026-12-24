import Gyre.Keyed.Proof.RelabelDeal
/-! # A dealing keeps the link between the two games -/
noncomputable section
namespace Gyre.Keyed.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}

theorem Coupled.map_right {Rel : α → γ → Prop} {A : PMF α} {B : PMF β} {φ : β → γ} (h : Coupled (fun a b => Rel a (φ b)) 1 0 A B) :
    Coupled Rel 1 0 A (B.map φ) := by rw [← PMF.map_id A]; exact Coupled.map h
theorem LL_sample (l : PMF α) (c : α → Tabs p π β) : LL g (sample l >>= c) T = l.bind fun a => LL g (c a) T := rfl
theorem link_dealt (h : Link g wd keys enc z ω (m, T) u) {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x) {M e coins mine hd b v l c T' U' s₂}
    (h0 : x.members = none) (hM : M x.party = some n) (mv : Keyed.Moved g u.1.shadow s₂)
    (gd : Good (readerL g keys z m) enc { m.state with procs := m.state.procs.set n (dealt x M e (keys n) coins mine hd) } (b, T'))
    (tb : Tables' g wd keys (after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party v) (dealt x M e (keys n) coins mine hd) { s₂ with book := b }) l T' U')
    (wi : Wider s₂ (after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party v) (dealt x M e (keys n) coins mine hd) { s₂ with book := b }))
    (no : n ∉ m.opened) :
    Link g wd keys enc z ω (⟨{ m.state with procs := m.state.procs.set n (dealt x M e (keys n) coins mine hd) }, b, m.opened,
        update m.streams n (streamsOf (ω.of n) (x.job, M) x.party v)⟩, T')
      (⟨after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party v) (dealt x M e (keys n) coins mine hd) { s₂ with book := b }, l, c⟩, U') := by
  have sd := h.side.moved mv
  refine ⟨rfl, ⟨by simp only [after', ← sd.state], sd.opened, (dealt_moves h.side.fine hx h0 hM).2, fun sid i w hw l => ?_⟩, good_move gd,
    mv.listed, ((h.trs.wider mv.wider).wider wi).set (y := dealt x M e (keys n) coins mine hd) hx rfl (fun _ _ V hV => ?_) ((h.trs.wider mv.wider).wider wi).2, tb⟩
  · dsimp only at hw
    rw [dealer_dealt (y := dealt x M e (keys n) coins mine hd) (e := e) hx h0 hM rfl rfl rfl] at hw
    split at hw
    · next a => obtain ⟨rfl, rfl⟩ := a; cases hw; simp only [after', update_self, no, or_false]; exact ⟨rfl, rfl⟩
    · have : w.1 ≠ n := fun en => by
        obtain ⟨-, g2, -, -, g5⟩ := dealer_iff.1 hw
        rw [en, hx] at g2; cases g2; simp [h0] at g5
      simp only [after', update_of_ne this]; exact sd.dealt _ _ _ hw l
  · rw [show (dealt x M e (keys n) coins mine hd).script = none from ((h.good.procs n x hx).idle h0).2.1] at hV; cases hV
theorem link_deal {Γ H E} (ok : p.Ok) (two : 2 ≤ p.T) (rows : p.rows ≤ 2 ^ 24) (inj : Injective enc) (h : Link g (widthOf Γ H E) keys enc z ω (m, T) u) {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x)
    (no : x.members = none → n ∉ m.opened) (M e a b) :
    Coupled (fun r r' => Worse r'.2 ∨ r.1.1 = r'.1 ∧ Link g (widthOf Γ H E) keys enc z ω (r.1.2, r.2) r'.2 ∧ r.1.2.opened = m.opened ∧ Grows m.state r.1.2.state) 1 0
      (LL g (dealAt 3 z keys ω enc n x M e a b m) T)
      ((lawWith (hostG g) (dealDeep z keys ω enc Γ H E n x M e a b u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨f1, f2, -, -⟩ := h.side.fine n x hx
  rw [dealAt_eq, dealDeep_eq, deep_then, LL_sample, RR_sample]
  refine Coupled.map_right (cthen (Coupled.refl _) fun coins _ ec => ?_)
  subst ec
  rw [LL_bind, LL_inside, PMF.bind_map, RR_bind,
    ← Calm.run (ω := ω) ((admit_mute n x M e a b coins).mono (fun y hy => by rcases y with y | y <;> trivial) fun _ _ => trivial)]
  generalize hR : (fun (a : (Sent p π × Mem p π) × Big p π) (b : Option (Sent p π × Digest) × Full p π × Big p π) => _) = Rel
  have R1 {r r'} (o : Over r'.2.1) : Rel r r' := by subst hR; obtain ⟨_ | _, _⟩ := r' <;> exact .inl (.inr o)
  have esc {c : Sim p π _} (ad : Keyed.Gains c) {v} (o : Over v.1) (A) : Coupled Rel 1 0 A (RR g c v) :=
    Coupled.of_forall _ fun _ hb _ => R1 (over_stays ad o _ hb)
  refine cthen (coupled_supp (code_couples (f := u.1) (S := Heads enc m.state) (ans := fun _ _ => True) (admit_mute n x M e a b coins)
    (fun _ _ => False.elim) (fun _ => False.elim) (fun _ _ _ => trivial) (fun _ _ _ => trivial) h.side
    ⟨h.book, h.heads, (Grown.refl h.listed).moved, rfl, h.tabs⟩)) ?_
  rintro ⟨links, bk, T₁⟩ ⟨o, v⟩ ⟨c, hl, hr⟩
  rcases c with c | ⟨c, big, sb⟩
  · exact esc (.elim _ (.pure _) (adds_rest n x M e coins)) c _
  cases c
  have eU : v.2 = u.2 := by
    rw [RR_trueRun] at hr
    refine (Path.holds (Inv := fun w : Full p π × Big p π => w.2 = u.2) (ans := fun _ _ => True) (fun y w hy e r hr => ⟨trivial, ?_⟩)
      (admit_mute n x M e a b coins) rfl _ hr).2
    obtain y | y := y
    · rw [RR_use] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact e
    · exact hy.elim
  have gd : Good (readerL g keys z m) enc m.state (bk, T₁) := h.good.quiet (Quiet.checkList ..) hl
  cases links with
  | none =>
    subst hR
    exact (RR_pure _ _).symm ▸ Coupled.pure (.inr ⟨rfl, ⟨sb.book, let s := h.side.moved sb.moved; ⟨s.state, s.opened, s.fine, s.dealt⟩,
      good_move gd, sb.moved.listed, h.trs.wider sb.moved.wider, sb.tabs⟩, rfl, .refl _⟩)
  | some links =>
  obtain ⟨h0, hM, h3⟩ := admit_runs h.good hx hl
  have dr (l) : drawn keys (x.job, M) x.party l = some (keys n l) := by simp [drawn, f1, hM, f2, Option.filter]
  simp only [comp, Option.elim]
  rw [dealRest, RR_bind]
  refine Coupled.of_right fun ⟨o, w⟩ hw => ?_
  obtain ⟨⟨gr, -, e1, -⟩, e2, e3, e4⟩ := RR_flat (Tri.batch (D := fun _ => True) sb.moved.listed (x.job, M)) ((Fo.batch v.1.shadow _).flat.out _) _ hw
  dsimp only at gr e1 e2 e3 e4
  have mv := sb.moved.trans gr.moved
  obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 ((h.trs.wider mv.wider).1 n x hx).1
  have ts : trSid w.1.shadow (x.job, M) = some (a', M) := by simp [trSid, ha]
  rw [e1, ts, Option.elim]
  by_cases ov : Over w.1
  · exact esc (.bind (.idealG _) fun _ => .bind (.lift _) fun _ => adds_end ..) ov _
  have tb : Tables' g (widthOf Γ H E) keys w.1.shadow w.1.loose T₁ w.2 := e2 ▸ sb.tabs.widen gr.wider gr.dealer e4
  have nd : w.1.shadow.dealer (x.job, M) x.party = none := by
    rw [sdealer, ← (h.side.moved mv).state]; simp [State.dealer, hM, hx, h0]
  obtain ⟨fr1, fr2⟩ := tb.fresh gr.listed (not_le.1 ov) ts f1 nd
  rw [RR_bind, RR_idealG, ro_none _ fr1, PMF.map_comp, PMF.bind_map, rows_eq ha]
  simp only [comp_def, RR_sample]
  rw [PMF.bind_comm, LL_sample]
  refine cthen (Coupled.refl (unif (Party p → Rows p Fq))) fun y _ ey => ?_
  subst ey
  let L : Mem p π := { m with book := bk, streams := update m.streams n (streamsOf (ω.of n) (x.job, M) x.party y) }
  by_cases cl : ∃ y ∈ u.1.loose, kappas g keys n (x.job, M) x.party (anchor M x.party) ∈ y.names
  · refine Coupled.of_right fun γ _ => end_right _ _ _ _ _ _ _ _ _ fun l' _ => Coupled.of_forall _ fun b hb _ => ?_
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    subst hR; exact .inl (.inl (.inr cl))
  have h4 (a) (c : w.2 (.inl a) ≠ none) : kappas g keys n (x.job, M) x.party (anchor M x.party) ∉ (a.elim id id).names := fun d => by
    obtain ⟨_, -, -, -, k⟩ := h.tabs
    exact cl ⟨_, (k a (by rwa [e2, eU] at c)).1, d⟩
  rw [LL_map, LL_inside, PMF.map_comp, body_left (m := L) ok rows ((by have := ok.2.1; omega : p.f + 1 ≤ p.T).trans (big rfl)) hM dr e links coins y _
    (update_self ..), ← PMF.map_id (PMF.bind (Index.law _) _)]
  generalize hκ : kappas g keys n (x.job, M) x.party = κ at h4
  obtain ⟨lj, hlj⟩ := Option.isSome_iff_exists.1 ((h3 (anchor M x.party)).1.1 (anchor_listed (two.trans (big rfl)) _))
  refine Coupled.map ((coupled_supp (Rel := fun r r' => ∃ hd l c, r.1 = ({ head := some hd, sigs := r.1.1.sigs }, dealt x M e (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) (ω.of n) t).at x.party) hd) ∧
    r'.1 = some (r.1.1, κ (anchor M x.party)) ∧ r'.2.1 = ⟨after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party y) (dealt x M e (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) (ω.of n) t).at x.party) hd)
      { w.1.shadow with book := r.2.1 }, l, c⟩ ∧ Wider w.1.shadow r'.2.1.shadow ∧ Tables' g (widthOf Γ H E) keys r'.2.1.shadow l r.2.2 r'.2.2) ?_).mono
    ?_ le_rfl le_rfl)
  swap
  · rintro ⟨⟨o, y'⟩, b', T'⟩ ⟨_, _, U'⟩ ⟨⟨hd, l, c, e5, rfl, rfl, wi, tb'⟩, hr, -⟩
    cases (Prod.mk.inj e5).2
    subst hR
    have := (publish_good (ρ := readerL g keys z L) inj (good_move gd) hx h0 hM h3 (fun l => by rw [← hκ]; exact (if_pos (dr l)).symm)
      (fun _ => Quiet.ask _) hr).1
    have lk := link_dealt (c := c ∨ ∃ y ∈ u.1.loose, κ (anchor M x.party) ∈ y.names) h hx h0 hM mv (good_move this) tb' wi (no h0)
    exact .inr ⟨rfl, lk, rfl, (dealt_moves h.side.fine hx h0 hM).1⟩
  rw [publish_eq, lawWith_seq]
  refine cleft fun r hr => ?_
  obtain ⟨e5, e6⟩ := wiring_left _ _ _ _ _ _ _ r hr
  obtain ⟨wr, wj, wk⟩ : ∃ a, wired g z x M links (keys n) κ (gaps (x.job, M) x.party y) (anchor M x.party) = some a ∧ a.kappa = κ (anchor M x.party) := by
    rw [wired, hlj]; exact ⟨_, rfl, rfl⟩
  have fr : T₁ (.inl (.inl (.deal (x.job, M) x.party (wired g z x M links (keys n) κ (gaps (x.job, M) x.party y))))) = none := by
    rw [fr2]; by_contra c; exact h4 _ c (.inr ⟨_, wj, wk⟩)
  rw [e5, e6, ask, lawWith_call_seq, hostL, serving, LL_map, show look 3 z keys True L (.deal _ _ _) = pub (.deal _ _ _) from rfl, LL_pub,
    host_deep (z := .inl (.inl (.deal ..))) id, ro_none _ fr, PMF.map_comp, PMF.map_comp, PMF.bind_map]
  refine cthen (Coupled.refl (unif (Ext Fq))) fun γ _ eγ => ?_
  subst eγ
  refine end_right _ _ _ _ _ _ _ _ _ fun l' hl' => ?_
  rw [hκ]
  simp only [comp_def, use, lawWith_call_seq, hostL_use, PMF.bind_map, lawWith_pure]
  rw [show w.1.shadow.book = bk by rw [gr.eq]; exact sb.book]
  rw [← PMF.bind_pure_comp]
  refine cthen (Coupled.refl _) ?_
  rintro σ _ rfl
  refine Coupled.pure ?_
  generalize hh : (⟨wired g z x M links (keys n) κ (gaps (x.job, M) x.party y), (header (Batch.rows (x.job, M)) (ω.of n) γ).sigma, γ⟩ : Head p π) = hd
  have dl (sid i) : (after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party y) (dealt x M e (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) (ω.of n) t).at x.party) hd)
      { w.1.shadow with book := σ.2 }).dealer sid i =
      if sid = (x.job, M) ∧ i = x.party then some (n, keys n, some hd) else w.1.shadow.dealer sid i := by
    rw [sdealer, sdealer, after', dealer_dealt (y := dealt x M e (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) (ω.of n) t).at x.party) hd) (e := e) ((h.side.moved mv).state ▸ hx) h0 hM rfl rfl rfl]
    split <;> rfl
  have wi : Wider w.1.shadow (after' ω n (Batch.rows (x.job, M)) (gaps (x.job, M) x.party y) (dealt x M e (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) (ω.of n) t).at x.party) hd)
      { w.1.shadow with book := σ.2 }) := ⟨List.prefix_refl _, fun sid i a c => by
    rw [dl, if_neg fun d => by rw [d.1, d.2, nd] at c; cases c]; exact c⟩
  refine ⟨hd, l', _, rfl, rfl, rfl, wi, fresh_moved (tb.adds (κ := κ (anchor M x.party)) ⟨wi, fun sid i a c => ?_⟩ hl' h4) gr.listed (not_le.1 ov)
    (.honest (wi.sid ts) f1 ⟨_, by rw [dl, if_pos ⟨rfl, rfl⟩]; rfl, hd, rfl, by rw [← hh]⟩) .rfl rfl⟩
  rw [Option.mem_def, dl] at c
  split at c
  · next d => cases c; exact .inr fun _ k => by cases k; rw [d.1, d.2, ← hh]; exact ⟨_, wj, wk⟩
  · exact .inl c
end Gyre.Keyed.Shape
