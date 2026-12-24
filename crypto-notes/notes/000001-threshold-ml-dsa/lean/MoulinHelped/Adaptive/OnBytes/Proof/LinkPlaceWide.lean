import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceStep
/-! # The step that reads the wide masks -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Fast.Link
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : Stand G}

theorem Inv.widen {W' : Watch G} (i : Inv W z s) {w : ℕ × ℕ × (ℕ ⊕ ℕ)} (f : W'.firsts = W.firsts) (e : W'.seconds = W.seconds) (d : W'.seeded = W.seeded)
    (o : W'.out = W.out) (ws : W'.wides = w :: W.wides) (pd : W'.pads = W.pads ∧ W'.seals = W.seals) (new : W.wides.lookup w.1 = none) (un : W.Unused w.2.1)
    (hy : ∃ y ∈ W.firsts, y.1 = w.1 ∧ ∀ e, w.2.2 = .inr e → ∃ a, z.s.runs[e]? = some a ∧ a.party = y.2.2.party ∧
      ∀ p ∈ (Disclosure.wide (a.own.2 .wideMask)).points w.2.1, s.fixed.lookup p.1 = some p.2) : Inv W' z s := by
  refine ⟨i.seated, i.counted, d ▸ i.seeded, f ▸ i.pairs, f ▸ d ▸ i.range, f ▸ d ▸ i.seeds, f ▸ e ▸ o ▸ i.shown, f ▸ i.named, f ▸ e ▸ i.dith,
    f ▸ i.owned, i.sub, f ▸ o ▸ i.quiet, pd.1 ▸ f ▸ i.pads, f ▸ i.lates, pd.1 ▸ pd.2 ▸ f ▸ i.seals, pd.1 ▸ i.ties, pd.1 ▸ i.powned, by rw [pd.2, f]; exact i.sealed, ?_⟩
  rw [f, d, ws]
  refine List.forall_mem_cons.2 ⟨⟨by obtain ⟨a, b⟩ := w; simp, un.1, un.2.2.1, fun w' m q => (List.mem_cons.1 m).elim id fun m => (un.2.2.2 w' m q.symm).elim, hy⟩, fun v m => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := i.wides v m
  refine ⟨?_, h2, h3, fun w' m' q => (List.mem_cons.1 m').elim (fun u => (un.2.2.2 v m (u ▸ q)).elim) (h4 w' · q), h5⟩
  have : (v.1 == w.1) = false := by simpa using fun q => by simp [q, new] at h1
  obtain ⟨a, b⟩ := w
  simpa only [List.lookup_cons, this] using h1
theorem unused_off {F t c} (i : Inv W z s) (co : CoreAt W F s t) (e : t.1 = s) (un : W.Unused c) : s.names[c]? = some (.inl c) ∧ c ∉ s.disclosed.map (·.1) ∧
    (∀ q : Place, q.1 = 2 → q.2.1 = c → ¬ Pts s W.firsts q) ∧ ∀ q : Place, q.1 = 2 → q.2.1 = c → s.fixed.lookup q = none := by
  have np (q : Place) (two : q.1 = 2) (cl : q.2.1 = c) : ¬ Pts s W.firsts q := fun ⟨y', hy', j, m', _, _, _, _, _, w⟩ =>
    (i.range y' hy' j m').2.2 c un.1 (cl ▸ (pt_two w two).2.1)
  refine ⟨i.seeded c un.1, fun q => ?_, np, fun q two cl => Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
  · obtain q | ⟨y, hy, ⟨j, m, w⟩ | ⟨m, -⟩⟩ := i.shown c q
    exacts [un.2.1 q, (i.range y hy j m).2.2 c un.1 w, un.2.2.1 y hy m]
  · obtain (((u | ⟨e', l', w₀, -, n', c', m', j, -, rfl⟩ | ⟨w, m, u⟩) | ⟨_, u⟩) | ⟨_, u⟩) | u | ⟨_, u⟩ := co.used q (e ▸ w)
    · exact np q two cl u
    · obtain ⟨⟨y', hy', -, -, -, -, b4⟩, -⟩ := i.dith _ _ w₀
      obtain rfl : c' = c := cl
      exact un.2.2.1 y' hy' (b4.symm ▸ List.mem_of_getElem? m')
    · exact un.2.2.2 w m (cl.symm.trans u.inner.2.2.1)
    · exact u.not_two two
    · exact absurd (u.kind.1.symm.trans two) (by decide)
    · exact u.1 two
    · exact absurd ((co.shift q _ u).1.1.symm.trans two) (by decide)
theorem wide_eq {c} (h : l.runBelow = .inl e) (w : l.wide = some c) (n : l.n = 23) (ideal : Bool) : @Eq (Low G (Response G))
    (Vault.answer ideal (.step l r p)) (wideStep ideal c e r { p with named := (List.lookup · []) } (List.getD [] · 0)) := by
  simp only [Vault.answer, h, w, n, Sum.elim_inl, show ¬ (23 = 1) by decide, show ¬ (23 = 2) by decide, false_and, decide_false, List.filter_false,
    List.mapM_nil, LawfulMonad.pure_bind, if_false]
theorem rr_look (σ H) : rr k g x (bare (.move (.online .look))) σ H =
    H ((σ.1.s.tags, σ.1.s.runs.map (·.log.head?.elim .other (·.1.step)), σ.1.s.stored.map fun y => (y.1, y.2.1)), σ) := by
  rw [rr_bare (by simp), look_eq]; exact avg_pure ..
theorem rr_wide {c} (w : l.wide = some c) (n : l.n = 23) (T) (F' : Response G × Stand G × HiddenStore G × Tabs G → ℝ≥0∞) :
    rr k g (.step l r p) (wideStep true c e r { p with named := (List.lookup · []) } (List.getD [] · 0)) (z, s', T) F' =
    avg wideLaw fun v => heed g z e r p (List.lookup · []) [] v fun y => if z.s.runs.length < y.2.s.runs.length then F' (y.1, y.2, s', T)
      else rr k g (.step l r p) (safely (.wide c)) (y.2, s', T) fun b => F' (y.1, b.2) := by
  have := rr_reply (k := k) (g := g) (l := l) (e := e) (r := r) (p := p) (r₀ := r) (p₀ := p) (List.lookup · []) [] 0 (z, s', T)
  simp only [n, w, show ¬ (23 = 1) by decide, show ¬ (23 = 2) by decide, false_and, if_false, avg_pure, fixed_pure, Option.isSome_some, if_true,
    filledAt_later (show l.n ≠ 1 by omega), rep] at this
  simp only [wideStep, if_true, rr_bind]
  refine (rr_look _ _).trans ((this _).trans (congrArg _ (funext fun v => congrArg _ (funext fun y => (rr_look _ _).trans ?_))))
  simp only [List.length_map]
  split_ifs
  exacts [rr_pure .., rr_map ..]
theorem goal_wide {c} (h : l.runBelow = .inl e) (w : l.wide = some c) : Goal k g (.step l r p) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases ok : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => ok ⟨(places_early h _ _).1 q.1, q.2⟩
  obtain ⟨pl, st⟩ := ok
  obtain ⟨-, -, up, pw⟩ := pl.1 e h
  obtain ⟨un, new, ⟨y, hy, rfl, yp⟩, zero⟩ := pw c w
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, -, seat, tt, -, -, -, -, -, -, wd, -⟩ := st
  obtain ⟨n, mk⟩ := wd.1 (by simp [w])
  set W₁ : Watch G := { W with wides := (y.1, c, goesOn z y.1 r p) :: W.wides } with hW
  have nt (v) : Alike W₁ (W.note z s (.step l r p) v) ∧ (W.note z s (.step l r p) v).seeded = W.seeded := by simp [Watch.note, shortOf, sentOf, h, n, w, Alike, hW]
  obtain ⟨nm, hid, np, off⟩ := unused_off i co rfl un
  have c₁ : CoreAt W₁ z.fallen s (s, s', μ) := Core.mono co (fun _ _ o => o) (fun _ _ => .inl)
    (fun _ => Or.imp_left (Or.imp_left (Or.imp_right (Or.imp_right fun ⟨v, m, u⟩ => ⟨v, List.mem_cons_of_mem _ m, u⟩))))
    (fun _ => Or.imp_right fun ⟨v, m, u⟩ => ⟨v, List.mem_cons_of_mem _ m, u⟩) labels_owners (unowned i.seals)
  have at' (v) (q : Place) (m : q ∈ ((Disclosure.wide v).points c).map (·.1)) : WideAt c q := by
    obtain ⟨o, mo, rfl⟩ := List.mem_map.1 m; obtain ⟨j, rfl, lt⟩ := wide_point mo; exact ⟨j, lt, rfl⟩
  have mark (v) (q : Place) (m : q ∈ ((Disclosure.wide v).points c).map (·.1)) :
    (((Pts s W₁.firsts q ∨ Samp W₁ q) ∨ ∃ e, POwns ∅ s (W₁.pads.map (·.1)) q e) ∨ ∃ q', Seals ∅ s W₁.seals q q') ∧ ∀ e, ¬ Owners z.fallen s W₁.firsts (padsOf W₁ z.fallen s) q e :=
    ⟨.inl (.inl (.inr (.inr ⟨_, List.mem_cons_self, at' v q m⟩))), fun e' o => o.elim (fun ⟨y', hy', j', m', _, d', _, w'⟩ =>
      np q (at' v q m).inner.2.1 (at' v q m).inner.2.2.1 ⟨y', hy', j', m', _, _, _, _, d', w'⟩) fun o => o.not_two (at' v q m).inner.2.1⟩
  have fin {v z₁} {t : Tri G} (said) (lg₁) (kz : Stays z z₁) (c₂ : CoreAt W₁ z.fallen s t) (e₂ : t.1 = { s with fixed := s.fixed ++ (Disclosure.wide v).points c })
      (hy' : ∀ e, goesOn z y.1 r p = .inr e → ∃ a, z₁.s.runs[e]? = some a ∧ a.party = y.2.2.party ∧
        ∀ p ∈ (Disclosure.wide (a.own.2 .wideMask)).points c, t.1.fixed.lookup p.1 = some p.2) :
      F (said, z₁, t.1, lg₁) ≤ avg t.2.2 fun T => F' (said, z₁, t.2.1, T) := by
    have gr : Grow s t.1 := e₂ ▸ grow_snoc ..
    have ps : t.1.pairs = s.pairs := by rw [gr.1]
    have ns : t.1.names = s.names := by rw [gr.1]
    have i₁ := i.pass (W' := W) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz.1 kz.2 (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) gr.2 (by rw [gr.1]; exact i.counted)
      (fun _ => .inl) (List.Subset.refl _) (fun c m => .inl (by rwa [gr.1] at m)) (by rw [gr.1]; exact ⟨rfl, rfl⟩)
    obtain ⟨⟨f1, f2, f3, f4, f6, f7⟩, f5⟩ := nt said
    exact hF said z₁ t lg₁ (i₁.widen f1 f2 f5 f4 f3 ⟨f6, f7⟩ new un ⟨y, hy, rfl, hy'⟩) (kz.fallen ▸ c₂.pass (.of_eq ps ns) ⟨.of_eq ps, .of_eq ps⟩ (.of_eq ps) (.of_eq ps) (nt said).1)
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [wide_eq h w n, rr_wide w n]
  have left : rl k g (wideStep false c y.1 r { p with named := (List.lookup · []) } (List.getD [] · 0)) (z, s, lg) F =
      rl k g (safely (.wide c)) (z, s, lg) fun b => heed g b.2.1 y.1 r p (List.lookup · []) [] b.1 fun u => F (u.1, u.2, b.2.2) := by
    simp only [wideStep, Bool.false_eq_true, if_false, rl_bind]
    exact congrArg _ (funext fun b => rl_reply _ [] _ _ _)
  rw [left]
  by_cases went : ∃ a ∈ z.w.runs[y.1]?, ∃ κ, @Run.heard G _ _ _ _ _ (Bad.of z.fallen) a r p = some (.inr (.done κ))
  · have go : goesOn z y.1 r p = .inr z.s.runs.length := if_pos went
    obtain ⟨a', ha', κ, hκ⟩ := went
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    have enter (v) := reply_wide ha i.seated (tt ▸ mk) r { p with named := (List.lookup · []) } (List.getD [] · 0) v hκ (zero a ha κ hκ)
    refine (sim_wide (k := k) (g := g) (x := .step l r p) c₁ nm hid off (fun v q m => ⟨.inr ⟨_, List.mem_cons_self, by simp [go], ⟨y, hy, rfl, yp ▸ up⟩, at' v q m⟩, mark v q m⟩)
      z lg (s, s', μ) rfl _ (fun b => heed g z y.1 r p (List.lookup · []) [] b.1 fun u => F' (u.1, u.2, b.2.2)) ?_).trans
      (avg_mono _ fun T => (rr_sample ..).trans_le (avg_mono _ fun v => avg_le_avg fun u m => ?_))
    · rintro v _ t lg₁ ⟨rfl, c₂, e₂, w₂⟩
      refine heed_le (fun _ _ => rfl) fun u m => fin u.1 lg₁ (leaves_fixed _ (reply_kept ..) u m) c₂ e₂ fun e' q => ?_
      obtain rfl : z.s.runs.length = e' := Sum.inr.inj (go.symm.trans q)
      obtain ⟨b, hb, b1, b2⟩ := leaves_fixed _ (enter v) u m
      exact ⟨b, hb, b1.trans (seat.trans yp.symm), b2 ▸ w₂⟩
    · obtain ⟨b, hb, -⟩ := leaves_fixed _ (enter v) u m
      exact (if_pos (List.getElem?_eq_some_iff.1 hb).1).ge
  · have go : goesOn z y.1 r p = .inl y.1 := if_neg went
    have idle (v v') := reply_idle (c := y.1) r { p with named := (List.lookup · []) } (List.getD [] · 0) v v' went
    have same (v H) : heed g z y.1 r p (List.lookup · []) [] v H = heed g z y.1 r p (List.lookup · []) [] 0 H := by unfold heed; rw [(idle v 0).1]
    erw [rl_safely]
    simp only [same, avg_const]
    unfold heed
    rw [avg_comm, avg_comm μ]
    refine avg_le_avg fun u m => ?_
    have st := leaves_fixed _ (idle 0 0).2 u m
    simp only [st, lt_irrefl, if_false]
    refine le_of_eq_of_le (rl_safely k g (.wide c) (u.2, s, lg) fun b => F (u.1, u.2, b.2.2)).symm
      (wide_both (k := k) (g := g) (x := .step l r p) c₁ nm hid off mark u.2 lg (s, s', μ) rfl _ _ ?_)
    rintro v _ t lg₁ ⟨rfl, c₂, -, e₂⟩
    exact fin u.1 lg₁ (leaves_fixed _ (reply_kept ..) u m) c₂ e₂ fun e' q => by rw [go] at q; cases q
end MoulinHelped.Adaptive.OnBytes.Linking.Place
