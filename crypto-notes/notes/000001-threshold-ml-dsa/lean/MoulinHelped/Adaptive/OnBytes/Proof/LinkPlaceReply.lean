-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceReply`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceStep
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
open scoped ENNReal
open MoulinHelped.Adaptive.OnBytes.Fast.Link
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : Stand G}

theorem goal_later (h : l.runBelow = .inl e) (n1 : l.n ≠ 1) (n2 : l.n ≠ 2) (w : l.wide = none) : Goal k g (.step l r p) :=
  fun W z s s' μ lg i c F F' _ hF => by
  have nt (y) : Alike W (W.note z s (.step l r p) y) ∧ (W.note z s (.step l r p) y).seeded = W.seeded := by
    simp [Watch.note, shortOf, sentOf, h, n1, n2, w, Alike]
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [step_eq h w, n1, n2, false_and, decide_false, List.filter_false, List.mapM_nil, LawfulMonad.pure_bind, if_false,
    Bool.false_eq_true, rr_reply, rl_reply, avg_pure, fixed_pure, filledAt_later n1, w, Option.isSome_none]
  refine heed_le (fun _ _ => rfl) fun y m => ?_
  have kz := leaves_fixed _ (reply_kept ..) y m
  exact hF y.1 y.2 (s, s', μ) lg (i.still (nt _).1 (nt _).2 kz) (c.still (nt _).1 kz)
theorem rr_samples (q : PMF β) (L : List ι) : ∀ (L' : List γ), L.length = L'.length → ∀ σ F,
    rr k g x (L.mapM fun _ => sample q) σ F = avg (fixed g (L'.mapM fun _ => sample q : Mc _)) fun d => F (d, σ) := by
  induction L with
  | nil => intro L' e σ F; obtain rfl := List.length_eq_zero_iff.1 e.symm; exact (rr_pure ..).trans (avg_pure _ fun d => F (d, σ)).symm
  | cons a L ih =>
    rintro (_ | ⟨b, L'⟩) e σ F
    · cases e
    simp only [List.mapM_cons, rr_bind, rr_sample, rr_pure, ih L' (by simpa using e), fixed_bind, fixed_sample, fixed_pure, avg_bind', avg_pure]
theorem goal_second (h : l.runBelow = .inl e) (n2 : l.n = 2) : Goal k g (.step l r p) := fun W z s s' μ lg i c F F' h0 hF => by
  by_cases ok : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => ok ⟨(places_early h _ _).1 q.1, q.2⟩
  obtain ⟨pl, st⟩ := ok
  obtain ⟨-, sec, stand, -⟩ := pl.1 e h
  obtain ⟨⟨⟨y, hy, rfl, h1, h2, h3, -, h5⟩, -⟩, new, nu⟩ := sec n2
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, wait, -, -, -, len, hear, -, -, -, wd, -⟩ := st
  have nw : l.wide = none := Option.not_isSome_iff_eq_none.1 fun q => by have := (wd.1 q).1; omega
  simp only at h1 h2 h3 h5
  let W₂ : Watch G := { W with seconds := (y.1, l) :: W.seconds }
  have nt (v) : Alike W₂ (W.note z s (.step l r p) v) ∧ (W.note z s (.step l r p) v).seeded = W₂.seeded := by
    simp [Watch.note, shortOf, sentOf, h, n2, nw, Alike, W₂]
  have lk {e' l'} (q : W.seconds.lookup e' = some l') : ((y.1, l) :: W.seconds).lookup e' = some l' := by
    have : (e' == y.1) = false := by simpa using fun w => by simp [w, new] at q
    simp [List.lookup_cons, this, q]
  have more {E q} : Diths E W.seconds q → Diths E ((y.1, l) :: W.seconds) q := fun ⟨e', l', w, u⟩ => ⟨e', l', lk w, u⟩
  have c' : CoreAt W₂ z.fallen s (s, s', μ) := Core.mono c (fun _ _ o => o) (fun _ _ => .inl) (fun _ => Or.imp_left (Or.imp_left (Or.imp_right (Or.imp_left more))))
    (fun _ => Or.imp_left more) labels_owners (unowned i.seals)
  have us := c.used
  have seed {n c : ℕ} (m : l.seeds[n]? = some c) := seed_name i hy (h5 ▸ m)
  have off {n c : ℕ} (m : l.seeds[n]? = some c) : c ∉ s.disclosed.map (·.1) ∧ (∀ q : Place, q.1 = 2 → q.2.1 = c → ¬ Pts s W.firsts q) ∧
      ∀ q : Place, q.1 = 2 → q.2.1 = c → s.fixed.lookup q = none := by
    have other {y'} (hy' : y' ∈ W.firsts) (m' : c ∈ y'.2.2.seeds) : y'.1 = y.1 :=
      by_contra fun ne => (i.seeds y hy).2.2 y' hy' ne (h5 ▸ List.mem_of_getElem? m) m'
    have np (q : Place) (two : q.1 = 2) (cl : q.2.1 = c) : ¬ Pts s W.firsts q := fun ⟨y', hy', j, m', _, _, _, _, _, w⟩ =>
      (i.range y' hy' j m').2.2 c (seed m).1 (cl ▸ (pt_two w two).2.1)
    have mine : c ∈ y.2.2.seeds := h5 ▸ List.mem_of_getElem? m
    refine ⟨fun q => ?_, np, fun q two cl => Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
    · obtain w | ⟨y', hy', ⟨j, m', w⟩ | ⟨m', w⟩⟩ := i.shown _ q
      · exact i.quiet y hy (h1 ▸ stand) c mine w
      · exact (i.range y' hy' j m').2.2 _ (seed m).1 w
      · rw [other hy' m', new, ha] at w
        obtain w | ⟨_, w, u⟩ := w
        · cases w
        · cases w; simp [u] at wait
    · rcases us q w with (((u | u) | ⟨_, u⟩) | ⟨_, u⟩) | u | ⟨_, u⟩
      · exact np q two cl u
      rotate_left
      · exact u.not_two two
      · exact absurd (u.kind.1.symm.trans two) (by decide)
      · exact u.1 two
      · exact absurd ((c'.shift q _ u).1.1.symm.trans two) (by decide)
      revert u
      rintro (⟨e', l', w₀, -, n', c', m', j, -, rfl⟩ | ⟨w', mw, hw⟩)
      swap; · exact (i.wides w' mw).2.2.1 y hy (hw.inner.2.2.1 ▸ cl ▸ mine)
      obtain ⟨⟨y', hy', rfl, -, -, -, b4⟩, -⟩ := i.dith _ _ w₀
      obtain rfl : c' = c := cl
      rw [other hy' (b4.symm ▸ List.mem_of_getElem? m'), new] at w₀; cases w₀
  have loop := Sim.mapM (k := k) (g := g) (x := .step l r p) (f := fun y : ℕ × ℕ => safely (.dither y.1 (l.dither y.2) l.task.roundingRow))
    (f' := fun _ => sample (dithLaw l)) l.seeds.zipIdx (fun d t => CoreAt W₂ z.fallen s t ∧ Grow s t.1 ∧
      (∀ q : Place, q.1 = 2 → q.2.1 ∉ d.map (·.1.1) → t.1.fixed.lookup q = s.fixed.lookup q) ∧ ∀ w ∈ d, w.2.1 = w.2.2 ∧
        ∀ q ∈ (Disclosure.dither (l.dither w.1.2) l.task.roundingRow w.2.1).points w.1.1, t.1.fixed.lookup q.1 = some q.2)
    fun d u rest eq => Sim.of fun t ⟨c₁, g₁, a₁, b₁⟩ => by
      have m : l.seeds[u.2]? = some u.1 := List.mem_zipIdx_iff_getElem?.1 (by simp [← eq])
      have nd : (d.map (·.1.1) ++ u.1 :: rest.map (·.1)).Nodup := by
        have := congrArg (List.map (·.1)) eq
        simp only [List.map_append, List.map_map, List.map_cons, List.zipIdx_map_fst] at this
        exact this ▸ h5 ▸ (i.seeds y hy).1
      have fresh : u.1 ∉ d.map (·.1.1) := fun w => List.disjoint_of_nodup_append nd w (by simp)
      refine (sim_dith (O := Owners z.fallen s W.firsts (padsOf W₂ z.fallen s)) (K := keysOf W₂) (U := fun x => ((Pts s W.firsts x ∨ Samp W₂ x) ∨ ∃ e, POwns ∅ s (W₂.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W₂.seals x q)
        (D := Pend z.fallen W₂) c₁ (by rw [g₁.1]; exact (seed m).2) (by rw [g₁.1]; exact (off m).1)
        (fun q two cl => (a₁ q two (cl ▸ fresh)).trans ((off m).2.2 q two cl)) fun v q w => ?_).mono (fun _ h => h)
        fun v v' t₁ ⟨e₁, c₂, f₂, w₂⟩ => ⟨c₂, g₁.trans (f₂ ▸ grow_snoc ..), fun q two n => ?_, fun w hw => ?_⟩
      · obtain ⟨o, mo, rfl⟩ := List.mem_map.1 w
        obtain ⟨b1, b2, -, j, rfl, lt⟩ := dith_point mo
        have (E : Finset (Party G)) (q : l.party ∉ E) : Diths E ((y.1, l) :: W.seconds) _ := ⟨y.1, l, by simp, q, u.2, u.1, m, j, lt, rfl⟩
        exact ⟨.inl (this _ stand), .inl (.inl (.inr (.inl (this ∅ (notMem_empty _))))), fun e' o => o.elim (fun ⟨y', hy', j', m', _, d', _, w'⟩ =>
          (off m).2.1 _ rfl rfl ⟨y', hy', j', m', _, _, _, _, d', w'⟩) fun o => o.not_two rfl⟩
      · simp only [List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil, List.mem_singleton] at n
        rw [f₂, lookup_add fun w => ?_, a₁ q two n.1]
        obtain ⟨o, mo, rfl⟩ := List.mem_map.1 w
        exact n.2 (dith_point mo).2.1
      · rcases List.mem_append.1 hw with hw | hw
        · exact ⟨(b₁ w hw).1, fun q mq => (f₂ ▸ grow_snoc t.1 _).2 _ _ ((b₁ w hw).2 q mq)⟩
        · rw [List.mem_singleton.1 hw]; exact ⟨e₁, w₂⟩
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [step_eq h nw, nw, Option.isSome_none, n2, show ¬ (2 = 1) by decide, false_and, decide_false, List.filter_false, List.mapM_nil,
    LawfulMonad.pure_bind, if_false, if_true, not_true, and_false, Bool.false_eq_true, not_false_eq_true, and_true, rr_reply, avg_pure,
    filledAt_later (show l.n ≠ 1 by omega), rl_bind, rl_reply]
  refine (loop z lg (s, s', μ) ⟨c', .refl _, fun _ _ _ => rfl, by simp⟩ _
    (fun b => heed g z y.1 r p (List.lookup · []) b.1 0 fun v => F' (v.1, v.2, b.2.2)) ?_).trans_eq
    (congrArg _ (funext fun T => rr_samples _ _ l.seeds (by simp) _ _))
  rintro _ _ t lg₁ ⟨d, eq, rfl, rfl, c₁, g₁, -, b₁⟩
  rw [← List.map_congr_left fun w hw => (b₁ w hw).1]
  dsimp only
  refine heed_le (fun _ _ => rfl) fun v m => ?_
  have kz := leaves_fixed _ (reply_kept ..) v m
  obtain ⟨a', ha', -, q⟩ := leaves_fixed _ (reply_runs ha ..) v m
  replace q := (if_pos (hear n2.le)).mp q
  have ps : t.1.pairs = s.pairs := by rw [g₁.1]
  have ns : t.1.names = s.names := by rw [g₁.1]
  have i₁ := i.pass (W' := W) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz.1 kz.2 (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₁.2 (by rw [g₁.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) (fun c m => .inl (by rwa [g₁.1] at m)) ⟨by rw [g₁.1], by rw [g₁.1]⟩
  refine hF v.1 v.2 t lg₁ (Inv.still (W := W₂) ?_ (nt _).1 (nt _).2 (.refl _)) (kz.fallen ▸ CoreAt.pass c₁ (Stable.of_eq ps ns) ⟨.of_eq ps, .of_eq ps⟩ (.of_eq ps) (.of_eq ps) (nt _).1)
  refine ⟨i₁.seated, i₁.counted, i₁.seeded, i₁.pairs, i₁.range, i₁.seeds, fun c m => ?_, i₁.named, ?_, i₁.owned, i₁.sub, i₁.quiet, i₁.pads, i₁.lates, i₁.seals, i₁.ties, i₁.powned, i₁.sealed, i₁.wides⟩
  · refine (i₁.shown c m).imp_right fun ⟨y', hy', w⟩ => ⟨y', hy', w.imp_right (And.imp_right (Or.imp_left fun w => ?_))⟩
    obtain ⟨l', w⟩ := Option.isSome_iff_exists.1 w
    show (((y.1, l) :: W.seconds).lookup _).isSome
    rw [lk w]; rfl
  · intro e' l' w
    replace w : ((y.1, l) :: W.seconds).lookup e' = some l' := w
    by_cases ee : e' = y.1
    swap
    · have : (e' == y.1) = false := by simpa using ee
      exact i₁.dith e' l' (by simpa only [List.lookup_cons, this] using w)
    subst ee
    obtain rfl : l = l' := by simpa using w
    refine ⟨⟨y, hy, rfl, h1, h2, h3, h5⟩, nu, a', by rw [ha']; simpa using get_set ha ha, by simp [q.2]; omega, fun n c m o mo => ?_⟩
    have at' : (d.map (·.1))[n]? = some (c, n) := by rw [eq, List.getElem?_zipIdx, m]; simp
    obtain ⟨w, hw, e₁⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ at')
    have := (b₁ w (List.mem_of_getElem? hw)).2 o
    rw [e₁] at this
    refine this ?_
    have : a'.own.2 n = w.2.1 := by
      simp only [q.1, ownAfter, show a.transcript.past.length = 1 by omega, if_true]; exact getD_of (by simp [hw])
    rwa [this] at mo
end MoulinHelped.Adaptive.OnBytes.Linking.Place
