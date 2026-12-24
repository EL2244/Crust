import MoulinHelped.Proof.Fast.LinkPlacePad
import MoulinHelped.Proof.LinkPlaceEasy
open MoulinMajority MoulinHelped.Linking.Place
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure leaves_map)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {W : Watch G} {z : GameState G}

def padLaw (l : Link G) (T : Tabs G) : PMF (Tabs G) :=
  if T.lookup (padKey l) = none then (unif (Table G)).map fun a => (padKey l, a) :: T else PMF.pure T
theorem avg_padTabs (kp : l.party ∈ l.task.signers) (T : Tabs G) (F : Tabs G × Vals → ℝ≥0∞) : avg (fixed g (padTabs l T)) F =
    avg (padLaw l T) fun T' => F (T', padOver l.party (l.task.signers \ G.corrupt) (fun i => (tab T' (padKey l) l.party i, tab T' (padKey l) i l.party)) .online) := by
  rw [padTabs, if_neg (not_not.2 kp), padLaw, fixed_map, avg_map]
  split_ifs
  · rw [fixed_map, fixed_sample]; rfl
  · rfl
theorem padsOk_cons (i : Place.Inv W z s) (pl : W.Pads s l) (kp : l.party ∈ l.task.signers) : PadsOk s W.firsts (l :: W.pads.map (·.1)) := by
  obtain ⟨-, -, len, -, h⟩ := pl kp
  have tw (l') (m : l' ∈ l :: W.pads.map (·.1)) : Twins s l l' := fun j mj => (h j mj).2.2 l' m
  refine ⟨List.forall_mem_cons.2 ⟨len, i.pads.len⟩, List.forall_mem_cons.2 ⟨fun j mj => ⟨(h j mj).1, (h j mj).2.1.1⟩, i.pads.hid⟩,
    List.forall_mem_cons.2 ⟨tw, fun a m => List.forall_mem_cons.2 ⟨(tw a (List.mem_cons_of_mem _ m)).symm, i.pads.twins a m⟩⟩, i.pads.real⟩
theorem pad_le {μ lg} (i : Place.Inv W z s) (c : CoreAt W s (s, s', μ)) (A : Vals → GameState G → X (Response G × GameState G)) (q : Vals → Low G (Response G))
    (hl : ∀ v σ F, rl k g (q v) σ F = avg (fixed (go g) (A v σ.1)) fun r => F (r.1, r.2, σ.2))
    (hr : ∀ v σ F, rr k g x (q v) σ F = avg (fixed g (padTabs l σ.2.2)) fun y =>
      avg (fixed (go g) (A (y.2 + v) σ.1)) fun r => F (r.1, r.2, σ.2.1, y.1))
    (world : ∀ v z, Leaves (fun r => r.2.1 = z.1) (A v z)) (pl : W.Pads s l) {W' : Response G → Watch G} {d : Transcript G}
    (nt : ∀ y, (W' y).firsts = W.firsts ∧ (W' y).seconds = W.seconds ∧ (W' y).seeded = W.seeded ∧
      (W' y).seals = W.seals ∧ (W' y).pads = if l.party ∈ l.task.signers then (l, d) :: W.pads else W.pads)
    (F : Response G × GameState G × HiddenStore G × Log → ℝ≥0∞) (F' : Response G × GameState G × HiddenStore G × Tabs G → ℝ≥0∞)
    (hF : ∀ y z₁ t₁ lg₁, Place.Inv (W' y) z₁ t₁.1 → CoreAt (W' y) t₁.1 t₁ → F (y, z₁, t₁.1, lg₁) ≤ avg t₁.2.2 fun T => F' (y, z₁, t₁.2.1, T)) :
    rl k g (l.pads false >>= q) (z, s, lg) F ≤ avg μ fun T => rr k g x (l.pads true >>= q) (z, s', T) F' := by
  have kept (v) (r) (m : r ∈ (fixed (go g) (A v z)).support) : Kept' z r.2 := .of_eq (by rw [leaves_fixed _ (world v z) r m])
  by_cases kp : l.party ∈ l.task.signers
  swap
  · simp only [pads_eq, kp, false_and, decide_false, List.filter_false, List.mapM_nil, map_pure, List.sum_nil, LawfulMonad.pure_bind, hl, hr,
      padTabs, not_false_eq_true, if_true, fixed_pure, avg_pure, add_zero]
    rw [avg_comm]
    refine avg_le_avg fun r m => ?_
    obtain ⟨a, b, e, sl, pd⟩ := nt r.1
    rw [if_neg kp] at pd
    exact hF _ _ (s, s', μ) lg (i.still a b e ⟨pd, sl⟩ (kept _ r m)) (c.pass (.of_eq rfl rfl) a b ⟨.of_eq rfl, .of_eq rfl⟩ ⟨pd, sl⟩)
  have po := padsOk_cons i pl kp
  obtain ⟨-, hon, -, seen, sl⟩ := pl kp
  have so : SealsOk s W.firsts (l :: W.pads.map (·.1)) W.seals := fun l' m => let ⟨a, b, c, d⟩ := i.seals l' m
    ⟨a, b, List.forall_mem_cons.2 ⟨fun j mj => ((sl j mj).2.1.2 l' m).symm, c⟩, d⟩
  have here : l ∈ l :: W.pads.map (·.1) := List.mem_cons_self
  have c₀ : Core (Seals s W.seals) (padKey l :: keysOf W) (Owners s W.firsts (padsOf W s)) (Used s W.firsts (Diths W.seconds) (padsOf W s)) (Diths W.seconds)
      (s, s', μ.bind (padLaw l)) := by
    by_cases u : padKey l ∈ keysOf W
    · rw [show μ.bind (padLaw l) = μ from (bind_congr_on fun T m => if_neg fun w => by simpa [w] using (c.keys T m _).2 u).trans (PMF.bind_pure μ)]
      exact c.rekey fun J => ⟨List.mem_cons_of_mem _, fun w => (List.mem_cons.1 w).elim (· ▸ u) id⟩
    · rw [show μ.bind (padLaw l) = grown μ (padKey l) from
        bind_congr_on fun T m => if_pos (Option.not_isSome_iff_eq_none.1 fun w => u ((c.keys T m _).1 w))]
      refine Core.grown c u fun o e' w b => (u ?_).elim
      rcases w with ⟨y, hy, _, _, _, _, b1, _⟩ | ⟨l', m, j, -, h, -, rfl⟩
      · exact List.mem_append_left _ (b ▸ b1 ▸ List.mem_map_of_mem hy)
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
        exact List.mem_append_right _ (List.mem_map.2 ⟨y, my, b⟩)
  let P := POwns s (l :: W.pads.map (·.1))
  have up {o e} (w : padsOf W s o e) : P o e := let ⟨l', m, w⟩ := w; ⟨l', List.mem_cons_of_mem _ m, w⟩
  have c₁ := c₀.mono (O' := Owners s W.firsts P) (U' := Used s W.firsts (Diths W.seconds) P) (fun _ _ => Or.imp_right up) (fun o e' u => by
      rcases u with u | ⟨l', m, j, mj, h, rfl, rfl⟩
      · exact .inl (.inl u)
      refine (Option.eq_none_or_eq_some _).symm.imp_left fun ⟨v, w⟩ => ?_
      rcases (c.used _ (by rw [w]; rfl)).resolve_right fun ⟨_, o⟩ => so.pad o ⟨l', m, j, mj, h, rfl, rfl⟩ with
        (⟨y, hy, j', -, a, b, u, f, -, w'⟩ | ⟨_, _, -, _, _, -, _, -, w'⟩) | ⟨_, l₂, m₂, j₂, mj₂, h₂, w', rfl⟩
      · exact (po.off m mj hy w').elim
      · exact absurd (congrArg (·.1) w') (by show (1 : Fin 3) ≠ 2; decide)
      · exact .inr ⟨l₂, m₂, j₂, mj₂, h₂, w', (po.iff m mj (List.mem_cons_of_mem _ m₂) mj₂).1 w'⟩)
    (fun _ => Or.imp_right fun ⟨e, w⟩ => ⟨e, up w⟩) (fun _ w => w) (unowned so)
  have sc : PScene s (padKey l :: keysOf W) (Owners s W.firsts P) (Used s W.firsts (Diths W.seconds) P) l := by
    refine ⟨List.mem_cons_self, fun j mj h => ⟨.inr ⟨l, here, j, mj, h, rfl, rfl⟩, ?_, ?_, .inr ⟨_, l, here, j, mj, h, rfl, rfl⟩⟩,
      fun j mj => (po.hid l here j mj).1, seen⟩
    · rintro o (⟨y, hy, _, _, _, _, b, _⟩ | ⟨l₂, m₂, j₂, mj₂, h₂, rfl, w⟩)
      exacts [(po.key hy b).elim, ((po.iff here mj m₂ mj₂).2 w).symm]
    · rintro e (⟨y, hy, _, _, _, _, _, w⟩ | ⟨l₂, m₂, j₂, mj₂, h₂, w, rfl⟩)
      exacts [(po.off here mj hy w).elim, ((po.iff here mj m₂ mj₂).1 w).symm]
  have loop := sim_pads (k := k) (g := g) (x := x) (S := Seals s W.seals) (D := Diths W.seconds) sc ((l.task.signers.erase l.party).sort (· ≤ ·))
    (fun j m => (mem_sort _).1 m) (Grow.refl s)
  simp only [pads_eq, kp, true_and, Bool.false_eq_true, not_false_eq_true, true_or, decide_true, List.filter_true, not_true, false_or,
    rl_bind, rr_bind, rl_map, rr_map, hl, hr, avg_padTabs kp]
  obtain ⟨ν, hν⟩ := local_pads (k := k) (g := g) (x := x) (l := l) (((l.task.signers.erase l.party).sort (· ≤ ·)).filter (· ∈ G.corrupt)) s'
  refine (loop z lg (s, s', μ.bind (padLaw l)) ⟨c₁, .refl _⟩ _ (fun b => avg (fixed (go g) (A (padOver l.party (l.task.signers \ G.corrupt)
    (fun i => (tab b.2.2.2 (padKey l) l.party i, tab b.2.2.2 (padKey l) i l.party)) .online + b.1.sum) z)) fun r => F' (r.1, r.2, b.2.2)) ?_).trans_eq
    (by simp only [hν, avg_bind']; exact congrArg _ (funext fun T => avg_comm ..))
  rintro res res' t lg₁ ⟨⟨c₂, g₂⟩, all⟩
  dsimp only
  have eq (T) (m : T ∈ t.2.2.support) := (all T fun j mj h v has => by
    obtain ⟨v', e', hv⟩ := c₂.held _ _ _ (sc.own j mj h).1 has.1
    simp only [Prod.mk.injEq, Stated.draws.injEq] at e'
    exact (hv T m).trans e'.1.2.symm).trans (congrArg (· + res'.sum) (sum_signed (mem_sdiff.2 ⟨kp, hon⟩) T))
  refine ((avg_le_avg fun r m => ?_).trans_eq (avg_comm ..)).trans (avg_le_avg fun T m => by rw [← eq T m])
  have ps : t.1.pairs = s.pairs := by rw [g₂.1]
  have ns : t.1.names = s.names := by rw [g₂.1]
  obtain ⟨f1, f2, f3, f5, f4⟩ := nt r.1
  rw [if_pos kp] at f4
  have i₁ := i.pass (W' := W) rfl rfl ⟨rfl, rfl⟩ (kept _ r m) (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2 (by rw [g₂.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) fun c m => .inl (by rwa [g₂.1] at m)
  refine hF r.1 r.2 t lg₁ ⟨i₁.seated, i₁.counted, f3 ▸ i₁.seeded, f1 ▸ i₁.pairs, f1 ▸ f3 ▸ i₁.range, f1 ▸ f3 ▸ i₁.seeds,
    f1 ▸ f2 ▸ i₁.shown, f1 ▸ i₁.named, f1 ▸ f2 ▸ i₁.dith, by rw [f1, f4]; exact (PStable.of_eq ps).ok po, f1 ▸ i₁.lates,
    by rw [f1, f4, f5]; exact (SStable.of_eq ps).ok so⟩ ?_
  unfold CoreAt keysOf Owners Used padsOf
  rw [f1, f2, f4, f5, (Stable.of_eq ps ns).owns, (Stable.of_eq ps ns).pts, (PStable.of_eq ps).owns, (SStable.of_eq ps).seals]
  exact c₂.rekey fun J => by simp only [keysOf, List.mem_cons, List.mem_append, List.map_cons]; tauto
theorem goal_brief (l : Link G) (c ts msg) : Goal k g (.fastSign l c ts msg) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases fine : W.Places z s (.fastSign l c ts msg) .quiet ∧ W.Steps z (.fastSign l c ts msg)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fine
  obtain ⟨pl, a, ha, -⟩ := fine
  refine pad_le i co (fun v => (StepCall.fastSign c ts msg v).answer) (fun v => bare (.fastSign c ts msg v)) (fun v => rl_bare k g (.fastSign ..))
    (fun v σ F => ?_) (fun v z => leaves_map _ fun _ => rfl) pl (W' := W.note z s (.fastSign l c ts msg))
    (d := ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩) (fun y => ⟨rfl, rfl, rfl, rfl, ?_⟩) F F' hF
  · unfold rr bare; erw [serve_one]
    simp only [filled, shortOf, Option.elim, fixed_bind, fixed_map, fixed_onOra, avg_bind', avg_map]
  · split_ifs with kp <;> simp [Watch.note, shortOf, nextDg, Option.mem_def.1 ha, Option.filter, kp]
theorem goal_onward {r p e} (h : l.runBelow = .inr e) (sh : l.fast = true) : Goal k g (.step l r p) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases fine : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fine
  obtain ⟨pl, st⟩ := fine
  simp only [Watch.Steps, h, Sum.elim_inr, sh, if_true] at st
  obtain ⟨-, a, ha, -⟩ := st
  have so : shortOf (.step l r p) = some (l, e, r) := by simp [shortOf, h, sh]
  have an (b : Bool) : @Eq (Low G (Response G)) (Vault.answer b (.step l r p)) (l.pads b >>= fun v => bare (.fastNext e r (v + l.extra))) := by
    simp only [Vault.answer, h, sh, Sum.elim_inr, if_true]
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  rw [an, an]
  refine pad_le i co (fun v => (StepCall.fastNext e r (v + l.extra)).answer) (fun v => bare (.fastNext e r (v + l.extra))) (fun v => rl_bare k g (.fastNext ..))
    (fun v σ F => ?_) (fun v z => leaves_map _ fun _ => rfl) (pl.2 (by rw [h]; rfl) sh) (W' := W.note z s (.step l r p))
    (d := ⟨a.transcript.task, r :: a.transcript.past⟩) (fun y => ?_) F F' hF
  · unfold rr bare; erw [serve_one]
    simp only [filled, so, Option.elim, fixed_bind, fixed_map, fixed_onOra, avg_bind', avg_map]
    exact congrArg _ (funext fun y => by rw [add_assoc])
  · split_ifs with kp <;> simp [Watch.note, so, h, nextDg, Option.mem_def.1 ha, Option.filter, kp]
end MoulinHelped.Fast.Link
