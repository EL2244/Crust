import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlacePad
/-! # The pads of a step of four rounds may come from a table that is drawn at the first step that sends -/
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Place
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure leaves_map leaves_bind)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {W : Watch G} {z : Stand G}

theorem fast_holds [Bad] (c : ℕ) (v : Vals) (p : PostCommit G Unit) : ∀ s : State G, Leaves (fun r => Holds s r.2) (State.fastSettle bared c v p s) := by
  induction p with
  | done => exact fun s => Holds.of_eq rfl
  | fail => exact fun s => Holds.of_eq rfl
  | send m f ih =>
    intro s
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact Holds.of_eq rfl
    | some a =>
      have set (v : Vals) (s₁ : State G) (e : s₁.runs = s.runs) (s₂ : State G) (e' : s₂.runs = s₁.runs.set c { a with log := (m, { sum := v }) :: a.log }) :
          Holds s s₂ := Holds.set (a' := { a with log := (m, { sum := v }) :: a.log }) ha (by rw [e', e]) rfl rfl
      refine set _ _ ?_ _ rfl
      split_ifs <;> rfl
  | ask y f ih =>
    intro s
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => exact Holds.of_eq rfl
    | some a => exact leaves_bind (serve_runs s a y) fun r e => leaves_weaken (ih r.1 r.2) fun _ u => (Holds.of_eq e).trans u
theorem fast_stays (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (v : Vals) (z : Stand G) : Leaves (fun r => Stays z r.2) (fastStep c y v z) := by
  letI := Bad.of z.fallen
  rcases y with ⟨ts, msg⟩ | r
  · refine leaves_map' (P := fun y => Holds z.s y.2) ?_ fun _ u => ⟨.late rfl u, rfl⟩
    cases ha : z.s.runs[c]? with
    | none => simp only [State.openFour, ha]; exact Holds.of_eq rfl
    | some a =>
      rcases q : a.result with _ | _ | pool <;> simp only [State.openFour, ha, q]
      · exact Holds.of_eq rfl
      · exact Holds.of_eq rfl
      split_ifs
      · exact leaves_map' (fast_holds _ _ _ _) fun _ u => Holds.trans (Holds.set ha (List.prefix_append ..) (by rfl) (by rfl)) u
      · exact Holds.of_eq rfl
  · refine leaves_map' (P := fun y => Holds z.s y.2) ?_ fun _ u => ⟨.late rfl u, rfl⟩
    cases ha : z.s.runs[c]? with
    | none => simp only [State.answer, ha]; exact Holds.of_eq rfl
    | some a =>
      rcases q : z.s.fast.waits.lookup c with _ | f <;> simp only [State.answer, ha, q]
      · exact Holds.of_eq rfl
      · exact leaves_weaken (fast_holds _ _ _ _) fun _ u => Holds.trans (Holds.set ha List.prefix_rfl (by rfl) (by rfl)) u

def padLaw (l : Link G) (T : Tabs G) : PMF (Tabs G) :=
  if T.lookup (padKey l) = none then (unif (Table G)).map fun a => (padKey l, a) :: T else PMF.pure T
theorem avg_padTabs {Fl} (kp : l.party ∈ l.task.signers) (T : Tabs G) (F : Tabs G × Vals → ℝ≥0∞) : avg (fixed g (padTabs Fl l T)) F =
    avg (padLaw l T) fun T' => F (T', padOver l.party (l.task.signers \ Fl) (fun i => (tab T' (padKey l) l.party i, tab T' (padKey l) i l.party)) .online) := by
  rw [padTabs, if_neg (not_not.2 kp), padLaw, fixed_map, avg_map]
  split_ifs
  · rw [fixed_map, fixed_sample]; rfl
  · rfl
theorem padsOk_cons (i : Place.Inv W z s) (pl : W.Pads z s l) (kp : l.party ∈ l.task.signers) : PadsOk z.fallen s W.firsts (l :: W.pads.map (·.1)) := by
  obtain ⟨-, hon, -, ⟨len, -⟩, seen, h⟩ := pl kp
  have tw (l') (m : l' ∈ l :: W.pads.map (·.1)) (lf : l'.party ∉ z.fallen) : Twins z.fallen s l l' := fun j mj => (h j mj).2.2 l' m lf
  refine ⟨List.forall_mem_cons.2 ⟨len, i.pads.len⟩, List.forall_mem_cons.2 ⟨fun _ j mj => ⟨(h j mj).1, (h j mj).2.1.1⟩, i.pads.hid⟩,
    List.forall_mem_cons.2 ⟨fun _ => tw, fun a m af => List.forall_mem_cons.2 ⟨fun _ => (tw a (List.mem_cons_of_mem _ m) af).symm, i.pads.twins a m af⟩⟩,
    i.pads.real, List.forall_mem_cons.2 ⟨fun j mj => ?_, i.pads.range⟩⟩
  obtain ⟨e, q⟩ : ∃ e, pairOf s l j = some e := by
    by_cases c : j ∈ z.fallen
    · exact let ⟨e, q, _⟩ := seen j (mem_inter.2 ⟨mem_of_mem_erase mj, c⟩); ⟨e, q⟩
    · exact let ⟨_, q, _⟩ := (h j (mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨mem_of_mem_erase mj, c⟩⟩)).1; ⟨_, q⟩
  exact (List.getElem?_eq_some_iff.1 q).1
theorem mates_all {Fl} {j} (m : j ∈ mates Fl l) : j ∈ mates ∅ l := by simp only [mates, mem_erase, mem_sdiff] at m ⊢; exact ⟨m.1, m.2.1, notMem_empty _⟩
/-- A step that sends under each pad. -/
theorem pad_le (hG : G.Ok) {μ lg} (i : Place.Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) (r : Vals → Response G × Stand G) (q : Vals → Low G (Response G))
    (hl : ∀ v σ F, rl k g (q v) (z, σ) F = F ((r v).1, (r v).2, σ))
    (hr : ∀ v s' T F, rr k g x (q v) (z, s', T) F = avg (fixed g (padTabs z.fallen l T)) fun u => F ((r (u.2 + v)).1, (r (u.2 + v)).2, s', u.1))
    (kept : ∀ v, Stays z (r v).2) (pl : W.Pads z s l) {W' : Response G → Watch G} {d : Transcript G}
    (tie : d = ⟨l.task, l.past⟩ ∧ (l.party ∈ l.task.signers → ∀ y ∈ W.pads, y.2 = d → padKey y.1 = padKey l))
    (nt : ∀ v, let V := W' (r v).1; V.firsts = W.firsts ∧ V.seconds = W.seconds ∧ V.wides = W.wides ∧ V.out = W.out ∧ V.seeded = W.seeded ∧
      V.seals = W.seals ∧ V.pads = if l.party ∈ l.task.signers then (l, d) :: W.pads else W.pads)
    (F : Response G × Stand G × HiddenStore G × Log → ℝ≥0∞) (F' : Response G × Stand G × HiddenStore G × Tabs G → ℝ≥0∞)
    (hF : ∀ y z₁ t₁ lg₁, Place.Inv (W' y) z₁ t₁.1 → CoreAt (W' y) z₁.fallen t₁.1 t₁ → F (y, z₁, t₁.1, lg₁) ≤ avg t₁.2.2 fun T => F' (y, z₁, t₁.2.1, T)) :
    rl k g (l.pads false >>= q) (z, s, lg) F ≤ avg μ fun T => rr k g x (l.pads true >>= q) (z, s', T) F' := by
  by_cases kp : l.party ∈ l.task.signers
  swap
  · simp only [pads_eq, kp, false_and, decide_false, List.filter_false, List.mapM_nil, map_pure, List.sum_nil, LawfulMonad.pure_bind, hl, hr,
      padTabs, not_false_eq_true, if_true, fixed_pure, avg_pure, add_zero]
    obtain ⟨a, b, e, o, sd, sl, pd⟩ := nt 0
    rw [if_neg kp] at pd
    exact hF _ _ (s, s', μ) lg (i.still ⟨a, b, e, o, pd, sl⟩ sd (kept 0)) (c.still ⟨a, b, e, o, pd, sl⟩ (kept 0))
  have po := padsOk_cons i pl kp
  obtain ⟨ok, hon, fz, ⟨len, same, offc⟩, seen, sl⟩ := pl kp
  have mf : mates l.fallen l = mates z.fallen l := by rw [fz]
  have so : SealsOk z.fallen s W.firsts (l :: W.pads.map (·.1)) W.seals := fun l' m => let ⟨a, b, c, d⟩ := i.seals l' m
    ⟨a, b, List.forall_mem_cons.2 ⟨(offc l' m).symm, c⟩, d⟩
  have here : l ∈ l :: W.pads.map (·.1) := List.mem_cons_self
  have c₀ := (show Core _ _ (padKey l :: keysOf W) _ _ _ (s, s', μ.bind (padLaw l)) from by
    by_cases u : padKey l ∈ keysOf W
    · rw [show μ.bind (padLaw l) = μ from (bind_congr_on fun T m => if_neg fun w => by simpa [w] using (c.keys T m _).2 u).trans (PMF.bind_pure μ)]
      exact rekeyed c fun J => ⟨List.mem_cons_of_mem _, fun w => (List.mem_cons.1 w).elim (· ▸ u) id⟩
    · rw [show μ.bind (padLaw l) = grown μ (padKey l) from
        bind_congr_on fun T m => if_pos (Option.not_isSome_iff_eq_none.1 fun w => u ((c.keys T m _).1 w))]
      refine Core.grown c u fun o e' w b => (u ?_).elim
      rcases w with ⟨y, hy, _, _, _, _, b1, _⟩ | ⟨l', m, -, j, -, h, -, rfl⟩
      · exact List.mem_append_left _ (b ▸ b1 ▸ List.mem_map_of_mem hy)
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
        exact List.mem_append_right _ (List.mem_map.2 ⟨y, my, b⟩))
  let P := POwns z.fallen s (l :: W.pads.map (·.1))
  let U' (x : Place) : Prop := ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (l :: W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q
  have up {Fl o e} (w : POwns Fl s (W.pads.map (·.1)) o e) : POwns Fl s (l :: W.pads.map (·.1)) o e := let ⟨l', m, w⟩ := w; ⟨l', List.mem_cons_of_mem _ m, w⟩
  have c₁ := c₀.mono (O' := Place.Owners z.fallen s W.firsts P) (U' := U') (fun _ _ => Or.imp_right up) (fun o e' u => by
      rcases u with u | ⟨l', m, lf, j, mj, h, rfl, rfl⟩
      · exact .inl (.inl u)
      rcases List.mem_cons.1 m with rfl | m'
      swap; · exact .inl (.inr ⟨l', m', lf, j, mj, h, rfl, rfl⟩)
      refine (Option.eq_none_or_eq_some _).symm.imp_left fun ⟨v, w⟩ => ?_
      have mine : P (ppt s l' j h) (pent l' j h) := ⟨l', m, lf, j, mj, h, rfl, rfl⟩
      rcases c.used _ (by rw [w]; rfl) with (((⟨y, hy, j', -, a, b, u, f, -, w'⟩ | w') | ⟨_, l₂, m₂, -, j₂, mj₂, h₂, w', rfl⟩) | ⟨_, l₂, m₂, -, j₂, -, h₂, w', -⟩) | w' | ⟨_, w'⟩
      · exact (po.off m lf mj hy w').elim
      · rcases w' with w' | ⟨_, -, w'⟩ <;> exact (mine.not_two w'.inner.2.1).elim
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m₂
        obtain ⟨e1, e2, e3⟩ := enc_all len (congrArg (·.2.2.2) w')
        have tt := same y my e1.symm
        have in₂ := mem_sdiff.1 (mem_of_mem_erase mj₂); have in₁ := mem_sdiff.1 (mem_of_mem_erase mj)
        rw [tt] at e2 e3
        have st : y.1.party ∉ z.fallen ∧ j₂ ∉ z.fallen := by
          rcases ends_eq hG ok (Task.keepers_old _ kp) (Task.keepers_old _ in₁.1) (Task.keepers_old _ (tt ▸ (i.ties y my).1))
            (Task.keepers_old _ (tt ▸ in₂.1)) e2 e3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
          exacts [⟨lf, in₁.2⟩, ⟨in₁.2, lf⟩]
        have mj' : j₂ ∈ mates z.fallen y.1 := mem_erase.2 ⟨(mem_erase.1 mj₂).1, mem_sdiff.2 ⟨in₂.1, st.2⟩⟩
        exact .inr ⟨y.1, m₂, st.1, j₂, mj', h₂, w', (po.iff m lf mj (List.mem_cons_of_mem _ m₂) st.1 mj').1 w'⟩
      · exact ((sl j mj).2.1.2 l₂ m₂ (enc_all len (congrArg (·.2.2.2) w')).1).elim
      · exact ((labels_owners (W := W) (L := W.firsts) _ (.inl ⟨_, .inr mine⟩)).head w').elim
      · exact (so.pad w' mine).elim)
    (fun _ => Or.imp_left (Or.imp_right fun ⟨e, w⟩ => ⟨e, up w⟩)) (fun _ w => w) labels_owners (unowned so)
  have sc : PScene s (padKey l :: keysOf W) (Place.Owners z.fallen s W.firsts P) U' l := by
    refine ⟨List.mem_cons_self, fun j mj h => ?_, fun j mj => ?_, fz ▸ seen⟩ <;> rw [mf] at mj
    · refine ⟨.inr ⟨l, here, hon, j, mj, h, rfl, rfl⟩, ?_, ?_, .inl (.inr ⟨_, l, here, notMem_empty _, j, mates_all mj, h, rfl, rfl⟩)⟩
      · rintro o (⟨y, hy, _, _, _, _, b, _⟩ | ⟨l₂, m₂, f₂, j₂, mj₂, h₂, rfl, w⟩)
        exacts [(po.key hy b).elim, ((po.iff here hon mj m₂ f₂ mj₂).2 w).symm]
      · rintro e (⟨y, hy, _, _, _, _, _, w⟩ | ⟨l₂, m₂, f₂, j₂, mj₂, h₂, w, rfl⟩)
        exacts [(po.off here hon mj hy w).elim, ((po.iff here hon mj m₂ f₂ mj₂).1 w).symm]
    · obtain ⟨c', a, b⟩ := (sl j mj).1
      exact ⟨c', a, fun u => b (i.sub _ u)⟩
  have loop := sim_pads (k := k) (g := g) (x := x) (S := Seals z.fallen s W.seals) (Fl := z.fallen) (D := Pend z.fallen W) sc ⟨fz.symm, fz ▸ hon⟩
    ((l.task.signers.erase l.party).sort (· ≤ ·)) (fun j m => (mem_sort _).1 m) (Grow.refl s)
  simp only [pads_eq, kp, true_and, Bool.false_eq_true, not_false_eq_true, true_or, decide_true, List.filter_true, not_true, false_or,
    rl_bind, rr_bind, rl_map, rr_map]
  obtain ⟨ν, hν⟩ := aside_pads (k := k) (g := g) (x := x) (l := l) (((l.task.signers.erase l.party).sort (· ≤ ·)).filter (· ∈ l.fallen)) s'
  let pad (T : Tabs G) : Vals := padOver l.party (l.task.signers \ z.fallen) (fun i => (tab T (padKey l) l.party i, tab T (padKey l) i l.party)) .online
  refine (loop z lg (s, s', μ.bind (padLaw l)) ⟨c₁, .refl _⟩ _
    (fun b => F' ((r (pad b.2.2.2 + b.1.sum)).1, (r (pad b.2.2.2 + b.1.sum)).2, b.2.2)) ?_).trans_eq
    (by simp only [hν, avg_bind', hr, avg_padTabs kp]; exact congrArg _ (funext fun T => avg_comm ..))
  rintro res res' t lg₁ ⟨⟨c₂, g₂⟩, all, got⟩
  dsimp only
  have eq (T) (m : T ∈ t.2.2.support) := (all T fun j mj h v has => by
    obtain ⟨v', e', hv⟩ := c₂.held _ _ _ (sc.own j mj h).1 has.1
    simp only [Prod.mk.injEq, Stated.draws.injEq] at e'
    exact (hv T m).trans e'.1.2.symm).trans (congrArg (· + res'.sum) (sum_signed (mem_sdiff.2 ⟨kp, fz ▸ hon⟩) T))
  rw [fz] at eq
  rw [hl]
  refine le_trans ?_ (avg_le_avg fun T m => by rw [← eq T m])
  have ps : t.1.pairs = s.pairs := by rw [g₂.1]
  have ns : t.1.names = s.names := by rw [g₂.1]
  have sk : t.1.shownKems = s.shownKems := by rw [g₂.1]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := nt res.sum
  rw [if_pos kp] at f7
  have kz := kept res.sum
  have i₁ := i.pass (W' := W) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz.1 kz.2 (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2 (by rw [g₂.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) (fun c m => .inl (by rwa [g₂.1] at m)) ⟨by rw [g₂.1], sk⟩
  refine hF _ _ t lg₁ ⟨i₁.seated, i₁.counted, f5 ▸ i₁.seeded, f1 ▸ i₁.pairs, f1 ▸ f5 ▸ i₁.range, f1 ▸ f5 ▸ i₁.seeds,
    f1 ▸ f2 ▸ f4 ▸ i₁.shown, f1 ▸ i₁.named, f1 ▸ f2 ▸ i₁.dith, f1 ▸ i₁.owned, i₁.sub, f1 ▸ f4 ▸ i₁.quiet,
    by rw [f1, f7, kz.fallen]; exact (PStable.of_eq ps).ok po sk (by rw [ps]), f1 ▸ i₁.lates,
    by rw [f1, f7, f6, kz.fallen]; exact (SStable.of_eq ps).ok (fun _ _ _ _ => by simp only [pairOf, ps]) so sk, ?_, ?_,
    f1 ▸ f6 ▸ i₁.sealed, f1 ▸ f3 ▸ f5 ▸ i₁.wides⟩ ?_
  · rw [f7]
    refine List.forall_mem_cons.2 ⟨⟨kp, tie.1, List.forall_mem_cons.2 ⟨fun _ => rfl, fun y m e => (tie.2 kp y m e.symm).symm⟩⟩, fun y m => ?_⟩
    exact ⟨(i.ties y m).1, (i.ties y m).2.1, List.forall_mem_cons.2 ⟨tie.2 kp y m, (i.ties y m).2.2⟩⟩
  · rw [f7, kz.fallen, List.map_cons, (PStable.of_eq ps).owns]
    rintro _ _ ⟨l', m, lf, j, mj, h, rfl, rfl⟩
    rcases List.mem_cons.1 m with rfl | m'
    · exact got j ((mem_sort _).2 (mem_erase.2 ⟨(mem_erase.1 mj).1, (mem_sdiff.1 (mem_of_mem_erase mj)).1⟩)) (fz ▸ (mem_sdiff.1 (mem_of_mem_erase mj)).2) h
    · obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 (i.powned _ _ ⟨l', m', lf, j, mj, h, rfl, rfl⟩)
      rw [g₂.2 _ _ w]; rfl
  · rw [kz.fallen]
    unfold CoreAt Samp Pend keysOf Place.Owners Place.padsOf
    rw [f1, f2, f3, f6, f7, List.map_cons, List.map_cons, (Stable.of_eq ps ns).owns, (Stable.of_eq ps ns).pts, (PStable.of_eq (F := z.fallen) ps).owns,
      (PStable.of_eq (F := ∅) ps).owns, (SStable.of_eq (F := z.fallen) ps).seals, (SStable.of_eq (F := ∅) ps).seals]
    exact rekeyed c₂ fun J => by simp only [keysOf, List.mem_cons, List.mem_append]; tauto
def isSent : Response G → Bool | .sent _ => true | _ => false
/-- A step of four rounds, where φ gives the pad that the steps take. -/
theorem round_le (hG : G.Ok) {μ lg c y e r} (i : Place.Inv W z s) (co : CoreAt W z.fallen s (s, s', μ)) (φ : Vals → Vals) (hφ : ∀ a b, φ (a + b) = a + φ b)
    (q : Vals → Low G (Response G)) (so : shortOf x = some (l, e, r))
    (hl : ∀ v σ F, rl k g (q v) σ F = avg (fixed (go g) (fastStep c y (φ v) σ.1)) fun r => F (r.1, r.2, σ.2))
    (hr : ∀ v σ F, rr k g x (q v) σ F = avg (fixed g (fastFilled x c y (φ v) σ)) F)
    (op : ∀ j ∈ (l.task.signers ∩ l.fallen).erase l.party, Open s l j) {W' : Response G → Watch G} {d : Transcript G}
    (tie : d = ⟨l.task, l.past⟩ ∧ (l.party ∈ l.task.signers → ∀ y ∈ W.pads, y.2 = d → padKey y.1 = padKey l))
    (nt : ∀ y, let V := W' y; V.firsts = W.firsts ∧ V.seconds = W.seconds ∧ V.wides = W.wides ∧ V.out = W.out ∧ V.seeded = W.seeded ∧
      V.seals = W.seals ∧ V.pads = if isSent y ∧ l.party ∈ l.task.signers then (l, d) :: W.pads else W.pads)
    (F : Response G × Stand G × HiddenStore G × Log → ℝ≥0∞) (F' : Response G × Stand G × HiddenStore G × Tabs G → ℝ≥0∞)
    (h0 : ∀ b σ, ¬ W.Pads z s l → F (.sent b, σ) = 0)
    (hF : ∀ y z₁ t₁ lg₁, Place.Inv (W' y) z₁ t₁.1 → CoreAt (W' y) z₁.fallen t₁.1 t₁ → F (y, z₁, t₁.1, lg₁) ≤ avg t₁.2.2 fun T => F' (y, z₁, t₁.2.1, T)) :
    rl k g (l.round false c y >>= q) (z, s, lg) F ≤ avg μ fun T => rr k g x (l.round true c y >>= q) (z, s', T) F' := by
  obtain ⟨f, hf, cs⟩ := det_fast (g := go g) c y z
  have kept (v) : Stays z (f v).2 := leaves_fixed _ (fast_stays c y v z) _ (by rw [hf]; simp)
  have dry : fixed (go g) ((StepCall.sends c y).answer z) = .pure (isSent (f 0).1, z) := by
    simp only [StepCall.answer, fixed_map, hf, PMF.pure_map]
    cases (f 0).1 <;> rfl
  have hl' (v σ F) : rl k g (q v) (z, σ) F = F ((f (φ v)).1, (f (φ v)).2, σ) := by rw [hl, hf, avg_pure]
  have left : rl k g (l.round false c y >>= q) (z, s, lg) F =
      rl k g ((if isSent (f 0).1 then l.pads false else pure 0) >>= q) (z, s, lg) F := by
    simp only [Link.round, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
    rw [rl_bind, rl_bare, dry, avg_pure]
  have hr' (v s' T F) : rr k g x (q v) (z, s', T) F = avg (fixed g (if isSent (f 0).1 then padTabs z.fallen l T else pure (T, 0)))
      fun u => F ((f (u.2 + φ v)).1, (f (u.2 + φ v)).2, s', u.1) := by
    rw [hr]
    simp only [fastFilled, so, Option.elim, fixed_bind, fixed_map, fixed_onOra, dry, hf, PMF.pure_bind, PMF.pure_map]
    split_ifs <;> simp only [fixed_bind, fixed_map, fixed_onOra, hf, PMF.pure_map, avg_bind', avg_pure, fixed_pure, PMF.pure_bind]
  rw [left, show l.round true c y = l.pads true from if_pos rfl]
  rcases cs with cs | ⟨no, cs⟩
  · have yes (v) : isSent (f v).1 = true := by obtain ⟨b, e⟩ := cs v; rw [e]; rfl
    simp only [yes, if_true] at hr' ⊢
    by_cases pl : W.Pads z s l
    · exact pad_le hG i co (fun v => f (φ v)) q hl' (fun v s' T F => by simp only [hr', hφ]) (fun _ => kept _) pl tie
        (fun v => by simpa only [yes, true_and] using nt (f (φ v)).1) F F' hF
    · rw [pads_eq, rl_bind, rl_map, zero_pads]
      · exact zero_le
      · intro v σ
        obtain ⟨b, e⟩ := cs (φ v.sum)
        rw [hl', e]; exact h0 b _ pl
  · have no' : isSent (f 0).1 = false := by
      rcases e : (f 0).1 with _ | _ | _ | _ <;> first | rfl | exact (no _ e).elim
    simp only [no', Bool.false_eq_true, if_false, fixed_pure, avg_pure, cs] at hr' hl' ⊢
    obtain ⟨a, b, w, o, sd, sl, pd⟩ := nt (f 0).1
    rw [if_neg (by simp [no'])] at pd
    rw [LawfulMonad.pure_bind, hl']
    refine (hF _ _ (s, s', μ) lg (i.still ⟨a, b, w, o, pd, sl⟩ sd (kept 0)) (co.still ⟨a, b, w, o, pd, sl⟩ (kept 0))).trans_eq (congrArg _ (funext fun T => ?_))
    rw [pads_eq, rr_bind, rr_map]
    refine (still_pads _ (fun j m => ?_) _ _ _ _ fun v => hr' ..).symm
    have m' := List.mem_filter.1 m
    have m₁ := mem_erase.1 ((mem_sort _).1 m'.1)
    have := op j (mem_erase.2 ⟨m₁.1, mem_inter.2 ⟨m₁.2, by simpa using (of_decide_eq_true m'.2).2⟩⟩)
    have e : s' = { s with fixed := s'.fixed } := co.same
    rw [e]; exact this
theorem goal_brief (hG : G.Ok) (l : Link G) (c ts msg) : Goal k g (.fastSign l c ts msg) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases fine : W.Places z s (.fastSign l c ts msg) .quiet ∧ W.Steps z (.fastSign l c ts msg)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun u => fine ⟨⟨nofun, u.1.2⟩, u.2⟩
  obtain ⟨pl, a, ha, -, e1, e2, -, e3⟩ := fine
  refine round_le (x := .fastSign l c ts msg) hG i co id (fun _ _ => rfl) (fun v => bare (.fastSign c ts msg v)) rfl (fun v => rl_bare k g (.fastSign ..))
    (fun v σ F => by unfold rr bare; erw [serve_one]; rfl) pl.2 (W' := W.note z s (.fastSign l c ts msg))
    (d := ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩) ⟨by rw [e1, e2], fun kp y m u => (e3 kp y m).2 (e1 ▸ u)⟩
    (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩) F F' (fun b σ n => h0 _ σ fun u => n (u.1.1 rfl)) hF
  by_cases kp : l.party ∈ l.task.signers <;> cases y <;> simp [Watch.note, shortOf, sentOf, isSent, nextDg, Option.mem_def.1 ha, Option.filter, kp]
theorem goal_onward (hG : G.Ok) {r p e} (h : l.runBelow = .inr e) (sh : l.fast = true) : Goal k g (.step l r p) := fun W z s s' μ lg i co F F' h0 hF => by
  have right : l.runBelow.isRight := by rw [h]; rfl
  by_cases fine : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun u => fine ⟨⟨u.1.1, fun a b => ⟨nofun, (u.1.2 a b).2⟩⟩, u.2⟩
  obtain ⟨pl, st⟩ := fine
  simp only [Watch.Steps, h, Sum.elim_inr, sh, if_true] at st
  obtain ⟨-, a, ha, -, e1, e2, -, e3⟩ := st
  have so : shortOf (.step l r p) = some (l, e, r) := by simp [shortOf, h, sh]
  have an (b : Bool) : @Eq (Low G (Response G)) (Vault.answer b (.step l r p)) (l.round b e (.inr r) >>= fun v => bare (.fastNext e r (v + l.extra))) := by
    simp only [Vault.answer, h, sh, Sum.elim_inr, if_true]
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  rw [an, an]
  refine round_le hG i co (· + l.extra) (fun _ _ => add_assoc ..) (fun v => bare (.fastNext e r (v + l.extra))) so (fun v => rl_bare k g (.fastNext ..))
    (fun v σ F => by unfold rr bare; erw [serve_one]; rfl) (pl.2 right sh).2 (W' := W.note z s (.step l r p))
    (d := ⟨a.transcript.task, r :: a.transcript.past⟩) ⟨by rw [e1, e2], fun kp y m u => (e3 kp y m).2 (e1 ▸ u)⟩ (fun y => ?_) F F'
    (fun b σ n => h0 _ σ fun u => n ((u.1.2 right sh).1 rfl)) hF
  dsimp only
  by_cases kp : l.party ∈ l.task.signers <;> cases y <;> simp [Watch.note, so, sentOf, isSent, h, nextDg, Option.mem_def.1 ha, Option.filter, kp]
end MoulinHelped.Adaptive.OnBytes.Fast.Link
