import MoulinHelped.Proof.LinkPlaceArc
import MoulinHelped.Proof.LinkPlaceShow
open MoulinMajority
noncomputable section
namespace MoulinHelped.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Fast.Link
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : GameState G}

abbrev dithLaw (l : Link G) : PMF Pair := (unif (Fin 8 → Stream)).map fun v => ditherOf l.task.roundingRow (nth v)
def isMake (t : Task G) : Bool := t matches .keygen _
abbrev wideLaw : PMF Vals := (unif (Fin 4 → Stream)).map wideOf
def rep (e : ℕ) (r : Broadcast G) (p : Private G) (named : Party G → Option (PairStreams × PairStreams)) (d : List Pair) (v : Vals) : Low G (Response G) :=
  bare (.reply e r { p with named := named } (d.getD · 0) v)
theorem step_eq (h : l.runBelow = .inl e) (ideal : Bool) : @Eq (Low G (Response G)) (Vault.answer ideal (.step l r p)) <|
    ((others l).filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ G.corrupt ∨ j ∈ l.apart)).mapM (pairArcs l) >>= fun named =>
    (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun y => safely (.dither y.1 (l.dither y.2) l.task.roundingRow) else pure []) >>= fun d =>
    (if l.n = 23 ∧ isMake l.task ∧ ¬ ideal then safely .wideMask else pure 0) >>= fun v =>
    rep e r p (named.lookup ·) d v := by
  simp only [Vault.answer, h, Sum.elim_inl]
  congr 1; funext named
  split_ifs <;> first | rfl | (exfalso; cases hl : l.task <;> simp_all [isMake])
def heed (g : Fixed) (z : GameState G) (e : ℕ) (r : Broadcast G) (p : Private G) (named : Party G → Option (PairStreams × PairStreams)) (d : List Pair) (v : Vals)
    (F : Response G × GameState G → ℝ≥0∞) : ℝ≥0∞ := avg (fixed (go g) ((StepCall.reply e r { p with named := named } (d.getD · 0) v).answer z)) F
def filledAt (l : Link G) (T : Table G) (named : Party G → Option (PairStreams × PairStreams)) (j : Party G) : Option (PairStreams × PairStreams) :=
  (named j).or (if l.n = 1 ∧ j ∈ others l then some (mask l j l.party j (T l.party j), mask l j j l.party (T j l.party)) else none)
theorem rl_reply (named d v σ F) : rl k g (rep e r p named d v) σ F =
    heed g σ.1 e r p named d v fun y => F (y.1, y.2, σ.2) := rl_bare k g (.reply ..) σ F
theorem rr_reply {r₀ p₀} (named d₀ v₀ σ F) : rr k g (.step l r₀ p₀) (rep e r p named d₀ v₀) σ F =
    avg (if l.n = 1 ∧ σ.2.2.lookup (ridOf l.task r) = none then (unif (Table G)).map fun T => (ridOf l.task r, T) :: σ.2.2 else .pure σ.2.2) fun tabs =>
    avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample (dithLaw l) else pure [] : Mc _)) fun d =>
    avg (if l.n = 23 ∧ isMake l.task then wideLaw else .pure 0) fun v =>
    heed g σ.1 e r p (filledAt l (tab tabs (ridOf l.task r)) named) d v fun y => F (y.1, y.2, σ.2.1, tabs) := by
  unfold rr rep bare; erw [serve_one]
  simp only [filled]
  split_ifs <;> first
    | (simp only [fixed_bind, fixed_map, fixed_sample, fixed_pure, fixed_onOra, avg_bind', avg_map, avg_pure]; rfl)
    | (exfalso; cases hl : l.task <;> simp_all [isMake])
theorem heed_le {named d v} {named' : Tabs G → Party G → Option (PairStreams × PairStreams)} {μ : PMF (Tabs G)} {F : Response G × GameState G → ℝ≥0∞}
    {F' : Tabs G → Response G × GameState G → ℝ≥0∞} (same : ∀ T ∈ μ.support, named' T = named)
    (h : ∀ y ∈ (fixed (go g) ((StepCall.reply e r { p with named := named } (List.getD d · 0) v).answer z)).support, F y ≤ avg μ (F' · y)) :
    heed g z e r p named d v F ≤ avg μ fun T => heed g z e r p (named' T) d v (F' T) := by
  refine ((avg_le_avg h).trans_eq (avg_comm ..)).trans (avg_le_avg fun T m => ?_)
  rw [same T m]; rfl
theorem pads_early (h : l.runBelow = .inl e) (y) : (W.note z s (.step l r p) y).pads = W.pads ∧ (W.note z s (.step l r p) y).seals = W.seals := by
  simp only [Watch.note, shortOf, h, Sum.elim_inl]; split_ifs <;> simp
theorem filledAt_later (n : l.n ≠ 1) (T) : filledAt l T (List.lookup · []) = (List.lookup · []) := by funext j; simp [filledAt, n]
theorem goal_later (h : l.runBelow = .inl e) (n1 : l.n ≠ 1) (n2 : l.n ≠ 2) : Goal k g (.step l r p) := fun W z s s' μ lg i c F F' _ hF => by
  have nt (y) : (W.note z s (.step l r p) y).firsts = W.firsts ∧ (W.note z s (.step l r p) y).seconds = W.seconds ∧
      (W.note z s (.step l r p) y).seeded = W.seeded := by simp [Watch.note, h, n1, n2]
  have fin (v) (lg) : heed g z e r p (List.lookup · []) [] v (fun y => F (y.1, y.2, s, lg)) ≤
      avg μ fun T => heed g z e r p (List.lookup · []) [] v fun y => F' (y.1, y.2, s', T) :=
    heed_le (fun _ _ => rfl) fun y m => hF y.1 y.2 (s, s', μ) lg
      (i.still (nt _).1 (nt _).2.1 (nt _).2.2 (pads_early h _) (leaves_fixed _ (reply_kept ..) y m))
      (c.pass (.of_eq rfl rfl) (nt _).1 (nt _).2.1 ⟨.of_eq rfl, .of_eq rfl⟩ (pads_early h _))
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [step_eq h, n1, n2, false_and, decide_false, List.filter_false, List.mapM_nil, LawfulMonad.pure_bind, if_false, not_true,
    and_false, Bool.false_eq_true, not_false_eq_true, and_true, rr_reply, avg_pure, fixed_pure, filledAt_later n1]
  split_ifs
  · rw [rl_bind, avg_comm]
    erw [rl_safely]
    simp only [plain, HiddenStore.answer, fixed_map, fixed_sample, avg_map (PMF.map _ _), rl_reply]
    exact avg_mono _ fun v => fin v _
  · simp only [LawfulMonad.pure_bind, rl_reply, avg_pure]; exact fin 0 _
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
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 ok
  obtain ⟨pl, st⟩ := ok
  obtain ⟨⟨⟨y, hy, rfl, h1, h2, h3, -, h5⟩, -⟩, new, nu⟩ := (pl.1 e h).2 n2
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, wait, -, -, -, len, hear, -⟩ := st
  simp only at h1 h2 h3 h5
  have nt (v) : (W.note z s (.step l r p) v).firsts = W.firsts ∧ (W.note z s (.step l r p) v).seconds = (y.1, l) :: W.seconds ∧
      (W.note z s (.step l r p) v).seeded = W.seeded := by simp [Watch.note, h, n2]
  have lk {e' l'} (q : W.seconds.lookup e' = some l') : ((y.1, l) :: W.seconds).lookup e' = some l' := by
    have : (e' == y.1) = false := by simpa using fun w => by simp [w, new] at q
    simp [List.lookup_cons, this, q]
  have more {q} : Diths W.seconds q → Diths ((y.1, l) :: W.seconds) q := fun ⟨e', l', w, u⟩ => ⟨e', l', lk w, u⟩
  have c' := Core.mono c (fun _ _ o => o) (fun _ _ => .inl) (fun _ => Or.imp_left (Or.imp_right more)) (fun _ => more) (unowned i.seals)
  have us := c.used
  have seed {n c : ℕ} (m : l.seeds[n]? = some c) := seed_name i hy (h5 ▸ m)
  have off {n c : ℕ} (m : l.seeds[n]? = some c) : c ∉ s.disclosed.map (·.1) ∧ (∀ q : Place, q.1 = 2 → q.2.1 = c → ¬ Pts s W.firsts q) ∧
      ∀ q : Place, q.1 = 2 → q.2.1 = c → s.fixed.lookup q = none := by
    have other {y'} (hy' : y' ∈ W.firsts) (m' : c ∈ y'.2.2.seeds) : y'.1 = y.1 :=
      by_contra fun ne => (i.seeds y hy).2.2 y' hy' ne (h5 ▸ List.mem_of_getElem? m) m'
    have np (q : Place) (two : q.1 = 2) (cl : q.2.1 = c) : ¬ Pts s W.firsts q := fun ⟨y', hy', j, m', _, _, _, _, _, w⟩ =>
      (i.range y' hy' j m').2.2 c (seed m).1 (cl ▸ (pt_two w two).2.1)
    refine ⟨fun q => ?_, np, fun q two cl => Option.not_isSome_iff_eq_none.1 fun w =>
      (((us q w).resolve_right fun ⟨q', o⟩ => c'.two two q' o).resolve_right fun ⟨_, o⟩ => o.not_two two).elim (np q two cl) ?_⟩
    · obtain ⟨y', hy', ⟨j, m', w⟩ | ⟨m', w⟩⟩ := i.shown _ q
      · exact (i.range y' hy' j m').2.2 _ (seed m).1 w
      · rw [other hy' m', new, ha] at w
        obtain w | ⟨_, w, u⟩ := w
        · cases w
        · cases w; simp [u] at wait
    · rintro ⟨e', l', w₀, n', c', m', j, -, rfl⟩
      obtain ⟨⟨y', hy', rfl, -, -, -, b4⟩, -⟩ := i.dith _ _ w₀
      obtain rfl : c' = c := cl
      rw [other hy' (b4.symm ▸ List.mem_of_getElem? m'), new] at w₀; cases w₀
  have loop := Sim.mapM (k := k) (g := g) (x := .step l r p) (f := fun y : ℕ × ℕ => safely (.dither y.1 (l.dither y.2) l.task.roundingRow))
    (f' := fun _ => sample (dithLaw l)) l.seeds.zipIdx (fun d t => Core (Seals s W.seals) (keysOf W) (Owners s W.firsts (padsOf W s))
      (Used s W.firsts (Diths ((y.1, l) :: W.seconds)) (padsOf W s)) (Diths ((y.1, l) :: W.seconds)) t ∧ Grow s t.1 ∧
      (∀ q : Place, q.1 = 2 → q.2.1 ∉ d.map (·.1.1) → t.1.fixed.lookup q = s.fixed.lookup q) ∧ ∀ w ∈ d, w.2.1 = w.2.2 ∧
        ∀ q ∈ (Disclosure.dither (l.dither w.1.2) l.task.roundingRow w.2.1).points w.1.1, t.1.fixed.lookup q.1 = some q.2)
    fun d u rest eq => Sim.of fun t ⟨c₁, g₁, a₁, b₁⟩ => by
      have m : l.seeds[u.2]? = some u.1 := List.mem_zipIdx_iff_getElem?.1 (by simp [← eq])
      have nd : (d.map (·.1.1) ++ u.1 :: rest.map (·.1)).Nodup := by
        have := congrArg (List.map (·.1)) eq
        simp only [List.map_append, List.map_map, List.map_cons, List.zipIdx_map_fst] at this
        exact this ▸ h5 ▸ (i.seeds y hy).1
      have fresh : u.1 ∉ d.map (·.1.1) := fun w => List.disjoint_of_nodup_append nd w (by simp)
      refine (sim_dith (O := Owners s W.firsts (padsOf W s)) (K := keysOf W) (U := Used s W.firsts (Diths ((y.1, l) :: W.seconds)) (padsOf W s))
        (D := Diths ((y.1, l) :: W.seconds)) c₁ (by rw [g₁.1]; exact (seed m).2) (by rw [g₁.1]; exact (off m).1)
        (fun q two cl => (a₁ q two (cl ▸ fresh)).trans ((off m).2.2 q two cl)) fun v q w => ?_).mono (fun _ h => h)
        fun v v' t₁ ⟨e₁, c₂, f₂, w₂⟩ => ⟨c₂, g₁.trans (f₂ ▸ grow_snoc ..), fun q two n => ?_, fun w hw => ?_⟩
      · obtain ⟨o, mo, rfl⟩ := List.mem_map.1 w
        obtain ⟨b1, b2, -, j, rfl, lt⟩ := dith_point mo
        have : Diths ((y.1, l) :: W.seconds) _ := ⟨y.1, l, by simp, u.2, u.1, m, j, lt, rfl⟩
        exact ⟨this, .inl (.inr this), fun e' o => o.elim (fun ⟨y', hy', j', m', _, d', _, w'⟩ =>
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
  simp only [step_eq h, n2, show ¬ (2 = 1) by decide, show ¬ (2 = 23) by decide, false_and, decide_false, List.filter_false, List.mapM_nil,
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
  have i₁ := i.pass (W' := W) rfl rfl ⟨rfl, rfl⟩ kz (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₁.2 (by rw [g₁.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) fun c m => .inl (by rwa [g₁.1] at m)
  refine hF v.1 v.2 t lg₁ ?_ ?_
  swap
  · unfold CoreAt keysOf Owners Used padsOf
    rw [(nt _).1, (nt _).2.1, (pads_early h _).1, (pads_early h _).2, (Stable.of_eq ps ns).owns, (Stable.of_eq ps ns).pts, (PStable.of_eq ps).owns,
      (SStable.of_eq ps).seals]; exact c₁
  obtain ⟨f1, f2, f3⟩ := nt v.1
  refine ⟨i₁.seated, i₁.counted, f3 ▸ i₁.seeded, f1 ▸ i₁.pairs, f1 ▸ f3 ▸ i₁.range, f1 ▸ f3 ▸ i₁.seeds, fun c m => ?_, f1 ▸ i₁.named, ?_,
    by rw [f1, (pads_early h _).1]; exact i₁.pads, f1 ▸ i₁.lates, by rw [f1, (pads_early h _).1, (pads_early h _).2]; exact i₁.seals⟩
  · obtain ⟨y', hy', w⟩ := i₁.shown c m
    refine ⟨y', f1 ▸ hy', w.imp_right (And.imp_right (Or.imp_left fun w => ?_))⟩
    obtain ⟨l', w⟩ := Option.isSome_iff_exists.1 w
    rw [f2, lk w]; rfl
  · rw [f1, f2]; intro e' l' w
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
end MoulinHelped.Linking.Place
