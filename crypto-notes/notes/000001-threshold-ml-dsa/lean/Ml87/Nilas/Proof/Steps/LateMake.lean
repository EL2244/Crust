import Ml87.Nilas.Proof.Steps.LateShow
-- A copy of `Nilas.Proof.Steps.LateMake` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The moves that make commitments, and the game's own steps -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b} {ρ : Type}

/-- The party of run `u` is corrupt. -/
def Dead (u : ℕ) (G : State P I) : Prop := u < G.next ∧ ∃ r, G.runs u = some r ∧ r.p ∈ G.corrupt
def Lost (u : ℕ) (y : (ρ × Held P I) × VBox P U) : Prop := y.2.lost ∨ Dead u y.1.2.2
def Matched (g : Table P I) (u : ℕ) (a : Rho × Mat) (y : (ρ × Held P I) × VBox P U) (y' : (ρ × Desk P I) × CoreState P) : Prop :=
  y.1.1 = y'.1.1 ∧ y.1.2.1.1 = a ∧ y'.2.1 = a ∧ Match g (Exposed y.1.2.2) u y.1.2 y.2 y'.1.2 y'.2.2
abbrev Follows (g : Table P I) (u : ℕ) (a : Rho × Mat) (p : PMF ((ρ × Held P I) × VBox P U))
    (p' : PMF ((ρ × Desk P I) × CoreState P)) : Prop := Tracks (Matched g u a) (Lost u) p p'
theorem Tracks.map {α β α' β' : Type} {M : α → β → Prop} {bad : α → Prop} {M' : α' → β' → Prop} {bad' : α' → Prop}
    {p : PMF α} {p' : PMF β} (h : Tracks M bad p p') (f : α → α') (f' : β → β')
    (m : ∀ y y', M y y' → bad' (f y) ∨ M' (f y) (f' y')) (l : ∀ y, bad y → bad' (f y)) : Tracks M' bad' (p.map f) (p'.map f') :=
  fun F F' z H => by
    rw [avg_map, avg_map]
    exact h _ _ (fun y b => z _ (l y b)) fun y y' k => (m y y' k).elim (fun b => (z _ b).trans_le zero_le) (H _ _)
theorem follows_lost {a} {p : Boxed P I U (ρ × Held P I)} {p'} (l : c.lost) : Follows g u a (left g u p c) p' :=
  .lost fun y hy => .inl (left_lost g u p c l y hy)
theorem Along.matched {a G} {y : (ρ × Held P I) × VBox P U} {y'} (h : Along g (Exposed G) u a G y y') : Matched g u a y y' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.exposed ▸ h.2.2.2.1⟩
theorem follows_pure {y : ρ} {s' : Held P I} {d'} (e : s'.1.1 = s.1.1) (h : Match g (Exposed s'.2) u s' c d' st) :
    Follows g u s.1.1 (.pure ((y, s'), c)) (.pure ((y, d'), s.1.1, st)) := .pure ⟨rfl, e, rfl, h⟩
theorem exposed_put {G : State P I} {q : Run I.PK P.b} {next log} (m : ℕ) (ne : m ≠ ℓ) :
    Exposed { G with runs := update G.runs ℓ (some q), next := next, log := log } m = Exposed G m := by
  funext k; simp only [Exposed, update_of_ne ne]
theorem not_exposed {G : State P I} (hr : G.runs ℓ = some r) (hp : r.p ∉ G.corrupt) (k) : ¬ Exposed G ℓ k := fun ⟨_, e, p⟩ => by
  cases hr.symm.trans e; exact hp p
theorem Other.free {Y Y' : ℕ → Prop} {a} (h : Other Y a ℓ r r' c d) (n : ∀ k, ¬ Y k) (n' : ∀ k, ¬ Y' k) : Other Y' a ℓ r r' c d := by
  rw [show Y' = Y from funext fun k => propext ⟨fun x => (n' k x).elim, fun x => (n k x).elim⟩]; exact h

/-- Both sides run one code, whose result gives each side its reply and state. -/
theorem follows_code {γ : Type} {K : Code I.PK P.b γ} (f : γ → ρ × State P I) (f' : γ → ρ × State P I)
    (k : ∀ y ∈ (fixed (seen g c.cells) K).support, ∀ L, (f y).1 = (f' y).1 ∧
      Match g (Exposed (f y).2) u (s.1, (f y).2) { c with lost := L } { d with g := (f' y).2 } st) :
    Follows g u s.1.1 (left g u (((fun y => ((f y).1, s.1, (f y).2)) <$> K).via (routeOwn P I U)) c)
      ((fixed (seen g c.cells) (f' <$> K)).map fun r => ((r.1, { d with g := r.2 }), s.1.1, st)) := by
  rw [Hop.via_map, left_map, fixed_map, PMF.map_comp]
  exact (tracks_own g u K c).map _ _ (fun y a ⟨m, L, e⟩ => .inr (by subst e; exact ⟨(k a m L).1, rfl, rfl, (k a m L).2⟩))
    fun _ b => b.elim
theorem follows_plain {x : Move P I} {γ : Type} (h : Match g X u s c d st) {K : Code I.PK P.b γ} (f f' : γ → x.Reply × State P I)
    (e : (host P I s.1.1 x s.2).via (signing P I s.1.2) = f <$> K) (e' : (host P I s.1.1 x d.g).via (signing P I s.1.2) = f' <$> K)
    (k : ∀ y ∈ (fixed (seen g c.cells) K).support, ∀ L, (f y).1 = (f' y).1 ∧
      Match g (Exposed (f y).2) u (s.1, (f y).2) { c with lost := L } { d with g := (f' y).2 } st) :
    Follows g u s.1.1 (left g u (plain P I U x s) c) (right' g (generic P I s.1.1 x d) (s.1.1, st)) := by
  rw [plain, Plan.step, e, right_generic, h.same.1, ← h.keys, e', Functor.map_map, h.cells]
  exact follows_code f f' k
theorem follows_point (h : Match g (Exposed s.2) u s c d st) (x) : Follows g u s.1.1 (left g u (boxHost P I U (.point x) s) c)
    (right' g (coreHost P I U u s.1.1 (.point x) d) (s.1.1, st)) := by
  simp only [boxHost, coreHost]
  rw [left_map, left_route, PMF.pure_map, right_generic, h.cells]
  exact (PMF.pure_map ..).symm ▸ follows_pure rfl h
theorem follows_other (h : Match g (Exposed s.2) u s c d st) (p ctx M) :
    Follows g u s.1.1 (left g u (boxHost P I U (.other p ctx M) s) c)
      (right' g (coreHost P I U u s.1.1 (.other p ctx M) d) (s.1.1, st)) := by
  have e (G : State P I) (k : G.keys = s.2.keys) (k' : G.corrupt = s.2.corrupt) :
      (host P I s.1.1 (.other p ctx M) G).via (signing P I s.1.2) = (·, G) <$>
        ((·.1) <$> (host P I s.1.1 (.other p ctx M) s.2).via (signing P I s.1.2)) := by
    simp only [host, k, k']
    cases s.2.keys[p]? with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> simp only [Hop.via_map, Functor.map_map, Hop.via_pure, map_pure]
  exact follows_plain h _ _ (e s.2 rfl rfl) (e d.g h.same.1 h.same.2.1) fun _ _ L => ⟨rfl, h.flag L⟩

theorem pads_share (d : Desk P I) (G b h i dg pd) : ({ d with g := G, body := b, sharePads := (update d.sharePads (h, i, dg)
    (some pd)) } : Desk P I).pads = update d.pads (.share h i, dg) (some pd) := by
  funext ⟨x, n⟩
  by_cases e : (x, n) = (Label.share h i, dg)
  · cases e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]
    cases x with
    | share h' i' => exact update_of_ne (fun c => e (by cases c; rfl)) ..
    | nonce h' i' => rfl
theorem pads_nonce (d : Desk P I) (q b h i dg pd) : ({ d.put ℓ q with bodies := b, noncePads := (update d.noncePads (h, i, dg)
    (some pd)) } : Desk P I).pads = update d.pads (.nonce h i, dg) (some pd) := by
  funext ⟨x, n⟩
  by_cases e : (x, n) = (Label.nonce h i, dg)
  · cases e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]
    cases x with
    | nonce h' i' => exact update_of_ne (fun c => e (by cases c; rfl)) ..
    | share h' i' => rfl
/-- What a commitment keeps for the other runs: it draws a digest that was not noted. -/
theorem grows_commit {h : Handle P U} (e : h.1.val = ℓ) (v L) {known} (k : ∀ x ∈ c.known, x ∈ known) {d' : Desk P I}
    (p : d'.pads = d.pads ∨ ∃ x pd, x ∉ c.noted ∧ d'.pads = update d.pads x (some pd))
    (b : ∀ k, k ≠ ℓ → d'.body k = d.body k ∧ ∀ n, d'.bodies (k, n) = d.bodies (k, n)) :
    Grows ℓ c ⟨h :: c.used, update c.made h v, known, c.noted, c.cells, L⟩ d d' := by
  refine ⟨fun _ ne => update_of_ne (fun k => ne (by rw [k]; exact e)) .., k, fun _ m => m, fun y m => ?_, fun y m => ?_, b⟩
  · rcases p with p | ⟨x, pd, n, p⟩ <;> rw [p]
    exact update_of_ne (fun k => n (by rw [← k]; exact m)) ..
  · rcases p with p | ⟨x, pd, n, p⟩ <;> rw [p]
    · exact m
    · by_cases k : y = x
      · subst k; rw [update_self]; rfl
      · rw [update_of_ne k]; exact m
theorem kept_put {x : Label} {dg pd} {known} (y : Label) (dg' pd') (e : update d.pads (x, dg) (some pd) (y, dg') = some pd') :
    d.pads (y, dg') = some pd' ∨ (⟨y, dg', pd'⟩ : (x : Label) × Dig × x.Pd P.b) ∈ ⟨x, dg, pd⟩ :: known := by
  by_cases k : (y, dg') = (x, dg)
  · cases k; rw [update_self] at e; cases e; exact .inr (.head _)
  · exact .inl ((update_of_ne k ..).symm.trans e)
theorem used_put {h : Handle P U} {k m : ℕ} (e : handle P U ℓ k = some h) (l : k ≤ m) (x) (hx : x ∈ h :: c.used) :
    x ∈ c.used ∨ (x.1.val = ℓ ∧ x.2.val ≤ m) :=
  (List.mem_cons.1 hx).elim (fun k => .inr (by rw [k, (handle_eq.1 e).1, (handle_eq.1 e).2]; exact ⟨rfl, l⟩)) .inl
theorem holds_put {h : Handle P U} {k v} (e : handle P U ℓ k = some h) (used known noted cells L) :
    Holds ⟨used, update c.made h (some v), known, noted, cells, L⟩ ℓ k v := ⟨h, e, update_self ..⟩
theorem enc_zero (b : ℕ) : enc b 0 = 0 := funext fun i => by
  simp only [enc, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add]
  rw [Nat.div_eq_of_lt (by norm_num), Nat.cast_zero]

theorem follows_offer (h : Match g (Exposed s.2) u s c d st) (p L i) :
    Follows g u s.1.1 (left g u (boxHost P I U (.offer p L i) s) c)
      (right' g (coreHost P I U u s.1.1 (.offer p L i) d) (s.1.1, st)) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.same
  simp only [boxHost, coreHost, e1, e2, e3]
  cases hk : s.2.keys[p]? with
  | none => exact follows_pure rfl h
  | some k =>
  dsimp only
  by_cases t : p ∉ s.2.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
  swap
  · rw [if_neg t, if_neg t]; exact follows_pure rfl h
  have none' (r) : s.2.runs s.2.next ≠ some r := fun e => lt_irrefl _ (h.good _ r e).1
  rw [if_pos t, if_pos t, left_bind, show left g u (routeOwn P I U (.list L)) c = .pure (seen g c.cells (.list L), c) from rfl,
    PMF.pure_bind, Plan.right_bind, right_answer, PMF.pure_bind, h.cells, left_bind]
  dsimp only
  generalize seen g c.cells (.list L) = hh
  by_cases big : U ≤ s.2.next
  · rw [if_pos big, commitAt, handle, dif_neg (by omega)]
    refine (PMF.pure_bind ..).symm ▸ follows_pure rfl ⟨h.keys, ⟨rfl, rfl, rfl, e4⟩, fun m r e => ⟨(h.good m r e).1.trans
      (Nat.lt_succ_self _), (h.good m r e).2⟩, h.runs, h.below, h.cells, h.used, h.written, h.kept, h.known,
      fun m r r' ne e e' => ?_, h.fresh, fun r e => ?_⟩
    · obtain ⟨a, b, c, d, e⟩ := h.others m r r' ne e e'
      exact ⟨a, b, c, d, e⟩
    · obtain ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.live r e
      exact ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  obtain ⟨hd, eh⟩ : ∃ hd, handle P U s.2.next 0 = some hd := ⟨_, dif_pos ⟨by omega, Nat.succ_pos _⟩⟩
  have free : hd ∉ c.used := fun m => by
    obtain ⟨r, e, -⟩ := h.used hd m
    exact none' r ((handle_eq.1 eh).1 ▸ e)
  rw [if_neg big]
  by_cases mine : s.2.next = u
  · subst mine
    simp only [left_commit_mine g _ eh free, if_true, Plan.right_bind, Plan.right_pure, right_sample, PMF.pure_bind,
      PMF.bind_map, comp_def, left_pure, image_zero, zero_add]
    refine .bind _ fun v _ => follows_pure rfl (h.put (fun r e => (none' r e).elim)
      ⟨Nat.lt_succ_self _, Nat.le_succ _, t.2.1, t.2.2.1, fun _ e => nomatch e⟩ ⟨by omega, by simp only [hk]; rfl⟩ rfl
      (by rw [← e1, ← e2, e4]) h.cells (grows_commit (handle_eq.1 eh).1 _ _ (fun _ m => m) (.inl rfl)
        fun k ne => ⟨update_of_ne ne .., fun _ => rfl⟩) (used_put eh le_rfl) (fun _ _ _ _ e => .inl e) (fun _ _ _ e => .inl e)
      (fun _ _ _ m => .inl m) (fun _ => le_rfl) exposed_put (fun c => absurd rfl c) fun _ => ?_)
    have fr := h.fresh (Option.eq_none_iff_forall_ne_some.2 none')
    exact ⟨∅, fun _ => [], fun _ => ⟨by simp only [update_self]; exact holds_put eh .., fr.1, rfl⟩, fun _ e => (nomatch e),
      fun _ _ e => (nomatch e), fun _ _ _ _ e => (nomatch e), fun k _ => fr.2 k, fun k e c => (by rw [fr.2] at c; cases c),
      ⟨empty_subset _, rfl, fun _ => le_rfl⟩, fun _ => rfl, fun _ e => nomatch e⟩
  simp only [left_commit_other g u mine eh free, if_neg mine, Plan.right_bind, Plan.right_pure, right_sample, PMF.pure_bind,
    PMF.bind_map, PMF.bind_bind, comp_def, left_pure]
  refine .bind _ fun w _ => .bind _ fun v _ => ?_
  by_cases nt : (Label.share hh i, v.1) ∈ c.noted
  · exact .lost fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact .inl (.inr nt)
  refine follows_pure rfl (h.put (q' := ⟨p, L, hh, i, w, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩)
    (fun r e => (none' r e).elim)
    ⟨Nat.lt_succ_self _, Nat.le_succ _, t.2.1, t.2.2.1, fun _ e => nomatch e⟩ ⟨by omega, by simp only [hk]; rfl⟩ rfl
    (by rw [← e1, ← e2, e4]) h.cells (grows_commit (handle_eq.1 eh).1 _ _ (fun _ m => .tail _ m) (.inr ⟨_, _, nt, pads_share ..⟩)
      fun k ne => ⟨update_of_ne ne .., fun _ => rfl⟩) (used_put eh le_rfl) (fun _ _ _ _ e => .inl e)
    (fun x dg pd e => kept_put x dg pd (by rw [pads_share] at e; exact e)) (fun x dg pd m => ?_) (fun _ => le_rfl) exposed_put
    (fun _ => ⟨rfl, rfl, rfl, fun a => a.elim (absurd rfl) fun x => (not_exposed (update_self ..) t.1 _ x).elim, fun _ _ =>
      ⟨by simp only [update_self]; exact holds_put eh .., by rw [pads_share, update_self]; rfl⟩, fun _ _ e => (nomatch e),
      fun _ _ e => nomatch e⟩) fun c => absurd c mine)
  rcases List.mem_cons.1 m with m | m
  · cases m; exact .inr (.inl (by rw [pads_share, update_self]; rfl))
  · exact .inl m

theorem follows_commit (h : Match g (Exposed s.2) u s c d st) (ℓ) : Follows g u s.1.1 (left g u (boxHost P I U (.commit ℓ) s) c)
    (right' g (coreHost P I U u s.1.1 (.commit ℓ) d) (s.1.1, st)) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.same
  simp only [boxHost, coreHost]
  cases hr : s.2.runs ℓ with
  | none => rw [h.none hr]; exact follows_pure rfl h
  | some r =>
  obtain ⟨r', hr', w⟩ := h.pair hr
  obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
  rw [hr']
  dsimp only
  by_cases hp : r.p ∈ s.2.corrupt
  · rw [if_pos hp, if_pos (e2 ▸ hp)]; exact follows_pure rfl h
  rw [if_neg hp, if_neg (e2 ▸ hp)]
  cases ho : r.opened with
  | none => exact follows_pure rfl h
  | some o =>
  dsimp only
  by_cases lt : r.made < P.cap
  swap
  · rw [if_neg lt, if_neg lt]; exact follows_pure rfl h
  obtain ⟨hd, eh⟩ : ∃ hd, handle P U ℓ (r.made + 1) = some hd := ⟨_, dif_pos ⟨(h.below ℓ r hr).1, by omega⟩⟩
  have free : hd ∉ c.used := fun m => by
    obtain ⟨q, e, l⟩ := h.used hd m
    rw [(handle_eq.1 eh).1, hr] at e; cases e
    have := (handle_eq.1 eh).2; omega
  have G := h.good ℓ r hr
  have G' : ∀ o', some o = some o' → _ := fun o' e => G.2.2.2 o' (ho.trans e)
  have wp (y cm) : wipe (⟨r.p, r.L, r.h, r.i, s', op', r.cm, some o, r.key, update ns r.made (some ⟨y, 0, cm, none⟩),
      r.made + 1, r.count, r.answered, r.ledger, sp⟩ : Run I.PK P.b) = wipe ⟨r.p, r.L, r.h, r.i, r.s, r.op, r.cm, some o, r.key,
        update r.nonces r.made (some ⟨0, 0, cm, none⟩), r.made + 1, r.count, r.answered, r.ledger, r.spent⟩ := by
    simp only [wipe, wipe_update]
    exact congrArg (fun z : Run I.PK P.b => (⟨z.p, z.L, z.h, z.i, z.s, z.op, z.cm, some o, z.key,
      update z.nonces r.made (some ⟨0, 0, cm, none⟩), r.made + 1, z.count, z.answered, z.ledger, z.spent⟩ : Run I.PK P.b)) w
  rw [if_pos lt, if_pos lt, left_bind]
  by_cases mine : ℓ = u
  · subst mine
    obtain ⟨D, msgs, lv⟩ := h.live r hr
    simp only [left_commit_mine g _ eh free, if_true, Plan.right_bind, Plan.right_pure, right_sample, PMF.pure_bind,
      PMF.bind_map, comp_def, left_pure, image_zero, enc_zero, zero_add]
    refine .bind _ fun v _ => follows_pure rfl (h.put (log := s.2.log) (next := s.2.next)
      (fun _ e => by cases hr.symm.trans e; exact ⟨rfl, Nat.le_succ _⟩) ⟨G.1, le_rfl, G.2.1, G.2.2.1, G'⟩ (h.below ℓ r hr) (wp ..)
      (by rw [← e3, ← e4]; rfl) h.cells (grows_commit (handle_eq.1 eh).1 _ _ (fun _ m => m) (.inl rfl)
        fun k ne => ⟨rfl, fun _ => update_of_ne (fun c => ne (congrArg Prod.fst c)) ..⟩) (used_put eh le_rfl)
      (fun _ _ _ _ e => .inl e) (fun _ _ _ e => .inl e) (fun _ _ _ m => .inl m) (fun _ => le_rfl) exposed_put
      (fun c => absurd rfl c) fun _ => ⟨D, msgs, ?_⟩)
    have old (n e) (c : update r.nonces r.made (some ⟨0, 0, v.1, none⟩) n = some e) (ne : n ≠ r.made) : r.nonces n = some e :=
      (update_of_ne ne ..).symm.trans c
    have bound (n e) (c : update r.nonces r.made (some ⟨0, 0, v.1, none⟩) n = some e) (hb : e.bound ≠ none) :
        r.nonces n = some e := old n e c fun k => by subst k; obtain rfl := put_some c; exact hb rfl
    refine ⟨fun e => (nomatch e), fun o' e => lv.opened o' (ho.trans e), fun n e c => ?_,
      fun n n' e e' c hb c' hb' => lv.slots n n' e e' (bound n e c hb) hb (bound n' e' c' hb') hb', lv.unused, lv.light,
      lv.ledger, lv.early, fun v hv => lv.log v (by unfold Run.vouch at hv ⊢; rw [ho]; exact hv)⟩
    by_cases k : n = r.made
    · subst k
      obtain rfl := put_some c
      exact ⟨Nat.lt_succ_self _, o, rfl, fun _ => by simp only [update_self]; exact holds_put eh .., fun _ e => nomatch e⟩
    · obtain ⟨l, o', ho', n1, n2⟩ := lv.nonces n e (old n e c k)
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      refine ⟨Nat.lt_succ_of_lt l, o, rfl, fun hb => ?_, n2⟩
      simp only [update_of_ne (show (ℓ, n) ≠ (ℓ, r.made) from fun c => k (congrArg Prod.snd c))]
      exact (n1 hb).skip (fun v => k (by have := (handle_eq.1 eh).2; omega)) ..
  have ot := (h.others ℓ r _ mine hr hr').free (Y' := fun _ => False) (not_exposed hr hp) fun _ => id
  simp only [left_commit_other g u mine eh free, if_neg mine, Plan.right_bind, Plan.right_pure, right_sample, PMF.pure_bind,
    PMF.bind_map, PMF.bind_bind, comp_def, left_pure]
  refine .bind _ fun y _ => .bind _ fun v _ => ?_
  by_cases nt : (Label.nonce o.kid r.i, v.1) ∈ c.noted
  · exact .lost fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact .inl (.inr nt)
  have gr := fun q b => grows_commit (c := c) (d := d) (handle_eq.1 eh).1 (some ⟨.nonce o.kid r.i, v.1,
    enc P.b (image s.1.1.2 y) + v.2, .pure y, fun y => enc P.b (image s.1.1.2 y)⟩) (c.lost ∨ (Label.nonce o.kid r.i, v.1) ∈ c.noted)
    (known := ⟨.nonce o.kid r.i, v⟩ :: c.known) (fun _ m => .tail _ m) (.inr ⟨_, _, nt, pads_nonce (ℓ := ℓ) d q
      (update d.bodies (ℓ, r.made) b) o.kid r.i v.1 v.2⟩) fun k ne => ⟨rfl, fun _ => update_of_ne (fun c => ne (congrArg Prod.fst c)) ..⟩
  refine follows_pure rfl (h.put (log := s.2.log) (next := s.2.next)
    (fun _ e => by cases hr.symm.trans e; exact ⟨rfl, Nat.le_succ _⟩) ⟨G.1, le_rfl, G.2.1, G.2.2.1, G'⟩ (h.below ℓ r hr) (wp ..)
    (by rw [← e3, ← e4]; rfl) h.cells (gr ..) (used_put eh le_rfl) (fun _ _ _ _ e => .inl e)
    (fun x dg pd e => kept_put x dg pd (by rw [pads_nonce] at e; exact e)) (fun x dg pd m => ?_) (fun _ => le_rfl) exposed_put
    (fun _ => ⟨rfl, rfl, Other.free (Y := fun _ => False) ⟨ot.spent, fun _ => ot.shown (.inl (by rw [ho]; exact Option.some_ne_none _)),
      fun e => (nomatch e), fun n e c b => ?_, fun n e c => ?_⟩ (fun _ => id) (not_exposed (update_self ..) hp)⟩)
    fun c => absurd c mine)
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact .inr (.inl (by rw [pads_nonce, update_self]; rfl))
    · exact .inl m
  · by_cases k : n = r.made
    · subst k; obtain rfl := put_some c; exact b.elim (absurd rfl) False.elim
    · exact (update_of_ne k ..).trans (ot.shown' n e ((update_of_ne k ..).symm.trans c) b)
  · by_cases k : n = r.made
    · subst k; obtain rfl := put_some c
      exact ⟨Nat.lt_succ_self _, o, rfl, fun _ _ => ⟨by simp only [update_self]; exact holds_put eh ..,
        by rw [pads_nonce, update_self]; rfl⟩⟩
    · obtain ⟨l, o', ho', f⟩ := ot.held' n e ((update_of_ne k ..).symm.trans c)
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      refine ⟨Nat.lt_succ_of_lt l, o, rfl, fun a b => ⟨?_, (gr r 0).some _ (f a b).2⟩⟩
      simp only [update_of_ne (show (ℓ, n) ≠ (ℓ, r.made) from fun c => k (congrArg Prod.snd c))]
      exact (f a b).1.skip (fun v => k (by have := (handle_eq.1 eh).2; omega)) ..
end Nilas.Steps
