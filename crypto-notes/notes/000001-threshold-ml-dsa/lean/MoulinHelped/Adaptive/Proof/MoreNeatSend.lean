import MoulinHelped.Adaptive.Proof.MoreNeatOpen
/-! # The shape of the state after the commit point: messages of rounds of four, falls, and new sessions -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}
attribute [local instance] noBad

theorem Flows.stepped (fl : Flows s s₁) (h : Stepped s C i d) : Stepped s₁ C i d := by
  obtain ⟨a, ha, e, no, sh, p, h3, lt⟩ := h
  obtain ⟨b, hb, e', no', p', lg⟩ := fl.stay a ha
  exact ⟨b, hb, e'.trans e, no'.trans no, short_of_pre sh p', p.trans p', h3, lt.trans_le lg.length_le⟩
/-- The run has not yet stepped on its transcript, nor at its place. -/
theorem Shape.fresh (h : Shape g F cs s L op) (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) (sh : C.Short a.transcript)
    (log : a.log.length = C.at a.transcript - 3) (low : ∀ k, C.told k ≠ none → k < 32) :
    ¬ Stepped s C a.party a.transcript ∧ ∀ d, Stepped s C a.party d → C.at a.transcript ≤ 6 → place C d ≠ place C a.transcript := by
  have mem := List.mem_of_getElem? hC
  have no := h.index _ _ hC
  have two (d) (st : Stepped s C a.party d) (le : C.at a.transcript ≤ 6) : place C d ≠ place C a.transcript := fun e => by
    obtain ⟨b, hb, pb, nb, -, sb, -, lt, ts, r⟩ := h.stepped mem st
    obtain ⟨t1, -, t3⟩ := (h.seated ha hC).under.2.2 sh.1
    have hd (l : List ℕ) (ne : l ≠ []) : l.headD 0 ∈ l := by cases l; exacts [absurd rfl ne, List.mem_cons_self]
    have m := hd _ r.tries.1; have m' := hd _ t1
    have l1 := low _ (r.tries.2.2 _ m); have l2 := low _ (t3 _ m')
    have e1 := congrArg (·.1.val) e; have e2 := congrArg (·.2.val) e
    simp only [place, Fin.ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at e1 e2
    obtain rfl := h.same_run ha hb hC pb.symm (no.symm.trans nb.symm) sh.1 sb.1 m' (ts ▸ e1 ▸ m)
    have := r.most; have := r.short.1.2; have := sh.1.2
    omega
  exact ⟨fun st => two _ st (h.stepped mem st).choose_spec.2.2.2.2.2.2.2.2.most rfl, two⟩
theorem Begun.starts (h : Neat g z) (e : prelude z t = some u) (b : Begun g z u C) (mv : mover z (.move t.move) = some u.a.party) : Starts g z t u C := by
  have get := prelude_get e
  have mem := List.mem_of_getElem? get
  have S := b.shape.seated mem b.crowd
  have h3 := b.short.1.2
  obtain ⟨f1, f2⟩ := b.shape.fresh mem b.crowd b.short b.log (h.roster.one _ _ b.crowd).2.2.2.2.2
  obtain ⟨x, hx, px, ox⟩ := b.own _ mem
  obtain ⟨c1, c2, c3⟩ := called_same (g := g) u.s u.a u.p
  refine ⟨b.crowd, get, ⟨S.under.1, b.short⟩, S.under.2.2 b.short.1, b.flow, mem_sdiff.2 ⟨S.under.1.t ▸ (S.short b.short).2.1, b.up⟩,
    ⟨fun st => f1 (b.flows.stepped st), fun d st => f2 d (b.flows.stepped st)⟩, ⟨b.log, ?_⟩, fun lt le => ?_,
    ⟨by rw [← ox, ← px, h.shares hx], ⟨x, hx, px, by rw [ox]⟩, fun no i => ?_⟩, by rw [c3, b.marks], mv⟩
  · simp only [OnlineRun.place, place, b.log, getD_rep S.under.1 h3, Crowd.ts]
  · have := b.shape.marked C (List.mem_of_getElem? b.crowd) u.a.party (pred u.a.transcript)
      ⟨u.a, mem, rfl, (b.shape.index _ _ b.crowd).symm, b.short, pred_pre _, by rw [at_pred]; omega, by rw [at_pred, b.log]; omega⟩ (by rw [at_pred]; omega)
    unfold State.Marked at this ⊢; rwa [b.marks] at this
  · rw [← shares_eq h.toShape b.shape b.flows b.own]; unfold State.sharesOf; rw [c1]
theorem Shape.send {f k v} {s₂ : State G} (h : Shape g F cs s L op) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (sh : C.Short a.transcript)
    (up : a.party ∉ F) (log : a.log.length = C.at a.transcript - 3) (low : ∀ k, C.told k ≠ none → k < 32) (free : ∀ k, (c, k) ∉ s.fast.waits)
    (flow : (flowAt g C a.party a.transcript).head g = .send f k) (pad : ¬ f.holds (s.last a) ∧ s₂ = s ∨ ∃ y, s₂ = More.marked s a y)
    (link : a.transcript ∈ L.map (·.1) ∧ L₁ = L ∨ a.transcript ∉ L.map (·.1) ∧ ∃ π, L₁ = L ++ [(a.transcript, π)]) :
    Shape g F cs (s₂.flew c a f k v).2 L₁ op ∧ Flows s (s₂.flew c a f k v).2 := by
  obtain ⟨rfl, h3, h5, holds⟩ := flow_send flow
  have mem := List.mem_of_getElem? ha
  have memC := List.mem_of_getElem? hC
  have no := h.index _ _ hC
  have S := h.seated mem hC
  obtain ⟨wait, seat, -, -, lg⟩ := S.short sh
  have new := (h.fresh mem hC sh log low).1
  generalize hs : (s₂.flew c a (said g C a.party a.transcript) k v).2 = s₃
  let a₁ : OnlineRun G := { a with log := (said g C a.party a.transcript, { sum := v }) :: a.log }
  have af : After C a a₁ := ⟨rfl, rfl, .refl _, id, List.suffix_cons _ _, id⟩
  obtain ⟨runs, tags, waits, marks⟩ : s₃.runs = s.runs.set c a₁ ∧ s₃.tags = s.tags ∧ s₃.fast.waits = (c, k) :: s.fast.waits ∧
      (6 ≤ C.at a.transcript ∧ s₃.fast.marks = s.fast.marks ∨ ∃ y, s₃.fast.marks = ((a.party, a.transcript), y) :: s.fast.marks) := by
    subst hs
    rcases pad with ⟨n, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨rfl, rfl, rfl, .inl ⟨not_lt.1 fun lt => n (holds lt _), rfl⟩⟩, ⟨rfl, rfl, rfl, .inr ⟨y, rfl⟩⟩]
  have suf : s.fast.marks <:+ s₃.fast.marks := by
    rcases marks with ⟨-, e⟩ | ⟨y, e⟩ <;> rw [e]
    exact List.suffix_cons _ _
  have mono {i d} (m : s.Marked i d) : s₃.Marked i d := (suf.map _).subset m
  have here : Stepped s₃ C a.party a.transcript := (stepped_set ha runs af).2 (.inr ⟨rfl, no.symm, sh, .refl _, h3, log ▸ Nat.lt_succ_self _⟩)
  have step (C') (hC' : C' ∈ cs) (i d) : Stepped s₃ C' i d ↔ Stepped s C' i d ∨ C' = C ∧ i = a.party ∧ d = a.transcript := by
    refine ⟨fun st => ((stepped_set ha runs af).1 st).elim .inl fun ⟨e, no', sh', p, ge, lt⟩ => ?_,
      fun q => q.elim (fun st => (stepped_set ha runs af).2 (.inl st)) fun ⟨e1, e2, e3⟩ => e1 ▸ e2 ▸ e3 ▸ here⟩
    cases hC.symm.trans (show cs[a.own.1]? = some C' from no' ▸ h.crowd hC')
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | q
    · exact .inl ⟨a, mem, e, no', sh', p, ge, lt⟩
    · refine .inr ⟨rfl, e.symm, p.eq (.refl _) ?_⟩
      rw [(under_back S.under.1 p (by omega)).length, S.under.1.length]; omega
  refine ⟨h.put ha runs af hC ⟨S.under, S.gone, fun _ lt => absurd lt h3.not_gt, fun _ => S.plain (.inr h3), fun p e => absurd e ((S.plain (.inr h3)).1 p),
    fun _ => ⟨wait, seat, show a.log.length + 1 ≤ C.at a.transcript - 2 by omega, show a.log.length + 1 ≤ 4 by omega, fun m y hy => ?_⟩⟩ (.inl sh.1)
    (fun x hx => .inl (tags ▸ hx)) (fun c' k' q => ?_) (fun C' hC' i d st lt => ?_) ?_ (fun i d m => ?_) ?_, flows_set ha runs af suf⟩
  · simp only [a₁, List.reverse_cons] at hy
    rcases Nat.lt_or_ge m a.log.reverse.length with lt | ge
    · exact lg m y (List.getElem?_append_left lt ▸ hy)
    · rw [List.getElem?_append_right ge, List.getElem?_singleton] at hy
      split_ifs at hy with q
      cases hy
      rw [List.length_reverse] at q ge
      rw [show C.len + 3 + m = C.len + C.at a.transcript by omega, Crowd.upto_at S.under.1]
  · rcases List.mem_cons.1 (waits ▸ q) with e | q
    · cases e; exact .inr ⟨rfl, up, sh, show a.log.length + 1 = C.at a.transcript - 2 by omega, flow⟩
    · exact .inl ⟨q, fun e => free k' (e ▸ q)⟩
  · rcases (step C' hC' i d).1 st with st | ⟨rfl, rfl, rfl⟩
    · exact mono (h.marked C' hC' i d st lt)
    · rcases marks with ⟨ge, -⟩ | ⟨y, e⟩
      · omega
      · unfold State.Marked; rw [e]; exact List.mem_cons_self
  · rcases marks with ⟨-, e⟩ | ⟨y, e⟩ <;> rw [e]
    · exact h.once
    · refine List.nodup_cons.2 ⟨fun m => ?_, h.once⟩
      obtain ⟨C', hC', st⟩ := h.marks _ _ m
      obtain rfl := h.alone C memC C' hC' _ S.under.1 (h.stepped hC' st).choose_spec.2.2.2.2.2.2.2.2.under
      exact new st
  · have old (m : s.Marked i d) : ∃ C ∈ cs, Stepped s₃ C i d := let ⟨C', hC', st⟩ := h.marks i d m; ⟨C', hC', (step C' hC' i d).2 (.inl st)⟩
    unfold State.Marked at m
    rcases marks with ⟨-, e⟩ | ⟨y, e⟩ <;> rw [e] at m
    · exact old m
    · rcases List.mem_cons.1 m with q | q
      · cases q; exact ⟨C, memC, here⟩
      · exact old q
  have keys (d) : (∃ C ∈ cs, ∃ i, Stepped s₃ C i d) ↔ d ∈ L.map (·.1) ∨ d = a.transcript := by
    rw [h.links.2.1]
    refine ⟨fun ⟨C', hC', i, st⟩ => ((step C' hC' i d).1 st).imp (fun st => ⟨C', hC', i, st⟩) (·.2.2), fun q => q.elim (fun ⟨C', hC', i, st⟩ =>
      ⟨C', hC', i, (step C' hC' i d).2 (.inl st)⟩) fun e => ⟨C, memC, a.party, e ▸ here⟩⟩
  rcases link with ⟨m, rfl⟩ | ⟨m, π, rfl⟩
  · exact ⟨h.links.1, fun d => by rw [keys]; exact ⟨.inl, fun q => q.elim id (· ▸ m)⟩, h.links.2.2⟩
  rw [show (L ++ [(a.transcript, π)]).map (·.1) = L.map (·.1) ++ [a.transcript] from List.map_append]
  refine ⟨List.nodup_append.2 ⟨h.links.1, List.nodup_singleton _, fun x hx y hy e => m (List.mem_singleton.1 hy ▸ e ▸ hx)⟩,
    fun d => by rw [keys, List.mem_append, List.mem_singleton], fun q d hq C' hC' un lt => ?_⟩
  rcases Nat.lt_or_ge q (L.map (·.1)).length with lq | ge
  · rw [List.take_append_of_le_length lq.le]
    exact h.links.2.2 q d (List.getElem?_append_left lq ▸ hq) C' hC' un lt
  · rw [List.getElem?_append_right ge, List.getElem?_singleton] at hq
    split_ifs at hq with e
    cases hq
    obtain rfl := h.alone C memC C' hC' _ S.under.1 un
    rw [List.take_append, List.take_of_length_le ge]
    exact List.mem_append_left _ ((h.links.2.1 _).2 ⟨C', hC', a.party, a, mem, rfl, no.symm, sh, pred_pre _, by rw [at_pred]; omega, by rw [at_pred, log]; omega⟩)
/-- More sessions have passed. -/
theorem Shape.more (h : Shape g F cs s L op) (pre : cs <+: cs₁) (index : ∀ (no : ℕ) (C : Crowd G), cs₁[no]? = some C → C.no = no)
    (alone : ∀ C ∈ cs₁, ∀ C' ∈ cs₁, ∀ d, C.Under d → C'.Under d → C' = C) : Shape g F cs₁ s L op := by
  have up {k : ℕ} {C} (e : cs[k]? = some C) : cs₁[k]? = some C := by
    obtain ⟨m, rfl⟩ := pre
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  have same {a} (ha : a ∈ s.runs) : cs₁[a.own.1]? = cs[a.own.1]? := let ⟨_, e, _⟩ := h.runs a ha; (up e).trans e.symm
  have back {C i d} (hC : C ∈ cs₁) (st : Stepped s C i d) : C ∈ cs := by
    obtain ⟨a, ha, -, no, -⟩ := st
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hC
    exact List.mem_of_getElem? ((same ha).symm.trans (by rw [no, index k C hk, hk]))
  refine ⟨index, alone, fun a ha => same ha ▸ h.runs a ha, fun c c' a b ha hb ne e e' => ?_, fun x hx => ?_, fun c k hk => ?_,
    fun C hC i d st => h.marked C (back hC st) i d st, h.once, fun i d m => (h.marks i d m).imp fun C q => ⟨pre.subset q.1, q.2⟩,
    ⟨h.links.1, fun d => (h.links.2.1 d).trans ⟨fun ⟨C, hC, q⟩ => ⟨C, pre.subset hC, q⟩, fun ⟨C, hC, i, st⟩ => ⟨C, back hC st, i, st⟩⟩,
      fun k d hk C hC un => ?_⟩, h.opened.trans (List.filterMap_congr fun a ha => by simp only [opening, same ha])⟩
  · rw [same (List.mem_of_getElem? ha)]; exact h.apart c c' a b ha hb ne e e'
  · obtain ⟨a, ha, q⟩ := h.tags x hx; exact ⟨a, ha, same ha ▸ q⟩
  · obtain ⟨a, ha, q⟩ := h.waits c k hk; exact ⟨a, ha, same (List.mem_of_getElem? ha) ▸ q⟩
  · obtain ⟨C', hC', i, st⟩ := (h.links.2.1 d).1 (List.mem_of_getElem? hk)
    obtain rfl := alone C hC C' (pre.subset hC') d un (h.stepped hC' st).choose_spec.2.2.2.2.2.2.2.2.under
    exact h.links.2.2 k d hk C' hC' un
/-- Party i falls. -/
theorem Shape.fall (h : Shape g z.fallen cs z.s L op) (i : Party G) : Shape g (insert i z.fallen) cs (z.without i).s L op ∧
    (∀ a ∈ z.s.runs, ∃ b ∈ (z.without i).s.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ a.transcript.Pre b.transcript ∧ a.log <:+ b.log) ∧
    (∀ b ∈ (z.without i).s.runs, ∃ a ∈ z.s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∧ ∀ a ∈ z.s.runs, a.party ≠ i → a ∈ (z.without i).s.runs := by
  let φ (a : OnlineRun G) : OnlineRun G := if a.party = i then { a with wait := none, result := none } else a
  have runs : (z.without i).s.runs = z.s.runs.map φ := rfl
  have k (a) : (φ a).party = a.party ∧ (φ a).own = a.own ∧ (φ a).transcript = a.transcript ∧ (φ a).log = a.log := by
    simp only [φ]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have up {x} (hx : x ∈ z.s.runs) : φ x ∈ (z.without i).s.runs := List.mem_map_of_mem hx
  have same (C' j d) : Stepped (z.without i).s C' j d ↔ Stepped z.s C' j d := by
    simp only [Stepped, runs, List.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, q⟩ => ⟨x, hx, by simpa only [k x] using q⟩, fun ⟨x, hx, q⟩ => ⟨_, ⟨x, hx, rfl⟩, by simpa only [k x] using q⟩⟩
  refine ⟨⟨h.index, h.alone, fun x hx => ?_, fun c c' x y hx hy ne => ?_, fun x hx => ?_, fun c q hk => ?_, fun C hC j d st => h.marked C hC j d ((same ..).1 st),
    h.once, fun j d m => (h.marks j d m).imp fun C q => ⟨q.1, (same ..).2 q.2⟩, by simpa only [same] using h.links, ?_⟩,
    fun x hx => ⟨_, up hx, (k x).1, by rw [(k x).2.1], (k x).2.2.1 ▸ .refl _, by rw [(k x).2.2.2]⟩, fun x hx => ?_, fun x hx ne => (show φ x = x from if_neg ne) ▸ up hx⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (runs ▸ hx)
    obtain ⟨C, hC, S⟩ := h.runs a ha
    refine ⟨C, by rw [(k a).2.1]; exact hC, ?_⟩
    by_cases e : a.party = i
    · rw [show φ a = _ from if_pos e]
      exact ⟨S.under, fun _ => ⟨rfl, rfl⟩, fun _ _ => nofun, fun _ => ⟨nofun, nofun⟩, nofun, fun sh => ⟨rfl, (S.short sh).2⟩⟩
    · rw [show φ a = a from if_neg e]
      exact ⟨S.under, fun m => S.gone ((mem_insert.1 m).resolve_left e), S.load, S.plain, S.kept, S.short⟩
  · rw [runs, List.getElem?_map, Option.map_eq_some_iff] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have := h.apart c c' x y hx hy ne
    simp only [Apart, k] at this ⊢
    refine fun e e' => ⟨(this e e').1, fun C hC => ⟨fun n => (((this e e').2 C hC).1 n).imp_right fun sp => ?_, ((this e e').2 C hC).2⟩⟩
    simp only [φ]
    split_ifs
    exacts [⟨rfl, nofun⟩, sp]
  · obtain ⟨a, ha, C, hC, e, had, q⟩ := h.tags x hx
    exact ⟨_, up ha, C, (k a).2.1 ▸ hC, (k a).1.trans e, by simpa only [Crowd.Had, k] using had, q⟩
  · obtain ⟨m, ne⟩ := List.mem_filter.1 hk
    obtain ⟨a, ha, C, hC, out, q⟩ := h.waits c q m
    have ne := of_decide_eq_true ne a ha
    exact ⟨a, by rw [Option.mem_def, runs, List.getElem?_map, ha, Option.map_some, show φ a = a from if_neg ne], C, hC,
      fun m => (mem_insert.1 m).elim ne out, q⟩
  · rw [runs, List.filterMap_map, h.opened]
    exact List.filterMap_congr fun a _ => by simp only [Function.comp, opening, k]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨a, ha, (k a).1.symm, by rw [(k a).2.1]⟩
end MoulinHelped.Adaptive.More
