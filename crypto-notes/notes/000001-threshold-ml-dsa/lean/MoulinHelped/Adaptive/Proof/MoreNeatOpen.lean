import MoulinHelped.Adaptive.Proof.MoreNeatLong
/-! # The shape of the state after the commit point: signing sessions open, and rounds of four begin -/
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
variable {pool : ReadyBatch} {ts : List ℕ} {msg : Bytes} {s₀ : State G}

/-- The run that a request r opens. -/
abbrev child (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, a.own, [], none, none⟩
theorem Shape.opens {r : Broadcast G} (h : Shape g F cs s L op) (ha : s.runs[c]? = some a) (hp : a.result = some (some pool))
    (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ k ∈ ts, pool.image k ≠ none) (req : r.request = (ts, msg))
    (seat : r.fast = true → a.party ∈ a.transcript.task.signers) (runs : s₀.runs = s.runs.set c (a.left pool ts) ++ [child a r])
    (tags : s₀.tags = s.tags) (side : s₀.fast = s.fast) : ∃ C ∈ cs[a.own.1]?, Seated g F C a ∧ a.party ∉ F ∧ C.Wave (child a r).transcript ∧
      C.at (child a r).transcript = 3 ∧ C.rep (child a r).transcript 3 = r ∧ Shape g F cs s₀ L (op ++ [(a.party, a.transcript.task, ts.length)]) ∧ Flows s s₀ ∧
      ∀ b ∈ s₀.runs, ∃ x ∈ s.runs, x.party = b.party ∧ x.own = b.own := by
  obtain ⟨C, hC, S⟩ := h.runs a (List.mem_of_getElem? ha)
  obtain ⟨wait, at2, k1, k2, k3, k4⟩ := S.kept pool hp
  have batch : C.t matches .batch .. := by_contra fun nb => (S.plain (.inl nb)).1 pool hp
  have up : a.party ∉ F := fun m => by rw [(S.gone m).2] at hp; cases hp
  have nw : ¬ C.Wave a.transcript := fun w => by have := w.2; omega
  have at3 : C.at (child a r).transcript = 3 := (S.under.1.at_cons r).trans (by rw [at2])
  have rp : C.rep (child a r).transcript 3 = r := by have := S.under.1.rep_cons r; rwa [at2] at this
  have hts : C.ts (child a r).transcript = ts := by rw [Crowd.ts, rp, req]
  have wv : C.Wave (child a r).transcript := ⟨batch, at3.ge⟩
  have af : After C a (a.left pool ts) := ⟨rfl, rfl, .refl _, id, List.suffix_rfl, fun _ => ⟨_, rfl⟩⟩
  have h₁ := h.put_long (s₁ := s.put c (a.left pool ts)) ha rfl af hC
    (seated_load ⟨S.under.1, S.under.2.1⟩ up batch (at2.trans_lt (by decide)) (wait ▸ nofun) fun p e => by
      cases e
      refine ⟨wait, at2, k1, k2, k3, fun k => ?_⟩
      dsimp only; split_ifs; exacts [.inl rfl, k4 k])
    (.inr (.inr fun ts' t => ⟨wait, fun p e k hk => by cases e; dsimp only; split_ifs; exacts [rfl, t.2 pool hp k hk]⟩)) (fun sh => nw sh.1) (fun _ => .inl) rfl
  have told (k) (hk : k ∈ ts) : C.told k ≠ none := fun e => ok.2.2 k hk ((k4 k).elim id fun q => q.trans (by simp only [poolAt, e, Option.map_none]))
  have Sb : Seated g F C (child a r) := ⟨⟨S.under.1.cons r, S.under.2.1, fun _ => hts.symm ▸ ⟨ok.1, ok.2.1, told⟩⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => nofun,
    fun _ => ⟨nofun, nofun⟩, nofun, fun sh => ⟨rfl, S.under.1.t ▸ seat (rp ▸ sh.2), Nat.zero_le _, Nat.zero_le _, nofun⟩⟩
  have h₂ := h₁.add (s₁ := s₀) runs hC Sb rfl (fun x hx => ?_) tags side
  · rw [show opening cs (child a r) = some (a.party, a.transcript.task, ts.length) from by
      simp only [opening, Option.mem_def.1 hC, Option.bind_some]; rw [if_pos wv, hts]] at h₂
    have own : ∀ b ∈ s₀.runs, ∃ x ∈ s.runs, x.party = b.party ∧ x.own = b.own := fun b hb => by
      rcases List.mem_append.1 (runs ▸ hb) with m | m
      · rcases List.mem_or_eq_of_mem_set m with m | rfl
        exacts [⟨b, m, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, rfl, rfl⟩]
      · exact ⟨a, List.mem_of_getElem? ha, List.mem_singleton.1 m ▸ ⟨rfl, rfl⟩⟩
    refine ⟨C, hC, S, up, wv, at3, rp, h₂, ⟨fun x hx => ?_, fun b hb => ?_, by rw [side], fun x hx q => ?_⟩, own⟩
    · obtain ⟨b, hb, q⟩ := (flows_set (s₁ := s.put c (a.left pool ts)) ha rfl af List.suffix_rfl).stay x hx
      exact ⟨b, runs ▸ List.mem_append_left _ hb, q⟩
    · obtain ⟨x, hx, e, e'⟩ := own b hb
      exact ⟨x, hx, e, by rw [e']⟩
    · obtain ⟨b, hb, q⟩ := (flows_set (s₁ := s.put c (a.left pool ts)) ha rfl af List.suffix_rfl).ready x hx q
      exact ⟨b, runs ▸ List.mem_append_left _ hb, q⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  by_cases e : k = c
  · subst e
    cases (set_get ha).symm.trans hk
    refine ⟨fun _ _ => ⟨rfl, fun C' hC' => ?_⟩, fun _ _ => ⟨rfl, fun C' hC' => ?_⟩⟩ <;> cases hC.symm.trans hC'
    · exact ⟨fun _ => ⟨wv, wait, fun p e k hk => by cases e; exact if_pos (hts ▸ hk)⟩, fun w => absurd w nw⟩
    · exact ⟨fun n => absurd wv n, fun _ w => absurd w nw⟩
  · have hk' : s.runs[k]? = some x := (List.getElem?_set_ne (Ne.symm e)).symm.trans hk
    have key (e1 : a.party = x.party) (e2 : a.own.1 = x.own.1) : a.own.2 = x.own.2 ∧ C.Wave x.transcript ∧ ts.Disjoint (C.ts x.transcript) := by
      obtain ⟨o, q⟩ := h.apart c k a x ha hk' (Ne.symm e) e1 e2
      obtain ⟨w, sp⟩ := (q C hC).1 nw
      exact ⟨o, w, fun k m m' => ok.2.2 k m (sp.2 pool hp k m')⟩
    refine ⟨fun e1 e2 => ?_, fun e1 e2 => ?_⟩
    · obtain ⟨o, w, dj⟩ := key e1.symm e2.symm
      refine ⟨o.symm, fun C' hC' => ?_⟩
      cases hC.symm.trans (show cs[a.own.1]? = some C' from e2 ▸ hC')
      exact ⟨fun n => absurd w n, fun _ _ => hts ▸ dj.symm⟩
    · obtain ⟨o, w, dj⟩ := key e1 e2
      refine ⟨o, fun C' hC' => ?_⟩
      cases hC.symm.trans hC'
      exact ⟨fun n => absurd wv n, fun _ _ => hts ▸ dj⟩
theorem Shape.open {r} (h : Shape g F cs s L op) (go : Goes (box G g) (State.open (Sim.hooksAt D) c ts msg s n) l τ ((r, s₁), n₁) l₁) :
    Shape g F cs s₁ L (op ++ r.2) ∧ Flows s s₁ := by
  have still (go : Goes (box G g) ((pure ((.quiet, []), s) : Sims G _) n) l τ ((r, s₁), n₁) l₁) : Shape g F cs s₁ L (op ++ r.2) ∧ Flows s s₁ := by
    cases (goes_pure.1 go).2.1
    exact ⟨by rwa [List.append_nil], .of_eq rfl List.suffix_rfl⟩
  unfold State.open at go
  rcases ha : s.runs[c]? with _ | a <;> simp only [ha] at go
  · exact still go
  rcases hp : a.result with _ | _ | pool <;> simp only [hp] at go
  · exact still go
  · exact still go
  split_ifs at go with ok
  swap
  · exact still go
  obtain ⟨⟨⟨r₁, s₂⟩, n₂⟩, g₁, e⟩ := goes_map.1 go
  clear go still
  cases e
  obtain ⟨C, hC, S, up, wv, at3, rp, h₀, fl, -⟩ := h.opens (r := { request := (ts, msg) }) (msg := msg)
    (s₀ := { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }) ha hp ok rfl nofun rfl rfl rfl
  have get : (s.runs.set c (a.left pool ts) ++ [a.wave ts msg])[s.runs.length]? = some (a.wave ts msg) := by
    have : (s.runs.set c (a.left pool ts)).length = s.runs.length := List.length_set
    exact this ▸ List.getElem?_concat_length ..
  have long : ¬ C.Short (a.wave ts msg).transcript := fun sh => by have := sh.2; rw [show C.rep (a.wave ts msg).transcript 3 = _ from rp] at this; cases this
  have Sb := h₀.seated (List.mem_of_getElem? get) hC
  obtain ⟨h₁, fl₁⟩ := h₀.settle (a₀ := a.wave ts msg) get hC (set_same get).symm rfl rfl ⟨rfl, rfl, .refl _, id, List.suffix_rfl, id⟩ long nofun
    (fun φ a₁ ld => seated_plain (a₀ := repoint φ (a.wave ts msg)) Sb.under up (.inr at3.ge) long rfl nofun ld) (.inl wv) g₁
  exact ⟨h₁, fl.trans fl₁⟩

/-! ## Rounds of four -/
theorem short_congr' {t : Task G} {p p' : ReadyBatch} (key : p.key = p'.key) (A : p.A = p'.A)
    (e : p.maskedKey = p'.maskedKey) (hon : p.on ts = p'.on ts) : fastSigning t i p ts msg = fastSigning t i p' ts msg := by
  have : shortGv t i p ts = shortGv t i p' ts := by
    funext mu z; unfold shortGv tildes; rw [A, e, hon]
  rw [short_eq, short_eq, key, A, hon, this]
theorem poolAt_pre (p : d.Pre d') (h : 2 ≤ C.at d) : poolAt g C d = poolAt g C d' := by
  simp only [poolAt, diffAt, Crowd.rep_pre p h (by decide)]
theorem chal_pre (p : d.Pre d') (h : 4 ≤ C.at d) : chal g C d = chal g C d' ∧ liveAt g C d = liveAt g C d' := by
  have e := Crowd.rep_pre p (h.trans' (by decide : 3 ≤ 4)) (by decide)
  have c : chal g C d = chal g C d' := by
    funext k; rw [chal, chal, Crowd.mu_congr g _ e, Crowd.ts_congr e, Crowd.rep_pre p h (by decide), poolAt_pre p (by omega)]
  exact ⟨c, by rw [liveAt, liveAt, c, Crowd.ts_congr e]⟩
theorem flow_next {f k} (u : C.Under d) (h : (flowAt g C i d).head g = .send f k) (r : Broadcast G) (l : Party G → Vals) :
    k r l = flowAt g C i ⟨d.task, r :: d.past⟩ := by
  have nx := u.at_cons r; have r0 := u.rep_cons r; have p := d.pre_cons r
  generalize (⟨d.task, r :: d.past⟩ : Transcript G) = d' at nx r0 p
  unfold flowAt at h ⊢
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | m <;> rw [hn] at nx r0 <;> simp only [hn, nx] at h ⊢
  · cases h
  · cases h
  · cases h
  · have e := Crowd.rep_pre (C := C) p hn.ge (by decide)
    rw [short_eq] at h; cases h
    rw [← poolAt_pre p (by omega), ← Crowd.ts_congr e, ← Crowd.mu_congr g _ e, show C.rep d' 4 = r from r0]; rfl
  · change PartySteps.head g (if liveAt g C d ≠ [] then _ else _) = _ at h
    split_ifs at h
    · cases h
      rw [← (chal_pre p hn.ge).1, ← (chal_pre p hn.ge).2, show C.rep d' 5 = r from r0]; rfl
    · cases h
  · cases h
    rw [← (chal_pre p (by omega)).1, ← (chal_pre p (by omega)).2, ← Crowd.rep_pre (C := C) p hn.ge (by decide), show C.rep d' 6 = r from r0]
  · cases h; rfl
  · cases h
theorem getD_rep (u : C.Under d) (h : 3 ≤ C.at d) : d.past.getD (C.at d - 3) {} = C.rep d 3 := by
  have := u.length
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega
theorem called_same {β : Type} (s : State G) (a : OnlineRun G) (p : PostCommit G β) :
    (s.called g a p).runs = s.runs ∧ (s.called g a p).tags = s.tags ∧ (s.called g a p).fast = s.fast := by
  unfold State.called
  generalize p.asks g = x
  induction x generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y x ih => exact ⟨(ih _).1.trans (did_runs ..), (ih _).2.1.trans (by cases y <;> rfl), (ih _).2.2.trans (by cases y <;> rfl)⟩
theorem shares_eq {F₁ L₁ op₁} (h : Shape g F cs s L op) (h₁ : Shape g F₁ cs s₁ L₁ op₁) (fl : Flows s s₁)
    (own : ∀ b ∈ s₁.runs, ∃ x ∈ s.runs, x.party = b.party ∧ x.own = b.own) (no : ℕ) (i : Party G) : s₁.sharesOf no i = s.sharesOf no i := by
  by_cases e : ∃ b ∈ s₁.runs, b.party = i ∧ b.own.1 = no
  · obtain ⟨b, hb, rfl, rfl⟩ := e
    obtain ⟨x, hx, e, e'⟩ := own b hb
    rw [h₁.shares hb, ← e, ← e', h.shares hx]
  · have e' : ¬ ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no := fun ⟨x, hx, q, q'⟩ =>
      let ⟨b, hb, r, r', _⟩ := fl.stay x hx; e ⟨b, hb, r.trans q, r'.trans q'⟩
    unfold State.sharesOf
    rw [List.find?_eq_none.2 fun x hx q => e ⟨x, hx, of_decide_eq_true q⟩, List.find?_eq_none.2 fun x hx q => e' ⟨x, hx, of_decide_eq_true q⟩]
variable (g) in
/-- The state in which a run steps. -/
structure Begun (z : Stand G) (u : Start G) (C : Crowd G) : Prop where
  shape : Shape g z.fallen (crowds z.w) u.s z.links (z.opened ++ u.op)
  flows : Flows z.s u.s
  own : ∀ b ∈ u.s.runs, ∃ x ∈ z.s.runs, x.party = b.party ∧ x.own = b.own
  crowd : (crowds z.w)[u.a.own.1]? = some C
  short : C.Short u.a.transcript
  flow : u.p = flowAt g C u.a.party u.a.transcript
  up : u.a.party ∉ z.fallen
  log : u.a.log.length = C.at u.a.transcript - 3
  free : ∀ k, (u.c, k) ∉ u.s.fast.waits
  marks : u.s.fast.marks = z.s.fast.marks
theorem Neat.begun (h : Neat g z) (e : prelude z t = some u) : ∃ C, Begun g z u C ∧ mover z (.move t.move) = some u.a.party := by
  cases t with
  | sign c ts msg x =>
    simp only [prelude, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, pool, hp, e⟩ := e
    split_ifs at e with ok
    cases e
    replace hp : a.result = some (some pool) := Option.join_eq_some_iff.1 hp
    obtain ⟨C, hC, S, up, wv, at3, rp, h₀, fl, own⟩ := h.toShape.opens (r := { request := (ts, msg), fast := true }) (msg := msg)
      (s₀ := { z.s with runs := z.s.runs.set c (a.left pool ts) ++ [a.short ts msg] }) ha hp ⟨ok.1, ok.2.1, ok.2.2.1⟩ rfl (fun _ => ok.2.2.2) rfl rfl rfl
    obtain ⟨-, at2, k1, k2, k3, k4⟩ := S.kept pool hp
    change C.at (a.short ts msg).transcript = 3 at at3
    change C.rep (a.short ts msg).transcript 3 = _ at rp
    refine ⟨C, ⟨h₀, fl, own, hC, ⟨wv, by rw [rp]⟩, ?_, up, by rw [at3]; rfl, fun k hk => ?_, rfl⟩, by simp only [mover, Turn.move, ha]; rfl⟩
    · have pl : poolAt g C a.transcript = poolAt g C (a.short ts msg).transcript := poolAt_pre (a.transcript.pre_cons _) at2.ge
      unfold flowAt
      simp only [at3, Crowd.ts, Crowd.msg, rp, ← pl, S.under.1.t]
      exact short_congr' k1 k2 k3 (funext fun k => by
        unfold ReadyBatch.on; split_ifs with m
        exacts [by rw [(k4 k).resolve_left (ok.2.2.1 k m)], rfl])
    · obtain ⟨b, hb, -⟩ := h.waits _ k hk
      simp at hb
  | reply c r x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, k, hk, rfl⟩ := e
    have mem : (c, k) ∈ z.s.fast.waits := by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hk
      rw [e]; simp
    obtain ⟨b, hb, C, hC, up, sh, len, fl⟩ := h.waits c k mem
    cases ha.symm.trans hb
    have S := h.seated (List.mem_of_getElem? ha) hC
    have p := a.transcript.pre_cons r
    have nx : C.at (a.on r).transcript = C.at a.transcript + 1 := S.under.1.at_cons r
    have h3 := sh.1.2
    have af : After C a (a.on r) := ⟨rfl, rfl, p, fun _ => sh.1, List.suffix_rfl, id⟩
    obtain ⟨wait, seat, le, le', lg⟩ := S.short sh
    have pl := S.plain (.inr h3)
    have h₀ := h.toShape.put_calm (s₁ := z.s.onward c a r) ha rfl af hC
      ⟨⟨S.under.1.cons r, S.under.2.1, fun w => af.ts w ▸ S.under.2.2 sh.1⟩, S.gone, fun _ lt => absurd lt (by omega), fun _ => pl,
        fun q e => absurd e (pl.1 q), fun _ => ⟨wait, seat, le.trans (by omega), le', fun m y hy => (lg m y hy).trans (by
          have lt : m < a.log.length := List.length_reverse ▸ (List.getElem?_eq_some_iff.1 hy).1
          have := S.under.1.length
          exact congrArg _ (p.upto (by omega)))⟩⟩
      (.inl (sh.1.of_pre p)) (fun _ => .inl) (fun c' k' q => ⟨(List.mem_filter.1 q).1, of_decide_eq_true (List.mem_filter.1 q).2⟩) rfl
      fun i d q => ⟨q.1, q.2.1, sh, ?_, q.2.2.2.2⟩
    · refine ⟨C, ⟨by rwa [List.append_nil], flows_set ha rfl af List.suffix_rfl, fun b hb => ?_, hC, short_of_pre sh p, flow_next S.under.1 fl r 0, up,
        by rw [nx]; exact len, fun k' q => absurd (of_decide_eq_true (List.mem_filter.1 q).2) (not_not.2 rfl), rfl⟩, by simp only [mover, Turn.move, ha]; rfl⟩
      rcases List.mem_or_eq_of_mem_set hb with m | rfl
      exacts [⟨b, m, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, rfl, rfl⟩]
    · obtain ⟨-, -, -, pre, ge, lt⟩ := q
      have un := under_back (S.under.1.cons r) pre (by omega)
      have l : d.past.length ≤ a.transcript.past.length := by
        rw [un.length, S.under.1.length]; change _ < a.log.length at lt; omega
      exact ⟨l, pre.2.trans (p.upto l).symm⟩
end MoulinHelped.Adaptive.More
