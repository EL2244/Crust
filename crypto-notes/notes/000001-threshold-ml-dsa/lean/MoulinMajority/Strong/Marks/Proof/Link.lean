import MoulinMajority.Strong.Marks.Proof.Book
import MoulinMajority.Strong.Proof.Link
import MoulinMajority.Strong.Proof.Reads
/-! # Each released mark of the ideal signer is a released mark in the protocol -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora KeyState Attempt)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {α : Type}

variable {g : Oracles} {s s' : State G} {a : OnlineRun G} {c : ℕ}

/-- A run of the phase that began with d has sent its shares of the commitments. -/
def Sent (s : State G) (no : ℕ) (d : Transcript G) (A : Mat) (part : ℕ → Vec 6 Fq) : Prop :=
  ∃ a ∈ s.runs, a.own.1 = no ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past ∧ ∃ e ∈ a.log, e.1.step = .w A part
theorem Sent.grow {no d A part} (h : Sent s no d A part) (r : Grows s s') : Sent s' no d A part :=
  let ⟨a, ha, h1, h2, h3, e, he, x⟩ := h; let ⟨a', ha', _, l2, l3, l4, l5⟩ := r.2.2 a ha
  ⟨a', ha', l2.trans h1, l3.trans h2, h3.trans l4, e, l5 he, x⟩
def Opened (g : Oracles) (cs : List (Crowd G)) (s : State G) (of b : ℕ) (i : Fin 4) (mu : Bytes) : Prop := ∃ C ∈ cs, ∃ S key K τ,
  C.t = .batch S key K ∧ key.keyNo = of ∧ τ < 32 ∧ b = 8 * C.no + τ / 4 ∧ i = .ofNat 4 τ ∧ ∃ j d, s.Reached C j d ∧ C.at d = 4 ∧ τ ∈ C.ts d ∧
    C.mu g d key = mu ∧ Sent s C.no (d.upto (C.len + 3)) (g (.a key.rho)) ((C.pool g key).on (C.ts d))
def Shown (g : Oracles) (cs : List (Crowd G)) (s : State G) (of : ℕ) (tag : Bytes) (x : ℕ × ℕ) : Prop := ∃ y ∈ s.sessions, y.1 = of ∧
  y.2.2.2.length = 64 ∧ s.Signed y.2.1 ∧ ∃ C ∈ cs, C.no = x.1 ∧ C.t = y.2.1.task ∧ (∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no) ∧
    (∃ A part p, Sent s C.no y.2.1 A part ∧ x.2 < 32 ∧ tag = y.2.2.2 ++ p.ct ∧ Up.Table.pick g C.t.row A y.2.2.2
      (enc' 14 (imageOf A (fun k => (C.tot (.nonce x.2) k).2) + part x.2)) = some p) ∧ ∃ a ∈ s.runs, a.own.1 = x.1 ∧
    a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ ∃ e ∈ a.log, ∃ testVal v, e.1.step = .accept testVal ∧
      testVal x.2 = some v ∧ ∑ j ∈ range 120 with Admitted C.t.row v j, (C.tot (.noise x.2) (1 + j)).1 = 1
abbrev Booked (g : Oracles) (cs : List (Crowd G)) (s : State G) (σ : Kept) : Prop := Noted (Opened g cs s) (Shown g cs s) σ
variable {cs cs' : List (Crowd G)} {σ : Kept}
theorem Booked.grow (h : Booked g cs s σ) (m : cs ⊆ cs') (r : Grows s s') : Booked g cs' s' σ := h.mono
  (fun _ _ _ _ ⟨C, hC, S, key, K, τ, a, b, c, d, e, j, t, f1, f2, f3, f4, f5⟩ =>
    ⟨C, m hC, S, key, K, τ, a, b, c, d, e, j, t, f1.more r.1, f2, f3, f4, f5.grow r⟩)
  fun _ _ _ ⟨y, hy, e1, e2, sg, C, hC, e3, e4, all, ⟨A, part, p, w, w'⟩, a, ha, h1, h2, h3, e, he, rest⟩ =>
    let ⟨a', ha', _, l2, l3, l4, l5⟩ := r.2.2 a ha
    ⟨y, r.2.1 hy, e1, e2, fun j hj => State.Tagged.more (sg j hj) r.1, C, m hC, e3, e4, fun j hj => let ⟨b, hb, p, q⟩ := all j hj; let ⟨b', hb', l⟩ := r.2.2 b hb
      ⟨b', hb', l.1.trans p, l.2.1.trans q⟩, ⟨A, part, p, w.grow r, w'⟩, a', ha', l2.trans h1, l3.trans h2, h3.trans l4, e, l5 he, rest⟩
def picksAt (g : Oracles) (s : State G) (mu : Bytes) : List (OnlineRun G × ℕ × Option Pick) := (opened s).map fun x =>
  (x.1, x.2.2.2, Up.Table.pick g x.1.transcript.task.row x.2.1 mu (enc' 14 (imageOf x.2.1 (fun k => (secrets s x.1 (.nonce x.2.2.2) k).2) + x.2.2.1 x.2.2.2)))
theorem fixed_picks (mu) : fixed g (picks s mu) = .pure (picksAt g s mu) :=
  fixed_mapM (fun _ => by rw [fixed_map]; erw [Up.fixed_steer]; rw [PMF.pure_map]) _
theorem secrets_eq (Y : s.Tidy g cs) {C : Crowd G} (hC : C ∈ cs) (all : ∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no)
    (h1 : a.own.1 = C.no) (h2 : a.transcript.task = C.t) {x : Output} (hx : x ≠ .wideMask) : secrets s a x = C.tot x := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
  rw [secrets, h2, Crowd.tot, total_congr (v' := C.E) (x' := x) fun j hj => ?_]
  obtain ⟨b, hb, b1, b2⟩ := all j hj
  cases hb' : s.runs.find? fun b => b.party = j ∧ b.own.1 = a.own.1 with
  | none => exact absurd (decide_eq_true ⟨b1, b2.trans h1.symm⟩) (List.find?_eq_none.1 hb' _ hb)
  | some b' =>
    have hp := List.find?_some hb'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨u, hu⟩ := (Y.fine (Y.at_no hn) (List.mem_of_find?_eq_some hb') (hp.2.trans h1)).own
    rw [Option.elim, hu, hp.1, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
theorem Shown.excused (Y : s.Tidy g cs) {of m mu ct x} (h : Shown g cs s of (mu ++ ct) x) (len : mu.length = 64) :
    Excused true s of m mu (picksAt g s mu) ct := by
  obtain ⟨y, hy, e1, e2, sg, C, hC, e3, e4, all, ⟨A, part, p, ⟨b, hb, b1, b2, b3, f, hf, st⟩, h32, tag, pk⟩, a, ha, h1, h2, h3, e, he, tv, v, q, q', r⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_inj tag (len.trans e2.symm)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
  have : Nonempty (OnlineRun G) := ⟨a⟩
  have all' := all
  choose! c hc c1 c2 using all'
  refine ⟨y, hy, e1, rfl, sg, b, x.2, p, List.mem_map.2 ⟨(b, A, part, x.2), List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨f, hf, ?_⟩⟩, ?_⟩, rfl, b2, b3,
    a, ha, h1.trans (e3.symm.trans b1.symm), h2, h3, e, he, tv, v, q, q', fun j => (c j).own.2, fun j hj => ?_, ?_⟩
  · rw [st]; exact List.mem_map.2 ⟨x.2, List.mem_range.2 h32, rfl⟩
  · dsimp only; rw [secrets_eq Y hC all b1 (b2.trans e4.symm) (x := .nonce x.2) nofun, b2, ← e4, pk]
  · rw [← e4] at hj; exact ⟨c j, hc j hj, c1 j hj, Prod.ext ((c2 j hj).trans b1.symm) rfl⟩
  rw [← e4, ← r, Crowd.tot, total_congr (v' := C.E) (x' := .noise x.2) fun j hj => ?_]
  obtain ⟨u, hu⟩ := (Y.fine (Y.at_no hn) (hc j hj) (c2 j hj)).own
  rw [hu, c1 j hj, Pi.add_apply, Pi.single_eq_of_ne (show Output.noise x.2 ≠ .wideMask from nofun), add_zero]

/-! ## The simulator's steps, with the list -/
variable {M : ℕ → ℕ → Fin 4 → Bytes → Prop} {R : ℕ → Bytes → ℕ × ℕ → Prop}
theorem onBook_boxed (p : Box.X α) (σ) : onBook G.caps g (viaIdeal p) σ = (fixed g p).map (·, σ) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, σ) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem settle_support (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    ∀ r ∈ (onBook G.caps g (State.settle Sim.hooks c p s) σ).support, r.2 = σ ∨ ∃ f k, p.head g = .send f k ∧
      ∃ y ∈ (onBook G.caps g (Sim.before a f.step (s.called g a p)) σ).support, r.2 = y.2 := by
  induction p with
  | done b => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | fail => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | send f k _ =>
    intro s h r hr
    simp only [State.settle, h, Option.elim, onBook_bind, PMF.mem_support_bind_iff, onBook_pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact .inr ⟨f, k, rfl, y, hy, rfl⟩
  | ask x k ih =>
    intro s h r hr
    simp only [State.settle, h, Option.elim] at hr
    change r ∈ (onBook G.caps g (viaIdeal (s.serve a x) >>= _) σ).support at hr
    rw [onBook_bind, onBook_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind] at hr
    exact ih _ _ (by rw [did_runs]; exact h) r hr
theorem settle_plain {p : PostCommit G (Option ReadyBatch)} (ha : s.runs[c]? = some a) (hp : ∀ f k, p.head g = .send f k → f.step = .other)
    (h : Noted M R σ) : ∀ r ∈ (onBook G.caps g (State.settle Sim.hooks c p s) σ).support, Noted M R r.2 := fun r hr => by
  rcases settle_support p s ha r hr with e | ⟨f, k, e, y, hy, e'⟩
  · exact e ▸ h
  · rw [hp f k e] at hy; exact e' ▸ calm_keeps (calm_other ..) h y hy
theorem enter_noted (e : Entry G) (s : State G) (h : Noted M R σ) :
    ∀ r ∈ (onBook G.caps g (State.enter Sim.hooks e s) σ).support, Noted M R r.2 := fun r hr => by
  rw [enter_eq, onBook_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  refine settle_plain (add_get ..) (fun f k e' => ?_) (calm_keeps ?_ h u hu) r hr
  · unfold Entry.flow at e'; split at e' <;> cases e' <;> rfl
  · unfold Entry.draw; split
    · show Tidy' _ _ (if _ then _ else _); split_ifs; exacts [trivial, calm_via _]
    · trivial
theorem first_noted (w : World G) (a κ) (h : Noted M R σ) : ∀ r ∈ (onBook G.caps g (Sim.firstCommit w a κ) σ).support, Noted M R r.2 :=
  calm_keeps (p := Sim.firstCommit w a κ) (by exact calm_first w a κ) h

variable {w : World G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState} {B : List (ℕ × Bytes)} {C : Crowd G}
theorem before_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) {a₀ : OnlineRun G} {r}
    (h₀ : a₀ ∈ s.runs) (hn : a₀.own.1 = C.no) (re : s.Reached C a₀.party (a₀.took r).transcript) {f k}
    (hf : (C.flow g a₀.party (a₀.took r).transcript).head g = .send f k) (gr : Grows s s') (W' : s'.Tidy g (w.crowds ds)) {a₁ : OnlineRun G} (h₁ : a₁ ∈ s'.runs)
    (l₁ : Later (a₀.took r) a₁) {b} (lg : (f, b) ∈ a₁.log) (h : Booked g (w.crowds ds) s' (l, B)) (ta : a.transcript = (a₀.took r).transcript)
    (na : a.own.1 = C.no) (s₁ : State G) :
    ∀ y ∈ (onBook G.caps g (Sim.before a f.step s₁) (l, B)).support, Booked g (w.crowds ds) s' y.2 := by
  set d := (a₀.took r).transcript with hd
  have does := Crowd.does_fly hf
  generalize (C.flow g a₀.party d).asks g = x at does
  have mem := List.mem_of_getElem? hC
  have loop {S key K} (ht : C.t = .batch S key K) (x : Step) (one : ∀ τ < 32, ∀ ts msg tot, (C.at d = 4 → ts = C.ts d ∧ msg = C.msg d) → ∀ σ : Kept,
      Booked g (w.crowds ds) s' σ → (∀ k', σ.1[key.keyNo]? = some k' → ∃ k, l[key.keyNo]? = some k ∧ k.cls = k'.cls ∧ k.live = k'.live ∧
        k'.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ)) →
      ∀ y ∈ (onBook G.caps g (Sim.one C.t.row key C.no ts msg tot x τ) σ).support,
        Booked g (w.crowds ds) s' y.2 ∧ Others key.keyNo (8 * C.no + τ / 4) (.ofNat 4 τ) σ.1 y.2.1) :
      ∀ y ∈ (onBook G.caps g (Sim.before a x s₁) (l, B)).support, Booked g (w.crowds ds) s' y.2 := by
    intro y hy
    have t : a.transcript.task = C.t := ta ▸ re.under.t
    rw [before_batch (t.trans ht), onBook_map, PMF.mem_support_map_iff, t, na, ta] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine (each_keeps _ g 32 _ (fun n σ => Booked g (w.crowds ds) s' σ ∧ ∀ k', σ.1[key.keyNo]? = some k' → ∃ k, l[key.keyNo]? = some k ∧
      k.cls = k'.cls ∧ k.live = k'.live ∧ ∀ τ < 32, n ≤ τ → k'.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ))
      _ ⟨h, fun k' e => ⟨k', e, rfl, rfl, fun _ _ _ => rfl⟩⟩ (fun i σ ⟨n, m⟩ z hz => ?_) y hy).1
    obtain ⟨n', bs⟩ := one i i.2 _ _ _ (fun h4 => by rw [re.under.opening h4]; exact ⟨rfl, rfl⟩) σ n
      (fun k' e => let ⟨k, a, b, c, d⟩ := m k' e; ⟨k, a, b, c, d i i.2 le_rfl⟩) z hz
    refine ⟨n', fun k' e => ?_⟩
    obtain ⟨k₁, e₁, a₁, b₁, c₁⟩ := bs _ k' e
    obtain ⟨k, a, b, c, d⟩ := m k₁ e₁
    exact ⟨k, a, b.trans a₁, c.trans b₁, fun τ h32 le => (c₁ _ _ fun q => by have := (place_inj i.2 h32 q.2.1 q.2.2).2; omega).trans (d τ h32 (by omega))⟩
  have still {σ : Kept} {of b i} (n : Booked g (w.crowds ds) s' σ) : ∀ y ∈ (onBook G.caps g (pure (0 : OutputShares)) σ).support,
      Booked g (w.crowds ds) s' y.2 ∧ Others of b i σ.1 y.2.1 := fun y hy => (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨n, .refl _ _ _ _⟩
  have mapped {β : Type} {q : Over β} {e : β → OutputShares} {σ} {E : Kept → Prop} (h : ∀ y ∈ (onBook G.caps g q σ).support, E y.2) :
      ∀ y ∈ (onBook G.caps g (e <$> q) σ).support, E y.2 := fun y hy => by
    rw [onBook_map, PMF.mem_support_map_iff] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact h z hz
  cases does with
  | @wave4 S key K ht h4 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    obtain ⟨rfl, rfl⟩ := e h4
    unfold Sim.one; dsimp only [spreadSent]; split_ifs with hτ
    swap; · exact still n
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (commit_call n fun k' pk t T hk hl _ => ?_)
    obtain ⟨k, a, -, c, -⟩ := m k' hk
    obtain ⟨k₀, a', -, lv, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
    cases a.symm.trans a'
    cases (hl.symm.trans c.symm).trans lv
    exact ⟨C, mem, S, key, K, τ, ht, rfl, h32, rfl, rfl, _, d, re.more gr.1, h4, hτ, rfl, a₁, h₁, l₁.2.1.trans hn, l₁.2.2.1,
      (List.drop_suffix ..).trans l₁.2.2.2.1, _, lg, rfl⟩
  | @wave6 S key K ht h6 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    unfold Sim.one; dsimp only [upList]
    cases C.c g d key τ
    exacts [still n, mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (test_call n)]
  | @wave7 S key K ht h7 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    unfold Sim.one; dsimp only [upList]
    by_cases lv : τ ∈ C.live g d key
    swap; · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]; exact still n
    have val := gvOf_live lv (t := C.t) (C.pool g key).maskedKey (C.c g d key) C.tot
    rw [Crowd.gv, val, Option.elim]
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (release_call n fun k' T mu v q y hk hT st acc => ?_)
    have hτ := live_ts lv
    obtain ⟨k, a, cl, -, e⟩ := m k' hk
    obtain ⟨k₀, a', row, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
    cases a.symm.trans a'
    obtain ⟨σ', -, H⟩ := J.batch hC ht
    obtain ⟨k₀, a', T', hT', H⟩ := H.tries τ (told_of_ts ht re hτ (by omega))
    cases a.symm.trans a'
    cases (hT.symm.trans e).trans hT'
    obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ st
    obtain ⟨d', e', hp, hc⟩ := came_same hG W.tidy hC ht re (by omega) hτ (by decide) cm
    rw [Crowd.c_congr g key e'] at hc
    rw [Crowd.pick_congr g key e', wave_pick_eq h32 hτ] at hp
    obtain ⟨C', m', S', key', K', τ', ht', kn, h32', e1, e2, j₁, d₁, re₁, a4, t₁, hm, sent⟩ := n.mus _ _ _ _ mu ⟨k', hk, hT⟩ (by rw [st]; rfl)
    obtain ⟨no, rfl⟩ := place_inj h32' h32 e1 e2
    obtain rfl : C = C' := (Option.some.inj ((no ▸ crowd_at m').symm.trans hC)).symm
    cases ht.symm.trans ht'
    have e₁ := W'.same_wave hG hC (by rw [ht]) re₁ (re.more gr.1) a4.ge (by omega) t₁ hτ
    rw [W'.same_first hG hC (by rw [ht]) re₁ (re.more gr.1) a4.ge (by omega) t₁ hτ, Crowd.ts_congr e₁] at sent
    have F := W.tidy.fine hC h₀ hn
    have a6 : C.at a₀.transcript = 6 := by have := F.under.1.at_cons r; change C.at d = _ at this; omega
    have pre : a₀.transcript.Pre d := a₀.transcript.pre_cons r
    have up := pre.upto (n := C.len + 3) (by rw [F.under.1.length]; omega)
    have em := Crowd.mu_congr g key (Crowd.rep_pre (C := C) pre (k := 3) (by omega) (by omega))
    refine ⟨_, gr.2.1 (F.spent _ _ _ ht ⟨by rw [ht], by omega⟩), rfl, ?_, fun j hj => ?_, C, mem, rfl, F.under.1.t.symm, fun j hj => ?_,
      ⟨_, _, q, up ▸ sent, h32, ?_, ?_⟩, a₁, h₁, l₁.2.1.trans hn,
      l₁.2.2.1, ((List.drop_suffix ..).trans (List.suffix_cons ..)).trans l₁.2.2.2.1, _, lg, _, _, rfl, val, ?_⟩
    · exact length_take64 _
    · show s'.Tagged j _
      rw [pre.upto (by rw [F.under.1.length]; omega)]
      exact (W.tidy.wave_run hC (by rw [ht]) re (by omega) (by rwa [Transcript.upto_t, F.under.1.t] at hj)).1.more gr.1
    · obtain ⟨b, hb, p, q⟩ := all_in W hC ht re (by omega) j hj
      obtain ⟨b', hb', l⟩ := gr.2.2 b hb
      exact ⟨b', hb', l.1.trans p, l.2.1.trans q⟩
    · exact congrArg (· ++ q.ct) (hm.symm.trans ((Crowd.mu_congr g key e₁).trans em.symm))
    · exact em ▸ hp.symm
    · rw [hc, Option.getD_some, H.gvTrue, ← hy, sum_congr rfl fun j _ => H.hotTrue j, sum_hot, if_pos]
      rwa [← cl, row, ← show C.t.row = (G.params key.committee).row by rw [ht]; rfl] at acc
  | load0 _ h | load1 _ h | wave3 _ h | wave5 _ h | wave8 _ h | key0 _ h | key1 _ h | key2 _ h | key3 _ h | key4 _ h | hand0 _ h | hand1 _ h
    | hand2 _ h | hand3 _ h => exact calm_keeps (calm_other ..) ‹_›
end MoulinMajority.Strong.Marks
