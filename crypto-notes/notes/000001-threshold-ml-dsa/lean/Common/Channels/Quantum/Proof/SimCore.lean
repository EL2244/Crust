import Common.Channels.Quantum.Proof.SimBase
/-! # Two worlds that agree on the calls of honest parties give one chance

A party commits once in a context, and releases only a commitment of its own, once. `Gh` records what the parties have
used, committed and released, and a relation between two worlds may read it. The parties' states on the two sides are
equal but for the stored openings of commitments that are not released. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Fixed
open _root_.Common.Channels.Real (Same leaves_dead same_update)
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β κ κ' : Type}

/-- The contexts that each party has used, the openings that it stores, and the places that it has released. -/
@[ext] structure Gh (Γ : Suite ρ) where
  (used : τ.Id → ρ.Cx → Prop) (own : τ.Id → ρ.At → Option Γ.Rnd) (done : τ.Id → ρ.At → Prop)
def ghost (loc : τ.Id → Γ.Local) : Gh Γ :=
  ⟨fun j => (loc j).used, fun j a => ((loc j).own a).map (·.2.2), fun j a => ((loc j).got a).isSome⟩
def Gh.commit (g : Gh Γ) (a : ρ.At) (i : τ.Id) (r : Γ.Rnd) : Gh Γ :=
  ⟨fun j c => g.used j c ∨ j = i ∧ c = ρ.ctx a.1, fun j b => if j = i ∧ b = a then some r else g.own j b, g.done⟩
def Gh.release (g : Gh Γ) (a : ρ.At) (i : τ.Id) (r : Γ.Rnd) : Gh Γ :=
  ⟨g.used, fun j b => if j = i ∧ b = a then some r else g.own j b, fun j b => g.done j b ∨ j = i ∧ b = a⟩
structure Gh.Ok (g : Gh Γ) : Prop where
  used : ∀ j a, g.own j a ≠ none → g.used j (ρ.ctx a.1)
  done : ∀ j a, g.done j a → g.own j a ≠ none
  one : ∀ j a a', g.own j a ≠ none → g.own j a' ≠ none → ρ.ctx a.1 = ρ.ctx a'.1 → a = a'
theorem Gh.Ok.commit {g : Gh Γ} (w : g.Ok) {a i} (h : ¬ g.used i (ρ.ctx a.1)) (r) : (g.commit a i r).Ok := by
  refine ⟨fun j b => ?_, fun j b d => ?_, fun j b b' => ?_⟩ <;> simp only [Gh.commit]
  · split_ifs with c
    · exact fun _ => .inr ⟨c.1, by rw [c.2]⟩
    · exact fun o => .inl (w.used j b o)
  · split_ifs
    · simp
    · exact w.done j b d
  · split_ifs with c c' c'
    · exact fun _ _ _ => c.2.trans c'.2.symm
    · exact fun _ o e => absurd (by have := w.used j b' o; rwa [← e, c.1, c.2] at this) h
    · exact fun o _ e => absurd (by have := w.used j b o; rwa [e, c'.1, c'.2] at this) h
    · exact w.one j b b'
theorem Gh.Ok.release {g : Gh Γ} (w : g.Ok) {a i} (h : g.own i a ≠ none) (r) : (g.release a i r).Ok := by
  have k (j b) : (g.release a i r).own j b ≠ none ↔ g.own j b ≠ none := by
    simp only [Gh.release]
    split_ifs with c
    · rw [c.1, c.2]; simpa using h
    · rfl
  refine ⟨fun j b o => w.used j b ((k j b).1 o), fun j b d => (k j b).2 ?_, fun j b b' o o' => w.one j b b' ((k _ _).1 o) ((k _ _).1 o')⟩
  rcases d with d | ⟨rfl, rfl⟩
  exacts [w.done j b d, h]
theorem ghost_keep (loc : τ.Id → Γ.Local) (i) {l : Γ.Local} (hu : l.used = (loc i).used) (ho : l.own = (loc i).own)
    (hg : l.got = (loc i).got) : ghost (update loc i l) = ghost loc := by
  have k (j) : (update loc i l j).used = (loc j).used ∧ (update loc i l j).own = (loc j).own ∧ (update loc i l j).got = (loc j).got := by
    by_cases e : j = i
    · subst e; rw [update_self]; exact ⟨hu, ho, hg⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl, rfl⟩
  simp only [ghost, (k _).1, (k _).2.1, (k _).2.2]
theorem ghost_vow (loc : τ.Id → Γ.Local) (i n a c r) : ghost (update loc i ((loc i).vow n a c r)) = (ghost loc).commit a i r := by
  ext j b <;> by_cases e : j = i
  · subst e; simp [ghost, Gh.commit, Local.vow]
  · simp [ghost, Gh.commit, e]
  · subst e; by_cases e' : b = a <;> simp [ghost, Gh.commit, Local.vow, e']
  · simp [ghost, Gh.commit, e]
  · subst e; simp [ghost, Gh.commit, Local.vow]
  · simp [ghost, Gh.commit, e]
theorem ghost_release (loc : τ.Id → Γ.Local) (i a h c r L H) : ghost (update loc i ⟨H, (loc i).sent, (loc i).used,
    update (loc i).own a (some (h, c, r)), update (loc i).got a (some L), (loc i).dead⟩) = (ghost loc).release a i r := by
  ext j b <;> by_cases e : j = i
  · subst e; simp [ghost, Gh.release]
  · simp [ghost, Gh.release, e]
  · subst e; by_cases e' : b = a <;> simp [ghost, Gh.release, e']
  · simp [ghost, Gh.release, e]
  · subst e; by_cases e' : b = a <;> simp [ghost, Gh.release, e']
  · simp [ghost, Gh.release, e]
/-- An act that neither commits nor releases reads no `G`, and keeps the record. -/
theorem emit_other {l l' : Γ.Local} (S : Same l l') (i n e) {x : Act ρ ρ.V ρ.D} (hc : ∀ a δ, x ≠ .commit a δ)
    (hr : ∀ a, x ≠ .release a) : ∃ (p : Γ.Code Γ.Msg) (l₁ l₁' : Γ.Local), Only NoG p ∧ Suite.emit i n e l x = (·, l₁) <$> p ∧
      Suite.emit i n e l' x = (·, l₁') <$> p ∧ Same l₁ l₁' ∧ l₁.used = l.used ∧ l₁.own = l.own ∧ l₁.got = l.got := by
  have A := Real.Same.after (i := i) S n e hr
  cases x with
  | commit a δ => exact absurd rfl (hc a δ)
  | release a => exact absurd rfl (hr a)
  | follow k => exact ⟨pure .none, _, _, trivial, rfl, rfl, A, rfl, rfl, rfl⟩
  | send a y =>
    simp only [Suite.emit, S.sent, S.hist]
    split_ifs
    · exact ⟨(fun z => .padded (y + z)) <$> zeroShare i (·.1) .pad (a, l.hist n) a.2, _, _, Only.map _ (noG_share ..),
        by rw [Functor.map_map], by rw [Functor.map_map]; rfl, A, rfl, rfl, rfl⟩
    · exact ⟨pure .none, _, _, trivial, rfl, rfl, S, rfl, rfl, rfl⟩
  | passes a =>
    have k : (l.after i n e (.passes a : Act ρ ρ.V ρ.D)).used = l.used ∧ (l.after i n e (.passes a : Act ρ ρ.V ρ.D)).own = l.own ∧
        (l.after i n e (.passes a : Act ρ ρ.V ρ.D)).got = l.got := by
      cases e <;> simp only [Local.after, and_self]
      split <;> exact ⟨rfl, rfl, rfl⟩
    have A' : Same (l.after i n e (.passes a : Act ρ ρ.V ρ.D)) (l'.after i n e (.passes a : Act ρ ρ.V ρ.D)) := A
    simp only [Suite.emit, A'.hist]
    split_ifs
    · exact ⟨.passed <$> tagsTo i .passed (a, _) _, _, _, Only.map _ (noG_tags ..),
        by rw [Functor.map_map], by rw [Functor.map_map], A', k⟩
    · exact ⟨pure .none, _, _, trivial, rfl, rfl, A', k⟩

variable {m : DM Γ κ} {m' : DM Γ κ'} (bad : τ.Id → Prop)
theorem run_get {K : κ → κ' → Prop}
    (hg : ∀ k k' x, K k k' → Leafwise (fun r r' => r.1 = r'.1 ∧ K r.2 r'.2) (m.get k x) (m'.get k' x)) (c) {P : β → Prop}
    {p : Γ.Code β} (hp : Leaves P p) (loc cur loc' cur' named tab k k') (h : K k k') :
    Leafwise (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ ∃ N T k k', r.2 = ⟨loc, cur, N, T, k⟩ ∧ r'.2 = ⟨loc', cur', N, T, k'⟩ ∧ K k k')
      (runD m bad ⟨loc, cur, named, tab, k⟩ c p) (runD m' bad ⟨loc', cur', named, tab, k'⟩ c p) := by
  induction p generalizing named tab k k' with
  | ret a => exact .ret ⟨rfl, hp, _, _, _, _, rfl, rfl, h⟩
  | draw p f ih => exact .draw p fun b => ih b (hp b) _ _ _ _ h
  | ask x f ih =>
    have one : Leafwise (fun r r' => r.1 = r'.1 ∧ ∃ N T k k', r.2 = ⟨loc, cur, N, T, k⟩ ∧ r'.2 = ⟨loc', cur', N, T, k'⟩ ∧ K k k')
        (primD m bad c x ⟨loc, cur, named, tab, k⟩) (primD m' bad c x ⟨loc', cur', named, tab, k'⟩) := by
      cases x with
      | G a j r => exact (hg k k' _ h).map fun _ _ e => ⟨e.1, _, _, _, _, rfl, rfl, e.2⟩
      | key => exact .ret ⟨rfl, _, _, _, _, rfl, rfl, h⟩
      | stream j x =>
        cases c with
        | none => exact .ret ⟨rfl, _, _, _, _, rfl, rfl, h⟩
        | some i =>
          simp only [primD]
          split_ifs
          · exact .ret ⟨rfl, _, _, _, _, rfl, rfl, h⟩
          · exact .ret ⟨rfl, _, _, _, _, rfl, rfl, h⟩
          · exact .maps _ fun _ => ⟨rfl, _, _, _, _, rfl, rfl, h⟩
    refine one.bind fun r r' ⟨e, N, T, k₁, k₁', e₁, e₂, h₁⟩ => ?_
    rw [← e, e₁, e₂]
    exact ih r.1 (hp r.1) _ _ _ _ h₁

/-- Two worlds answer alike on the calls that honest parties make. -/
structure Sims (m : DM Γ κ) (m' : DM Γ κ') (Rel : Gh Γ → κ → κ' → Prop) : Prop where
  get : ∀ g k k' x, Rel g k k' → Leafwise (fun r r' => r.1 = r'.1 ∧ Rel g r.2 r'.2) (m.get k x) (m'.get k' x)
  commit : ∀ g k k' a i, g.Ok → Rel g k k' → ¬ g.used i (ρ.ctx a.1) →
    Leafwise (fun r r' => r.1.2 = r'.1.2 ∧ Rel (g.commit a i r.1.1) r.2 r'.2) (m.commit a i k) (m'.commit a i k')
  release : ∀ g k k' a i r₀ r₀', g.Ok → Rel g k k' → g.own i a = some r₀ → ¬ g.done i a →
    Leafwise (fun r r' => r.1 = r'.1 ∧ Rel (g.release a i r.1) r.2 r'.2) (m.release a i r₀ k) (m'.release a i r₀' k')
def Joint (Rel : Gh Γ → κ → κ' → Prop) (s : WSt Γ κ) (s' : WSt Γ κ') : Prop := (∀ j, Same (s.loc j) (s'.loc j)) ∧ s.cur = s'.cur ∧
  s.named = s'.named ∧ s.tab = s'.tab ∧ (ghost s.loc).Ok ∧ Rel (ghost s.loc) s.k s'.k
variable {Rel : Gh Γ → κ → κ' → Prop}
theorem emit_sim (H : Sims m m' Rel) {s s'} (J : Joint Rel s s') (i n x) (ok : Allowed (s.cur i) (s.loc i) x) :
    Leafwise (fun r r' => r.1 = r'.1 ∧ Joint Rel r.2 r'.2) (emitD m bad i n ((s.cur i).getD .none) s x)
      (emitD m' bad i n ((s.cur i).getD .none) s' x) := by
  obtain ⟨loc, cur, named, tab, k⟩ := s
  obtain ⟨loc', cur', named', tab', k'⟩ := s'
  obtain ⟨S, rfl, rfl, rfl, w, h⟩ := J
  dsimp only at S w h ok ⊢
  have other (hc : ∀ a δ, x ≠ .commit a δ) (hr : ∀ a, x ≠ .release a) : Leafwise (fun r r' => r.1 = r'.1 ∧ Joint Rel r.2 r'.2)
      ((fun r => (r.1.1, { r.2 with loc := update loc i r.1.2 })) <$>
        runD m bad ⟨loc, cur, named, tab, k⟩ i (Suite.emit i n ((cur i).getD .none) (loc i) x))
      ((fun r => (r.1.1, { r.2 with loc := update loc' i r.1.2 })) <$>
        runD m' bad ⟨loc', cur, named, tab, k'⟩ i (Suite.emit i n ((cur i).getD .none) (loc' i) x)) := by
    obtain ⟨p, l₁, l₁', np, e₁, e₂, S₁, hu, ho, hg⟩ := emit_other (S i) i n ((cur i).getD .none) hc hr
    rw [e₁, e₂, runD_noG _ _ _ _ (np.map _), runD_noG _ _ _ _ (np.map _)]
    simp only [serve_map, Functor.map_map]
    refine .maps _ fun r => ⟨rfl, same_update S S₁, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [ghost_keep loc i hu ho hg]; exact ⟨w, h⟩
  cases x with
  | send => exact other (by simp) (by simp)
  | passes => exact other (by simp) (by simp)
  | follow => exact other (by simp) (by simp)
  | commit a δ =>
    simp only [emitD, (S i).used, (S i).hist]
    split_ifs with c
    swap
    · exact .pure ⟨rfl, S, rfl, rfl, rfl, w, h⟩
    simp only [runD_noG _ _ _ _ (noG_share ..), runD_noG _ _ _ _ (noG_tags ..), bind_map_left, Functor.map_map]
    refine .both _ fun z => (H.commit _ _ _ a i w h c.2).bind fun y y' e => ?_
    rw [← e.1]
    refine .maps _ fun t => ⟨rfl, same_update S ?_, rfl, rfl, rfl, ?_⟩
    · refine ⟨(S i).hist, (S i).sent, by simp only [Local.vow, (S i).used], (S i).got, (S i).dead, fun b => ?_⟩
      by_cases eb : b = a
      · subst eb
        refine .inr ⟨_, _, _, y'.1.1, update_self .., by simp only [Local.vow, update_self, (S i).hist], fun g => ?_⟩
        exact absurd (w.used i b (w.done i b g)) c.2
      · simpa only [Local.vow, update_of_ne eb] using (S i).own b
    · dsimp only
      rw [ghost_vow]; exact ⟨w.commit c.2 _, e.2⟩
  | release a =>
    obtain ⟨⟨L, tags, he⟩, hg⟩ := allowed_release ok
    simp only [emitD, he]
    rcases (S i).own a with ⟨h1, h2⟩ | ⟨hi, c, r₁, r₂, h1, h2, -⟩ <;> simp only [h1, h2]
    · exact .pure ⟨rfl, S, rfl, rfl, rfl, w, h⟩
    have ho : (ghost loc).own i a = some r₁ := by simp [ghost, h1]
    refine (H.release _ _ _ a i r₁ r₂ w h ho (by simp [ghost, hg])).bind fun y y' e => ?_
    rw [← e.1, emit_release, emit_release, runD_noG _ _ _ _ ((noG_tags ..).map _), runD_noG _ _ _ _ ((noG_tags ..).map _)]
    simp only [serve_map, Functor.map_map]
    refine .maps _ fun t => ⟨rfl, same_update S ?_, rfl, rfl, rfl, ?_⟩
    · refine ⟨by simp only [(S i).hist], (S i).sent, (S i).used, by simp only [(S i).got], (S i).dead, fun b => ?_⟩
      by_cases eb : b = a
      · subst eb
        exact .inr ⟨_, _, _, _, update_self .., update_self .., fun _ => rfl⟩
      · simpa only [update_of_ne eb] using (S i).own b
    · dsimp only
      rw [ghost_release]; exact ⟨w.release (by simp [ho]) _, e.2⟩
theorem core_step (H : Sims m m' Rel) (x : Core Γ) (s s') (J : Joint Rel s s') :
    Leafwise (fun r r' => r.1 = r'.1 ∧ Joint Rel r.2 r'.2) (coreD m bad x s) (coreD m' bad x s') := by
  cases x with
  | emit i n x =>
    have e : Allowed (s'.cur i) (s'.loc i) x ↔ Allowed (s.cur i) (s.loc i) x := by
      rw [← J.2.1]; cases x <;> simp only [Allowed, (J.1 i).got]
    simp only [coreD, e]
    split_ifs with c
    · exact .pure ⟨rfl, J⟩
    · rw [← J.2.1]; exact emit_sim bad H J i n x (not_not.1 (not_or.1 c).2)
  | prim c y =>
    obtain ⟨loc, cur, named, tab, k⟩ := s
    obtain ⟨loc', cur', named', tab', k'⟩ := s'
    obtain ⟨S, rfl, rfl, rfl, w, h⟩ := J
    simp only [coreD]
    split_ifs
    · refine (run_get bad (H.get _) c (P := fun _ => True) (p := .ask y .ret) (fun _ => trivial) _ _ _ _ _ _ _ _ h).imp ?_
      rintro r r' ⟨e, -, N, T, k₁, k₁', e₁, e₂, h₁⟩
      exact ⟨e, by rw [e₁, e₂]; exact ⟨S, rfl, rfl, rfl, w, h₁⟩⟩
    · exact .pure ⟨rfl, S, rfl, rfl, rfl, w, h⟩
  | hear i e =>
    obtain ⟨loc, cur, named, tab, k⟩ := s
    obtain ⟨loc', cur', named', tab', k'⟩ := s'
    obtain ⟨S, rfl, rfl, rfl, w, h⟩ := J
    dsimp only at S w h
    simp only [coreD]
    split_ifs
    · exact .pure ⟨rfl, S, rfl, rfl, rfl, w, h⟩
    rw [(S i).hear, show ∀ f p, runD m' bad ⟨loc', cur, named, tab, k'⟩ i ((f : Prop × Γ.Local → Prop × Γ.Local) <$> p) =
      (fun r => (f r.1, r.2)) <$> runD m' bad ⟨loc', cur, named, tab, k'⟩ i p from fun _ _ => serve_map .., Functor.map_map]
    refine (run_get bad (H.get _) i (leaves_dead i (loc i) e) _ _ _ _ _ _ _ _ h).map ?_
    rintro r r' ⟨e, d, N, T, k₁, k₁', e₁, e₂, h₁⟩
    rw [← e, e₁, e₂]
    refine ⟨rfl, same_update S ?_, rfl, rfl, rfl, ?_⟩
    · rw [d]; exact ⟨(S i).hist.symm ▸ rfl, rfl, rfl, rfl, rfl, (S i).own⟩
    · dsimp only
      rw [ghost_keep loc i (by rw [d]) (by rw [d]) (by rw [d])]; exact ⟨w, h₁⟩
/-- **Worlds that answer alike give one chance.** -/
theorem core_sim (H : Sims m m' Rel) {k k'} (h : Rel (ghost fun _ => .init Γ) k k') (Z : Prog (Core Γ) Core.Ans Prop) :
    win (lawOf (coreD m bad)) Z (.init k) = win (lawOf (coreD m' bad)) Z (.init k') :=
  win_le_of_leafwise (core_step bad H) Z ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩⟩, rfl, rfl, rfl,
    ⟨fun _ _ o => (o rfl).elim, fun _ _ d => by simp [ghost, WSt.init, Local.init] at d, fun _ _ _ o => (o rfl).elim⟩, h⟩
end Common.Channels.Quantum
