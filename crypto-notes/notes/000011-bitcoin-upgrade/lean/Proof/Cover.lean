import Spec.Cover
namespace Upgrade.Cover
variable {P : Protocol} {d : Disabling} {Δ b : ℕ} {r : Run P} {held rival : ℕ → P.Tx → Option P.Wit}
  {o : Outline P.Event P.Tx} {t : P.Tx} {w : P.Wit} {e s x : ℕ}

theorem Settled.mono {h h' : ℕ} (H : Settled o t h) (le : h ≤ h') : Settled o t h' :=
  let ⟨s, a, k⟩ := H; ⟨s, a.trans le, k⟩

theorem Makes.mono {h h' : ℕ} (H : Makes o h t w) (le : h ≤ h') : Makes o h' t w :=
  ⟨H.1, fun i k => let ⟨s, a, g⟩ := H.2 i k; ⟨s, a.trans le, g⟩⟩

theorem Disabling.Shields.mono {a : ℕ} (H : d.Shields a) (le : a ≤ s) : d.Shields s := fun h k => H h (le.trans k)

/-- From height `s` on, the transaction is settled or stands with one witness that may be mined, against no rival that may die. -/
def Steady (d : Disabling) (r : Run P) (held rival : ℕ → P.Tx → Option P.Wit) (t : P.Tx) (s : ℕ) : Prop :=
  ∃ w, ∀ h, s ≤ h → Settled r.outline t h ∨ held h t = some w ∧ (P.pqc w ∨ h < d.c) ∧
    ∀ v, rival h t = some v → P.pqc v ∨ Settled r.outline t d.c

/-- The ancestors are steady. -/
def Rooted (d : Disabling) (r : Run P) (held rival : ℕ → P.Tx → Option P.Wit) (t : P.Tx) (s : ℕ) : Prop :=
  ∀ p, P.ancestor p t → Steady d r held rival p s

/-- The wait that starts at `s` is the last one. -/
def Takes (d : Disabling) (Δ : ℕ) (r : Run P) (held rival : ℕ → P.Tx → Option P.Wit) (t : P.Tx) (s : ℕ) : Prop :=
  Steady d r held rival t s ∧ Settled r.outline t (s + Δ)

theorem Steady.mono {s' : ℕ} (H : Steady d r held rival t s) (le : s ≤ s') : Steady d r held rival t s' :=
  H.imp fun _ k h a => k h (le.trans a)

theorem Settled.takes (H : Settled r.outline t s) : Takes d Δ r held rival t s :=
  ⟨⟨P.usual r.outline t, fun _ a => .inl (H.mono a)⟩, H.mono (by omega)⟩

/-- A witness that is neither evicted nor replaced for `Δ` blocks settles its transaction. -/
theorem Nodes.stays (N : Nodes d Δ r held rival) (c : P.called r.outline t = some e) (le : e ≤ s) (up : Rooted d r held rival t s)
    (h0 : held s t = some w)
    (ok : P.pqc w ∨ s + Δ ≤ d.c ∧ ∀ h w', h < s + Δ → held h t = some w' → P.pqc w' → ¬ d.replace)
    (calm : s + Δ ≤ d.c ∨ ∀ h v, s ≤ h → held h t = some w → rival h t = some v → P.pqc v) :
    Takes d Δ r held rival t s := by
  have key : ∀ h, s ≤ h → h < s + Δ → Settled r.outline t h ∨ held h t = some w := fun h a => by
    induction h, a using Nat.le_induction with
    | base => exact fun _ => .inr h0
    | succ h a ih =>
      intro lt
      rcases ih (by omega) with k | k
      · exact .inl (k.mono (by omega))
      rcases N.keep h t w k with k | k | ⟨np, k⟩ | ⟨p, an, n, ne⟩ | ⟨v, rv, np, ev⟩
      · exact .inr k
      · exact .inl k
      · obtain ⟨l, ok⟩ := ok.resolve_left np
        rcases k with k | ⟨k, w', k1, k2⟩
        · omega
        · exact (ok _ _ lt k1 k2 k).elim
      · obtain ⟨w', k⟩ := up p an
        have k₁ := (k h a).resolve_left fun g => n (g.mono (by omega))
        exact (ne (((k (h + 1) (by omega)).resolve_left n).1.trans k₁.1.symm)).elim
      · exact (np (calm.resolve_left (by omega) h v a k rv)).elim
  have done : Settled r.outline t (s + Δ) := by
    by_contra n
    have same := fun h a lt => (key h a lt).resolve_left fun k => n (k.mono (Nat.le_of_lt lt))
    exact n (N.confirm t e s w c le h0 same (ok.imp_right (·.1))
      (fun h v a lt rv => calm.symm.imp_left fun g => g h v a (same h a lt) rv) fun p an => (up p an).imp fun _ k h a _ => k h a)
  refine ⟨⟨w, fun h a => ?_⟩, done⟩
  rcases lt_or_ge h (s + Δ) with lt | ge
  · exact (key h a lt).imp_right fun k => ⟨k, ok.imp_right fun g => by omega,
      fun v rv => calm.symm.imp (fun g => g h v a k rv) done.mono⟩
  · exact .inl (done.mono ge)

/-- No ancestor is missing, so a send is accepted. -/
theorem Nodes.accepts (N : Nodes d Δ r held rival) (up : Rooted d r held rival t s) (h : r.sent s t w) (ok : P.pqc w ∨ s < d.c) :
    Settled r.outline t s ∨ ∃ w', held s t = some w' ∧ (d.replace → P.pqc w → P.pqc w') := by
  refine (N.accept s t w h ok).imp_right (·.resolve_right fun ⟨p, an, n, k⟩ => ?_)
  obtain ⟨w', g⟩ := up p an
  cases k.symm.trans ((g s le_rfl).resolve_left n).1

/-- Shielded from `s` on, a PQC witness has only PQC rivals. -/
theorem Nodes.shielded (N : Nodes d Δ r held rival) (sh : d.Shields s) (p : P.pqc w) :
    ∀ h v, s ≤ h → held h t = some w → rival h t = some v → P.pqc v := fun h v a k rv =>
  (N.rivals h t v rv).2 ((le_or_gt _ h).imp_right fun lt => ⟨sh h a lt, w, k, p⟩)

/-- A send after which the nodes hold a PQC witness takes `Δ` blocks. -/
theorem Nodes.of_pqc (N : Nodes d Δ r held rival) (c : P.called r.outline t = some e) (le : e ≤ s) (up : Rooted d r held rival t s)
    (h : r.sent s t w) (p : P.pqc w) (now : d.replace ∨ d.c + d.lag ≤ s) (sh : d.Shields s) : Takes d Δ r held rival t s := by
  rcases N.accepts up h (.inl p) with k | ⟨w', k, q⟩
  · exact k.takes
  · have p' := now.elim (q · p) (N.evict s t w' k)
    exact N.stays c le up k (.inl p') (.inr (N.shielded sh p'))

variable (D : Disabled d Δ b r) (c : P.called r.outline t = some e)
include D c

theorem Disabled.sent_usual (lt : e < b) : r.sent e t (P.usual r.outline t) :=
  (D.switches _ _ _).2 ⟨e, c, .inl ⟨rfl, .inl lt, rfl⟩⟩

theorem Disabled.sent_backup (C : Covered P) (h : s = e ∧ b ≤ e ∨ s = b ∧ Pending r.outline t b ∧ d.c < e + Δ) :
    r.sent s t (P.backup r.outline t) ∧ P.pqc (P.backup r.outline t) := by
  obtain ⟨p, m⟩ := C.unaided r D.legal t e c
  refine ⟨(D.switches _ _ _).2 ⟨e, c, .inr ⟨h, ⟨p, m.mono ?_⟩, rfl⟩⟩, p⟩
  rcases h with h | ⟨h, ⟨⟨e', c', lt⟩, -⟩, -⟩
  · omega
  · rw [c] at c'; cases c'; omega

/-- An early event, with nodes that replace nothing. -/
theorem Nodes.early (N : Nodes d Δ r held rival) (up : Rooted d r held rival t e) (lt : e < b) (hb : b ≤ d.c) (le : e + Δ ≤ d.c)
    (nr : ¬ d.replace) : Takes d Δ r held rival t e := by
  rcases N.accepts up (D.sent_usual c lt) (.inr (by omega)) with k | ⟨w', k, -⟩
  · exact k.takes
  · exact N.stays c le_rfl up k (.inr ⟨le, fun _ _ _ _ _ => nr⟩) (.inl le)

omit c in
/-- The guarantee applies to a run under disabling through the run that is not switched. The last wait of a transaction
starts at its event, or at `b` if it is sent again, and that of an ancestor starts no later. -/
theorem Disabled.pays (C : Covered P) (O : Ordered P) {A : ℕ} (G : Guarantees P x Δ A) (hb : b ≤ d.c)
    (N : Nodes d Δ r held rival) (again : ∀ e < b, d.c < e + Δ → b + Δ ≤ e + A ∧ (d.replace ∨ d.c + d.lag ≤ b) ∧ d.Shields b)
    (once : ∀ t e, P.called r.outline t = some e → b ≤ e ∨ e + Δ ≤ d.c → Rooted d r held rival t e → Takes d Δ r held rival t e) :
    x ≤ P.payout r.outline := by
  have all : ∀ t e, P.called r.outline t = some e → Takes d Δ r held rival t (if e < b ∧ d.c < e + Δ then b else e) := fun t => by
    induction t using O.founded.induction with
    | _ t ih =>
      intro e c
      have up : Rooted d r held rival t (if e < b ∧ d.c < e + Δ then b else e) := fun p an => by
        rcases O.first r D.legal t e p c an with k | ⟨e', le, c'⟩
        · exact (k.takes (Δ := Δ)).1.mono (by split_ifs <;> omega)
        · exact (ih p an e' c').1.mono (by split_ifs <;> omega)
      split_ifs at up ⊢ with late
      · by_cases k : Settled r.outline t b
        · exact k.takes
        obtain ⟨h, p⟩ := D.sent_backup c C (.inr ⟨rfl, ⟨⟨e, c, late.1⟩, k⟩, late.2⟩)
        exact N.of_pqc c late.1.le up h p (again e late.1 late.2).2.1 (again e late.1 late.2).2.2
      · exact once t e c (by omega) up
  obtain ⟨r', l, u, eq⟩ := C.harmless r D.legal
  rw [← eq]
  refine G r' l u b (eq ▸ fun t e c => ?_)
  have k := (all t e c).2
  split_ifs at k with late
  · by_cases g : Settled r.outline t b
    · exact .inl (g.mono (by omega))
    · exact .inr ⟨⟨⟨e, c, late.1⟩, g⟩, k.mono (again e late.1 late.2).1⟩
  · exact .inl k

omit D c

theorem notice (C : Covered P) (O : Ordered P) (G : Guarantees P x Δ Δ) {a : ℕ} (ac : a ≤ d.c) (n : a + Δ ≤ d.c + 1)
    (nr : ¬ d.replace) (al : Alone P (¬ P.pqc ·)) (sh : d.Shields a) : Safe P x d Δ a := fun r D => by
  obtain ⟨held, rival, N⟩ := D.nodes
  refine D.pays C O G ac N (fun _ _ _ => by omega) fun t e c _ up => ?_
  rcases lt_or_ge e a with lt | le
  · exact N.early D c up lt ac (by omega) nr
  obtain ⟨h, p⟩ := D.sent_backup c C (.inl ⟨rfl, le⟩)
  have only : ∀ h w, r.Spends h t w → P.pqc w := fun _ w' v => by_contra fun np => by
    obtain ⟨s, -, w, h', np'⟩ := al r D.legal t e _ w' c np v
    obtain ⟨e', c', h'⟩ := (D.switches _ _ _).1 h'
    rw [c] at c'; cases c'
    rcases h' with ⟨rfl, lt | nc, -⟩ | ⟨-, -, rfl⟩
    · omega
    · exact nc (C.unaided r D.legal t _ c)
    · exact np' p
  rcases N.accepts up h (.inl p) with k | ⟨w', k, -⟩
  · exact k.takes
  have p' := only _ _ (N.origin _ _ _ k)
  exact N.stays c le_rfl up k (.inl p') (.inr (N.shielded (sh.mono le) p'))

theorem no_notice (C : Covered P) (O : Ordered P) {A : ℕ} (G : Guarantees P x Δ A) (n : 2 * Δ ≤ A + 1) (lag : d.lag = 0)
    (nr : ¬ d.replace) : Safe P x d Δ d.c := fun r D => by
  obtain ⟨held, rival, N⟩ := D.nodes
  refine D.pays C O G le_rfl N (fun _ _ _ => ⟨by omega, .inr (by omega), fun _ _ _ => by omega⟩) fun t e c soon up => ?_
  rcases lt_or_ge e d.c with lt | le
  · exact N.early D c up lt le_rfl (by omega) nr
  · obtain ⟨h, p⟩ := D.sent_backup c C (.inl ⟨rfl, le⟩)
    exact N.of_pqc c le_rfl up h p (.inr (by omega)) fun _ _ _ => by omega

theorem replacement (C : Covered P) (O : Ordered P) {a n k : ℕ} (G : Guarantees P x Δ (Δ + k)) (ac : d.c = a + n)
    (nk : Δ ≤ n + k + 1) (re : d.replace) (al : Alone P P.pqc) (sh : d.Shields a) : Safe P x d Δ a := fun r D => by
  obtain ⟨held, rival, N⟩ := D.nodes
  refine D.pays C O G (by omega) N (fun _ _ _ => ⟨by omega, .inl re, sh⟩) fun t e c soon up => ?_
  rcases lt_or_ge e a with lt | le
  · rcases N.accepts up (D.sent_usual c lt) (.inr (by omega)) with k | ⟨w', k, q⟩
    · exact k.takes
    by_cases p : P.pqc w'
    · exact N.stays c le_rfl up k (.inl p) (.inl (by omega))
    refine N.stays c le_rfl up k (.inr ⟨by omega, fun h w'' _ k' p' _ => ?_⟩) (.inl (by omega))
    obtain ⟨s, -, w, h', p''⟩ := al r D.legal t e _ w'' c p' (N.origin _ _ _ k')
    obtain ⟨e', c', h'⟩ := (D.switches _ _ _).1 h'
    rw [c] at c'; cases c'
    rcases h' with ⟨-, -, rfl⟩ | ⟨h' | h', -, -⟩
    · exact p (q re p'')
    · omega
    · omega
  · obtain ⟨h, p⟩ := D.sent_backup c C (.inl ⟨rfl, le⟩)
    exact N.of_pqc c le_rfl up h p (.inl re) (sh.mono le)

/-! ### Putting the usual witnesses back -/

/-- The run with the usual witnesses. -/
def Run.unswitch (r : Run P) : Run P where
  events := r.events
  sent s t w := P.called r.outline t = some s ∧ w = P.usual r.outline t
  mined h t w := ∃ w', r.mined h t w' ∧
    if ∃ e < h, P.called r.outline t = some e then w = P.usual r.outline t else w = w'

theorem Run.outline_unswitch : r.unswitch.outline = r.outline := by
  simp only [Run.outline, Run.unswitch]
  congr 1; funext h; ext t
  refine ⟨fun ⟨_, w, k, _⟩ => ⟨w, k⟩, fun ⟨w, k⟩ => ?_⟩
  by_cases c : ∃ e < h, P.called ⟨r.events, fun h => {t | ∃ w, r.mined h t w}⟩ t = some e
  · exact ⟨_, w, k, by simp only [c, ite_true]; rfl⟩
  · exact ⟨w, w, k, by simp only [c, ite_false]⟩

theorem Run.Seen.mono {h h' : ℕ} {i} (H : r.Seen h i) (le : h ≤ h') : r.Seen h' i :=
  H.imp (fun ⟨s, a, k⟩ => ⟨s, a.trans le, k⟩) fun ⟨s, a, k⟩ => ⟨s, a.trans_le le, k⟩

theorem seen_usual (c : P.called r.outline t = some e) {h i} (lt : e < h) (k : i ∈ P.items (P.usual r.outline t)) :
    r.unswitch.Seen h i := .inr ⟨e, lt, t, _, ⟨c, rfl⟩, k⟩

theorem seen_given {h i} (k : ∃ s ≤ h, i ∈ P.given r.outline s) : r.unswitch.Seen h i :=
  .inl (by rwa [Run.outline_unswitch])

theorem seen_preimage (l : r.Legal) (D : Discreet P r) {y} (h : ℕ) :
    r.Seen h (.preimage y) → r.unswitch.Seen h (.preimage y) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rintro (k | ⟨s, lt, t, w, se, k⟩)
    · exact seen_given k
    obtain ⟨-, e, c, ⟨rfl, rfl⟩ | ⟨le, rfl⟩⟩ := l.sends s t w se
    · exact seen_usual c lt k
    rcases D.preimages s t y se k with k | k
    · exact seen_usual c (by omega) k
    · exact (ih s lt k).mono lt.le

theorem harmless (A : Able P) (l : r.Legal) (D : Discreet P r) :
    ∃ r' : Run P, r'.Legal ∧ r'.Unswitched ∧ r'.outline = r.outline := by
  have O := Run.outline_unswitch (r := r)
  refine ⟨r.unswitch, ⟨O ▸ l.consistent, fun h v a y k => seen_preimage l D h (l.caused h v a y k), ?_, ?_, ?_, ?_⟩,
    fun s t w k => O ▸ k, O⟩
  · rintro h t w ⟨w', m, k⟩
    split_ifs at k with c
    · obtain ⟨e, lt, c⟩ := c
      refine k ▸ ⟨(A r l t e c).1, fun i k => ?_⟩
      cases i
      exacts [seen_usual c lt k, .inl (seen_usual c lt k)]
    subst k
    obtain ⟨cp, v⟩ := l.valid h t w m
    refine ⟨cp, fun i k => ?_⟩
    rcases i with y | ⟨κ, μ⟩
    · exact seen_preimage l D h (v _ k)
    by_cases ow : P.own κ
    swap; · exact .inr (.inl ow)
    rcases v _ k with (g | ⟨s, lt, t', w', se, g⟩) | g | ⟨ot, m₁, m₂, ne, g₁, g₂⟩
    · exact .inl (seen_given g)
    · obtain ⟨-, e, c', ⟨rfl, rfl⟩ | ⟨le, rfl⟩⟩ := l.sends s t' w' se
      · exact .inl (seen_usual c' lt g)
      · obtain rfl := D.whole s t' κ μ t w se g ow cp k
        exact (c ⟨e, by omega, c'⟩).elim
    · exact (g ow).elim
    · exact (ne (D.once h κ _ _ ow ot g₁ g₂)).elim
  · rintro h t w y ⟨w', m, k⟩ i
    rw [O]
    split_ifs at k with c
    · obtain ⟨e, lt, c⟩ := c
      exact ((A r l t e c).mono lt.le).2 _ (k ▸ i)
    · exact l.learnt h t w' y m (k ▸ i)
  · rintro s t w ⟨c, rfl⟩
    rw [O]
    exact ⟨A r l t s c, s, c, .inl ⟨rfl, rfl⟩⟩
  · exact fun t e c => ⟨_, O ▸ c, rfl⟩

end Upgrade.Cover
