import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedRoute
/-! # The seeded safe is the safe over the first form of the box -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.Real
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing)
open Common.Hop.Key (avg_bind')
open scoped ENNReal
variable {G : Setup} {β γ : Type} {k : Kit G} {g : Table}

theorem val_mono {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {F F' : β → σ → ℝ≥0∞} (e : ∀ a s, F a s ≤ F' a s)
    (p : Prog Q R β) (s : σ) : val h F p s ≤ val h F' p s := Key.avg_mono _ fun _ => e ..
theorem le_pure {p : PMF β} {a : β} {F : β → ℝ≥0∞} {c : ℝ≥0∞} (h : p = .pure a) (e : c ≤ F a) : c ≤ avg p F := h ▸ e.trans_eq (avg_pure a F).symm
theorem clean_bind {p : Sf G β} {f : β → Sf G γ} (h : Clean p) (h' : ∀ a, Clean (f a)) : Clean (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q j ih => exact fun b => ih b (h b)
  | ask x j ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem clean_map {p : Sf G β} (f : β → γ) (h : Clean p) : Clean (f <$> p) := clean_bind h fun _ => trivial
theorem clean_each {n : ℕ} {f : Fin n → Sf G β} (h : ∀ i, Clean (f i)) : Clean (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact clean_bind (h 0) fun _ => clean_bind (ih fun i => h i.succ) fun _ => trivial
theorem clean_ring (x : RingCall G) : Clean (Safe.ringed x) := ⟨trivial, fun _ => trivial⟩
theorem clean_prf (key w y) : Clean (Safe.prfAt (G := G) key w y) := ⟨trivial, fun _ => trivial⟩
theorem clean_g {w : String} (h : label w ≠ label "source") (y) : Clean (Safe.gAt (G := G) w y) := ⟨h, fun _ => trivial⟩
theorem input_label {x : StreamId} {y} (h : x.input = some y) : label y.1 ≠ label "source" := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> cases h <;> dsimp only <;> decide +kernel

abbrev Box := List Bytes × Tape
def strip (x : Source G) : Source G := { x with coin := none }
/-- The box holds the bytes of each call, and the stream in use while it has bytes left. -/
def Rel (s t : Safe G) (b : Box) : Prop := ∃ u l, t = { s with u := u, sources := l } ∧ s.opened = [] ∧ l.map strip = s.sources.map strip ∧
  s.sources.map (·.coin) = b.1.map some ∧ (s.pos < 2 ^ 25 → b.2 = ⟨s.u, s.pos, true⟩)
abbrev real (F : β → Ring G → ℝ≥0∞) (p : Sf G β) (r : Ring G) := val (realAt k g) F p r
abbrev up (F : β → Ring G × Box → ℝ≥0∞) (p : Sq G β) (u : Ring G × Box) := val (upAt k g earlyHost) F p u

theorem lifted {p : Sf G β} (hp : Clean p) {f f' : β → γ} {F : γ → Ring G → ℝ≥0∞} {F' : γ → Ring G × Box → ℝ≥0∞} {b : Box}
    (h : ∀ a r, F (f a) r ≤ F' (f' a) (r, b)) (r : Ring G) : real (k := k) (g := g) F (f <$> p) r ≤ up (k := k) (g := g) F' (lift (f' <$> p)) (r, b) := by
  unfold real up
  rw [val_lift k g earlyHost (clean_map _ hp), val_map, val_map]
  exact val_mono h p r
theorem ret_le {a a' : β} {F : β → Ring G → ℝ≥0∞} {F' : β → Ring G × Box → ℝ≥0∞} {r u} (h : F a r ≤ F' a' u) :
    real (k := k) (g := g) F (.ret a) r ≤ up (k := k) (g := g) F' (.ret a') u := by unfold real up; rwa [val_ret, val_ret]
theorem source_le {s t : Safe G} {b : Box} (h : Rel s t b) {F : Safe G → Ring G → ℝ≥0∞} {F' : Safe G → Ring G × Box → ℝ≥0∞} (r : Ring G)
    (e : ∀ s' t' b', Rel s' t' b' → s'.pos = 0 → F s' r ≤ F' t' (r, b')) :
    real (k := k) (g := g) F (s.source true) r ≤ up (k := k) (g := g) F' (SafeS.source t) (r, b) := by
  obtain ⟨u, l, rfl, o, a, c, d⟩ := h
  unfold real up
  simp only [Safe.source, if_true, val_bind, val_fresh, SafeS.source, val_ask, val_ret, val_pure, Safe.gAt, Safe.pub, realAt, upAt, boxAt, earlyHost,
    Key.avg_map, avg_pure, fixed_bind, avg_bind', funAt]
  refine (Key.avg_mono _ fun c' => ?_).trans_eq (Key.avg_map ..).symm
  have i : encode (Source.input (⟨s.owner, s.hedge, none, []⟩ : Source G) (List.ofFn c')) =
      encode [List.ofFn c'] ++ encode (Source.rest (⟨s.owner, s.hedge, none, []⟩ : Source G)) := by
    simp only [Source.input, encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [i]
  refine le_pure rfl (e _ _ _ ⟨u, _, rfl, o, ?_, ?_, fun _ => rfl⟩ rfl)
  · simp only [List.map_append, a]; rfl
  · simp only [List.map_append, c]; rfl
theorem next_le {s t : Safe G} {b : Box} (h : Rel s t b) {n : ℕ} (n0 : 0 < n) (n1 : n ≤ 2 ^ 25) {F : Bytes × Safe G → Ring G → ℝ≥0∞}
    {F' : Bytes × Safe G → Ring G × Box → ℝ≥0∞} (r : Ring G) (e : ∀ x s' t' b', Rel s' t' b' → F (x, s') r ≤ F' (x, t') (r, b')) :
    real (k := k) (g := g) F (s.next true n) r ≤ up (k := k) (g := g) F' (SafeS.next t n) (r, b) := by
  have read (s t : Safe G) (b : Box) (h : Rel s t b) (p : s.pos + n ≤ 2 ^ 25) : F (s.u.read s.pos n, { s with pos := s.pos + n }) r ≤
      up (k := k) (g := g) F' (.ask (.inr (.read n)) fun x => .ret (x, { t with pos := t.pos + n })) (r, b) := by
    obtain ⟨u, l, rfl, o, a, c, d⟩ := h
    have q : b.2.read n = (s.u.read s.pos n, ⟨s.u, s.pos + n, true⟩) := by rw [d (by omega)]; exact if_pos ⟨rfl, p⟩
    unfold up
    simp only [val_ask, val_ret, upAt, boxAt, earlyHost, Key.avg_map, q]
    exact (e _ { s with pos := s.pos + n } _ (b.1, ⟨s.u, s.pos + n, true⟩) ⟨u, l, rfl, o, a, c, fun _ => rfl⟩).trans_eq (Eq.symm (avg_pure ..))
  have p : t.pos = s.pos := by obtain ⟨u, l, rfl, -⟩ := h; rfl
  unfold real up
  simp only [Safe.next, Safe.room, SafeS.next, if_true, val_bind, val_pure, p]
  split_ifs with c
  · exact source_le h r fun s' t' b' h' z => read s' t' b' h' (by omega)
  · rw [val_pure, val_pure]; exact read s t b h (by omega)

theorem real_fold (coins : ℕ → Bytes) {s : Safe G} (h : ∀ x ∈ s.sources, x.coin ≠ none) (L : List ℕ) : L.foldlM (Safe.reveal coins) s = pure s := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    have : Safe.reveal coins s n = pure s := by
      unfold Safe.reveal
      rcases e : s.sources[n]? with _ | x
      · rfl
      · rw [Option.filter_some, if_neg (by simpa using h x (List.mem_of_getElem? e))]; rfl
    rw [List.foldlM_cons, this]; exact ih
def Told (c : List Bytes) (t : Safe G) (n : ℕ) : Prop := ∀ x ∈ t.sources[n]?, x.coin = some (c.getD n [])
theorem up_fold (c : List Bytes) (r : Ring G) (F : Safe G → Ring G × Box → ℝ≥0∞) (L : List ℕ) : ∀ (t : Safe G) (p : Tape), ∃ l p',
    l.map strip = t.sources.map strip ∧ (∀ n, n ∈ L ∨ Told c t n → Told c { t with sources := l } n) ∧
    up (k := k) (g := g) F (L.foldlM SafeS.reveal t) (r, c, p) = F { t with sources := l } (r, c, p') := by
  induction L with
  | nil => exact fun t p => ⟨t.sources, p, rfl, fun n h => h.resolve_left List.not_mem_nil, val_ret ..⟩
  | cons n L ih =>
    intro t p
    unfold up at *
    rw [List.foldlM_cons, val_bind]
    unfold SafeS.reveal
    rcases e : t.sources[n]? with _ | x
    · obtain ⟨l, p', a, b, d⟩ := ih t p
      refine ⟨l, p', a, fun m h => b m ?_, (val_pure ..).trans d⟩
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr fun y hy => by rw [e] at hy; cases hy
        · exact .inl h
      · exact .inr h
    · obtain ⟨l, p', a, b, d⟩ := ih { t with sources := t.sources.set n { x with coin := some (c.getD n []) } } { p with live := false }
      have lt : n < t.sources.length := (List.getElem?_eq_some_iff.1 e).1
      refine ⟨l, p', a.trans ?_, fun m h => b m ?_, ?_⟩
      · rw [List.map_set]
        exact List.ext_getElem? fun i => by
          by_cases q : n = i
          · subst q; rw [List.getElem?_set_self (by simpa using lt), List.getElem?_map, e]; rfl
          · exact List.getElem?_set_ne q
      · by_cases q : n = m
        · subst q; exact .inr fun y hy => by rw [Option.mem_def, List.getElem?_set_self lt] at hy; cases hy; rfl
        · rcases h with h | h
          · exact .inl ((List.mem_cons.1 h).resolve_left (Ne.symm q))
          · exact .inr fun y hy => h y (by rwa [Option.mem_def, List.getElem?_set_ne q] at hy)
      · simp only [Option.elim, val_ask, val_ret, upAt, boxAt, earlyHost, Key.avg_map]
        exact (avg_pure ..).trans d
theorem coinsOf_congr (h : Party G) : ∀ l l' : List (Source G), l.map strip = l'.map strip →
    (∀ (n : ℕ) x x', l[n]? = some x → l'[n]? = some x' → x.owner = some h → x.coin = x'.coin) → coinsOf l h = coinsOf l' h
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ | _ :: _, [], e, _ => by cases e
  | x :: l, x' :: l', e, c => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    have ih := coinsOf_congr h l l' e₂ fun n => c (n + 1)
    have o : x.owner = x'.owner := congrArg (·.owner) e₁
    have d : x.hedge = x'.hedge := congrArg (·.hedge) e₁
    unfold coinsOf at *
    by_cases q : x.owner = some h
    · rw [List.filter_cons_of_pos (by simpa using q), List.filter_cons_of_pos (by simpa using o ▸ q), List.map_cons, List.map_cons, ih, d,
        c 0 x x' rfl rfl q]
    · rw [List.filter_cons_of_neg (by simpa using q), List.filter_cons_of_neg (by simpa using o ▸ q), ih]

theorem step_g (w y : Bytes) (s t : Safe G) (r : Ring G) (b : Box) (F : (SecretCall.ask (G := G) (.g w y)).Reply × Safe G × Ring G → ℝ≥0∞)
    (F' : (SecretCall.ask (G := G) (.g w y)).Reply × (Safe G × Ring G) × Box → ℝ≥0∞) (h : Rel s t b) (e : ∀ a s' t' r b', Rel s' t' b' → F (a, s', r) ≤ F' (a, (t', r), b')) :
    real (k := k) (g := g) (fun a r => F (a.1, a.2, r)) (s.answer k true (SecretCall.ask (G := G) (.g w y))) r ≤
      up (k := k) (g := g) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t (SecretCall.ask (G := G) (.g w y))) (r, b) := by
  have same (y) := e y _ _ r b h
  obtain ⟨u, l, rfl, o, -⟩ := h
  have q : s.ask (.g w y) = Safe.pub (.g w y) := by simp only [Safe.ask, o, List.find?_nil]
  unfold real up
  simp only [Safe.answer, q, SafeS.answer, val_map, Safe.pub, val_ask, val_ret, realAt, avg_pure, funAt]
  split_ifs
  · simp only [val_ask, val_ret, upAt, boxAt, earlyHost, Key.avg_map]
    exact le_pure rfl (same _)
  · simp only [val_ask, val_ret, upAt, avg_pure]; exact same _
theorem step_enc (j : Party G) (s t : Safe G) (r : Ring G) (b : Box) (F : (SecretCall.enc (.inl j)).Reply × Safe G × Ring G → ℝ≥0∞)
    (F' : (SecretCall.enc (.inl j)).Reply × (Safe G × Ring G) × Box → ℝ≥0∞) (h : Rel s t b) (e : ∀ a s' t' r b', Rel s' t' b' → F (a, s', r) ≤ F' (a, (t', r), b')) :
    real (k := k) (g := g) (fun a r => F (a.1, a.2, r)) (s.answer k true (SecretCall.enc (.inl j))) r ≤
      up (k := k) (g := g) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t (SecretCall.enc (.inl j))) (r, b) := by
  have h₀ := h
  obtain ⟨u, l, rfl, -⟩ := h
  obtain ⟨_, _ | i, _, _, _, _, _, _, _, _, _⟩ := s
  · exact ret_le (e _ _ _ r b h₀)
  unfold real up
  simp only [Safe.answer, SafeS.answer, if_true, Option.elim, val_bind]
  refine next_le h₀ (Nat.succ_pos 31) (by norm_num) r fun x s' t' b' q => ?_
  obtain ⟨u, l, rfl, q⟩ := q
  simp only [val_map, Safe.ringed, val_ask, val_ret, realAt, upAt, Key.avg_map]
  refine Key.avg_mono _ fun y => ?_
  rcases y with ⟨_ | y, r'⟩
  · exact e _ s' _ _ _ ⟨u, l, rfl, q⟩
  · exact e _ { s' with kems := _ } _ _ _ ⟨u, l, rfl, q⟩
theorem step_key (key : Bytes) (s t : Safe G) (r : Ring G) (b : Box) (F : (SecretCall.enc (G := G) (.inr key)).Reply × Safe G × Ring G → ℝ≥0∞)
    (F' : (SecretCall.enc (G := G) (.inr key)).Reply × (Safe G × Ring G) × Box → ℝ≥0∞) (h : Rel s t b) (e : ∀ a s' t' r b', Rel s' t' b' → F (a, s', r) ≤ F' (a, (t', r), b')) :
    real (k := k) (g := g) (fun a r => F (a.1, a.2, r)) (s.answer k true (SecretCall.enc (G := G) (.inr key))) r ≤
      up (k := k) (g := g) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t (SecretCall.enc (G := G) (.inr key))) (r, b) := by
  unfold real up
  simp only [Safe.answer, SafeS.answer, val_map]
  refine next_le h (Nat.succ_pos 31) (by norm_num) r fun x s' t' b' q => ?_
  obtain ⟨u, l, rfl, q⟩ := q
  exact e _ { s' with kems := _ } _ _ _ ⟨u, l, rfl, q⟩
theorem step_fall (j : Party G) (set pads) (s t : Safe G) (r : Ring G) (b : Box) (F : (SecretCall.fall j set pads).Reply × Safe G × Ring G → ℝ≥0∞)
    (F' : (SecretCall.fall j set pads).Reply × (Safe G × Ring G) × Box → ℝ≥0∞) (h : Rel s t b) (e : ∀ a s' t' r b', Rel s' t' b' → F (a, s', r) ≤ F' (a, (t', r), b')) :
    real (k := k) (g := g) (fun a r => F (a.1, a.2, r)) (s.answer k true (SecretCall.fall j set pads)) r ≤
      up (k := k) (g := g) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t (SecretCall.fall j set pads)) (r, b) := by
  obtain ⟨u, l, rfl, o, a, c, d⟩ := h
  have all : ∀ x ∈ s.sources, x.coin ≠ none := fun x m q => by
    have : x.coin ∈ b.1.map some := c ▸ List.mem_map_of_mem m
    simp [q] at this
  unfold real up
  simp only [Safe.answer, SafeS.answer, Safe.ringed, val_bind, val_ask, val_ret, realAt, upAt, Key.avg_map, real_fold _ all, val_pure, val_map]
  refine Key.avg_mono _ fun y => ?_
  obtain ⟨l', p', a', told, v⟩ := up_fold (k := k) (g := g) b.1 y.2 (fun t v => F' (⟨y.1.1, coinsOf t.sources j, ownedBy t.pairs t.pairsOf j,
    ownedBy t.names t.namesOf j⟩, ({ t with pos := 2 ^ 25 }, v.1), v.2)) ((List.range l.length).filter fun n => ∃ x ∈ l[n]?, x.owner = some j)
    { s with u := u, sources := l } b.2
  refine le_of_le_of_eq ?_ v.symm
  have q : coinsOf l' j = coinsOf s.sources j := coinsOf_congr j _ _ (a'.trans a) fun n x x' m m' ow => by
    have m₁ : (l.map strip)[n]? = some (strip x) := by rw [← a', List.getElem?_map, m]; rfl
    rw [List.getElem?_map] at m₁
    obtain ⟨z, mz, ez⟩ := Option.map_eq_some_iff.1 m₁
    have := told n (.inl (List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 mz).1,
      decide_eq_true ⟨z, mz, (congrArg (·.owner) ez).trans ow⟩⟩)) x m
    have m₂ : (b.1.map some)[n]? = some x'.coin := by rw [← c, List.getElem?_map, m']; rfl
    rw [List.getElem?_map] at m₂
    obtain ⟨z', mz', ez'⟩ := Option.map_eq_some_iff.1 m₂
    rw [this, ← ez', List.getD_eq_getElem?_getD, mz']; rfl
  dsimp only
  rw [q]
  exact e _ { s with pos := 2 ^ 25 } _ _ _ ⟨u, l', rfl, o, a'.trans a, c, fun p => absurd p (lt_irrefl _)⟩
theorem step (x : SecretCall G) (s t : Safe G) (r : Ring G) (b : Box) (F : x.Reply × Safe G × Ring G → ℝ≥0∞)
    (F' : x.Reply × (Safe G × Ring G) × Box → ℝ≥0∞) (h : Rel s t b) (e : ∀ a s' t' r b', Rel s' t' b' → F (a, s', r) ≤ F' (a, (t', r), b')) :
    real (k := k) (g := g) (fun a r => F (a.1, a.2, r)) (s.answer k true x) r ≤
      up (k := k) (g := g) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t x) (r, b) := by
  have h₀ := h
  obtain ⟨u, l, rfl, o, a, c, d⟩ := h
  have same (y) (r) := e y _ _ r b h₀
  cases x with
  | ask f =>
    cases f with
    | g w y => exact step_g w y _ _ r b F F' h₀ e
    | hash y => exact lifted (p := Safe.pub (.hash y)) ⟨trivial, fun _ => trivial⟩ (fun _ => same _) r
    | prf key w y =>
      refine lifted (p := s.ask (.prf key w y)) ?_ (fun _ => same _) r
      simp only [Safe.ask]; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  | hash y => exact lifted (p := Safe.pub (.hash y)) ⟨trivial, fun _ => trivial⟩ (fun _ => same _) r
  | hedge y n => exact ret_le (e _ { s with hedge := (y, n) } _ r b ⟨u, l, rfl, o, a, c, d⟩)
  | source j =>
    unfold real up
    simp only [Safe.answer, SafeS.answer, val_map]
    exact source_le (s := { s with owner := some j }) ⟨u, l, rfl, o, a, c, d⟩ r fun s' t' b' q _ => e _ _ _ _ _ q
  | nonce => exact next_le h₀ (by norm_num) (by norm_num) r fun x s' t' b' q => e _ _ _ _ _ q
  | seed =>
    unfold real up
    simp only [Safe.answer, SafeS.answer, val_map]
    refine next_le h₀ (by norm_num) (by norm_num) r fun x s' t' b' q => ?_
    obtain ⟨u, l, rfl, q⟩ := q
    exact e _ { s' with names := _, namesOf := _ } _ _ _ ⟨u, l, rfl, q⟩
  | enc j => rcases j with j | key; exacts [step_enc j _ _ r b F F' h₀ e, step_key key _ _ r b F F' h₀ e]
  | pair j ct n x y =>
    have one : Clean ((s.kems.getD n (.inr [])).elim (fun c => Safe.ringed (G := G) (.mine c (encode x))) fun b => Safe.ringed (.ask b (encode x))) := by
      cases s.kems.getD n (.inr []) <;> exact clean_ring _
    unfold real up
    have two : Clean (Safe.answer k true { s with u := u, sources := l } (.pair j ct n x y)) :=
      clean_bind one fun _ => clean_bind (clean_ring _) fun _ => by exact True.intro
    refine le_of_le_of_eq ?_ (val_lift k g earlyHost two ..).symm
    simp only [Safe.answer, val_bind, val_pure]
    refine val_mono (fun _ r => ?_) _ r
    refine val_mono (fun _ r => ?_) _ r
    exact e _ _ _ r b ⟨u, l, rfl, o, a, c, d⟩
  | outside j ct y => exact lifted (clean_ring _) (fun _ => same _) r
  | run n y =>
    refine lifted (clean_prf ..) (fun _ r => ?_) r
    exact e _ _ _ r b ⟨u, l, rfl, o, a, c, d⟩
  | tag n y => exact lifted (clean_prf ..) (fun _ => same _) r
  | check n y τ => exact lifted (clean_prf ..) (fun _ => same _) r
  | commitHash n key y => exact lifted (clean_g (by cases key <;> decide +kernel) _) (fun _ => same _) r
  | onlinePad n y h => exact lifted (clean_prf ..) (fun _ => same _) r
  | draws n x =>
    simp only [SafeS.answer, Safe.answer]
    rcases i : x.input with _ | y
    · exact ret_le (same _ r)
    · exact lifted (clean_g (input_label i) _) (fun _ => same _) r
  | dither n y ρ => exact lifted (clean_each fun _ => clean_g (by decide +kernel) _) (fun _ => same _) r
  | wide n => exact lifted (clean_each fun _ => clean_g (by decide +kernel) _) (fun _ => same _) r
  | disclose n set => exact ret_le (same _ r)
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [SafeS.answer, Safe.answer]
      rcases i : x.input with _ | y
      · exact ret_le (same _ r)
      · exact lifted (clean_g (input_label i) _) (fun _ => same _) r
    · exact lifted (clean_prf ..) (fun _ => same _) r
  | fall j set pads => exact step_fall j set pads _ _ r b F F' h₀ e
end MoulinHelped.Adaptive.OnBytes.KemSeed.Real
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
theorem realEarly : RealEarly := fun _ k C => real_le k earlyHost true ([], {}) (fun _ s t => s.2 = t.1.2 ∧ Real.Rel s.1 t.1.1 t.2)
  (fun _ _ => ⟨rfl, 0, [], rfl, rfl, rfl, rfl, fun p => absurd p (lt_irrefl _)⟩)
  (fun _ x s t F F' h e => h.1 ▸ Real.step x s.1 t.1.1 s.2 t.2 F F' h.2 fun a s' t' r b' q => e a (s', r) ((t', r), b') ⟨rfl, q⟩) C
end MoulinHelped.Adaptive.OnBytes.KemSeed
