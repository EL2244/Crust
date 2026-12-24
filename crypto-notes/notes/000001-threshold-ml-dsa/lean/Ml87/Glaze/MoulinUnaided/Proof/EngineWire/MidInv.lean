import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidBase
-- A copy of `MoulinUnaided.Proof.EngineWire.MidInv`, cut to what is used here, with no constant changed.
/-! # The joint state of the two games, and its invariant -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G}

structure St (K : Rest G α) (Γ : Suite G) where
  (own : ℕ → Dealt) (seals : Name G × Party G × Party G → Option (Dealt × Dealt)) (w : World G)
  (tags : Input G (Digest G) (Name G) → Option Γ.Tag) (toss : Tosses.State Γ.plan) (rows : Rows G) (named : Named Γ)
  (k : K.σ) (cl cr : Tossed G)
variable {K : Rest G α} (ρ : Rules G) (s : Crs G) (L : Limits)
def St.left (u : St K Γ) : (Parties G × (K.after ρ.lay).σ) × Gadgets Γ :=
  ((⟨u.w.runs, u.w.passed, u.own⟩, u.k, u.cl), ⟨u.named, u.tags, u.seals, u.toss⟩)
def St.right (u : St K Γ) : HybSt (K.after ρ.lay) Γ :=
  ((u.w, u.k, u.cr), ⟨u.named, u.tags, fun x => (u.seals x).map (·.1), u.toss⟩, u.rows)
abbrev Post (Q : β → γ → St K Γ → Prop) (r : β × (Parties G × (K.after ρ.lay).σ) × Gadgets Γ) (r' : γ × HybSt (K.after ρ.lay) Γ) : Prop :=
  ∃ u, r.2 = u.left ρ ∧ r'.2 = u.right ρ ∧ Q r.1 r'.1 u
/-- From the joint state `u`, the two programs end in a joint state that meets `Q`. -/
def Tri (u : St K Γ) (p : Code K.face Γ β) (p' : Code K.face Γ γ) (Q : β → γ → St K Γ → Prop) : Prop :=
  Cp (Post ρ Q) (p.serve (mid ρ s (K.after ρ.lay)) (u.left ρ)) (p'.serve (hyb ρ s L (K.after ρ.lay)) (u.right ρ))
variable {ρ s L}
theorem Tri.pure {u : St K Γ} {a : β} {b : γ} {Q : β → γ → St K Γ → Prop} (h : Q a b u) : Tri ρ s L u (pure a) (pure b) Q :=
  Cp.pure ⟨u, rfl, rfl, h⟩
theorem Tri.bind {β' γ' : Type} {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {Q : β → γ → St K Γ → Prop}
    {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop} (h : Tri ρ s L u p p' Q)
    (hf : ∀ a b u', Q a b u' → Tri ρ s L u' (f a) (f' b) Q') : Tri ρ s L u (p >>= f) (p' >>= f') Q' := by
  unfold Tri; rw [serve_seq, serve_seq]
  refine Cp.bind h ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ ⟨u', rfl, rfl, q⟩
  exact hf a b u' q
theorem Tri.mono {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {Q Q' : β → γ → St K Γ → Prop}
    (h : Tri ρ s L u p p' Q) (hQ : ∀ a b u', Q a b u' → Q' a b u') : Tri ρ s L u p p' Q' :=
  Cp.mono h fun _ _ ⟨u', a, b, q⟩ => ⟨u', a, b, hQ _ _ _ q⟩
theorem Tri.map {β' γ' : Type} {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {f : β → β'} {f' : γ → γ'}
    {Q : β' → γ' → St K Γ → Prop} (h : Tri ρ s L u p p' fun a b => Q (f a) (f' b)) : Tri ρ s L u (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ q => .pure q
theorem Tri.ite {β' γ' : Type} {u : St K Γ} {c : Prop} [Decidable c] {p q : Code K.face Γ β} {p' q' : Code K.face Γ γ}
    {Q : β → γ → St K Γ → Prop} {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop}
    (h : Tri ρ s L u (if c then p else q) (if c then p' else q') Q) (hf : ∀ a b u', Q a b u' → Tri ρ s L u' (f a) (f' b) Q') :
    Tri ρ s L u (if c then p >>= f else q >>= f) (if c then p' >>= f' else q' >>= f') Q' := by
  split_ifs at h ⊢ <;> exact h.bind hf
/-- A loop with an invariant that may read the part of the list that is left. -/
theorem Tri.mapM {ι : Type} {f f' : ι → Code K.face Γ β} (I : List ι → List β → St K Γ → Prop)
    (step : ∀ x l acc u, I (x :: l) acc u → Tri ρ s L u (f x) (f' x) fun a b u' => a = b ∧ I l (acc ++ [a]) u') :
    ∀ l acc u, I l acc u → Tri ρ s L u (l.mapM f) (l.mapM f') fun a b u' => a = b ∧ I [] (acc ++ a) u'
  | [], _, _, h => .pure ⟨rfl, by simpa using h⟩
  | x :: l, acc, u, h => by
    rw [List.mapM_cons, List.mapM_cons]
    refine (step x l acc u h).bind ?_
    rintro a _ u' ⟨rfl, h'⟩
    refine (Tri.mapM I step l _ u' h').bind ?_
    rintro a' _ u'' ⟨rfl, h''⟩
    exact .pure ⟨rfl, by simpa using h''⟩

def Mine (c : ℕ) (i : Party G) (τ : Tag G) : Prop := τ.party = i ∧ τ.dg.2 ≠ [] ∧ (nameOf τ.dg).2 i = .inl c
def Suite.Filled (Γ : Suite G) (d : Digest G) : Prop := d.2.map (fun r => Γ.fill d.1 (bare r)) = d.2
/-- Each honest party of `S` has sent the echo `e` on what a new party reads of `d`. -/
def Near (l : List (Tag G)) (S : Finset (Party G)) (e : Echo) (d : Digest G) : Prop :=
  ∀ j ∈ S \ G.C, ∃ τ ∈ l, τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near
/-- The commitment for the toss `e` in a listed entry. -/
def Suite.entry (Γ : Suite G) (l : List ℕ) (e : Echo) : Piece × Γ.W :=
  (l.getD (2 * Echo.number e) 0, Γ.enc (l.getD (2 * Echo.number e + 1) 0))
def cnt (l : List (Run G)) (c : ℕ) : ℕ := (l.take c).countP fun a => a.Leads ∧ a.dg.1.to.isSome
/-- What the invariant reads. -/
structure Core (Γ : Suite G) where
  (own : ℕ → Dealt) (seals : Name G × Party G × Party G → Option (Dealt × Dealt)) (runs : List (Run G)) (tags : List (Tag G))
  (fours : List (Digest G × Coin)) (table : Input G (Digest G) (Name G) → Option Γ.Tag)
  (vowed : (Name G × Echo) × Party G → Option ((Piece × Γ.W) × Option Piece)) (opened : (Name G × Echo) × Party G → Option (Digest G))
  (done : Name G × Echo → Option (Digest G × Value G)) (rows : Rows G)
  (nonces : ℕ → Option (Party G → ℕ ⊕ ℕ)) (listed : ℕ → List ℕ) (seeded : ℕ × ℕ → Option Matrices)
def St.core (u : St K Γ) (D : Desk G) : Core Γ := ⟨u.own, u.seals, u.w.runs, u.w.tags, u.w.fours, u.tags, u.toss.vowed, u.toss.opened,
  u.toss.done, u.rows, D.nonces, D.listed, D.seeded⟩
variable (L) in
structure RunOk (x : Core Γ) (c : ℕ) (a : Run G) : Prop where
  ok : a.dg.1.Ok
  mem : a.party ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C
  cap : a.Leads → a.dg.1.to.isSome → cnt x.runs c < L.tries
  named : a.dg.2 ≠ [] → ∃ ns, x.nonces c = some ns ∧ nameOf a.dg = (a.dg.1, ns)
  nonce : ∀ ns, x.nonces c = some ns → ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < x.runs.length
  filled : a.party ∈ a.dg.1.old → Γ.Filled a.dg
  shape : ∀ e f, a.wait = some (e, f) → ∃ k, Next a.dg.1 e (a.dg.2.length + 1) k f ∧
    (∀ τ ∈ x.tags, Mine c a.party τ → Echo.rank τ.echo ≤ k) ∧ (e = some .one ↔ a.dg.2.length = 1) ∧
    ∀ e' ∈ e, e' ≠ .final ∧ a.dg.2 ≠ [] ∧ (a.party ∈ e'.senders a.dg.1 →
      ∃ τ ∈ x.tags, τ.party = a.party ∧ τ.echo = e' ∧ τ.dg = a.dg ∧ x.own c = τ.dealing a.party)
  kept : a.kept.isSome → a.wait = none ∧ ∃ τ ∈ x.tags, τ.party = a.party ∧ τ.echo = .final ∧ τ.dg = a.dg
  past : 2 ≤ a.dg.2.length → Near x.tags (a.dg.1.old ∪ a.dg.1.new) .one a.dg.rid
  vows₀ : a.dg.2 = [] → ∀ ns, x.nonces c = some ns → ∀ e ≠ Echo.final, a.party ∈ e.pieces a.dg.1 →
    ∃ v, x.vowed (((a.dg.1, ns), e), a.party) = some v ∧ Γ.entry (x.listed c) e = v.1
  vows₁ : a.dg.2 ≠ [] → ∀ e ≠ Echo.final, a.party ∈ e.pieces a.dg.1 →
    ∃ v, x.vowed ((nameOf a.dg, e), a.party) = some v ∧ Γ.plan.list (nameOf a.dg, e) a.dg a.party = v.1
structure TagOk (x : Core Γ) (τ : Tag G) : Prop where
  nil : τ.dg.2 = [] → τ.echo = .final
  run : τ.dg.2 ≠ [] → ∃ (c : ℕ) (a : Run G), x.runs[c]? = some a ∧ a.party = τ.party ∧ τ.dg.rid = a.dg.rid
  filled : τ.party ∈ τ.dg.1.old → Γ.Filled τ.dg
  sealed : τ.echo = .one → τ.party ∈ τ.dg.1.old → ∀ j ∈ τ.dg.1.new.erase τ.party \ G.C, x.seals (nameOf τ.dg, τ.party, j) ≠ none
  opened : τ.echo ≠ .final → τ.party ∈ Γ.plan.late (nameOf τ.dg, τ.echo) →
    x.opened ((nameOf τ.dg, τ.echo), τ.party) = some (view τ.echo τ.dg)
  coin : τ.echo ∈ [Echo.one, .two, .three] → (honest τ.dg.1.old).head? = some τ.party →
    ∃ v, x.done (nameOf τ.dg, τ.echo) = some (τ.dg, v) ∧ τ.coin = some v.1.1 ∧ ∀ c, (nameOf τ.dg).2 τ.party = .inl c →
      τ.echo = .two → ∀ j ∈ τ.dg.1.new, x.rows (row (cnt x.runs c + 1) j) = some (nth v.2 (G.point j - 1))
  four : τ.echo = .four → Near x.tags τ.dg.1.new .four τ.dg → (x.fours.lookup τ.dg.near).isSome
variable (L) in
structure Inv (x : Core Γ) : Prop where
  runs : ∀ (c : ℕ) a, x.runs[c]? = some a → RunOk L x c a
  fresh : ∀ c, x.runs.length ≤ c → x.nonces c = none
  tags : ∀ τ ∈ x.tags, TagOk x τ
  uniq : ∀ τ ∈ x.tags, ∀ τ' ∈ x.tags, τ.party = τ'.party → τ.echo = τ'.echo → τ.echo ≠ .final → nameOf τ.dg = nameOf τ'.dg → τ = τ'
  table : ∀ e i j v y, x.table (.inl (e, i, j, v, y)) ≠ none → ∃ τ ∈ x.tags, τ.party = i ∧ τ.echo = e ∧ between i j τ.dg = v
  sealed : ∀ n i j y, x.seals (n, i, j) = some y →
    ∃ τ ∈ x.tags, τ.party = i ∧ τ.echo = .one ∧ nameOf τ.dg = n ∧ τ.dealing j = y.2
  opened : ∀ n e i k, x.opened ((n, e), i) = some k →
    ∃ τ ∈ x.tags, τ.party = i ∧ τ.echo = e ∧ e ≠ .final ∧ nameOf τ.dg = n ∧ view e τ.dg = k
  pending : ∀ n i c, x.vowed (n, i) = some (c, none) → i ∈ Γ.plan.late n
  shown : ∀ n e i c r, x.vowed ((n, e), i) = some (c, some r) → i ∈ Γ.plan.late (n, e) →
    ∃ τ ∈ x.tags, τ.party = i ∧ τ.echo = e ∧ e ≠ .final ∧ nameOf τ.dg = n
  fours : ∀ d g, x.fours.lookup d = some g → Near x.tags d.1.new .four d ∧ ∃ v, x.done (nameOf d, .four) = some (d, v) ∧ v.1.2 = g
  seeded : ∀ h a m, x.seeded (h, a) = some m → ∀ j ∈ G.on h, x.rows (row a j) = some (nth m (G.point j - 1))
  rows : ∀ p, p.1 ≠ 0 → x.rows p ≠ none → ∃ (c : ℕ) (b : Run G), x.runs[c]? = some b ∧ b.Leads ∧ b.dg.1.to.isSome ∧
    p.1 = cnt x.runs c + 1 ∧ ∃ τ ∈ x.tags, Mine c b.party τ ∧ τ.echo = .two

/-! ## The calls that change little -/
def looks (w : World G) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
variable {u : St K Γ}
theorem serve_op {σ Z : Type} {V : Z → Type} {F : Face G} (h) (x : Op F) (z : σ) :
    (op (Γ := Γ) x).serve (Q' := Z) (R' := V) h z = h (.inl x) z := bind_pure (h _ z)
theorem serve_prim {σ Z : Type} {V : Z → Type} {F : Face G} (h) (x : Prim Γ) (z : σ) :
    (prim (F := F) x).serve (Q' := Z) (R' := V) h z = h (.inr x) z := bind_pure (h _ z)
theorem hyb_reveal {F : Face G} (P : After F α) (n i d) (z : HybSt P Γ) : hyb ρ s L P (.inr (.toss (.reveal n i d))) z =
    match z.2.1.toss.vowed (n, i) with
    | some (c, none) => late ρ s L P n.1 n.2 i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal n i d)) z.2.1) := rfl
theorem value_mem {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x : X} {r} (h : r ∈ (value μ T x).support) :
    r.2 x = some r.1 ∧ (∀ z ≠ x, r.2 z = T z) ∧ ∀ v, T x = some v → r.1 = v := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨by simp, fun z c => by simp [c], fun v e => by simpa [e] using hy⟩
theorem tri_look : Tri ρ s L u (op .look) (op .look) fun a b u' => a = looks u.w ∧ b = looks u.w ∧ u' = u :=
  Cp.pure ⟨u, rfl, rfl, rfl, rfl, rfl⟩
theorem tri_test (e j i d x t) : Tri ρ s L u (prim (.test e j i d x t)) (prim (.test e j i d x t)) fun a b u' =>
    a = b ∧ u' = u ∧ (a → j ∉ G.C → u.tags (.inl (e, j, i, between j i d, x)) ≠ none) := by
  unfold Tri; rw [serve_prim, serve_prim]
  refine Cp.pures ⟨u, rfl, rfl, rfl, rfl, fun h hj => ?_⟩
  dsimp only [St.left] at h; rw [if_neg hj] at h; simp [h]
theorem tri_tested (i e d x t) : Tri ρ s L u (tested i e d x t) (tested i e d x t) fun a b u' =>
    a = b ∧ u' = u ∧ (a → ∀ j ∈ (e.senders d.1).erase i, j ∉ G.C → u.tags (.inl (e, j, i, between j i d, x j)) ≠ none) := by
  refine .map ((Tri.mapM (fun l acc u' => u' = u ∧ ((∀ ok ∈ acc, ok) → ∀ j ∈ (e.senders d.1).erase i, j ∉ l → j ∉ G.C →
    u.tags (.inl (e, j, i, between j i d, x j)) ≠ none)) ?_ _ [] u ⟨rfl, fun _ j h h' => absurd ((mem_sort _).2 h) h'⟩).mono ?_)
  · rintro j l acc _ ⟨rfl, h⟩
    refine (tri_test e j i d (x j) (t j)).mono ?_
    rintro a _ _ ⟨rfl, rfl, ha⟩
    refine ⟨rfl, rfl, fun all j' m nl => ?_⟩
    by_cases e : j' = j
    · subst e; exact ha (all a (by simp))
    · exact h (fun ok m => all ok (by simp [m])) j' m (by simp [e, nl])
  · rintro a _ _ ⟨rfl, rfl, h⟩
    exact ⟨rfl, rfl, fun all j m => h (by simpa using all) j m (by simp)⟩
theorem tri_key (n i j k) : Tri ρ s L u (prim (.key n i j k)) (prim (.key n i j k)) fun _ _ u' => ∃ y, u' = { u with named := y } := by
  unfold Tri; rw [serve_prim, serve_prim]
  exact Cp.pures ⟨{ u with named := u.named.set n i j k }, rfl, rfl, _, rfl⟩
/-- A call of the tosses that is no late opening. -/
theorem tri_toss (x : Tosses.Call Γ.plan) (hx : ∀ n i d c, x = .reveal n i d → u.toss.vowed (n, i) ≠ some (c, none)) :
    Tri ρ s L u (prim (.toss x)) (prim (.toss x)) fun a b u' => a = b ∧
      ∃ z, u' = { u with toss := z } ∧ (a, z) ∈ (Tosses.host false x u.toss).support := by
  unfold Tri; rw [serve_prim, serve_prim]
  have e : hyb ρ s L (K.after ρ.lay) (.inr (.toss x)) (u.right ρ) =
      (fun r => (r.1, (u.right ρ).1, r.2, (u.right ρ).2.2)) <$> sample (tables (.toss x) (u.right ρ).2.1) := by
    cases x with
    | reveal n i d =>
      rw [hyb_reveal]
      rcases h : (u.right ρ).2.1.toss.vowed (n, i) with _ | ⟨c, _ | r⟩
      exacts [rfl, absurd h (hx _ _ _ _ rfl), rfl]
    | _ => rfl
  rw [e]
  exact Cp.maps _ _ _ fun y hy => ⟨{ u with toss := y.2 }, rfl, rfl, rfl, _, rfl, hy⟩
theorem tri_tag (e i j d x) : Tri ρ s L u (prim (.tag e i j d x)) (prim (.tag e i j d x)) fun a b u' => a = b ∧
    ∃ T, u' = { u with tags := T } ∧ ∀ y, T y ≠ none → u.tags y ≠ none ∨ y = .inl (e, i, j, between i j d, x) := by
  unfold Tri; rw [serve_prim, serve_prim]
  show Cp _ (_ <$> sample (gadgets (.tag e i j d x) _)) (_ <$> sample (tables (.tag e i j d x) _))
  by_cases hj : j ∈ G.C
  · simp only [gadgets, tables, if_pos hj]
    exact Cp.pures ⟨u, rfl, rfl, rfl, _, rfl, fun _ => .inl⟩
  · simp only [gadgets, tables, if_neg hj]
    refine Cp.maps _ _ _ fun y hy => ⟨{ u with tags := y.2 }, rfl, rfl, rfl, _, rfl, fun z hz => ?_⟩
    by_cases c : z = .inl (e, i, j, between i j d, x)
    exacts [.inr c, .inl fun e => hz (((value_mem hy).2.1 z c).trans e)]
theorem tri_encrypt (n i j) {m m' : Dealt} (hm : j ∈ G.C → m = m') (hs : u.seals (n, i, j) = none) :
    Tri ρ s L u (prim (.encrypt n i j m)) (prim (.encrypt n i j m')) fun a b u' => a = b ∧
      (j ∈ G.C ∧ u' = u ∨ j ∉ G.C ∧ ∃ T, u' = { u with seals := T } ∧ T (n, i, j) = some (a, m) ∧ ∀ x ≠ (n, i, j), T x = u.seals x) := by
  unfold Tri; rw [serve_prim, serve_prim]
  show Cp _ (_ <$> sample (gadgets (.encrypt n i j m) _)) (_ <$> sample (tables (.encrypt n i j m') _))
  by_cases hj : j ∈ G.C
  · simp only [gadgets, tables, if_pos hj, hm hj]
    exact Cp.pures ⟨u, rfl, rfl, rfl, .inl ⟨hj, rfl⟩⟩
  · simp only [gadgets, tables, if_neg hj, Seals.ideal, value, St.left, St.right, hs, Option.map_none, Option.elim_none,
      PMF.map_comp]
    refine Cp.maps _ _ _ fun y _ => ⟨{ u with seals := @update _ _ (fun _ _ => propDecidable _) u.seals (n, i, j) (some (y, m)) }, rfl, ?_, by simp, .inr ⟨hj, _, rfl, by simp, fun x c => by simp [c]⟩⟩
    simp only [St.right, Function.comp]
    congr 3
    funext x; by_cases c : x = (n, i, j) <;> simp [c]
theorem less_set {X M Y : Type} [AddCommGroup M] (μ : PMF Y) (f : Y → M) (T : X → Option Y) (y : X → Y) :
    ∀ (l : List X) (sum : M), (∀ x ∈ l, T x = some (y x)) → Seals.less μ f l sum T = .pure (sum - (l.map (f ∘ y)).sum, T)
  | [], _, _ => by simp [Seals.less]
  | x :: l, sum, h => by
    have e := h x (by simp)
    rw [Seals.less, value, e, Option.elim_some, PMF.pure_map, PMF.pure_bind, ← e, update_eq_self,
      less_set μ f T y l _ fun z m => h z (by simp [m])]
    simp [sub_sub]
theorem tri_receive (n : Name G) (i sum) (m : Party G → Dealt) (hs : ∀ j ∈ n.1.old.erase i \ G.C, ∃ c, u.seals (n, j, i) = some (c, m j)) :
    Tri ρ s L u (prim (.receive n i sum)) (prim (.receive n i sum)) fun a b u' =>
      a = b + ∑ j ∈ n.1.old.erase i \ G.C, m j ∧ u' = u := by
  unfold Tri; rw [serve_prim, serve_prim]
  choose! c hc using hs
  show Cp _ (_ <$> sample (gadgets (.receive n i sum) _)) (_ <$> sample (tables (.receive n i sum) _))
  simp only [gadgets, tables, Seals.ideal, St.left]
  rw [less_set _ _ _ (fun x => (c x.2.1, m x.2.1)) _ _ (by
    simp only [List.mem_map, mem_sort]; rintro _ ⟨j, hj, rfl⟩; exact hc j hj), PMF.pure_map]
  refine Cp.pures ⟨u, rfl, rfl, ?_, rfl⟩
  simp only [List.map_map, St.right]
  rw [sum_ite, filter_mem_eq_inter, ← sdiff_eq_filter, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset,
    sum_congr (s₁ := _ \ _) rfl (f := fun j => (Option.map _ _).getD 0) (g := c) fun j hj => by rw [hc j hj]; rfl]
  simp only [Function.comp, sum_sub_distrib]
  abel
end MoulinUnaided.EngineWire
