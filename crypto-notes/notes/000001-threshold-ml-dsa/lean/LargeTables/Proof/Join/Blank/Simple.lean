import LargeTables.Proof.Join.Blank.Start

/-! # Turns that read no outputs, and starts -/
noncomputable section
namespace LargeTables.Run.Blank.Case
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable (c : Case)

/-- One source for both sides. -/
theorem sourced_of {x : Move' c.F} {u₀ v₀ : Right c.F} {Ω : Type} (ω : PMF Ω) (φ φ' : Ω → Right c.F → x.Ans × Right c.F)
    (h : ∀ μ b u v μ₁ b₁, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → c.turn c.S x u = ω.map (φ · u) ∧ c.turn c.B x v = ω.map (φ' · v) ∧
      ∀ w, c.Ends μ b u (φ w u) (φ' w v) ∧ (Early u.1.1 → Early (φ w u).2.1.1)) : c.Sourced x u₀ v₀ :=
  ⟨Ω, Ω, ω, ω, Eq, φ, φ', Coupled.refl ω, fun μ b u v μ₁ b₁ _ _ p p₁ _ _ =>
    let ⟨e, e', n⟩ := h μ b u v μ₁ b₁ p p₁; ⟨e, e', fun w _ r _ _ => r ▸ n w⟩⟩
/-- A turn with no draw. -/
theorem sourced_pure {x : Move' c.F} {u₀ v₀ : Right c.F} (φ φ' : Right c.F → x.Ans × Right c.F)
    (h : ∀ μ b u v μ₁ b₁, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → c.turn c.S x u = .pure (φ u) ∧ c.turn c.B x v = .pure (φ' v) ∧
      c.Ends μ b u (φ u) (φ' v) ∧ (Early u.1.1 → Early (φ u).2.1.1)) : c.Sourced x u₀ v₀ :=
  c.sourced_of (.pure ()) (fun _ => φ) (fun _ => φ') fun μ b u v μ₁ b₁ p p₁ =>
    let ⟨e, e', n⟩ := h μ b u v μ₁ b₁ p p₁; ⟨by rw [e, PMF.pure_map], by rw [e', PMF.pure_map], fun _ => n⟩
variable {c} in
theorem Pair'.same {β : Type} {μ b u v} (p : c.Pair' μ b u v) (a : β) : c.Ends μ b u (a, u) (a, v) := ⟨rfl, p.alike, p.stock, fun _ e => e⟩
theorem shown : shownKey c.key = some c.key.pub := if_pos c.test

theorem src_wired {x : Wire.Move c.F.rings} {μ b u₀ v₀} (h : c.Pair' μ b u₀ v₀)
    (e : ∀ M μ b u v, (c.Pair' μ b u v₀ ∨ c.Pair' μ b u₀ u ∨ ∃ w μ' b', c.Pair' μ b w u ∧ c.Pair' μ' b' w v₀) → v = u →
      c.turn M (.move x) v = (c.wiredOne (.move x) v.2).map fun o => (o.1, v.1, o.2)) : c.Sourced (.move x) u₀ v₀ :=
  c.sourced_of (c.wiredOne (.move x) u₀.2) (fun o u => (o.1, u.1, o.2)) (fun o u => (o.1, u.1, o.2)) fun μ' b' u v μ₁ b₁ p p₁ =>
    ⟨by rw [e _ _ _ u u (.inl p₁) rfl, p₁.stock, h.stock], by rw [e _ _ _ v v (.inr (.inr ⟨u, _, _, p, p₁⟩)) rfl, ← p.stock, p₁.stock, h.stock],
      fun _ => ⟨⟨rfl, p.alike, rfl, fun _ e => e⟩, id⟩⟩
theorem src_move {x : Wire.Move c.F.rings} {μ b u₀ v₀} (h : c.Pair' μ b u₀ v₀) : c.Sourced (.move x) u₀ v₀ := by
  by_cases h₁ : ∃ z, x = .hash z
  · obtain ⟨z, rfl⟩ := h₁; exact c.src_wired h fun _ _ _ _ _ _ _ => fixed_map ..
  by_cases h₂ : ∃ κ l i, x = .late (.plus κ l i)
  · obtain ⟨κ, l, i, rfl⟩ := h₂; exact c.src_wired h fun _ _ _ _ _ _ _ => fixed_map ..
  have form (M u) : c.turn M (.move x) u = if u.1.1.desk.book.key = none then (c.play M (.move x) u.1).map fun o => (o.1, o.2, u.2)
      else (c.wiredOne (.move x) u.2).map fun o => (o.1, u.1, o.2) := by
    have : Over.right c.C c.C' c.N c.X c.ν c.key c.dealer M (.move x) u = if u.1.1.desk.book.key = none then
        (fun o => (o.1, o.2, u.2)) <$> playedO c.C c.C' c.N c.X M (.move x) u.1 else (fun o => (o.1, u.1, o.2)) <$> wiredO c.C c.C' c.N c.ν c.key (.move x) u.2 := by
      rcases x with _ | _ | _ | _ | x
      · exact (h₁ ⟨_, rfl⟩).elim
      iterate 3 rfl
      cases x <;> first | rfl | exact (h₂ ⟨_, _, _, rfl⟩).elim
    rw [turn, this]; split_ifs <;> exact fixed_map ..
  by_cases hk : v₀.1.1.desk.book.key = none
  · refine c.sourced_of (c.moved x v₀.1.1.desk) (fun r u => (r.1, ({ u.1.1 with desk := r.2 }, u.1.2), u.2)) (fun r u => (r.1, ({ u.1.1 with desk := r.2 }, u.1.2), u.2))
      fun μ' b' u v μ₁ b₁ p p₁ => ?_
    have k : u.1.1.desk.book.key = none := by rw [p₁.alike.homes.book, hk]
    have k' : v.1.1.desk.book.key = none := by rw [← p.alike.homes.book, k]
    have no κ l i (e : x = .late (.plus κ l i)) := h₂ ⟨κ, l, i, e⟩
    refine ⟨?_, ?_, fun r => ⟨⟨rfl, p.alike.home ⟨p.alike.homes.salts, p.alike.homes.runs, p.alike.homes.seeded, p.alike.homes.split, rfl, fun _ => rfl,
      p.alike.homes.stage⟩, p.stock, fun _ e => e⟩, id⟩⟩
    · rw [form, if_pos k, c.play_move _ no, PMF.map_comp, p₁.alike.homes.desk k]; rfl
    · rw [form, if_pos k', c.play_move _ no, PMF.map_comp, ← p.alike.homes.desk k, p₁.alike.homes.desk k]; rfl
  · refine c.src_wired h fun M μ b u v q e => ?_
    subst e; rw [form, if_neg]
    rcases q with q | q | ⟨w, _, _, q, q'⟩
    · rwa [q.alike.homes.book]
    · rwa [← q.alike.homes.book, h.alike.homes.book]
    · rwa [← q.alike.homes.book, q'.alike.homes.book]
theorem src_draw {j u₀ v₀} : c.Sourced (.draw j) u₀ v₀ := by
  let φ (a : c.F.Dg) (u : Right c.F) : Option c.F.Dg × Right c.F := if j ∉ c.C ∧ u.1.2.ready then
    (some a, ({ u.1.1 with salts := update u.1.1.salts j (u.1.1.salts j + 1) }, { u.1.2 with salts := u.1.2.salts.draw j a }), u.2) else (none, u)
  have form (M u) : c.turn M (.draw j) u = (unif c.F.Dg).map (φ · u) := by
    rw [turn_draw, play_draw]; simp only [φ]; split_ifs
    · rw [PMF.map_comp]; rfl
    · rw [PMF.pure_map]; exact (PMF.map_const ..).symm
  refine c.sourced_of (unif c.F.Dg) φ φ fun μ b u v _ _ p _ => ⟨form _ u, form _ v, fun a => ?_⟩
  have H := p.alike.homes; have G := p.alike.funcs
  simp only [φ, ← G.ready]; split_ifs
  · exact ⟨⟨rfl, p.alike.kept ⟨by simp only [H.salts], H.runs, H.seeded, H.split, H.book, H.desk, H.stage⟩
      ⟨rfl, by simp only [G.salts], G.joined, G.passed, G.records, G.store, G.made, G.used, G.known⟩ rfl rfl rfl rfl, p.stock, fun _ e => e⟩, id⟩
  · exact ⟨p.same _, id⟩
theorem src_key {u₀ v₀} : c.Sourced .key u₀ v₀ := by
  refine c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨rfl, rfl, ⟨rfl, p.alike.home ?_, p.stock, fun _ e => e⟩, id⟩
  have H := p.alike.homes
  refine ⟨H.salts, H.runs, H.seeded, H.split, by simp only [H.book], fun k => ?_, H.stage⟩
  cases hd : c.dealer
  · simp only [hd, Bool.false_eq_true, if_false] at k ⊢; rw [H.desk k]
  · simp [hd, shown] at k
theorem src_share {y ring u₀ v₀} : c.Sourced (.share y ring) u₀ v₀ := by
  let w (u : Right c.F) : Wire.Stock c.F.rings := if c.dealer ∧ u.1.1.desk.book.key ≠ none then (if u.2.desk.book.key ≠ none ∧ ¬ u.2.shared then
    { u.2 with shared := True, desk := { u.2.desk with mine := fun j => { u.2.desk.mine j with key := Wire.keyPoints c.C' c.key.2 y j } } } else u.2) else u.2
  let φ (k : KeyOnly.Key) (u : Right c.F) : Unit × Right c.F :=
    ((), if c.dealer ∧ u.1.1.desk.book.key ≠ none ∧ ∀ j kid, u.1.1.stage j ≠ .stored kid then c.dealtAt k y ring u.1 else u.1, w u)
  have form (M : Mode c.F) (k) (hM : M.dealt = if c.dealer then some k else none) (u) : c.turn M (.share y ring) u = .pure (φ k u) := by
    have : c.wired (if c.dealer ∧ u.1.1.desk.book.key ≠ none then [.share y] else []) u.2 = .pure (w u) := by
      simp only [w]; split_ifs with h₁ h₂
      · rw [wired_cons, wiredOne_share, PMF.pure_bind, if_pos h₂]; rfl
      · rw [wired_cons, wiredOne_share, PMF.pure_bind, if_neg h₂]; rfl
      · rfl
    rw [turn, Over.right, fixed_bind]
    refine (congrArg (PMF.bind · _) this).trans ?_
    rw [PMF.pure_bind, fixed_map]
    refine (congrArg _ (c.play_share M y ring u.1)).trans ?_
    rw [PMF.pure_map, hM]; simp only [φ]; cases c.dealer <;> simp
  refine c.sourced_pure (φ c.key) (φ default) fun μ b u v _ _ p _ => ⟨form _ _ rfl u, form _ _ rfl v, ?_⟩
  have H := p.alike.homes; have G := p.alike.funcs
  have st : (∀ j kid, u.1.1.stage j ≠ .stored kid) ↔ ∀ j kid, v.1.1.stage j ≠ .stored kid := forall₂_congr fun j kid => by
    have := H.stage j; cases h : u.1.1.stage j <;> cases h' : v.1.1.stage j <;> simp_all [bare]
  have ww : w u = w v := by simp only [w, H.book, p.stock]
  simp only [φ, ← H.book, ← st]; split_ifs with h₁
  · exact ⟨⟨rfl, p.alike.kept ⟨H.salts, H.runs, H.seeded, H.split, H.book, fun k => (h₁.2.1 k).elim, fun _ => rfl⟩
      ⟨G.ready, G.salts, G.joined, G.passed, G.records, Stores.foldl c.ok.sets.2 _ _ _ _ G.store, G.made, G.used, G.known⟩ rfl rfl rfl rfl, ww, fun _ e => nomatch e⟩,
      fun e => ⟨e.1, fun _ => ⟨nofun, nofun⟩⟩⟩
  · exact ⟨⟨rfl, p.alike, ww, fun _ e => e⟩, id⟩
theorem src_engine {z : c.F.setting.Adv} (hz : ∀ i n e a y, z ≠ .pass i n e a y) {u₀ v₀} : c.Sourced (.engine z) u₀ v₀ := by
  have form (M u) : c.turn M (.engine z) u = (fixed c.prime (adversary c.C c.C' z u.1.2)).map fun r => (r.1, (u.1.1, r.2), u.2) := by rw [turn_engine, c.copy_adv M hz]
  cases z with
  | hash z => exact c.sourced_pure (fun u => (c.prime z, u)) (fun u => (c.prime z, u)) fun μ b u v _ _ p _ =>
      ⟨by rw [form, adversary, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map], by rw [form, adversary, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map], p.same _, id⟩
  | ready =>
    refine c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨(form _ u).trans (PMF.pure_map ..), (form _ v).trans (PMF.pure_map ..), ?_, id⟩
    have G := p.alike.funcs
    exact ⟨rfl, p.alike.kept p.alike.homes ⟨rfl, G.salts, G.joined, G.passed, G.records, G.store, G.made, G.used, G.known⟩ rfl rfl rfl rfl, p.stock, fun _ e => e⟩
  | points => exact c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨(form _ u).trans (PMF.pure_map ..), (form _ v).trans (PMF.pure_map ..),
      ⟨funext₂ p.alike.funcs.store, p.alike, p.stock, fun _ e => e⟩, id⟩
  | chosen i n =>
    refine c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨(form _ u).trans (PMF.pure_map ..), (form _ v).trans (PMF.pure_map ..), ⟨?_, p.alike, p.stock, fun _ e => e⟩, id⟩
    simp only [← p.alike.funcs.joined]; split_ifs with hi
    · cases u.1.2.joined i n with
      | none => rfl
      | some rid =>
        have := congrArg (fun o => o.bind fun B : c.F.setting.Record => B.priv i) (p.alike.funcs.records rid)
        simp only [Option.bind_some]
        cases h : u.1.2.records rid <;> cases h' : v.1.2.records rid <;> simp_all [veiled]
    · rfl
  | pass => exact (hz _ _ _ _ _ rfl).elim
theorem src_simple {x : Move' c.F} (hx : match x with | .start .. | .collect .. | .take .. | .engine (.pass ..) => False | _ => True)
    {μ b u v} (h : c.Pair' μ b u v) : c.Sourced x u v := by
  cases x with
  | key => exact c.src_key
  | share => exact c.src_share
  | draw => exact c.src_draw
  | move => exact c.src_move h
  | weights d =>
    have form (M u) : c.turn M (.weights d) u = .pure (c.W d, u) := (fixed_map ..).trans ((congrArg _ (c.play_weights M d u.1)).trans (PMF.pure_map ..))
    exact c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨form _ u, form _ v, p.same _, id⟩
  | matrix =>
    have form (M : Mode c.F) (u) : c.turn M .matrix u = .pure (if u.1.1.seeded then some M.matrix else none, u) :=
      (fixed_map ..).trans ((congrArg _ (c.play_matrix M u.1)).trans (PMF.pure_map ..))
    refine c.sourced_pure _ _ fun μ b u v _ _ p _ => ⟨form _ u, form _ v, ⟨?_, p.alike, p.stock, fun _ e => e⟩, id⟩
    simp only [p.alike.homes.seeded, blank, Over.star, shown]; rfl
  | engine z => exact c.src_engine fun _ _ _ _ _ e => by subst e; exact hx
  | _ => exact hx.elim
theorem dealt_some (k : KeyOnly.Key) : (if c.dealer then some k else none).isSome = c.dealer := by cases c.dealer <;> rfl
/-- A start on a state of the right game. -/
def begun (j : c.p.Party) (y : c.F.Order × (c.p.Party → c.F.Dg)) (n : c.F.Stage) (a : c.F.setting.Priv) (u : Right c.F) : Option (c.F.Dg × ℕ) × Right c.F := ((c.started j y n a u.1).1, (c.started j y n a u.1).2, u.2)
theorem start_form (M : Mode c.F) (hM : M.dealt.isSome = c.dealer) (j y) (u : Right c.F) : c.turn M (.start j y) u = match (u.1.1.stage j).next y.1 with
    | some n => if c.dealer ∧ y.1 = .first then .pure (none, u) else (if y.1 = .first then M.own j else .pure 0).map (c.begun j y n · u)
    | none => .pure (none, u) := by
  rw [turn_start, play_start, hM]
  cases (u.1.1.stage j).next y.1 with
  | none => exact PMF.pure_map ..
  | some n => simp only; split_ifs <;> first | exact PMF.pure_map .. | (rw [PMF.map_comp]; rfl)
variable {c} in
theorem begun_ends {j y n n' a a' μ b u v} (p : c.Pair' μ b u v) (h : (u.1.1.stage j).next y.1 = some n) (e : bare n = bare n')
    (m : y.1 = .first → (c.begun j y n a u).1 ≠ none → Masked c.C' c.key.2 j μ b a a') (k : y.1 ≠ .first → a = a') :
    c.Ends μ b u (c.begun j y n a u) (c.begun j y n' a' v) ∧ (Early u.1.1 → Early (c.begun j y n a u).2.1.1) := by
  unfold begun at m ⊢
  rcases started_cases (j := j) (x := y) p.alike.funcs with z | z | ⟨-, rid, B, B', D, hB, hB', d₁, d₂, hx, z⟩
  · rw [(z n a n' a').1, (z n a n' a').2]; exact ⟨p.same _, id⟩
  · rw [(z n a n' a').1, (z n a n' a').2]; exact ⟨⟨rfl, alike_spend p.alike, p.stock, fun _ e => e⟩, id⟩
  · rw [(z n a n' a').1] at m ⊢; rw [(z n a n' a').2]
    have m' (f : y.1 = .first) := m f nofun
    have q := next_cases h
    refine ⟨⟨by simp only [p.alike.funcs.salts], alike_join p.alike hB hB' d₁ d₂ hx e m' fun hj => ?_, p.stock, idle_at ?_⟩, fun E => early_at E ?_ ?_⟩
    · by_cases f : y.1 = .first
      exacts [(m' f).eq hj, k f]
    · rcases q with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _, rfl⟩ | ⟨rfl, _, w⟩⟩
      exacts [nofun, nofun, by rw [w]; nofun]
    · rcases q with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _, rfl⟩ | ⟨rfl, _, w⟩⟩
      exacts [nofun, nofun, by rw [w]; nofun]
    · rcases q with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _, rfl⟩ | ⟨rfl, _, w⟩⟩
      exacts [nofun, nofun, fun _ _ => rfl]
variable {c} in
/-- Whether a start is taken does not read the masks, and alike states agree on it. -/
theorem begun_none {j y n n' a a' μ b u v} (p : c.Pair' μ b u v) : (c.begun j y n a u).1 = none ↔ (c.begun j y n' a' v).1 = none := by
  unfold begun
  rcases started_cases (j := j) (x := y) p.alike.funcs with z | z | ⟨-, rid, B, B', D, -, -, -, -, -, z⟩ <;> rw [(z n a n' a').1, (z n a n' a').2] <;> simp
variable {c} in
theorem begun_const {j y n n' μ b u v} (p : c.Pair' μ b u v) (h : (c.begun j y n 0 u).1 = none) (a) :
    c.begun j y n a u = c.begun j y n 0 u ∧ c.begun j y n' a v = c.begun j y n' 0 v := by
  unfold begun at h ⊢
  rcases started_cases (j := j) (x := y) p.alike.funcs with z | z | ⟨-, rid, B, B', D, -, -, -, -, -, z⟩
  iterate 2 rw [(z n a n' a).1, (z n a n' a).2, (z n 0 n' 0).1, (z n 0 n' 0).2]; exact ⟨rfl, rfl⟩
  rw [(z n 0 n' 0).1] at h; cases h
theorem src_start {j y μ b u v} (h : c.Pair' μ b u v) (no : ¬ c.Joins (.start j y) u) : c.Sourced (.start j y) u v := by
  let φ (u : Right c.F) : Option (c.F.Dg × ℕ) × Right c.F := match (u.1.1.stage j).next y.1 with
    | some n => if c.dealer ∧ y.1 = .first then (none, u) else c.begun j y n 0 u
    | none => (none, u)
  refine c.sourced_pure φ φ fun μ' b' u' v' μ₁ b₁ p p₁ => ?_
  rw [c.start_form _ (c.dealt_some _), c.start_form _ (c.dealt_some _)]; simp only [φ]
  have nb := next_bare (p.alike.homes.stage j) y.1
  cases h₁ : (u'.1.1.stage j).next y.1 <;> cases h₂ : (v'.1.1.stage j).next y.1 <;> simp only [h₁, h₂, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at nb ⊢
  · exact ⟨trivial, trivial, p.same _, id⟩
  rename_i n n'
  split_ifs with d f
  · exact ⟨rfl, rfl, p.same _, id⟩
  · have fail : (c.begun j y n 0 u').1 = none := by
      obtain ⟨o, y⟩ := y; subst f
      have idle : u.1.1.stage j = .idle := by
        rcases next_cases h₁ with ⟨w, -⟩ | ⟨w, -⟩
        · have := (p₁.alike.homes.stage j).trans (h.alike.homes.stage j).symm
          rw [w] at this; cases z : u.1.1.stage j <;> simp_all [bare]
        · exact (w rfl).elim
      have hd : c.dealer = false := by simpa using d
      by_cases hj : j ∈ c.C
      · unfold begun
        rcases started_cases (j := j) (x := (.first, y)) p.alike.funcs with z | z | ⟨z, -⟩
        iterate 2 rw [(z n 0 n 0).1]
        exact (p.left.1.honest j z hj).elim
      · obtain ⟨a, ha⟩ := (masks : PMF c.F.setting.Priv).support_nonempty
        by_contra ne
        refine no ⟨j, y, rfl, hd, hj, idle, c.begun j (.first, y) .joined a u, ?_, fun z => ne ((begun_none p₁).2 ((begun_none (n' := n) (a' := 0) h).1 z))⟩
        rw [c.start_form _ (c.dealt_some _), idle]; simp only [Stage.next, hd, Bool.false_eq_true, false_and, if_false, if_true]
        exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩
    refine ⟨?_, ?_, begun_ends p h₁ nb (fun _ z => (z fail).elim) fun z => (z f).elim⟩
    · rw [funext fun a => (begun_const (n' := n') p fail a).1]; exact PMF.map_const ..
    · rw [funext fun a => (begun_const (n' := n') p fail a).2]; exact PMF.map_const ..
  · exact ⟨PMF.pure_map .., PMF.pure_map .., begun_ends p h₁ nb (fun z => (f z).elim) fun _ => rfl⟩
/-- A start of the first batch that is taken. -/
theorem joins {j y μ₀ b₀ u₀ v₀} (h : c.Pair' μ₀ b₀ u₀ v₀) (yes : c.Joins (.start j (.first, y)) u₀) :
    ∃ φ φ' : c.F.setting.Priv → Right c.F → Option (c.F.Dg × ℕ) × Right c.F, ∀ μ b u v μ₁ b₁ μ₂ b₂, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → c.Pair' μ₂ b₂ u₀ v →
      c.turn c.S (.start j (.first, y)) u = masks.map (φ · u) ∧ c.turn c.B (.start j (.first, y)) v = (widened c.C' j).map (φ' · v) ∧
      ∀ x x', Masked c.C' c.key.2 j μ b x x' → c.Ends μ b u (φ x u) (φ' x' v) ∧ (φ x u).2.1.1.stage j ≠ .idle ∧ (Early u.1.1 → Early (φ x u).2.1.1) := by
  obtain ⟨j', y', e, hd, -, idle, r, hr, ne⟩ := yes
  cases e
  refine ⟨c.begun j (.first, y) .joined, c.begun j (.first, y) .joined, fun μ b u v μ₁ b₁ μ₂ b₂ p p₁ p₂ => ?_⟩
  have i₁ : u.1.1.stage j = .idle := by
    have := (p₁.alike.homes.stage j).trans (h.alike.homes.stage j).symm
    rw [idle] at this; cases z : u.1.1.stage j <;> simp_all [bare]
  have i₂ : v.1.1.stage j = .idle := by
    have := p.alike.homes.stage j
    rw [i₁] at this; cases z : v.1.1.stage j <;> simp_all [bare]
  have form (M : Mode c.F) (hM : M.dealt.isSome = c.dealer) (u : Right c.F) (i : u.1.1.stage j = .idle) :
      c.turn M (.start j (.first, y)) u = (M.own j).map (c.begun j (.first, y) .joined · u) := by
    rw [c.start_form M hM, i]; simp only [Stage.next, hd, Bool.false_eq_true, false_and, if_false, if_true]
  refine ⟨form _ (c.dealt_some _) u i₁, form _ (c.dealt_some _) v i₂, fun x x' m => ?_⟩
  have z := begun_ends (n := .joined) (n' := .joined) (y := (.first, y)) (a := x) (a' := x') p (by rw [i₁]; rfl) rfl (fun _ _ => m) fun z => (z rfl).elim
  refine ⟨z.1, ?_, z.2⟩
  rw [form _ (c.dealt_some _) u₀ idle] at hr
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have taken : (c.begun j (.first, y) .joined x u).1 ≠ none := fun w => ne ((begun_none (n' := .joined) (a' := 0) h).2 ((begun_none p₁).1 w))
  unfold begun at taken ⊢
  rcases started_cases (j := j) (x := (.first, y)) p.alike.funcs with w | w | ⟨-, _, _, _, _, -, -, -, -, -, w⟩ <;> rw [(w .joined x .joined x).1] at taken ⊢
  · exact (taken rfl).elim
  · exact (taken rfl).elim
  · simp [Home.at]

end LargeTables.Run.Blank.Case
