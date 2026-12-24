import Gyre.Adaptive.Proof.StepParts
/-! # A release gets twin answers -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {F : Finset (Party p)} {ω₁ ω₂ : Coins p} {s s' t t' : State p}
  {g N : ℕ} {π : Record p} {z : Engine.Side p} {sh : PadIn p → Fq} {u : Inner p}

theorem keygen_note (M : Members p) (V : View p) : (skeleton Γ H E (.keygen, M) V).1.front.2.2 = [] := by
  cases hl : (skeleton Γ H E (.keygen, M) V).2
  · exact unlocked_note _ _ hl
  obtain ⟨L, ⟨U, rfl⟩, a⟩ := exists_lockedAt hl
  obtain ⟨D, h, W, o, rfl, a₁, a₂, -⟩ := a.shape
  obtain ⟨-, after⟩ := keygen_after (V₀ := W ++ [Event.shown o]) (h := ⟨a₂, by rw [List.dropLast_concat]; exact a₁⟩)
  rw [List.cons_append, skeleton_dealt]
  refine (congrArg (fun y : Plan PUnit × Bool => y.1.front.2.2) (after U)).trans ?_
  dsimp only
  generalize Option.join _ = m
  cases m with
  | none => rw [keyRest_none]; rfl
  | some m => rcases keyRest_some E m U with ⟨-, c⟩ | ⟨-, c⟩ | ⟨_, -, c⟩ | ⟨_, _, -, c⟩ | c <;> rw [c] <;> rfl
/-- The hook of the middle game, in closed form. -/
def eagerFn (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (u : Inner p) :
    HookFn p (Engine.Side p) := fun s sid j V note v z =>
  if ¬ Chosen g s sid then (v, z) else
    let z' := sideAfter H E G N k δ sid V note z
    (v.mapIdx fun i x => x + (bump u.fallen).eval (point j) *
      ((target k.2.2 (image (E k.2.2) k.key) z'.1.1 sid V).getD i 0 - (values Γ H E u.coins sid V).getD i 0), z')
theorem eager_eq (G : Γ.Good) (k : KeyDraw) (δ : ℕ → G.Draw) (s sid j V note v z) :
    eager G H E g N k δ u s sid j V note v z = pure (eagerFn G H E g N k δ u s sid j V note v z) := by
  unfold eager planted eagerFn
  split
  · rfl
  · unfold sideAfter
    split
    · rfl
    · rw [serve_seq, serve_map, serve_notes]; rfl
theorem values_eq (ω : Coins p) (sid : Sid p) (V : View p) : values Γ H E ω sid V = (polys Γ H E ω sid V).map (eval 0) := by
  unfold values held; rfl
theorem list_moves {P P' : List Fq[X]} {w w' : List Fq} {y b : Fq} (hl : P.length = P'.length)
    (mv : ∀ i, (P.getD i 0).eval y = (P'.getD i 0).eval y + b * (w.getD i 0 - w'.getD i 0)) :
    ((P'.map (eval y)).mapIdx fun i x => x + b * (w.getD i 0 - w'.getD i 0)) = P.map (eval y) := by
  apply List.ext_getElem (by simpa using hl.symm)
  intro i h1 h2
  have hi : i < P.length := by simpa using h2
  have := mv i
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hl ▸ hi)] at this
  simp only [List.getElem_mapIdx, List.getElem_map]
  exact this.symm
theorem Near.moves (G : Γ.Good) (hn : Near Γ H E g ω₁ sh u t) {sid j x V v} (hx : t.member sid j = some x) (hV : V <+: x.view)
    (hs : (j, sid, .shares V v) ∈ t.said) (hf : j ∉ u.fallen)
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) :
    (((polys Γ H E u.coins sid V).map (eval (point j))).mapIdx fun i x => x + (bump u.fallen).eval (point j) *
      (((polys Γ H E ω₁ sid V).map (eval 0)).getD i 0 - (values Γ H E u.coins sid V).getD i 0)) =
      (polys Γ H E ω₁ sid V).map (eval (point j)) := by
  rw [← values_eq]
  exact list_moves (polys_length G ω₁ u.coins sid V) (hn.move sid j x V v hx hV hs hf hk)
theorem Near.same (G : Γ.Good) (hn : Near Γ H E g ω₁ sh u t) {sid j x V v} (hx : t.member sid j = some x) (hV : V <+: x.view)
    (hs : (j, sid, .shares V v) ∈ t.said) (hf : j ∉ u.fallen)
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4)
    (hz : (skeleton Γ H E sid V).2 = false ∨ ¬ Spent g t sid ∧ ∃ k, (sid, V, k) ∈ t.first) :
    (polys Γ H E ω₁ sid V).map (eval (point j)) = (polys Γ H E u.coins sid V).map (eval (point j)) := by
  have e := (values_eq ω₁ sid V).symm.trans (hn.zero sid j x V hx hV hk hz)
  rw [← hn.moves G hx hV hs hf hk, e]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

section
variable (G : Γ.Good) (hp : Bound F) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ)
  (hs : Hopeful Γ H E g N F π ω₁ s) (ht : Hopeful Γ H E g N F π ω₁ t) (e : Extends s t) (hd : t.disk = s.disk)
  (h : Beside (Γ := Γ) H E g ω₁ u.coins s s' z)
  (ht' : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E u.coins x.2.1 i).eval (point x.1)) })
  (hn : Near Γ H E g ω₁ sh u t)
include hp L hs ht e hd h ht' hn
/-- After the lock, the hook of the middle game gives the real shares. -/
theorem locked_release {sid j x v} (hx : s.member sid j = some x) (hsaid : (j, sid, .shares x.view v) ∈ t.said) (hj : j ∉ u.fallen)
    (hl : (skeleton Γ H E sid x.view).2 = true)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4)
    (hft : t.first = if ¬ ∃ k, (sid, x.view, k) ∈ s.first then
      (sid, x.view, (skeleton Γ H E sid x.view).1.front.2.2.length) :: s.first else s.first) :
    let y := eagerFn G H E g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) u s' sid j x.view
      (skeleton Γ H E sid x.view).1.front.2.2 ((polys Γ H E u.coins sid x.view).map (eval (point j))) z
    y.1 = (polys Γ H E ω₁ sid x.view).map (eval (point j)) ∧ Beside (Γ := Γ) H E g ω₁ u.coins t t' y.2 := by
  have B := hs.basic G hp
  obtain ⟨s₁, Z⟩ := ht.final G hp
  obtain ⟨M₀, hM₀, eS⟩ := Z.key_sid
  obtain ⟨xt, hxt, grt⟩ := e.member hx
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans Z.ext).member hx
  have hne : x.view ≠ [] := by intro h; rw [h] at hl; simp [skeleton] at hl
  have inf : ∃ k, (sid, x.view, k) ∈ t.first := by
    rw [hft]; split
    · exact ⟨_, List.mem_cons_self⟩
    · rename_i h; exact not_not.1 h
  have keep : ¬ Signs g t sid ∨ (skeleton Γ H E sid x.view).1.front.2.2 = [] ∨ (∃ k, (sid, x.view, k) ∈ s.first) →
      Beside (Γ := Γ) H E g ω₁ u.coins t t' z := fun hc => beside_keep h B e hd ht' (by
    by_cases hf : ∃ k, (sid, x.view, k) ∈ s.first
    · exact .inl (by rw [hft, if_neg (not_not.2 hf)])
    · refine .inr ⟨_, by rw [hft, if_pos hf], ?_⟩
      rcases hc with hc | hc | hc
      exacts [.inr hc, .inl (by rw [hc]; rfl), absurd hc hf])
  have same : ¬ Chosen g t sid →
      (polys Γ H E u.coins sid x.view).map (eval (point j)) = (polys Γ H E ω₁ sid x.view).map (eval (point j)) := fun a =>
    (hn.same G hxt grt.2.2.2.1 hsaid hj hk (.inr ⟨fun b => a b.1, inf⟩)).symm
  have mv := hn.moves G hxt grt.2.2.2.1 hsaid hj hk
  have eb : s'.born = s.born := by rw [h.state]; rfl
  rcases sid with ⟨_ | ⟨name, w, b⟩, M⟩
  · have rule := born_rule e.born_prefix (nodup_eraseDups _) (M := M) (mem_born.2 ⟨_, inf⟩) (fun M' hM' => by
      obtain ⟨V, k, hk⟩ := mem_born.1 hM'
      rw [hft] at hk
      split at hk
      · rcases List.mem_cons.1 hk with hk | hk
        · exact .inr (by cases hk; rfl)
        · exact .inl (mem_born.2 ⟨V, k, hk⟩)
      · exact .inl (mem_born.2 ⟨V, k, hk⟩)) g
    have rule' := born_rule (l := t.born) List.prefix_rfl (nodup_eraseDups _) (M := M) (mem_born.2 ⟨_, inf⟩) (fun _ h => .inl h) g
    rw [not_or, not_not] at rule rule'
    have c1 : Chosen g s' (.keygen, M) ↔ t.born[g]? = some M := by rw [← rule, ← eb]; rfl
    have c2 : Chosen g t (.keygen, M) ↔ t.born[g]? = some M := rule'
    have kp := keep (.inl fun ⟨_, _, _, h, _⟩ => by cases h)
    simp only [eagerFn]
    split
    · rename_i hc
      exact ⟨same fun a => hc (c1.2 (c2.1 a)), kp⟩
    · rename_i hc
      have := Z.ext.born_get (c1.1 (not_not.1 hc))
      rw [hM₀] at this; cases this
      have := key_zero G hp Z L (eS ▸ hx₁) gr.2.2.2.1 (eS ▸ hl) (eS ▸ hk)
      rw [eS] at this
      rw [sideAfter, if_pos (.inl (keygen_note _ _))]
      refine ⟨?_, kp⟩
      rw [show target k.2.2 (image (E k.2.2) k.key) z.1.1 (.keygen, _) x.view = keyVec E k x.view from rfl, this]
      exact mv
  have held : (s.stored j name).isSome := by
    obtain ⟨n, -, hn, rfl, htk, -⟩ := member_spec hx
    exact B.holds x (List.mem_of_getElem? hn) name w b htk
  have c1 : Chosen g s' (.sign name w b, M) ↔ s.born[g]? = some name.members := by rw [← eb]; rfl
  simp only [eagerFn]
  split
  · rename_i hc
    have no : ¬ t.born[g]? = some name.members := fun h => hc (c1.2 (born_back B e held h))
    refine ⟨same no, keep (.inl ?_)⟩
    rintro ⟨_, _, _, h3, h4⟩
    cases h3; exact no h4
  · rename_i hc
    have hg : s.born[g]? = some name.members := c1.1 (not_not.1 hc)
    have sg : Signs g s (.sign name w b, M) := ⟨name, w, b, rfl, hg⟩
    have bs : Beside (Γ := Γ) H E g ω₁ u.coins t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
        (.sign name w b, M) x.view (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 z) := by
      by_cases hn : (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 = []
      · rw [sideAfter, if_pos (.inl hn)]; exact keep (.inr (.inl hn))
      by_cases hf : ∃ k, ((.sign name w b, M), x.view, k) ∈ s.first
      · obtain ⟨k₀, hk₀⟩ := hf
        obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G hp B hs.not_lucky hx List.prefix_rfl hk₀ hk
        rw [sideAfter, if_pos (.inr (.inl ⟨_, (h.cache _).2 ⟨_, V₀, k₁, _, sg, a1, a2, a3, rfl⟩⟩))]
        exact keep (.inr (.inr ⟨k₀, hk₀⟩))
      · exact beside_new G hp L hs ht e hd h ht' hx hg hn hf (by rw [hft, if_pos hf])
    obtain ⟨k₀, hk₀⟩ := inf
    obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G hp (ht.basic G hp) ht.not_lucky hxt grt.2.2.2.1 hk₀ hk
    refine ⟨?_, bs⟩
    simp only [target]
    rw [bs.lookup G ⟨_, (bs.cache _).2 ⟨_, V₀, k₁, _, e.signs sg, a1, a2, a3, rfl⟩⟩]
    exact mv

end

theorem release_twin (G : Γ.Good) (hp : Bound F) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ)
    {Good : State p → Prop} (hG : ∀ t, Good t → Hopeful Γ H E g N F π ω₁ t ∧ Near Γ H E g ω₁ sh u t)
    (hs : Hopeful Γ H E g N F π ω₁ s) (h : Beside (Γ := Γ) H E g ω₁ u.coins s s' z) {n x} (hx : s.procs[n]? = some x)
    (hf : x.party ∉ u.fallen) (ht : Good (releaseOut Γ H E (fun _ _ _ _ _ v (z : Unit) => (v, z)) ω₁ n s ()).2.1) :
    let y := releaseOut Γ H E (fun _ _ _ _ _ v (z : Unit) => (v, z)) ω₁ n s ()
    let y' := releaseOut Γ H E (eagerFn G H E g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) u) u.coins n s' z
    y.1 = y'.1 ∧ Beside (Γ := Γ) H E g ω₁ u.coins y.2.1 y'.2.1 y'.2.2 := by
  dsimp only
  have B := hs.basic G hp
  have K := skel_of_natural (p := p) (H := H) (E := E) Engine.natural G
  have ep : s'.procs = s.procs := by rw [h.state]
  unfold releaseOut at ht ⊢
  rw [ep]
  rw [hx] at ht ⊢
  · dsimp only at ht ⊢
    cases hM : x.members with
    | none => exact ⟨rfl, h⟩
    | some M =>
      rw [hM] at ht
      dsimp only at ht ⊢
      simp only [← K.kind, ← K.note, ← K.locked, ite_self] at ht ⊢
      split
      swap
      · exact ⟨rfl, h⟩
      rename_i hc
      rw [if_pos hc] at ht
      obtain ⟨hh, hk⟩ := hc
      have mem := ((B.honest n x hx).2.2 M hM).1
      obtain ⟨D, hd, W, eV⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := (x.task, M)) (V := x.view) (by omega)
      obtain ⟨n1, n2⟩ := B.onPoly Engine.natural G hp hs.not_lucky mem (V := x.view) (by simp [eV]) rfl
      have m1 : (node Γ H E u.coins s' (x.task, M) x.party x.view).1.front.2.1 =
          (polys Γ H E u.coins (x.task, M) x.view).map (eval (point x.party)) := by
        rw [h.state]
        exact (congrArg (fun c => c.1.front.2.1) (mid_poly G hp B hs.not_lucky u.coins mem (V := x.view) (by simp [eV]) rfl).1).trans
          (by rw [Plan.front_map])
      have v1 : (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.2.1 =
          (polys Γ H E ω₁ (x.task, M) x.view).map (eval (point x.party)) := by rw [n1, Plan.front_map]
      rw [v1] at ht ⊢
      rw [m1]
      dsimp only at ht ⊢
      have ex := released_extends (sid := (x.task, M)) (kind := (skeleton Γ H E (x.task, M) x.view).1.front.1)
        (locked := (skeleton Γ H E (x.task, M) x.view).2) (k := (skeleton Γ H E (x.task, M) x.view).1.front.2.2.length)
        (y := (polys Γ H E ω₁ (x.task, M) x.view).map (eval (point x.party))) hx hh
      cases hl : (skeleton Γ H E (x.task, M) x.view).2 with
      | false =>
        rw [hl] at ht ex
        obtain ⟨x₁, hx₁, gr⟩ := ex.member mem
        have this := ((hG _ ht).2.same G hx₁ gr.2.2.2.1 released_said hf hk (.inl hl)).symm
        simp only [Bool.false_eq_true, if_false]
        rw [this]
        exact ⟨rfl, beside_keep h B ex released_disk (by rw [h.state]; exact released_map _) (.inl (by rw [released_first]; simp))⟩
      | true =>
        rw [hl] at ht ex
        obtain ⟨a, b⟩ := locked_release G hp L hs (hG _ ht).1 ex released_disk h rfl (hG _ ht).2 mem released_said hf hl hk (by rw [released_first]; simp)
        simp only [if_true]
        rw [a]
        refine ⟨rfl, ?_⟩
        convert b using 1
        rw [h.state]; exact released_map _
end Gyre.Adaptive
