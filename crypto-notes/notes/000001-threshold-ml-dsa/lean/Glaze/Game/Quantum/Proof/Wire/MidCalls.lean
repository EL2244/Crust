import Glaze.Game.Quantum.Proof.Wire.Plan
/-! # The middle step over any ideal host for tosses: single calls -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Anew
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
theorem opens' {P : Tosses.Plan} [Tosser P] {z : Tosses.State P} {s j k c v u r} (h : r ∈ (Tosser.opening s j k c v u z).support) :
    (r.2.vowed (s, j) = some (c, some r.1) ∧ ∀ p ≠ (s, j), r.2.vowed p = z.vowed p) ∧
    (r.2.opened (s, j) = some k ∧ ∀ p ≠ (s, j), r.2.opened p = z.opened p) ∧
    (Tosses.IsLast z s j k c → r.2.done s = some (k, v, if P.seeded s then u else default)) ∧
    ∀ p, (Tosses.IsLast z s j k c → p ≠ s) → r.2.done p = z.done p := by
  obtain ⟨h1, h2, h3⟩ := Tosser.opens h
  rw [h1, h2, h3]
  refine ⟨⟨by simp, fun p e => by simp [e]⟩, ⟨by simp, fun p e => by simp [e]⟩, fun l => by simp [l], fun p e => ?_⟩
  split_ifs with l
  exacts [by simp [e l], by simp [e l], rfl]
variable {G : Setup} {α β γ : Type} {Γ : Suite G} [Tosser Γ.plan] {K : Rest G α} (ρ : Rules G) (s : Crs G) (L : Limits)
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
  Cp.mono h fun _ _ ⟨u', a, b, hq⟩ => ⟨u', a, b, hQ _ _ _ hq⟩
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

variable {u : St K Γ}
theorem hyb_reveal {F : Face G} (P : After F α) (n i d) (z : HybSt P Γ) : hyb ρ s L P (.inr (.toss (.reveal n i d))) z =
    match z.2.1.toss.vowed (n, i) with
    | some (c, none) => late ρ s L P n.1 n.2 i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal n i d)) z.2.1) := rfl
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
      ∃ z, u' = { u with toss := z } ∧ (a, z) ∈ (Tosser.host x u.toss).support := by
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
variable (ρ s L) in
/-- The right side still has to draw the value `x` of a toss. -/
def TriS (U : Coins G → St K Γ) (p : Code K.face Γ β) (p' : Code K.face Γ γ) (Q : β → γ → St K Γ → Prop) : Prop :=
  Cp (Post ρ Q) (p.serve (mid ρ s (K.after ρ.lay)) ((U (0, 0, 1, 0)).left ρ))
    (sample (unif _) >>= fun x => p'.serve (hyb ρ s L (K.after ρ.lay)) ((U x).right ρ))
variable {U : Coins G → St K Γ} {Q : β → γ → St K Γ → Prop}
theorem TriS.all {p : Code K.face Γ β} {p' : Code K.face Γ γ} (e : ∀ x, (U x).left ρ = (U (0, 0, 1, 0)).left ρ)
    (h : ∀ x, Tri ρ s L (U x) p p' Q) : TriS ρ s L U p p' Q := Cp.right _ fun x _ => e x ▸ h x
theorem TriS.bind {β' γ' : Type} {p : Code K.face Γ β} {p' : Code K.face Γ γ}
    {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop} (h : TriS ρ s L U p p' Q)
    (hf : ∀ a b u', Q a b u' → Tri ρ s L u' (f a) (f' b) Q') : TriS ρ s L U (p >>= f) (p' >>= f') Q' := by
  unfold TriS; simp only [serve_seq]; rw [← LawfulMonad.bind_assoc]
  refine Cp.bind h ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ ⟨u', rfl, rfl, q⟩
  exact hf a b u' q
theorem cp_run {P : Seen G × World G → Prop} {p : World G → Mid K.face (Seen G × World G)} (hp : Draws P (p ⟨u.w.runs, [], [], []⟩))
    (c i lead) {f : Option (Said G) → Code K.face Γ β} {f' : Option (Said G) → Code K.face Γ γ}
    (h : ∀ r, P r → TriS ρ s L (u.after c i lead r) (f (saidL r)) (f' (saidR r)) Q) :
    Cp (Post ρ Q) ((ofCoins ((u.left ρ).1.1.run c i p)).serve (K.after ρ.lay).around (u.k, u.cl) >>= fun r =>
        (f r.1.1).serve (mid ρ s (K.after ρ.lay)) ((r.1.2, r.2), (u.left ρ).2))
      ((ofCoins (logged u.w lead p)).serve (K.after ρ.lay).around (u.k, u.cr) >>= fun r =>
        (f' r.1.1).serve (hyb ρ s L (K.after ρ.lay)) ((r.1.2, r.2), (u.right ρ).2)) := by
  rw [Parties.run, logged, oc_map, oc_bind]
  erw [Common.serve_map, bind_map_left, serve_seq, LawfulMonad.bind_assoc]
  refine (hp.cp (K.after ρ.lay) _ _).bind ?_
  rintro ⟨⟨m, runs, _ | ⟨τ, l⟩, f₁, f₂⟩, _⟩ _ ⟨rfl, rfl, hr⟩ <;> exact (h _ hr).coin
theorem tri_base (x) : Tri ρ s L u (op (.base x)) (op (.base x)) fun a b u' => a = b ∧ ∃ k, u' = { u with k := k } := by
  unfold Tri; rw [serve_op, serve_op]
  show Cp _ (_ <$> (ofCoins (_ <$> answer ρ s (real ρ s) (.base x) ⟨[], [], [], []⟩)).serve _ _)
    (_ <$> (ofCoins (answer ρ s (real ρ s) (.base x) u.w)).serve _ _)
  rcases x with x | x
  · have (w : World G) : answer ρ s (real ρ s) (.base (F := K.face) (.inl x)) w = .ask (.base (.inl x)) fun r => .ret (some r, w) :=
      if_pos rfl
    rw [this, this]
    show Cp _ (_ <$> ((_ <$> K.answer x u.k) >>= fun r => pure _)) (_ <$> ((_ <$> K.answer x u.k) >>= fun r => pure _))
    simp only [bind_pure_comp, Functor.map_map]
    refine .map (.map ((Cp.refl _).mono ?_))
    rintro r _ rfl
    exact ⟨{ u with k := r.2 }, rfl, rfl, rfl, _, rfl⟩
  · have (w : World G) : answer ρ s (real ρ s) (.base (F := K.face) (.inr x)) w = .ret (none, w) := if_neg nofun
    rw [this, this]
    exact Cp.pure ⟨u, rfl, rfl, rfl, _, rfl⟩
theorem tri_pass (hK : Blind K) (c v) (h : ∀ a, u.w.runs[c]? = some a → a.Leads → a.kept.isSome → u.w.Tagged .final a.dg) :
    Tri ρ s L u (op (.pass c v)) (op (.pass c v)) fun a b u' => a = b ∧ ∃ k p, u' = { u with k := k, w := { u.w with passed := p } } := by
  unfold Tri; rw [serve_op, serve_op]
  show Cp _ (_ <$> (ofCoins (parties ρ s (.pass c v) ⟨u.w.runs, u.w.passed, u.own⟩)).serve _ _)
    (_ <$> (ofCoins (answer ρ s (real ρ s) (.pass c v) u.w)).serve _ _)
  have stay : Post ρ (fun (a b : Option K.face.T) u' => a = b ∧ ∃ k p, u' = { u with k := k, w := { u.w with passed := p } })
    (none, u.left ρ) (none, u.right ρ) := ⟨u, rfl, rfl, rfl, _, _, rfl⟩
  simp only [parties, answer]
  rcases e : u.w.runs[c]? with _ | a
  · exact Cp.pure stay
  dsimp only
  by_cases h1 : a.Leads ∧ a.kept.isSome ∧ c ∉ u.w.passed
  swap
  · rw [if_neg h1, if_neg fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩]; exact Cp.pure stay
  rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, h1.2.2, h a e h1.1 h1.2.1⟩]
  simp only [real, entry_bare]
  rcases u.w.entry ρ s a with _ | o
  · exact Cp.pure stay
  show Cp _ (_ <$> (K.handOver v _ (u.k, u.cl) >>= fun r => pure _)) (_ <$> (K.handOver v o (u.k, u.cr) >>= fun r => pure _))
  simp only [Rest.handOver]
  split_ifs
  swap
  · exact Cp.pure stay
  have : Engine.honestPart { o with given := fun j => if j ∈ o.t.new then o.given j else 0 } = { Engine.honestPart o with
      given := fun j => if j ∈ (Engine.honestPart o).t.new then (Engine.honestPart o).given j else (0 : Party G → Dealt) j } := by
    simp only [Engine.honestPart]; congr 1; funext j; split_ifs <;> simp [*]
  rw [this, hK]
  simp only [bind_pure_comp, Functor.map_map]
  refine .map ((Cp.refl _).mono ?_)
  rintro r _ rfl
  exact ⟨{ u with k := r.2, w := { u.w with passed := c :: u.w.passed } }, rfl, rfl, rfl, _, _, rfl⟩
end MoulinUnaided.EngineWire.Anew
