import MoulinUnaided.Carries.Proof.EngineWire.Core
import MoulinUnaided.Proof.EngineWire.MidInv
/-! # The joint state of the two games, and its invariant -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G}

variable {K : Rest G α} (ρ : Rules G) (s : Crs G) (L : Limits)
/-- From the joint state `u`, the two programs end in a joint state that meets `Q`. -/
def TriC (u : St K Γ) (p : Code K.face Γ β) (p' : Code K.face Γ γ) (Q : β → γ → St K Γ → Prop) : Prop :=
  Cp (Post ρ Q) (p.serve (midC ρ s (K.after ρ.lay)) (u.left ρ)) (p'.serve (hybC ρ s L (K.after ρ.lay)) (u.right ρ))
variable {ρ s L}
theorem TriC.pure {u : St K Γ} {a : β} {b : γ} {Q : β → γ → St K Γ → Prop} (h : Q a b u) : TriC ρ s L u (pure a) (pure b) Q :=
  Cp.pure ⟨u, rfl, rfl, h⟩
theorem TriC.bind {β' γ' : Type} {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {Q : β → γ → St K Γ → Prop}
    {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop} (h : TriC ρ s L u p p' Q)
    (hf : ∀ a b u', Q a b u' → TriC ρ s L u' (f a) (f' b) Q') : TriC ρ s L u (p >>= f) (p' >>= f') Q' := by
  unfold TriC; rw [serve_seq, serve_seq]
  refine Cp.bind h ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ ⟨u', rfl, rfl, q⟩
  exact hf a b u' q
theorem TriC.mono {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {Q Q' : β → γ → St K Γ → Prop}
    (h : TriC ρ s L u p p' Q) (hQ : ∀ a b u', Q a b u' → Q' a b u') : TriC ρ s L u p p' Q' :=
  Cp.mono h fun _ _ ⟨u', a, b, q⟩ => ⟨u', a, b, hQ _ _ _ q⟩
theorem TriC.map {β' γ' : Type} {u : St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {f : β → β'} {f' : γ → γ'}
    {Q : β' → γ' → St K Γ → Prop} (h : TriC ρ s L u p p' fun a b => Q (f a) (f' b)) : TriC ρ s L u (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ q => .pure q
theorem TriC.ite {β' γ' : Type} {u : St K Γ} {c : Prop} [Decidable c] {p q : Code K.face Γ β} {p' q' : Code K.face Γ γ}
    {Q : β → γ → St K Γ → Prop} {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop}
    (h : TriC ρ s L u (if c then p else q) (if c then p' else q') Q) (hf : ∀ a b u', Q a b u' → TriC ρ s L u' (f a) (f' b) Q') :
    TriC ρ s L u (if c then p >>= f else q >>= f) (if c then p' >>= f' else q' >>= f') Q' := by
  split_ifs at h ⊢ <;> exact h.bind hf
/-- A loop with an invariant that may read the part of the list that is left. -/
theorem TriC.mapM {ι : Type} {f f' : ι → Code K.face Γ β} (I : List ι → List β → St K Γ → Prop)
    (step : ∀ x l acc u, I (x :: l) acc u → TriC ρ s L u (f x) (f' x) fun a b u' => a = b ∧ I l (acc ++ [a]) u') :
    ∀ l acc u, I l acc u → TriC ρ s L u (l.mapM f) (l.mapM f') fun a b u' => a = b ∧ I [] (acc ++ a) u'
  | [], _, _, h => .pure ⟨rfl, by simpa using h⟩
  | x :: l, acc, u, h => by
    rw [List.mapM_cons, List.mapM_cons]
    refine (step x l acc u h).bind ?_
    rintro a _ u' ⟨rfl, h'⟩
    refine (TriC.mapM I step l _ u' h').bind ?_
    rintro a' _ u'' ⟨rfl, h''⟩
    exact .pure ⟨rfl, by simpa using h''⟩

/-! ## The calls that change little -/
variable {u : St K Γ}
theorem hyb_revealC {F : Face G} (P : After F α) (n i d) (z : HybSt P Γ) : hybC ρ s L P (.inr (.toss (.reveal n i d))) z =
    match z.2.1.toss.vowed (n, i) with
    | some (c, none) => lateC ρ s L P n.1 n.2 i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal n i d)) z.2.1) := rfl
theorem tri_lookC : TriC ρ s L u (op .look) (op .look) fun a b u' => a = looks u.w ∧ b = looks u.w ∧ u' = u :=
  Cp.pure ⟨u, rfl, rfl, rfl, rfl, rfl⟩
theorem tri_testC (e j i d x t) : TriC ρ s L u (prim (.test e j i d x t)) (prim (.test e j i d x t)) fun a b u' =>
    a = b ∧ u' = u ∧ (a → j ∉ G.C → u.tags (.inl (e, j, i, between j i d, x)) ≠ none) := by
  unfold TriC; rw [serve_prim, serve_prim]
  refine Cp.pures ⟨u, rfl, rfl, rfl, rfl, fun h hj => ?_⟩
  dsimp only [St.left] at h; rw [if_neg hj] at h; simp [h]
theorem tri_testedC (i e d x t) : TriC ρ s L u (tested i e d x t) (tested i e d x t) fun a b u' =>
    a = b ∧ u' = u ∧ (a → ∀ j ∈ (e.senders d.1).erase i, j ∉ G.C → u.tags (.inl (e, j, i, between j i d, x j)) ≠ none) := by
  refine .map ((TriC.mapM (fun l acc u' => u' = u ∧ ((∀ ok ∈ acc, ok) → ∀ j ∈ (e.senders d.1).erase i, j ∉ l → j ∉ G.C →
    u.tags (.inl (e, j, i, between j i d, x j)) ≠ none)) ?_ _ [] u ⟨rfl, fun _ j h h' => absurd ((mem_sort _).2 h) h'⟩).mono ?_)
  · rintro j l acc _ ⟨rfl, h⟩
    refine (tri_testC e j i d (x j) (t j)).mono ?_
    rintro a _ _ ⟨rfl, rfl, ha⟩
    refine ⟨rfl, rfl, fun all j' m nl => ?_⟩
    by_cases e : j' = j
    · subst e; exact ha (all a (by simp))
    · exact h (fun ok m => all ok (by simp [m])) j' m (by simp [e, nl])
  · rintro a _ _ ⟨rfl, rfl, h⟩
    exact ⟨rfl, rfl, fun all j m => h (by simpa using all) j m (by simp)⟩
theorem tri_keyC (n i j k) : TriC ρ s L u (prim (.key n i j k)) (prim (.key n i j k)) fun _ _ u' => ∃ y, u' = { u with named := y } := by
  unfold TriC; rw [serve_prim, serve_prim]
  exact Cp.pures ⟨{ u with named := u.named.set n i j k }, rfl, rfl, _, rfl⟩
/-- A call of the tosses that is no late opening. -/
theorem tri_tossC (x : Tosses.Call Γ.plan) (hx : ∀ n i d c, x = .reveal n i d → u.toss.vowed (n, i) ≠ some (c, none)) :
    TriC ρ s L u (prim (.toss x)) (prim (.toss x)) fun a b u' => a = b ∧
      ∃ z, u' = { u with toss := z } ∧ (a, z) ∈ (Tosses.host false x u.toss).support := by
  unfold TriC; rw [serve_prim, serve_prim]
  have e : hybC ρ s L (K.after ρ.lay) (.inr (.toss x)) (u.right ρ) =
      (fun r => (r.1, (u.right ρ).1, r.2, (u.right ρ).2.2)) <$> sample (tables (.toss x) (u.right ρ).2.1) := by
    cases x with
    | reveal n i d =>
      rw [hyb_revealC]
      rcases h : (u.right ρ).2.1.toss.vowed (n, i) with _ | ⟨c, _ | r⟩
      exacts [rfl, absurd h (hx _ _ _ _ rfl), rfl]
    | _ => rfl
  rw [e]
  exact Cp.maps _ _ _ fun y hy => ⟨{ u with toss := y.2 }, rfl, rfl, rfl, _, rfl, hy⟩
theorem tri_tagC (e i j d x) : TriC ρ s L u (prim (.tag e i j d x)) (prim (.tag e i j d x)) fun a b u' => a = b ∧
    ∃ T, u' = { u with tags := T } ∧ ∀ y, T y ≠ none → u.tags y ≠ none ∨ y = .inl (e, i, j, between i j d, x) := by
  unfold TriC; rw [serve_prim, serve_prim]
  show Cp _ (_ <$> sample (gadgets (.tag e i j d x) _)) (_ <$> sample (tables (.tag e i j d x) _))
  by_cases hj : j ∈ G.C
  · simp only [gadgets, tables, if_pos hj]
    exact Cp.pures ⟨u, rfl, rfl, rfl, _, rfl, fun _ => .inl⟩
  · simp only [gadgets, tables, if_neg hj]
    refine Cp.maps _ _ _ fun y hy => ⟨{ u with tags := y.2 }, rfl, rfl, rfl, _, rfl, fun z hz => ?_⟩
    by_cases c : z = .inl (e, i, j, between i j d, x)
    exacts [.inr c, .inl fun e => hz (((value_mem hy).2.1 z c).trans e)]
theorem tri_encryptC (n i j) {m m' : Dealt} (hm : j ∈ G.C → m = m') (hs : u.seals (n, i, j) = none) :
    TriC ρ s L u (prim (.encrypt n i j m)) (prim (.encrypt n i j m')) fun a b u' => a = b ∧
      (j ∈ G.C ∧ u' = u ∨ j ∉ G.C ∧ ∃ T, u' = { u with seals := T } ∧ T (n, i, j) = some (a, m) ∧ ∀ x ≠ (n, i, j), T x = u.seals x) := by
  unfold TriC; rw [serve_prim, serve_prim]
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
theorem tri_receiveC (n : Name G) (i sum) (m : Party G → Dealt) (hs : ∀ j ∈ n.1.old.erase i \ G.C, ∃ c, u.seals (n, j, i) = some (c, m j)) :
    TriC ρ s L u (prim (.receive n i sum)) (prim (.receive n i sum)) fun a b u' =>
      a = b + ∑ j ∈ n.1.old.erase i \ G.C, m j ∧ u' = u := by
  unfold TriC; rw [serve_prim, serve_prim]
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
