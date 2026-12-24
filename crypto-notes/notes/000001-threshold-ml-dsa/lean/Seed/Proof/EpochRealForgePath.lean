import Seed.Proof.EpochRealForgeFront
/-! # The invariant of the game with checked signatures -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (XCall XDraws xAnswer sState expand)
variable {w : World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws}
local notation "H" => host seeds pk ψ d e

theorem told_cons {x : w.SeedCall} {xs a m} (h : (a, Sum.inl m) ∈ told (x :: xs)) :
    (∃ c, x = .signed (.sign a (.inl m) c)) ∨ (a, Sum.inl m) ∈ told xs := by
  cases x with
  | signed y =>
    cases y with
    | sign b o c =>
      rcases List.mem_cons.1 h with g | g
      · cases g; exact .inl ⟨c, rfl⟩
      · exact .inr g
    | _ => exact .inr h
  | _ => exact .inr h
variable (pk d) in
structure Inv (s : Option w.Run) (σ : w.State) : Prop where
  unset : s = none → σ.2.named = none ∧ ∀ a m, w.mine m.1 → (a, Sum.inl m) ∉ told σ.1
  set : ∀ r, s = some r → ∃ n, Named pk d σ r n ∧ Synced pk d σ.1 r σ.2.keys ∧
    ∀ a s j t, w.mine s → (a, Sum.inl (s, j, t)) ∈ told σ.1 → (j, .sid, .show t) ∈ σ.2.keys.log
variable (pk d) in
/-- A step that takes nobody over, and signs only roots that were posted. -/
structure Keep (σ σ' : w.State) : Prop where
  seed : ss pk d σ'.1 = ss pk d σ.1
  named : σ'.2.named = σ.2.named
  exposed : σ'.2.keys.exposed = σ.2.keys.exposed
  wiped : σ'.2.keys.wiped = σ.2.keys.wiped
  corrupt : σ'.2.keys.corrupt = σ.2.keys.corrupt
  log : σ.2.keys.log ⊆ σ'.2.keys.log
  told : ∀ a s (y : Zp × w.Root), (a, Sum.inl (s, y)) ∈ told σ'.1 →
    (a, Sum.inl (s, y)) ∈ told σ.1 ∨ (σ.2.named ≠ none ∧ (y.1, .sid, .show y.2) ∈ σ'.2.keys.log)
theorem Still.keep {σ σ' : w.State} (h : Still pk d σ σ') : Keep pk d σ σ' :=
  ⟨h.1, by rw [h.2.2.1], by rw [h.2.2.1], by rw [h.2.2.1], by rw [h.2.2.1], h.2.2.1 ▸ List.Subset.refl _,
    fun _ _ _ g => .inl (h.2.1 ▸ g)⟩
theorem Keep.trans {a b c : w.State} (h : Keep pk d a b) (g : Keep pk d b c) : Keep pk d a c :=
  ⟨g.seed.trans h.seed, g.named.trans h.named, g.exposed.trans h.exposed, g.wiped.trans h.wiped,
    g.corrupt.trans h.corrupt, List.Subset.trans h.log g.log, fun _ _ _ x => (g.told _ _ _ x).elim
      (fun y => (h.told _ _ _ y).imp_right fun z => ⟨z.1, g.log z.2⟩) fun y => .inr ⟨h.named ▸ y.1, y.2⟩⟩
theorem Inv.keep {s} {σ σ' : w.State} (h : Inv pk d s σ) (k : Keep pk d σ σ') : Inv pk d s σ' := by
  have eb : bk pk d σ'.1 = bk pk d σ.1 := congrArg (·.book) k.seed
  refine ⟨fun a => ⟨k.named.trans (h.unset a).1, fun b m v g => (k.told b m.1 m.2 g).elim ((h.unset a).2 b m v)
    fun c => c.1 (h.unset a).1⟩, fun r a => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := h.set r a
  refine ⟨n, ⟨k.named.trans h1.named, h1.first, h1.same, h1.size, eb ▸ h1.test⟩, ⟨?_, fun j g => ?_, fun j g c => ?_,
    k.exposed ▸ k.corrupt ▸ h2.taken, fun j g c => k.wiped ▸ h2.erased j g (by unfold Erased at c ⊢; rwa [eb] at c)⟩,
    fun b s j t v g => (k.told b s (j, t) g).elim (fun c => k.log (h3 b s j t v c)) (·.2)⟩
  · exact (k.exposed.trans h2.exposed).trans (by unfold bared; rw [eb])
  · unfold Erased
    rw [eb]
    exact h2.wiped j (k.wiped ▸ g)
  · exact k.corrupt ▸ h2.corrupt j g (eb ▸ c)

/-- The calls that keep the takeovers as they are. -/
def Mild : w.Inner → Prop
  | .seed y => (∃ π, y = onGame (.bared π)) ∨ (∃ a, y = .signed (.verifyKey a)) ∨ ∃ a o s, y = .signed (.vouch a o s)
  | .begin .. => False
  | .keys y => ∀ j, y ≠ .act (.corrupt j) ∧ y ≠ .act (.erase j)
  | _ => True
theorem act_round (g : Phase.Host Zp w.τ) (τ : Phase.Scene Zp w.τ) (j x) : let o := act g τ (.round j x)
    o.2.exposed = τ.exposed ∧ o.2.wiped = τ.wiped ∧ o.2.corrupt = τ.corrupt ∧ o.2.fixed = τ.fixed ∧ τ.log ⊆ o.2.log ∧
      ∀ y, o.1 = some (some y) → (j, y.1, y.2.1) ∈ o.2.log ∧ ∀ t, y.2.1 = .show t → y.1 = .sid := by
  simp only [act]
  split
  · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, nofun⟩
  · rename_i m y h
    refine ⟨rfl, rfl, rfl, rfl, List.subset_append_right _ _, fun z hz => ?_⟩
    cases hz
    refine ⟨List.mem_cons_self, fun t ht => ?_⟩
    split_ifs at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    rcases Phase.round_cases h with ⟨-, -, c, -⟩ | ⟨c, -⟩ | ⟨n, s, b, ps, sl, mv, -, c⟩ <;> cases c
    cases mv <;> first | rfl | cases ht
theorem mild_keep {u : w.Inner} (hu : Mild u) (σ : w.State) : Keep pk d σ (H u σ).2 := by
  have st := (Still.refl (pk := pk) (d := d) σ).keep
  cases u with
  | seed y =>
    rcases hu with ⟨π, rfl⟩ | ⟨a, rfl⟩ | ⟨a, o, s, rfl⟩
    · exact Still.keep ⟨if_neg id, rfl, rfl, List.suffix_cons _ _⟩
    all_goals exact Still.keep ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩
  | begin => exact hu.elim
  | keys y =>
    cases y with
    | act a =>
      simp only [host]
      split
      swap
      · exact st
      cases a with
      | corrupt j => exact absurd rfl (hu j).1
      | erase j => exact absurd rfl (hu j).2
      | round j x =>
        obtain ⟨a1, a2, a3, -, a5, -⟩ := act_round (KeysOpen.hostAt w.kem e.1 _) σ.2.keys j x
        exact ⟨rfl, rfl, a1, a2, a3, a5, fun _ _ _ => .inl⟩
      | fix t => exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ _ _ => .inl⟩
    | _ => exact st
  | «seal» y => exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ _ _ => .inl⟩
  | _ => exact st
theorem exec_mild {α : Type} {q : w.Back α} (hq : Only Mild q) (σ : w.State) : Keep pk d σ (exec H q σ).2 :=
  exec_inv (I := Keep pk d σ) (fun _ hu _ i => i.trans (mild_keep hu _)) hq (Still.refl σ).keep
theorem keep_sign {σ : w.State} (hn : σ.2.named ≠ none) (r j y c) (h1 : (j, y.1, y.2.1) ∈ σ.2.keys.log)
    (h2 : ∀ t, y.2.1 = .show t → y.1 = .sid) : Keep pk d σ (exec H (signPost r j y c) σ).2 := by
  unfold signPost
  split
  · rename_i t ht
    refine ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun a i u g => (told_cons g).symm.imp_right fun ⟨c, g⟩ => ?_⟩
    cases g
    exact ⟨hn, by rw [← h2 t ht, ← ht]; exact h1⟩
  · exact (Still.refl σ).keep
  · exact (Still.refl σ).keep

theorem Named.later {σ : w.State} {r n} (h : Named pk d σ r n) {σ' : w.State} (h1 : σ.1 <:+ σ'.1)
    (h2 : σ'.2.named = σ.2.named) : Named pk d σ' r n :=
  ⟨h2.trans h.named, h.first, h.same, h.size, (bk_grows h1).2.2.1 h.test⟩
theorem inv_follow (hl : w.keys.keys.limit = w.f) {σ : w.State} {r n} (hn : Named pk d σ r n)
    (h1 : σ.2.keys.exposed ⊆ bared pk d σ.1 r) (h2 : ∀ j ∈ σ.2.keys.wiped, Erased pk d σ.1 r j)
    (h3 : ∀ j ∈ bared pk d σ.1 r, j ∈ σ.2.keys.exposed ∨ j ∉ σ.2.keys.wiped)
    (h4 : ∀ a s j t, w.mine s → (a, Sum.inl (s, j, t)) ∈ told σ.1 → (j, .sid, .show t) ∈ σ.2.keys.log) :
    Inv pk d (some r) (exec H (follow r) σ).2 := by
  obtain ⟨a1, a2, a3, a4⟩ := follow_spec (seeds := seeds) (ψ := ψ) (e := e) hl hn h1 h2 h3
  refine ⟨nofun, fun _ c => ?_⟩
  cases c
  exact ⟨n, hn.later a1.2.2.2 a2, a3, fun a s j t v g => a4.2.1 ▸ h4 a s j t v (a1.2.1 ▸ g)⟩
theorem inv_seed (hl : w.keys.keys.limit = w.f) {s} {σ : w.State} (h : Inv pk d s σ) {y} (hy : ¬ Barred y) :
    Inv pk d s (exec H ((s.map follow).getD (pure ())) (y :: σ.1, σ.2)).2 := by
  have tl : ∀ a m, w.mine m.1 → (a, Sum.inl m) ∈ told (y :: σ.1) → (a, Sum.inl m) ∈ told σ.1 := fun a m v g =>
    (told_cons g).resolve_left fun ⟨c, g⟩ => hy (by subst g; exact v)
  cases s with
  | none => exact ⟨fun a => ⟨(h.unset a).1, fun b m v g => (h.unset a).2 b m v (tl b m v g)⟩, nofun⟩
  | some r =>
    obtain ⟨n, h1, h2, h3⟩ := h.set r rfl
    have gr := bk_grows (pk := pk) (d := d) (List.suffix_cons y σ.1)
    refine inv_follow hl (h1.later (σ' := (y :: σ.1, σ.2)) (List.suffix_cons _ _) rfl) (fun j g => ?_) (fun j g => ?_)
      (fun j g => or_iff_not_imp_left.2 fun a b => ?_) fun a s j t v g => h3 a s j t v (tl a _ v g)
    · obtain ⟨a, x, b, c⟩ := Session.Frame.mem_bared.1 (h2.exposed ▸ g)
      exact Session.Frame.mem_bared.2 ⟨a, x, b, fun ⟨π, p1, p2⟩ => c ⟨π, fun f => p1 (gr.1 f), p2⟩⟩
    · obtain ⟨π, a, b⟩ := h2.wiped j g
      exact ⟨π, gr.2.1 a, b⟩
    · obtain ⟨π, p1, p2, p3, p4⟩ := h2.wiped j b
      obtain ⟨j1, x, hx, c⟩ := Session.Frame.mem_bared.1 g
      obtain rfl : x = (fr d).keys π := Option.some.inj ((Option.mem_def.1 hx).symm.trans p4)
      refine a (h2.exposed ▸ Session.Frame.mem_bared.2 ⟨j1, _, hx, fun ⟨ρ, q1, _, _, q4⟩ => ?_⟩)
      obtain rfl : π = ρ := Sum.inl.inj (congrArg Prod.snd q4)
      exact (gr.2.2.2 π (not_not.1 fun f => c ⟨π, f, p2, p3, rfl⟩)).elim q1 (· p1)
theorem tested {xs : List w.SeedCall} {r : w.Run} {v}
    (h : Option.join (xAnswer (signing pk) seeds w.kem d xs (onGame (.testTail r v))) ≠ none) :
    (r, v) ∈ (bk pk d (onGame (.testTail r v) :: xs)).tailTests := by
  by_contra c
  have e1 : xAnswer (signing pk) seeds w.kem d xs (onGame (.testTail r v)) = some _ := if_neg id
  have e2 : ss pk d (onGame (.testTail r v) :: xs) = _ := if_neg id
  rw [e1, Option.join_some] at h
  refine h (Option.bind_eq_none_iff.2 fun D _ => if_neg fun g => c ?_)
  unfold bk
  rw [e2]
  exact g
theorem inv_front (hl : w.keys.keys.limit = w.f) {s : Option w.Run × Bool} {σ : w.State} (h : Inv pk d s.1 σ)
    (x : w.Call) : Inv pk d (exec H (front x s) σ).1.2.1 (exec H (front x s) σ).2 := by
  obtain ⟨o, n⟩ := s
  cases x with
  | seed y =>
    simp only [front]
    split_ifs with c
    · exact h
    · simp only [exec_bind, exec_pure]
      exact inv_seed hl h c
  | start r u =>
    simp only [front]
    split_ifs with c
    · exact h
    obtain ⟨c1, c2, c3⟩ : o = none ∧ _ ∧ _ := by simpa only [not_or, not_not] using c
    subst c1
    rw [exec_bind]
    have st := (exec_standing (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) r σ).2
    generalize exec H (standing r) σ = a at st
    replace h := h.keep st.keep
    split_ifs
    · exact h
    rw [exec_bind]
    have q : ∀ (y : Session.Real.Call w.seed w.Dg) (τ : w.State), Inv pk d none τ →
        Inv pk d none (onGame y :: τ.1, τ.2) :=
      fun y τ i => ⟨fun a => ⟨(i.unset a).1, (i.unset a).2⟩, nofun⟩
    split_ifs with c4
    · exact q _ _ h
    simp only [exec_bind, exec_pure]
    have := exec_inv (h := H) (P := fun u => ∃ y, u = .seed (onGame y)) (I := fun τ => Inv pk d none τ ∧
      (r, w.row u) ∈ (bk pk d τ.1).tailTests) (fun _ ⟨y, hy⟩ τ i => hy ▸ ⟨q y τ i.1,
        (bk_grows (List.suffix_cons _ _)).2.2.1 i.2⟩) (only_forM (univ.erase u).toList
          (g := fun v => (fun _ => ()) <$> ask (.seed (onGame (.tail r (w.row v))))) fun _ _ =>
            (only_call ⟨_, rfl⟩).map _) (s := (onGame (.testTail r (w.row u)) :: a.2.1, a.2.2)) ⟨q _ _ h, tested c4⟩
    change Inv pk d (some r) (exec H (follow r) (H (.begin r u ∅) (exec H _ (_ :: a.2.1, a.2.2)).2).2).2
    generalize (exec H _ (onGame (.testTail r (w.row u)) :: a.2.1, a.2.2)).2 = τ at this
    obtain ⟨i1, i2⟩ := this.1.unset rfl
    simp only [host, KeysOpen.serve, if_pos i1]
    exact inv_follow hl ⟨rfl, rfl, c2, c3, this.2⟩ (empty_subset _) (fun _ g => absurd g (notMem_empty _))
      (fun _ _ => .inr (notMem_empty _)) fun a s j t v g => absurd g (i2 a _ v)
  | round j y sg c =>
    cases o with
    | none => exact h
    | some r =>
      simp only [front, exec_bind, exec_pure]
      have st := (exec_listed (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) r σ).2
      generalize exec H (listed r) σ = a at st
      replace h := h.keep st.keep
      obtain ⟨m, h1, -⟩ := h.set r rfl
      have k := mild_keep (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e)
        (u := .keys (.act (.round j (verified a.1 y sg)))) (fun _ => ⟨nofun, nofun⟩) a.2
      have p := (act_round (KeysOpen.hostAt w.kem e.1 m.1) a.2.2.keys j (verified a.1 y sg)).2.2.2.2.2
      simp only [ask, exec_call, host, h1.named] at k ⊢
      generalize act (KeysOpen.hostAt w.kem e.1 m.1) a.2.2.keys (.round j (verified a.1 y sg)) = b at k p
      rcases b with ⟨_ | _ | z, b⟩
      · exact h.keep k
      · exact h.keep k
      · exact (h.keep k).keep (keep_sign (by simp) r j z c (p z rfl).1 (p z rfl).2)
  | fix t sg =>
    cases o with
    | none => exact h
    | some r =>
      have m : Only Mild (front (.fix t sg) (some r, n)) := by
        simp only [front]
        refine Only.bind (only_gather (fun j => ?_) _ _) fun _ => Only.bind (only_gather (fun j => ?_) _ _) fun _ => ?_
        · exact only_call (.inr (.inl ⟨_, rfl⟩))
        · exact only_call (.inr (.inr ⟨_, _, _, rfl⟩))
        exact only_ite _ (((only_call fun _ => ⟨nofun, nofun⟩).map _).bind fun _ => trivial) trivial
      have k := h.keep (exec_mild (seeds := seeds) (ψ := ψ) (e := e) m σ)
      simp only [front, exec_bind] at k ⊢
      split_ifs at k ⊢ <;> simpa only [exec_bind, exec_pure] using k
  | look y =>
    simp only [front]
    split_ifs with c
    · exact h
    · rw [exec_map]
      exact h.keep (mild_keep (u := .keys y) (fun _ => ⟨fun g => c (g ▸ rfl), fun g => c (g ▸ rfl)⟩) σ)
  | phaseSeed π =>
    have m : Only Mild (front (.phaseSeed π) (o, n)) :=
      (only_call (.inl ⟨_, rfl⟩)).bind fun _ => only_ite _ ((only_call trivial).map _) trivial
    have k := h.keep (exec_mild (seeds := seeds) (ψ := ψ) (e := e) m σ)
    simp only [front, exec_bind] at k ⊢
    split_ifs at k ⊢ <;> simpa only [exec_map, exec_pure] using k
  | «seal» y => exact h.keep (mild_keep (seeds := seeds) (ψ := ψ) (u := .seal y) trivial σ)
end Seed.EpochReal.World
