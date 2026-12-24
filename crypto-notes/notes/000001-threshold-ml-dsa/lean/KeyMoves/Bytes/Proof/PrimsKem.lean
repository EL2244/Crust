import KeyMoves.Bytes.Proof.PrimsStr

/-! # Calls for values, coins and the KEM -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
theorem Scene.host_iff (G : Scene F) {K : Com (On T)} {j q : ℕ} : G.host K j = some q ↔ K.line j = some (q, q) ∧ q < F.n := by
  unfold Scene.host
  rcases K.line j with _ | ⟨a, c⟩
  · simp
  · simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, h⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨⟨rfl, h⟩, rfl⟩
theorem Scene.host_owner (G : Scene F) {K : Com (On T)} {j : ℕ} {q : Fin F.n} : G.host (G.com K) j = some q.val ↔ owner G.P F K j = some q := by
  rw [G.host_iff, G.owner_iff]; exact and_iff_left q.2
theorem Scene.host_none (G : Scene F) {K : Com (On T)} {j : ℕ} : G.host (G.com K) j = none ↔ owner G.P F K j = none := by
  simp only [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h q e => h _ (G.host_owner.2 e), fun h q e => h ⟨q, (G.host_iff.1 e).2⟩ (G.host_owner.1 e)⟩
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {p n j s d : ℕ} {K own' : Com (On T)}
theorem spot_priv {b : Book F} {z σ} (h : b.spot X.G z = .inr σ) : σ = .priv z := by
  unfold Book.spot at h
  (repeat' split at h) <;> cases h <;> rfl
theorem val_gives {z y} (h : X.Stays u.book (·.spot X.G z) y) (s : ∀ σ, y = .inr σ → S σ) :
    X.Gives S u (ask (.val z)) (X.value y) fun b => ∀ σ, y = .inr σ → b.Has σ := gives_ask (c := .val z) fun w f => by
  have now : u.book.spot X.G z = y := h _ le_rfl f
  rcases e : u.vals z with _ | a
  swap
  · obtain ⟨y', c, rfl, d⟩ := w.vals z a e
    cases c.unique h f
    exact ⟨u, by simp only [once, Store.answer, e]; rfl, fun _ => ⟨w, .refl, rfl, d⟩⟩
  rcases y with y | σ
  · have new : y ∉ u.seen := fun m => by
      obtain ⟨z', a, c⟩ := w.seen y m
      cases f.spot_inj ((c _ le_rfl f).trans now.symm)
      simp [e] at a
    refine ⟨{ u with vals := update u.vals z (some (X.t y)), seen := y :: u.seen }, by simp only [once, Store.answer, e, now, if_neg new, solve_map]; rfl,
      fun _ => ⟨w.extend ⟨le_rfl, fun _ => id, fun _ => isSome_update, fun _ => id, fun _ _ => id⟩ w.fit w.named (fun _ => .inl) (fun _ _ => .inl)
        (fun z' a c => ?_) (fun y' m => ?_) (fun _ _ _ _ _ => .inl) fun _ _ => .inl,
      ⟨le_rfl, fun _ => .inl, rfl, fun _ _ => id, fun _ _ => .inl, fun _ => .inl, fun _ => .inl⟩, rfl, nofun⟩⟩
    · exact (of_update (a := z) (v := X.t y) c).imp_right fun ⟨c, d⟩ => ⟨.inl y, by rw [c]; exact h, d, nofun⟩
    · exact (List.mem_cons.1 m).symm.imp_right fun c : y' = y => ⟨z, by simp, c ▸ h⟩
  · obtain rfl := spot_priv now
    have new : ¬ u.book.Has (.priv z) := fun m => by have := w.called m; simp [Called, e] at this
    have le : u.book ≤ X.put u.book (.priv z) [] := le_put w.fit
    refine ⟨{ u with book := X.put u.book (.priv z) [], named := .priv z :: u.named, vals := update u.vals z (some (X.raw (.priv z)).val) }, ?_,
      fun _ => ⟨w.extend ⟨le, fun _ => id, fun _ => isSome_update, fun _ => id, fun _ _ => id⟩ (w.fit.put new trivial nofun nofun nofun) (named_put w)
        (fun τ m => (has_put.1 m).symm.imp_right fun c : τ = _ => c ▸ by simp [Called]) (fun _ _ => .inl)
        (fun z' a c => (of_update (a := z) (v := (X.raw (.priv z)).val) c).imp_right fun ⟨c, d⟩ =>
          ⟨.inr (.priv z), by rw [c]; exact h.up le, d, fun _ e => by cases e; exact has_put.2 (.inl rfl)⟩) (fun _ => .inl)
        (fun _ _ _ _ _ => .inl) fun _ _ => .inl, ⟨le, fun τ m => (has_put.1 m).symm.imp_right fun c : τ = _ => c ▸ s _ rfl, rfl, fun _ _ => id, fun _ _ => .inl,
        fun k m => .inl ((has_put.1 m).resolve_left nofun), fun y m => .inl (by simpa [put] using m)⟩, rfl, fun _ e => by cases e; exact has_put.2 (.inl rfl)⟩⟩
    simp only [once, Store.answer, e, now, solve_map, fresh_eq, if_neg new, put, List.append_nil]; rfl
theorem coins_call (no : ¬ X.G.IsSlot (.kept p (X.G.com K) j n)) (h : u.book.Has (.cap (.kept p (X.G.com K) j n)) ∨ S (.cap (.kept p (X.G.com K) j n))) :
    X.Gives S u (ask (.coins p K j n)) (X.raw (.cap (.kept p (X.G.com K) j n))).coins (·.Has (.cap (.kept p (X.G.com K) j n))) :=
  gives_ask (c := .coins p K j n) fun w f => by
  generalize hk : KeyMoves.Key.kept p (X.G.com K) j n = k at *
  rcases e : u.coins (p, K, j, n) with _ | a
  swap
  · obtain ⟨c, rfl, -⟩ := w.coins p K j n a e
    exact ⟨u, by simp only [once, Store.answer, e, hk]; rfl, fun _ => ⟨w, .refl, rfl, hk ▸ c⟩⟩
  have new : ¬ u.book.Has (.cap k) := fun m => by
    subst hk
    rcases w.called m with ⟨p', K', j', n', c, d⟩ | ⟨x, -, K', j', c, d⟩
    · obtain ⟨rfl, c', rfl, rfl⟩ := KeyMoves.Key.kept.inj c
      cases X.G.com_inj c'; simp [e] at d
    · obtain ⟨-, rfl, rfl, -⟩ := KeyMoves.Key.kept.inj c
      exact no (by simp [Scene.IsSlot, d])
  have le : u.book ≤ X.put u.book (.cap k) [] := le_put w.fit
  refine ⟨{ u with book := X.put u.book (.cap k) [], named := .cap k :: u.named, coins := update u.coins (p, K, j, n) (some (X.raw (.cap k)).coins) }, ?_,
    fun _ => ⟨w.extend ⟨le, fun _ => id, fun _ => id, fun _ => isSome_update, fun _ _ => id⟩
      (w.fit.put new ⟨⟨_, _, _, _, hk.symm⟩, fun c => (no c).elim⟩ nofun nofun nofun) (named_put w)
      (fun τ m => (has_put.1 m).symm.imp_right fun c : τ = _ => by subst c; exact Or.inl ⟨p, K, j, n, hk.symm, by simp⟩) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl)
      (fun p' K' j' n' a c => (of_update (a := (p, K, j, n)) (v := (X.raw (.cap k)).coins) c).imp_right fun ⟨c, d⟩ => by cases c; subst hk; exact ⟨has_put.2 (.inl rfl), d, no⟩) fun _ _ => .inl,
      ⟨le, fun τ m => (has_put.1 m).symm.imp_right fun c : τ = _ => c ▸ h.resolve_left new, rfl, fun _ _ => id, fun _ _ => .inl,
      fun k' m => (has_put.1 m).symm.imp_right fun c => .inl (by cases c; exact no), fun y m => .inl (by simpa [put] using m)⟩, rfl, has_put.2 (.inl rfl)⟩⟩
  simp only [once, Store.answer, e, hk, solve_map, fresh_eq, if_neg new, put, List.append_nil]
theorem link_call {x : F.Slot} {k} (hk : k = KeyMoves.Key.kept x.1 (X.G.com K) j x.2.1) (o : owner X.G.P F K j = some x.host)
    (h : (u.book.Has (.cap k) ∧ u.links x = some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) ∨
      (¬ u.book.Has (.cap k) ∧ u.links x = none ∧ u.mode.toward x = k ∧ S (.cap k) ∧ S (.sec k))) :
    X.Gives S u (ask (.kem (.link x))) ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret) (·.Has (.cap k)) :=
  gives_ask (c := .kem (.link x)) fun w f => by
  rcases h with ⟨c, e⟩ | ⟨new, e, m, s, s'⟩
  · exact ⟨u, by simp only [once, Store.answer, e]; rfl, fun _ => ⟨w, .refl, rfl, c⟩⟩
  have new' : ¬ u.book.Has (.sec k) := fun c => new (w.called c)
  have f₁ : X.Fit (X.put u.book (.sec k) []) := w.fit.put new' trivial nofun nofun nofun
  have f₂ : X.Fit (X.put (X.put u.book (.sec k) []) (.cap k) []) :=
    f₁.put (fun c => (has_put.1 c).elim nofun new) ⟨⟨_, _, _, _, hk⟩, fun _ => has_put.2 (.inr (has_put.2 (.inl rfl)))⟩ nofun nofun nofun
  have le : u.book ≤ X.put (X.put u.book (.sec k) []) (.cap k) [] := (le_put w.fit).trans (le_put f₁)
  have has {τ} : (X.put (X.put u.book (.sec k) []) (.cap k) []).Has τ ↔ u.book.Has τ ∨ τ = .cap k ∨ τ = .sec k := by simp only [has_put]; tauto
  have host := X.G.host_owner.2 o
  have up {y a} (c : update u.links x (some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) y = some a) := of_update c
  have keep (y a) (c : u.links y = some a) : update u.links x (some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) y = some a := by
    rwa [update_of_ne fun c' => by simp [c', e] at c]
  refine ⟨{ u with
      book := X.put (X.put u.book (.sec k) []) (.cap k) [], named := .sec k :: .cap k :: u.named
      links := update u.links x (some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) }, ?step,
    fun _ => ⟨w.extend ⟨le, fun _ => id, fun _ => id, fun _ => id, keep⟩ f₂ (fun τ => ?named) (fun τ c => (has.1 c).imp_right ?called) (fun _ _ => .inl)
      (fun _ _ => .inl) (fun _ => .inl) (fun _ _ _ _ _ => .inl) fun y a c => (up c).imp_right fun c => ⟨X.G.com K, j, ?link⟩,
      ⟨le, fun τ c => (has.1 c).imp_right ?new, rfl, keep, fun y a c => (up c).imp_right fun c => ?newLink,
      fun k' c => (has.1 c).imp_right fun c => .inr ⟨x, ?newCap, by simp⟩, fun y m => .inl (by simpa [put] using m)⟩, rfl, has.2 (.inr (.inl rfl))⟩⟩
  case step =>
    have n₂ : ¬ Book.Has { u.book with got := update u.book.got (.cap k) (some (X.raw (.cap k))) } (.sec k) := fun c => new' (by simpa [Book.Has] using c)
    have ek : (X.G.keys x.host).1 = (((X.G.back (X.G.com K)).line j).getD (0, 0)).1 := by
      rw [X.G.back_com, X.G.owner_eq.1 o]; simp [Scene.P, spread]
    simp only [once, Store.answer, e, m, solve_bind, fresh_eq, if_neg new, if_neg n₂, put, List.append_nil, ek]
    rw [update_comm (show Term.cap k ≠ .sec k from nofun)]
    subst hk; rfl
  case named => simp only [has, w.named, List.mem_cons]; tauto
  case called =>
    rintro (rfl | rfl)
    exacts [.inr ⟨x, by simp, _, j, hk, host⟩, has.2 (.inr (.inl rfl))]
  case link => obtain ⟨rfl, d⟩ := c; subst hk; exact ⟨host, has.2 (.inr (.inl rfl)), d⟩
  case new => rintro (rfl | rfl); exacts [s, s']
  case newLink => obtain ⟨rfl, d⟩ := c; rw [m]; exact ⟨s, has.2 (.inr (.inl rfl)), d⟩
  case newCap => rcases c with c | c <;> cases c; exact m.symm
theorem slot_cases (hp : p < F.n) (hn : n < F.cap) : (slot X.G.P F p own' K j n = none ∧ ¬ X.G.IsSlot (.kept p (X.G.com K) j n)) ∨
    ∃ x, slot X.G.P F p own' K j n = some x ∧ x.1.val = p ∧ x.2.1.val = n ∧ owner X.G.P F K j = some x.host ∧ X.G.IsSlot (.kept p (X.G.com K) j n) := by
  rw [slot, dif_pos ⟨hp, hn⟩]
  rcases e : owner X.G.P F K j with _ | q
  · exact .inl ⟨rfl, by simp [Scene.IsSlot, X.G.host_none.2 e]⟩
  · exact .inr ⟨_, rfl, rfl, rfl, rfl, by simp [Scene.IsSlot, X.G.host_owner.2 e]⟩
/-- The encapsulation was read before, or the mode names its slot. -/
def Aimed (X : Case F) (S : Term T → Prop) (u : Store F) (p : Place) (own' K : Com (On T)) (j n : ℕ) : Prop := let k := KeyMoves.Key.kept p (X.G.com K) j n
  (u.book.Has (.cap k) ∨ S (.cap k) ∧ S (.sec k)) ∧ ∀ x, slot X.G.P F p own' K j n = some x →
    (u.book.Has (.cap k) ∧ u.links x = some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) ∨
    (¬ u.book.Has (.cap k) ∧ u.links x = none ∧ u.mode.toward x = k)
theorem guard_pos {p : Prop} [Decidable p] (h : p) : X.Gives S u (guard p) () fun _ => True := by
  unfold _root_.guard; rw [if_pos h]; exact .pure trivial
theorem encaps_gives (hp : p < F.n) (hn : n < F.cap) (h : X.Aimed S u p own' K j n) : let k := KeyMoves.Key.kept p (X.G.com K) j n
    X.Gives S u (encaps X.G.P p own' K j n) (⟨0, .own (X.str (.cap k))⟩, .own (X.secret k)) (·.Has (.cap k)) := by
  intro k
  unfold encaps _root_.guard
  rw [if_pos hn, pure_bind]
  rcases slot_cases (X := X) (own' := own') (K := K) (j := j) hp hn with ⟨e, no⟩ | ⟨x, e, rfl, rfl, o, yes⟩ <;> simp only [e]
  · refine ((coins_call no (h.1.imp_right (·.1))).map _).bind fun _ _ q => (Gives.pure q).eq ?_
    simp only [secret, k, if_neg no, Case.str, Scene.shown, Scene.capsule, X.G.back_com, Option.getD_some]
  · refine (link_call (k := k) rfl o ((h.2 x e).imp_right fun c => ⟨c.1, c.2.1, c.2.2, h.1.resolve_left c.1⟩)).bind fun _ _ q => (Gives.pure q).eq ?_
    simp only [secret, k, if_pos yes, Case.str, Scene.shown, Option.getD_some]
theorem encaps_capped {β : Type} {R} (hn : F.cap ≤ n) : X.Ends S u (encaps X.G.P p own' K j n) (none : Option β) R := by
  unfold encaps _root_.guard
  rw [if_neg (not_lt.2 hn)]
  exact Ends.failure
theorem decaps_gives {c' : Ct (On T)} (hp : p < F.n) (h : X.Stays u.book (·.ct X.G ⟨0, .own s⟩) c')
    (ok : ∀ q K j n, c'.secret = .kept q K j n → K.Ok X.G.D ∧ (K.line j).isSome) :
    X.Gives S u (decaps p ⟨0, .own s⟩) (.own (X.secret (c'.open p))) fun _ => True := .intro fun w f => by
  rw [decaps, dif_pos hp]
  have key : ∃ a, X.once (.kem (.open ⟨p, hp⟩ s)) u = (a, u) ∧ F.suite.secretBits a = X.secret (c'.open p) := by
    refine ⟨_, rfl, ?_⟩
    have link {x a} (e : u.links x = some (s, a)) : ∃ K j, let k := KeyMoves.Key.kept x.1 K j x.2.1
        X.G.host K j = some x.host.val ∧ c' = ⟨x.host, k⟩ ∧ a = (X.raw (.sec k)).secret := by
      obtain ⟨K, j, o, c, d⟩ := w.links x _ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
      refine ⟨K, j, o, (h.unique (stays_ct c w.fit) f).trans ?_, rfl⟩
      rw [(X.G.host_iff.1 o).1]; rfl
    split
    · next m =>
      obtain ⟨e, l⟩ := m.choose_spec.choose_spec
      obtain ⟨K, j, o, rfl, d⟩ := link l
      rw [d, Ct.open, if_pos (congrArg Fin.val e), secret, if_pos (by simp [Scene.IsSlot, o])]
    · next m =>
      rcases ct_forms h f with rfl | ⟨q, K, j, n, rfl, a, rfl⟩
      · simp only [Ct.open, if_neg hp.ne', secret, dif_pos hp, junk]
      unfold Ct.open
      split
      swap
      · simp only [secret, dif_pos hp]
      next e =>
      obtain ⟨⟨_, K₀, _, _, c⟩, -⟩ := f.shape _ a
      obtain ⟨rfl, rfl, rfl, rfl⟩ := KeyMoves.Key.kept.inj c
      refine (m ?_).elim
      rcases w.called a with ⟨_, K₁, _, _, c, d⟩ | ⟨x, l, K', j', c, o⟩
      · obtain ⟨rfl, c', rfl, rfl⟩ := KeyMoves.Key.kept.inj c
        cases X.G.com_inj c'
        obtain ⟨z, d⟩ := Option.isSome_iff_exists.1 d
        obtain ⟨o, l⟩ := ok _ _ _ _ rfl
        have no : X.G.host (X.G.com K₀) j = none := by simpa [Scene.IsSlot] using (w.coins _ _ _ _ z d).2.2
        rw [X.G.com_line, Option.isSome_map] at l
        obtain ⟨y, l⟩ := Option.isSome_iff_exists.1 l
        rw [X.G.com_line, l, Option.map_some, X.G.unowned (X.G.com_ok.1 o) (X.G.host_none.1 no) l] at e
        exact absurd hp (not_lt.2 (e ▸ Nat.le_add_right _ _))
      · obtain ⟨-, rfl, rfl, -⟩ := KeyMoves.Key.kept.inj c
        exact ⟨x, _, Fin.ext (by simpa [(X.G.host_iff.1 o).1] using e), l⟩
  obtain ⟨a, e, v⟩ := key
  exact (Gives.map (gives_ask (c := .kem (.open ⟨p, hp⟩ s)) (a := a) fun w _ => ⟨u, e, fun _ => ⟨w, .refl, rfl, trivial⟩⟩) _).eq (congrArg _ v)
theorem coins_gives (hp : p < F.n) (hn : n < F.cap) (h : u.book.Has (.cap (.kept p (X.G.com K) j n))) : let k := KeyMoves.Key.kept p (X.G.com K) j n
    X.Gives S u (coins X.G.P p own' K j n) (if X.G.IsSlot k then none else some (X.raw (.cap k)).coins) fun _ => True := by
  intro k
  unfold coins
  rcases slot_cases (X := X) (own' := own') (K := K) (j := j) hp hn with ⟨e, no⟩ | ⟨x, e, rfl, rfl, o, yes⟩ <;> simp only [e]
  · rw [if_neg no]; exact ((coins_call no (.inl h)).map _).mono fun _ _ _ => trivial
  · rw [if_pos yes]; exact gives_ask (c := .opens x) fun w _ => ⟨u, rfl, fun _ => ⟨w, .refl, rfl, trivial⟩⟩
theorem weights_gives {o e} (h : X.Name u.book d (X.G.H (.weights (X.G.H (.chain (X.G.H (.order o)) e))))) :
    X.Gives S u (ask (.val (some .common, d))) (X.t (some .common, X.G.H (.weights (X.G.H (.chain (X.G.H (.order o)) e))))) fun _ => True :=
  (val_gives (y := .inl _) (fun b le g => by simp only [Book.spot, (h b le g : b.name X.G d = _)]; exact if_pos ⟨o, e, rfl⟩) nofun).mono fun _ _ _ => trivial
end Case

end KeyMoves.Bytes
