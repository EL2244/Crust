import Model.AR.BxA
/-! Names of the labels under growth. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {x y : SB K} {a b n u : KN K}

theorem Leaf.up (h : Leaf x a) (g : Grow x y) : Leaf y a := h.imp_right fun ⟨m, e, l⟩ => ⟨m, e, g.lt l⟩
theorem Fits.up (h : Fits x n u) (g : Grow x y) : Fits y n u := by
  cases n with
  | pair => exact ⟨h.1, h.2.1.up g, h.2.2.1.up g, h.2.2.2.1, h.2.2.2.2.grow g⟩
  | _ => exact ⟨Leaf.up h.1 g, h.2⟩
theorem PairM.up {i j cx lo hi} (h : PairM x a b i j cx lo hi n) (g : Grow x y) : PairM y a b i j cx lo hi n :=
  let ⟨k, m, h1, h2, h3, h4⟩ := h
  ⟨k, m, g.lg.memo _ _ h1, g.lt h2, (g.name h2).trans h3, h4.imp (·.grow g) fun q => ⟨q.1.grow g, q.2.1.grow g, q.2.2.1.grow g, q.2.2.2⟩⟩
theorem For.up {e : AK.Await} (h : For x e n) (g : Grow x y) : For y e n := by
  obtain ⟨h1, r, h2, h3, h4⟩ := h
  have q : (e.l.map fun t => (t.1, y.1.name t.2)) = e.l.map fun t => (t.1, x.1.name t.2) :=
    List.map_congr_left fun t ht => by rw [g.name (h1 t ht).1]
  exact ⟨fun t ht => ⟨g.lt (h1 t ht).1, by rw [g.name (h1 t ht).1]; exact (h1 t ht).2⟩, r, h2, fun v hv => (h3 v (q ▸ hv)).grow g, h4⟩
theorem HotB.down (h : HotB y a) (l : Leaf x a) (g : Grow x y) : HotB x a := by
  rcases l with l | ⟨m, rfl, l⟩
  · exact .inl l
  · rcases h with h | ⟨m', e, h⟩
    · cases h
    · cases e
      refine .inr ⟨m, rfl, ?_⟩
      cases q : look x.2.L.n.opn m with
      | some => rfl
      | none => rw [(g.lg.opn m).2 l q] at h; cases h
theorem half_hot {c v} (h : HalfN x a c v) (p : HotB x a) : HotB x v := by
  cases a with
  | val => obtain ⟨_, _, rfl⟩ := h; exact .inl rfl
  | _ => cases h; exact p
theorem pairN_hot {i j cx lo hi} (h : PairN x a b i j cx lo hi n) (p : HotB x a) (q : HotB x b) : Hot x n := by
  obtain ⟨u, v, h1, h2, rfl⟩ := h
  have p := half_hot h1 p; have q := half_hot h2 q
  split
  · trivial
  · split
    · exact ⟨p, q⟩
    · exact ⟨q, p⟩
theorem pairN_swap {i j : Id} {cx lo hi} (h : PairN x a b i j cx lo hi n) (ne : i ≠ j) (p : isPair n = true) : PairN x b a j i cx lo hi n := by
  obtain ⟨u, v, h1, h2, e⟩ := h
  refine ⟨v, u, h2, h1, ?_⟩
  have o : i < j ↔ ¬ j < i := by have : i.val ≠ j.val := fun q => ne (Fin.ext q); simp only [Fin.lt_def]; omega
  cases u <;> cases v <;> first | (rw [e] at p; cases p; done) | (rw [e]; by_cases q : j < i <;> simp [o, q])
theorem pairN_base {i j cx lo hi} (h : PairN x a b i j cx lo hi n) (p : (∃ m, a = .base m) ∨ ∃ m, b = .base m) : isPair n = true := by
  obtain ⟨u, v, h1, h2, rfl⟩ := h
  rcases p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases h1; dsimp only; split <;> rfl
  · cases h2; cases u <;> dsimp only <;> split <;> rfl
theorem Fits.hot (h : Fits x n u) (p : Hot x n) : Hot x u ∧ (isVal u = true ∨ isPair u = true) := by
  cases n with
  | pair => exact ⟨pairN_hot h.2.2.2.2 p.1 p.2, .inr h.2.2.2.1⟩
  | val => cases h.2; exact ⟨trivial, .inl rfl⟩
  | _ => rcases h.1 with q | ⟨_, q, _⟩ <;> first | cases q; done | exact p.elim
theorem Fits.tree (h : Fits x n u) (t : SB.isTree u) : False := by
  cases n with
  | pair => have := h.2.2.2.1; cases u <;> first | (cases this; done) | exact t
  | _ => cases h.2; rcases h.1 with q | ⟨_, q, _⟩ <;> first | cases q; done | exact t
theorem Fits.low (h : Fits x n u) : isVal u = true ∨ isPair u = true ∨ ∃ m, u = .base m := by
  cases n with
  | pair => exact .inr (.inl h.2.2.2.1)
  | _ => cases h.2; exact h.1.imp_right fun ⟨m, q, _⟩ => .inr ⟨m, q⟩
theorem name_big {s : ISt K} {h : Nat} (l : s.names.length ≤ h) : s.name h = .val [] := by
  simp [ISt.name, List.getD, List.getElem?_eq_none l]
theorem name_last {s t : ISt K} (e : t.names = s.names ++ [n]) : t.name s.names.length = n := by simp [ISt.name, e]
theorem mem_look {X Z : Type} [DecidableEq X] {τ : Table X Z} {e : X × Z} (h : e ∈ τ) : (look τ e.1).isSome := by
  induction τ with
  | nil => cases h
  | cons d τ ih =>
    obtain ⟨d1, d2⟩ := d
    by_cases q : d1 = e.1
    · simp [look, q]
    · rw [bx_ne q]; exact ih ((List.mem_cons.1 h).resolve_left fun r => q (by rw [r]))

/-- One handle more, with the name u of the store and m of the labels. -/
theorem lbl_push (l : Lbl x) (g : Grow x y) {m : KN K} (hn : y.1.names = x.1.names ++ [u])
    (mk : y.2.L.mk' = (x.1.names.length, m) :: x.2.L.mk') (fit : Fits y m u) (cold : y.2.L.cold = x.2.L.cold) (pend : y.1.pend = x.1.pend)
    (hot : isPair m = true → Hot y m → (look y.2.L.n.lab m).isSome)
    (memo : ∀ n h v, look y.2.L.memo n = some (h, v) → look x.2.L.memo n = some (h, v) ∨ (h = x.1.names.length ∧ v = m ∧
      (m = n ∨ (Hot y n ∧ (isVal m = true ∨ (isPair m = true ∧ (look y.2.L.n.lab m).isSome))))))
    (made : y.1.made = y.2.L.n.made.map fun e => (e.1, e.2.1, .base e.2.2))
    (encs : ∀ k i j q v, look y.1.encs (k, i, j, .inl q) = some v → q = partyAt k.2.1 j ∧ look y.2.L.n.encs (k, i, j) = some v)
    (back : ∀ e ∈ y.2.L.n.encs, look y.1.encs (e.1.1, e.1.2.1, e.1.2.2, .inl (partyAt e.1.1.2.1 e.1.2.2)) = some e.2)
    (log : ∀ e ∈ y.1.made, ∃ u ∈ y.2.log, u.ct = e.2.1)
    (opn : ∀ m, (look y.2.L.n.opn m).isSome → m < y.1.names.length ∧
      ∀ k i j q ct, look y.1.encs (k, i, j, .inl q) = some (ct, .base m) → q ∈ y.2.L.n.corrupted ∨ Under y k.1)
    (aim : ∀ k i j q e, look y.1.encs (k, i, j, .inl q) = none ∨ look y.1.encs (k, i, j, .inr e) = none)
    (tos : ∀ k i j e v, look y.1.encs (k, i, j, .inr e) = some v →
      ∃ z, look y.2.L.t (.row k.1 (.coins k.2 i j e)) = some z ∧ v.2 = .val (bytesOf (K.encI e (coinsOf z)).2)) : Lbl y := by
  have len : y.1.names.length = x.1.names.length + 1 := by rw [hn, List.length_append]; rfl
  have last := name_last hn
  have lab := g.lg.lab
  have new : ∀ h n, look y.2.L.mk' h = some n → look x.2.L.mk' h = some n ∨ (h = x.1.names.length ∧ n = m) := fun h n q => bx_new (mk ▸ q)
  refine ⟨fun h n q => ?_, fun h p => ?_, fun n h v q => ?_, fun e he => ?_, fun h n q p t => ?_, made, encs, back, log, opn, aim, tos,
    fun th i w ids r hm v hv => ?_, fun e he => g.mem (l.pend e (pend ▸ he)), fun e he => ?_⟩
  · rcases new h n q with q | ⟨rfl, rfl⟩
    · have := l.fits h n q; exact ⟨g.lt this.1, by rw [g.name this.1]; exact this.2.up g⟩
    · exact ⟨by omega, by rw [last]; exact fit⟩
  · by_cases c : h < x.1.names.length
    · rw [g.name c] at p; exact twSome (g.lg.keep h) (l.pairs h p)
    · by_cases d : h = x.1.names.length
      · rw [d, mk, bx_self]; rfl
      · rw [name_big (by omega)] at p; cases p
  · rcases memo n h v q with q | ⟨rfl, rfl, q⟩
    · have := l.memo n h v q
      exact ⟨g.lg.keep _ _ this.1, this.2.imp_right fun r => ⟨r.1.grow g, by rw [lab]; exact r.2⟩⟩
    · exact ⟨by rw [mk, bx_self], q⟩
  · obtain ⟨p, q⟩ := l.lab e (lab ▸ he)
    refine ⟨p.grow g, q.imp_right fun ⟨h, c, q⟩ => ⟨h, g.lt c, ?_⟩⟩
    rw [g.lg.mk' h c, g.name c]; exact q
  · rcases new h n q with q | ⟨rfl, rfl⟩
    · rw [lab]; refine l.hot h n q p ?_
      have f := (l.fits h n q).2
      cases n with
      | pair => exact ⟨t.1.down f.2.1 g, t.2.down f.2.2.1 g⟩
      | _ => cases p
    · exact hot p t
  · have old : .vk th i w ids r ∈ x.1.names := by
      rw [hn] at hm
      refine (List.mem_append.1 hm).resolve_right fun q => ?_
      have := fit.low; rw [← List.mem_singleton.1 q] at this
      rcases this with q | q | ⟨_, q⟩ <;> cases q
    refine (l.cover th i w ids r old v hv).imp g.known fun ⟨e, he, f, e1, e2⟩ => ⟨e, cold ▸ he, f.up g, e1, ?_⟩
    rw [g.name (f.1 _ (l.cold e he).1).1]; exact e2
  · obtain ⟨p, q, n, r, f⟩ := l.cold e (cold ▸ he)
    exact ⟨p, by rw [g.name (f.1 _ p).1]; exact q, n, g.mem r, f.up g⟩
/-- The same when no ciphertext is made. -/
theorem lbl_push' (l : Lbl x) (g : Grow x y) {m : KN K} (hn : y.1.names = x.1.names ++ [u])
    (mk : y.2.L.mk' = (x.1.names.length, m) :: x.2.L.mk') (fit : Fits y m u) (cold : y.2.L.cold = x.2.L.cold) (pend : y.1.pend = x.1.pend)
    (hot : isPair m = true → Hot y m → (look y.2.L.n.lab m).isSome)
    (memo : ∀ n h v, look y.2.L.memo n = some (h, v) → look x.2.L.memo n = some (h, v) ∨ (h = x.1.names.length ∧ v = m ∧
      (m = n ∨ (Hot y n ∧ (isVal m = true ∨ (isPair m = true ∧ (look y.2.L.n.lab m).isSome))))))
    (e1 : y.1.made = x.1.made) (e2 : y.1.encs = x.1.encs) (e3 : y.2.log = x.2.log) (e4 : y.2.L.n.made = x.2.L.n.made)
    (e5 : y.2.L.n.encs = x.2.L.n.encs) (e6 : y.2.L.n.opn = x.2.L.n.opn) (t : ∀ k v, look x.2.L.t k = some v → look y.2.L.t k = some v) : Lbl y :=
  lbl_push l g hn mk fit cold pend hot memo (by rw [e1, e4]; exact l.made) (by rw [e2, e5]; exact l.encs) (by rw [e2, e5]; exact l.back)
    (by rw [e1, e3]; exact l.log)
    (fun m h => let a := l.opn m (e6 ▸ h); ⟨g.lt a.1, fun k i j q ct r => (a.2 k i j q ct (e2 ▸ r)).imp (by rw [g.lg.corrupted]; exact id) (·.grow g)⟩)
    (by rw [e2]; exact l.aim) fun k i j e v r => let ⟨z, a, b⟩ := l.tos k i j e v (e2 ▸ r); ⟨z, t _ _ a, b⟩
/-- The labels grow with the handle. -/
theorem lg_push (l : Lbl x) {L : AK.LSt K} {m : KN K} (mk : L.mk' = (x.1.names.length, m) :: x.2.L.mk') (corrupted : L.n.corrupted = x.2.L.n.corrupted)
    (lab : L.n.lab = x.2.L.n.lab) (cold : L.cold = x.2.L.cold) (memo : ∀ a v, look x.2.L.memo a = some v → look L.memo a = some v)
    (opn : L.n.opn = x.2.L.n.opn ∨ ∃ v, L.n.opn = (x.1.names.length, v) :: x.2.L.n.opn) : LGrow x.1.names.length x.2.L L := by
  have o : ∀ k, k < x.1.names.length → look L.n.opn k = look x.2.L.n.opn k := fun k c => by
    rcases opn with e | ⟨v, e⟩ <;> rw [e]; exact bx_ne (by omega)
  refine ⟨fun k => ⟨fun h => by rw [o k (l.opn k h).1]; exact h, fun c h => (o k c).trans h⟩, corrupted, lab,
    fun h c => by rw [mk]; exact bx_ne (by omega), memo, fun e he => .inl (cold ▸ he), fun h v q => ?_⟩
  have := (l.fits h v q).1
  rw [mk, bx_ne (by omega)]; exact q
theorem Grow.setL {L : AK.LSt K} (g : Grow x y) (h : LGrow x.1.names.length x.2.L L) : Grow x (setL y L) := { g with lg := h }
theorem Sound0.setL {L : AK.LSt K} (s : Sound0 y) : Sound0 (setL y L) := { s with }

end E2E.AR
