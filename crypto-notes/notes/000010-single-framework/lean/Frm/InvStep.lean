import Frm.InvDef
namespace Frm.Inv
open Skel Skel.Dist Comp Classical
variable {Pt Ky Pk Sp In X O HX HY : Type} (C : Cls Ky Pk Sp In X O HX HY) (P : Pol Pt) (n : Nat) (uY : List HY)

theorem lazy_keep {τ : Table HX HY} {x : HX} {r} (h : (lazy uY τ x).Supp r) :
    look r.2 x = some r.1 ∧ ∀ z y, look τ z = some y → look r.2 z = some y := by
  unfold lazy at h
  split at h
  · rename_i y hy; rw [supp_pure h]; exact ⟨hy, fun _ _ h => h⟩
  · rename_i hy
    obtain ⟨y, _, e⟩ := supp_map h
    rw [e]; refine ⟨by simp [look], fun z y' hz => ?_⟩
    simp only [look]; split
    · next c => rw [← c, hy] at hz; cases hz
    · exact hz

abbrev ES (Pt Pk Sp In X O : Type) := ESt Pt (Pub Pt Pk Sp) In Nat X O
noncomputable def rd (c : Cache (Pub Pt Pk Sp) X) (g : Nat) : Option (Pub Pt Pk Sp × X) → Option (Pub Pt Pk Sp) × Cache (Pub Pt Pk Sp) X
  | some x => ((c.keep g x g).map (·.1), c.keep g x)
  | none => (none, c)
noncomputable abbrev low := (C.src (Pt := Pt) n).par (oracle (HX := HX) uY)
theorem E_read (c) (i : Pt) (g : Nat) (s : SSt Pt Ky Sp X) (τ : Table HX HY) (G) :
    ((inL (read1 c i g) : Prog _ (_ ⊕ HY) _).run (low C n uY).hon (s, τ)).E G = G (rd c g (ans C s i g), (s, τ)) := by
  refine (E_inL (st := (low C n uY).hon) (s1 := (C.src n).hon) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) _ s G).trans ?_
  refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ?_)
  dsimp only
  cases ans C s i g <;> exact E_ret _ _ _ _
theorem E_hash {α : Type} (x : HX) (k : HY → α) (s : SSt Pt Ky Sp X) (τ : Table HX HY) (G) :
    ((inR (Prog.ask x fun h => Prog.ret (k h)) : Prog (_ ⊕ HX) (Option (Pub Pt Pk Sp × X) ⊕ HY) α).run (low C n uY).hon (s, τ)).E G =
      (lazy uY τ x).E fun r => G (k r.1, (s, r.2)) :=
  (E_inR (st := (low C n uY).hon) (s1 := lazy uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) _ τ G).trans
    ((E_ask _ _ _ _ _).trans (E_congr _ fun _ => E_ret _ _ _ _))

inductive Ph (e : ES Pt Pk Sp In X O) (s : SSt Pt Ky Sp X) (τ : Table HX HY) (t : Mir Pt Pk Sp In O) (u : List Nat) (a : Nat) : Prop
  | idle : e.ph (a, none) = none → t.ph a = none → a ∉ u → Ph e s τ t u a
  | bound (m : In) : e.ph (a, none) = some (m, []) → t.ph a = some (m, none) → a ∉ u → P.Signed true e.appr m →
      (e.c 0).isSome → (e.c (a + 1)).isSome → Ph e s τ t u a
  | run (m : In) (vs : List O) (h : HY) : e.ph (a, none) = some (m, vs) →
      t.ph a = some (m, some (C.go s.k (s.xs a) m h (C.d - vs.length) vs)) → look τ (C.pt m) = some h →
      (e.c 0).isSome → (e.c (a + 1)).isSome → Ph e s τ t u a

structure Inv (l : ES Pt Pk Sp In X O × (SSt Pt Ky Sp X × Table HX HY)) (r : Mir Pt Pk Sp In O × GSt Pt Ky Sp In X HX HY) : Prop where
  k : r.2.k = l.2.1.k
  τ : r.2.τ = l.2.2
  appr : r.2.appr = l.1.appr
  given : r.2.given = l.2.1.given
  given' : r.1.given = l.2.1.given
  handed : r.1.handed = l.2.1.handed
  held : r.1.held = l.1.held
  sets : ∀ a, r.1.sets a = (l.2.1.sets a).map (·, (l.2.1.xs a).1)
  lt : ∀ a W, l.2.1.sets a = some W → a < n
  sp : ∀ a, (r.2.xs a).1 = (l.2.1.xs a).1
  xs : ∀ a, a ∉ r.2.used → r.2.xs a = l.2.1.xs a
  c0 : ∀ x, l.1.c 0 = some x → x = (.key (C.pk l.2.1.k), C.kval l.2.1.k)
  cS : ∀ a x, l.1.c (a + 1) = some x → ∃ W, l.2.1.sets a = some W ∧ x = (.slot W (l.2.1.xs a).1, (l.2.1.xs a).2)
  hc : ∀ i g, (i, g) ∈ l.1.held → (l.1.c g).isSome
  ph : ∀ a, Ph C P l.1 l.2.1 l.2.2 r.1 r.2.used a

theorem signed_cons {l : List (Appr Pt In)} {m : In} (x) (h : P.Signed true l m) : P.Signed true (x :: l) m := by
  obtain ⟨W, o, g⟩ := h
  refine ⟨W, o, ?_⟩
  simp only [Pol.Gate, if_true] at g ⊢
  exact fun i hi hc => (g i hi hc).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem keep_some (c : Cache (Pub Pt Pk Sp) X) (g x g') (h : (c g').isSome) : (c.keep g x g').isSome := by
  unfold Cache.keep; split
  · exact h
  · unfold put; split
    · rfl
    · exact h
theorem keep_self (c : Cache (Pub Pt Pk Sp) X) (g x) : (c.keep g x g).isSome := by
  unfold Cache.keep; split
  · assumption
  · simp [put]
theorem keep_get (c : Cache (Pub Pt Pk Sp) X) (g x g' y) (h : c.keep g x g' = some y) : c g' = some y ∨ (g' = g ∧ y = x) := by
  unfold Cache.keep at h; split at h
  · exact .inl h
  · unfold put at h; split at h
    · next e => cases h; exact .inr ⟨e, rfl⟩
    · exact .inl h

variable {C P n} {e : ES Pt Pk Sp In X O} {s : SSt Pt Ky Sp X} {τ : Table HX HY} {t : Mir Pt Pk Sp In O} {u : List Nat} {a : Nat}
theorem Ph.move (h : Ph C P e s τ t u a) {e' : ES Pt Pk Sp In X O} {s' τ'} {t' : Mir Pt Pk Sp In O} {u'}
    (h1 : e'.ph (a, none) = e.ph (a, none)) (h2 : t'.ph a = t.ph a) (h3 : a ∉ u → a ∉ u') (h4 : s'.k = s.k) (h5 : s'.xs = s.xs)
    (h6 : ∀ m, P.Signed true e.appr m → P.Signed true e'.appr m) (h7 : ∀ g, (e.c g).isSome → (e'.c g).isSome)
    (h8 : ∀ z y, look τ z = some y → look τ' z = some y) : Ph C P e' s' τ' t' u' a := by
  cases h with
  | idle a b c => exact .idle (h1.trans a) (h2.trans b) (h3 c)
  | bound m a b c d x y => exact .bound m (h1.trans a) (h2.trans b) (h3 c) (h6 _ d) (h7 _ x) (h7 _ y)
  | run m vs h a b c x y => exact .run m vs h (h1.trans a) (by rw [h2, h4, h5]; exact b) (h8 _ _ c) (h7 _ x) (h7 _ y)

variable {g : GSt Pt Ky Sp In X HX HY}
theorem Inv.read (h : Inv C P n (e, (s, τ)) (t, g)) (i : Pt) (j : Nat) (hd : List (Pt × Nat)) (t' : Mir Pt Pk Sp In O)
    (ht : t' = { t with held := hd }) (hh : ∀ x ∈ hd, x ∈ e.held ∨ (x = (i, j) ∧ (ans C s i j).isSome)) :
    Inv C P n ({ e with c := (rd e.c j (ans C s i j)).2, held := hd }, (s, τ)) (t', g) ∧
      (rd e.c j (ans C s i j)).1 = (ans C s i j).map (·.1) := by
  subst ht
  cases ha : ans C s i j with
  | none =>
    refine ⟨{ h with held := rfl, hc := fun i' g' hm => ?_, ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => id) fun _ _ => id }, rfl⟩
    rcases hh _ hm with x | ⟨_, x⟩
    · exact h.hc _ _ x
    · rw [ha] at x; cases x
  | some x =>
    have tru : (j = 0 ∧ x = (.key (C.pk s.k), C.kval s.k)) ∨
        ∃ a W, j = a + 1 ∧ s.sets a = some W ∧ x = (.slot W (s.xs a).1, (s.xs a).2) := by
      cases j with
      | zero => simp only [ans] at ha; split at ha <;> cases ha; exact .inl ⟨rfl, rfl⟩
      | succ a =>
        simp only [ans] at ha; split at ha
        · obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 ha; exact .inr ⟨a, W, rfl, hW, rfl⟩
        · cases ha
    refine ⟨{ h with
      held := rfl
      c0 := fun y hy => ?_
      cS := fun a y hy => ?_
      hc := fun i' g' hm => ?_
      ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => keep_some _ _ _ _) fun _ _ => id }, ?_⟩
    · rcases keep_get _ _ _ _ _ hy with z | ⟨z, rfl⟩
      · exact h.c0 _ z
      · rcases tru with ⟨_, w⟩ | ⟨a, W, w, _⟩
        · exact w
        · omega
    · rcases keep_get _ _ _ _ _ hy with z | ⟨z, rfl⟩
      · exact h.cS _ _ z
      · rcases tru with ⟨w, _⟩ | ⟨a', W, w, w1, w2⟩
        · omega
        · obtain rfl : a = a' := by omega
          exact ⟨W, w1, w2⟩
    · rcases hh _ hm with z | ⟨z, _⟩
      · exact keep_some _ _ _ _ (h.hc _ _ z)
      · cases z; exact keep_self _ _ _
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keep_self e.c j x)
      show (e.c.keep j x j).map _ = _
      rw [hy]
      rcases keep_get _ _ _ _ _ hy with z | ⟨_, rfl⟩
      · rcases tru with ⟨rfl, w⟩ | ⟨a, W, rfl, w1, w2⟩
        · rw [h.c0 _ z, w]
        · obtain ⟨W', w3, w4⟩ := h.cS _ _ z
          have : W' = W := by have := w3.symm.trans w1; cases this; rfl
          rw [w4, w2, this]
      · rfl

theorem Inv.both (h : Inv C P n (e, (s, τ)) (t, g)) (h0 : (e.c 0).isSome) (h1 : (e.c (a + 1)).isSome) :
    ∃ W, s.sets a = some W ∧ pubs e.c [0, a + 1] = some [.key (C.pk s.k), .slot W (s.xs a).1] ∧
      e.c.val C.x0 0 = C.kval s.k ∧ e.c.val C.x0 (a + 1) = (s.xs a).2 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h0
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨W, w, rfl⟩ := h.cS _ _ hy
  obtain rfl := h.c0 _ hx
  exact ⟨W, w, by simp [pubs, hx, hy], by simp [Cache.val, hx], by simp [Cache.val, hy]⟩

theorem Inv.ready (h : Inv C P n (e, (s, τ)) (t, g)) (m : In) : e.Ready C.prg P a m ↔ t.Ready P e.appr a m := by
  constructor
  · rintro ⟨p, W, -, -, sg, i, hc, hh⟩
    exact ⟨sg, i, hc, h.held ▸ hh 0 (by simp [Cls.prg]), h.held ▸ hh (a + 1) (by simp [Cls.prg])⟩
  · rintro ⟨sg, i, hc, h0, h1⟩
    have h0 : (i, 0) ∈ e.held := h.held ▸ h0
    have h1 : (i, a + 1) ∈ e.held := h.held ▸ h1
    obtain ⟨W', w, hp, -⟩ := h.both (h.hc _ _ h0) (h.hc _ _ h1)
    refine ⟨_, W', hp, rfl, sg, i, hc, fun j hj => ?_⟩
    simp only [Cls.prg, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> assumption

end Frm.Inv
