import LedgerRules.HiddenWords
/-! The machine on byte words, against a byte adversary with calls to the function. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders Classical List
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat}
/-- secrets are the words y; the coalition may write any word -/
def envB (accts : List Acct) (roles : List Role) (o : Ops W) (y : Term → W) : Env W := let E := symEnv accts roles
  { seed := fun p => y (E.seed p), coin := fun t i => y (E.coin t i), memo := fun t i => y (E.memo t i), nseed := fun k => y (E.nseed k),
    accts, roles, knows := fun _ _ => true, lt := o.lt, pub := fun x => o.H 0 [x] }
structure BT (W A : Type) where
  rq : List A
  inp : List (Doc W)
  out : List (Doc W)
  ans : List W
def BT.obs (t : BT W A) : List A × Doc W := (t.rq, .cons (.cons (.list t.inp) (.list t.out)) (.ws t.ans))
inductive FolB (B : BAdv W A) (o : Ops W) : Nat → BT W A → Prop
  | nil : FolB B o 0 ⟨[], [], [], []⟩
  | ask {n t g ws} : FolB B o n t → B t.obs = .inl (g, ws) → FolB B o (n + 1) { t with ans := o.H g ws :: t.ans }
  | mv {n t q d} (v) : FolB B o n t → B t.obs = .inr (q, d) → FolB B o (n + 1) ⟨t.rq ++ [q], t.inp ++ [d], v :: t.out, t.ans⟩
def OnB {c : Core W} (E : Env W) (w : A → Ev × Nat) (t : BT W A) (u : World c) : Prop := ∃ ms, run E (World.start c) ms = some u ∧
  u.ev.reverse.map Ev.req = t.rq.map (w · |>.1) ∧ ms.map Move.disk = t.rq.map (w · |>.2) ∧ ms.map Move.input = t.inp ∧ u.view.map (·.wire E.lt) = t.out
variable {c : Core W} {E : Env W} {w : A → Ev × Nat} {B : BAdv W A} {o : Ops W}
theorem onB_pre {t : BT W A} {q d v} {u : World c} (h : OnB E w ⟨t.rq ++ [q], t.inp ++ [d], v :: t.out, t.ans⟩ u) : ∃ u0 : World c, OnB E w t u0 := by
  obtain ⟨ms, ok, h1, h0, h2, h3⟩ := h
  obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
  · simp at h2
  rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, TwoOrders.run_snoc, reverse_reverse] at ok
  obtain ⟨u0, r, z⟩ := bind_some ok; obtain ⟨e, d, p1, ⟨p2, _⟩, _⟩ := step_said z
  simp only [p1, p2, reverse_cons, map_append, map_cons, map_nil, concat_eq_append, cons.injEq] at h1 h0 h2 h3
  exact ⟨u0, ms, r, append_inj_left' h1 rfl, append_inj_left' h0 rfl, append_inj_left' h2 rfl, h3.2⟩
theorem runB_uniq (wi : Wire c) : ∀ {n t t'} {u u' : World c}, FolB B o n t → OnB E w t u → FolB B o n t' → OnB E w t' u' → t = t' ∧ u = u' := by
  have fin : ∀ {t t' : BT W A} {u u' : World c}, OnB E w t u → OnB E w t' u' → t.rq = t'.rq → t.inp = t'.inp → t.ans = t'.ans → t = t' ∧ u = u' :=
    fun {t t' u u'} ⟨ms, r, a⟩ ⟨ms', r', b⟩ x y z => by
    obtain rfl : u = u' := run_det wi ms.reverse ms'.reverse (by rwa [reverse_reverse]) (by rwa [reverse_reverse])
      (reverse_inj.1 (by rw [← map_reverse, ← map_reverse, a.1, b.1, x])) (by rw [map_reverse, map_reverse, a.2.1, b.2.1, x]) (by rw [map_reverse, map_reverse, a.2.2.1, b.2.2.1, y])
    have := a.2.2.2.symm.trans b.2.2.2; cases t; cases t'; simp_all
  intro n; induction n with
  | zero => rintro _ _ _ _ ⟨⟩ x ⟨⟩ y; exact fin x y rfl rfl rfl
  | succ n ih =>
    intro _ _ _ _ f x f' y
    cases f with
    | ask f k =>
      cases f' with
      | ask f' k' => cases (ih f x f' y).1; cases k.symm.trans k'; exact fin x y rfl rfl rfl
      | mv _ f' k' => obtain ⟨_, b⟩ := onB_pre y; cases (ih f x f' b).1; cases k.symm.trans k'
    | mv _ f k =>
      obtain ⟨_, b0⟩ := onB_pre x
      cases f' with
      | ask f' k' => cases (ih f b0 f' y).1; cases k.symm.trans k'
      | mv _ f' k' => obtain ⟨_, b⟩ := onB_pre y; cases (ih f b0 f' b).1; cases k.symm.trans k'; exact fin x y rfl rfl rfl
def Tape.bytes (l : Term → W) (t : Tape A) : BT W A := ⟨t.rq, t.inp.map (dmap l), t.out.map (dmap l), t.asks.map l⟩
theorem bytes_obs (l : Term → W) (t : Tape A) : (t.bytes l).obs = t.obs l := by
  simp [BT.obs, Tape.obs, Tape.bytes, Tape.doc, frame, dmap, dmap_list, Doc.ws, Function.comp_def]
/-- the function as the hash -/
def opsR (e : Code W G a) (lw : W → W → Bool) (F : Pt W G a → W) : Ops W := ⟨fun g xs => F (mkPt e.tg g xs), fun k => e.c (.num k), lw⟩
theorem fol_bytes {e : Code W G a} {U lw Rd} {z : Om W G a U} {n t} (h : Fol Rd (e.strat B) (labR U e.c e.tg z) n t) : FolB B (opsR e lw z.1) n (t.bytes (labR U e.c e.tg z)) := by
  induction h with
  | nil => exact .nil
  | @ask n t r _ s _ ih =>
    cases q : B (t.obs (labR U e.c e.tg z)) with
    | inl y => obtain ⟨_, s', _, k⟩ := Code.byte_ask (g := y.1) (ws := y.2) q; cases s.symm.trans s'; have := FolB.ask ih ((congrArg B (bytes_obs ..)).trans q); simpa [Tape.bytes, k, opsR] using this
    | inr y => rw [Code.strat, q] at s; cases s
  | @mv n t r i v _ s _ _ ih =>
    cases q : B (t.obs (labR U e.c e.tg z)) with
    | inl y => rw [Code.strat, q] at s; cases s
    | inr y =>
      obtain ⟨_, s', _, k⟩ := Code.byte_mv (q := y.1) (d := y.2) (coded_R U e.c e.tg z) q; cases s.symm.trans s'
      have := FolB.mv (dmap (labR U e.c e.tg z) v) ih ((congrArg B (bytes_obs ..)).trans q); simpa [Tape.bytes, k] using this
namespace Exp
open Finset
variable [Fintype W] [Fintype G] (X : Exp W A) (e : Code W G a) (B : BAdv W A) (n : Nat)
/-- The experiment on bytes: function z.1, secrets z.2, the design's own code at W -/
def winB (L : Leak) (U : Finset Term) (T : List A × Doc W → Doc Nat → Prop) (z : Om W G a U) : Prop := let o := opsR e X.lw z.1
  ∃ t, ∃ u : World (X.D W o), FolB B o n t ∧ OnB (envB X.accts X.roles o (labI U e.c z)) X.w t u ∧ T t.obs (L X.roles u.ev.reverse)
/-- the code is a program over Ops: while the words Ex t keep apart, the run on bytes is the image of the run on terms -/
def Hom (Ex : Tape A → Term → Prop) : Prop := ∀ (o : Ops W) l t p, X.grun l n t p → o.lt = X.lw → (∀ g xs, l (.h g (.ofList xs)) = o.H g (xs.map l)) → (∀ k, l (.num k) = o.num k) →
  (∀ x y, Ex t x → Ex t y → l x = l y → x = y) → ∃ u : World (X.D W o), OnB (envB X.accts X.roles o l) X.w (t.bytes l) u ∧ u.ev = p.w.ev
variable {X e B n} {L U Ex Ex' w' M N M' N'}
theorem lift (hs : X.s = e.strat B) (hm : X.Hom n Ex) {z : Om W G a U} {t p} (r : X.grun (labR U e.c e.tg z) n t p)
    (k : ∀ x y, Ex t x → Ex t y → labR U e.c e.tg z x = labR U e.c e.tg z y → x = y) : let o := opsR e X.lw z.1
    ∃ u : World (X.D W o), FolB B o n (t.bytes (labR U e.c e.tg z)) ∧ OnB (envB X.accts X.roles o (labI U e.c z)) X.w (t.bytes (labR U e.c e.tg z)) u ∧ u.ev.reverse = p.x :=
  let ⟨u, x, y⟩ := hm (opsR e X.lw z.1) _ t p r rfl (fun g xs => by rw [labR_h, args_list]; rfl) (fun k => coded_R U e.c e.tg z _ rfl) k
  ⟨u, fol_bytes (hs ▸ r.1.2.1), x, congrArg _ y⟩
/-- End. From the bound on the term machine under byte order to the machine on bytes. -/
theorem machine {d} (ok : X.Ok) (wi : ∀ o, Wire (X.D W o)) (hs : X.s = e.strat B) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N) (pre : X.Pre) (pre' : (X.other w').Pre)
    (hm : X.Hom n Ex) (hm' : (X.other w').Hom n Ex') (h : X.Adv w' L e n M N d) : ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Hid e Ex n M' N' U → (X.other w').Hid e Ex' n M' N' U →
    ∀ T : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → T o a → T o b) → #{z | X.winB e B n L U T z} * Fintype.card W ≤
      (#{z | (X.other w').winB e B n L U T z} + d U + #{z : Om W G a U | ¬ ∃ t p, X.grun (labI U e.c z) n t p} + #{z : Om W G a U | ¬ ∃ t p, (X.other w').grun (labI U e.c z) n t p}) *
        Fintype.card W + (4 * (M * N) + 2 * (M' * N')) * Fintype.card (Om W G a U) := by
  obtain ⟨U0, f⟩ := fit_ex ok pre b.sm b.size; obtain ⟨U1, f'⟩ := fit_ex (ok.other w') pre' b'.sm b'.size; obtain ⟨U2, h⟩ := h
  refine ⟨U0 ∪ U1 ∪ U2, fun U s i i' T hT => ?_⟩
  have h0 := h U (union_subset_right s) T hT
  have h1 := hidden ok pre b (f U (union_subset_left (union_subset_left s))) i
  have h2 := hidden (ok.other w') pre' b' (f' U (union_subset_right (union_subset_left s))) i'
  have k1 : #{z | X.winB e B n L U T z} ≤ #{o : Om W G a U | ∃ t p, X.run (labR U e.c e.tg o) n t p ∧ T (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | ¬ ∃ t p, X.grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex t x → Ex t y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} :=
    un fun z ⟨t, u, x, y, v⟩ => or_iff_not_imp_right.2 fun q => by
      obtain ⟨t', p, r, k⟩ := not_not.1 q; obtain ⟨u', x', y', v'⟩ := lift hs hm r k
      obtain ⟨rfl, rfl⟩ := runB_uniq (wi _) x y x' y'
      exact ⟨t', p, r.1, by rwa [bytes_obs, v'] at v⟩
  have k2 : #{o : Om W G a U | ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ T (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} ≤ #{z | (X.other w').winB e B n L U T z} +
      #{o : Om W G a U | ¬ ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex' t x → Ex' t y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} :=
    un fun z ⟨t, p, r0, v⟩ => or_iff_not_imp_right.2 fun q => by
      obtain ⟨t', p', r, k⟩ := not_not.1 q; obtain ⟨u', x', y', v'⟩ := lift (X := X.other w') hs hm' r k
      obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r0.1 r.1
      exact ⟨_, u', x', y', by rwa [bytes_obs, v', ← x]⟩
  replace k1 := Nat.mul_le_mul_right (Fintype.card W) k1; replace k2 := Nat.mul_le_mul_right (Fintype.card W) k2
  simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
#print axioms machine
end Exp
end LedgerRules.Law
