import Model.AR.LiteA
/-! The calls of the store with labels. -/
namespace E2E.AR.Li
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {α β : Type}

/-- p holds on each path of T. -/
def AS {σ Q A : Type} (st : Step σ Q A) (p : α → σ → Prop) : Prog Q A α → σ → Prop
  | .ret x, s => p x s
  | .ask q k, s => ∀ r, (st s q).Supp r → AS st p (k r.1) r.2
  | .coin _ k, s => ∀ b, AS st p (k b) s
theorem AS.supp {σ Q A : Type} {st : Step σ Q A} {p : α → σ → Prop} {T s} (h : AS st p T s) {r} (hr : (T.run st s).Supp r) : p r.1 r.2 := by
  induction T generalizing s with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, hu, hr⟩ := supp_bind hr; exact ih u.1 (h u hu) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
theorem AS.bind {σ Q A : Type} {st : Step σ Q A} {p : α → σ → Prop} {p' : β → σ → Prop} {T s} {f : α → Prog Q A β} (h : AS st p T s)
    (hf : ∀ a t, p a t → AS st p' (f a) t) : AS st p' (T.bind f) s := by
  induction T generalizing s with
  | ret x => exact hf x s h
  | ask q k ih => exact fun r u => ih r.1 (h r u)
  | coin d k ih => exact fun b => ih b (h b)
theorem as_fail {σ Q A : Type} {st : Step σ Q A} {p : α → σ → Prop} {s} : AS st p Prog.fail s := fun b => b.elim
theorem as_ite {σ Q A : Type} {st : Step σ Q A} {p : α → σ → Prop} {s} {c : Prop} {d : Decidable c} {a b : Prog Q A α}
    (ha : AS st p a s) (hb : AS st p b s) : AS st p (@ite _ c d a b) s := by split <;> assumption

/-- The lists that the facts read. -/
def Eqv (L L' : AK.LSt K) : Prop := L'.n.lab = L.n.lab ∧ L'.mk' = L.mk' ∧ L'.cold = L.cold
structure Mv (n lo hi : Nat) (L L' : AK.LSt K) : Prop where
  lab : L'.n.lab = L.n.lab
  mk' : L'.mk' = L.mk' ∨ ∃ h u, L'.mk' = (h, u) :: L.mk' ∧ lo ≤ h ∧ h < hi
  cold : ∃ l, L'.cold = L.cold ++ l ∧ l.length ≤ n ∧ ∀ e ∈ l, L.shut e.x.2 = true
theorem Eqv.mv {L L' : AK.LSt K} (e : Eqv L L') {n lo hi} : Mv n lo hi L L' :=
  ⟨e.1, .inl e.2.1, [], by rw [e.2.2, List.append_nil], Nat.zero_le _, nofun⟩
theorem mv_set {L L' : AK.LSt K} {n lo hi h u} (a : L'.n.lab = L.n.lab) (b : L'.mk' = (h, u) :: L.mk') (c : L'.cold = L.cold)
    (d : lo ≤ h) (e : h < hi) : Mv n lo hi L L' := ⟨a, .inr ⟨h, u, b, d, e⟩, [], by rw [c, List.append_nil], Nat.zero_le _, nofun⟩
def vkLen : BQ K → Nat | .vkey _ _ _ l => l.length | _ => 0
def whoA : AK.BQA K → Option Party | .q x => who x | _ => none

variable {bx : ISt K → BQ K → KP K (BA K × ISt K)} (hb : ∀ s q, KA (who q = some ·) (Nm s.names.length) (bx s q)) {nk cm : Nat}
  {A : Party → Prop} {p : α → SB K → Prop} {x y : SB K}
include hb
theorem as_ask {q} {f : AK.BAX K → AK.XP K α} (g : Lo A x y) (hq : ∀ u, whoX q = some u → A u)
    (h : ∀ b z, Lo A x z → y.1.names.length ≤ z.1.names.length →
      (∀ a n, b = .a a → hOf a = some n → x.1.names.length ≤ n ∧ n < z.1.names.length) → AS (kx bx nk cm) p (f b) z) :
    AS (kx bx nk cm) p (.ask q f) y := fun r u =>
  let ⟨a, b⟩ := kx_step hb u
  h _ _ (g.trans ⟨a.len, a.keys.mono hq⟩) a.len fun c n e e' => ⟨Nat.le_trans g.len (b c n e e').1, (b c n e e').2⟩
theorem as_low {q} {f : BA K → AK.XP K α} (g : Lo A x y) (hq : ∀ u, whoX q = some u → A u)
    (h : ∀ a z, Lo A x z → (∀ n, hOf a = some n → x.1.names.length ≤ n ∧ n < z.1.names.length) → AS (kx bx nk cm) p (f a) z) :
    AS (kx bx nk cm) p (AK.low q f) y := as_ask hb g hq fun b z l _ e => by
  cases b <;> first | exact h _ z l fun n => e _ n rfl | exact as_fail
theorem as_lowH {q} {f : Nat → AK.XP K α} (g : Lo A x y) (hq : ∀ u, whoX q = some u → A u)
    (h : ∀ n z, Lo A x z → x.1.names.length ≤ n → n < z.1.names.length → AS (kx bx nk cm) p (f n) z) :
    AS (kx bx nk cm) p (AK.lowH q f) y := as_low hb g hq fun a z l e => by
  cases a <;> first | exact h _ z l (e _ rfl).1 (e _ rfl).2 | exact as_fail
theorem as_lowB {q} {f : Big → AK.XP K α} (g : Lo A x y) (hq : who q = none) (h : ∀ b z, Lo A x z → AS (kx bx nk cm) p (f b) z) :
    AS (kx bx nk cm) p (AK.lowB q f) y := as_low hb g (fun _ e => by rw [whoX, hq] at e; cases e) fun a z l _ => by
  cases a <;> first | exact h _ z l | exact as_fail
theorem as_named {s} {f : List (KN K) → AK.XP K α} (g : Lo A x y) (h : ∀ l z, Lo A x z → AS (kx bx nk cm) p (f l) z) :
    AS (kx bx nk cm) p (AK.named s f) y := as_ask hb g nofun fun b z l _ _ => by
  cases b <;> first | exact h _ z l | exact as_fail
theorem as_send (l) {f : AK.XP K α} (g : Lo A x y) (h : ∀ z, Lo A x z → AS (kx bx nk cm) p f z) : AS (kx bx nk cm) p (AK.sendL l f) y := by
  induction l generalizing y with
  | nil => exact h y g
  | cons e l ih => exact as_lowB hb g rfl fun _ z u => ih u
omit hb in
theorem as_own {s j} {f : AK.LSt K → Big → AK.XP K α} (h : ∀ t b, Eqv s t → AS (kx bx nk cm) p (f t b) y) :
    AS (kx bx nk cm) p (AK.own s j f) y := fun _ => h _ _ ⟨rfl, rfl, rfl⟩
omit hb in
theorem as_half {s u d} {f : AK.LSt K → Bytes → AK.XP K α} (h : ∀ t b, Eqv s t → AS (kx bx nk cm) p (f t b) y) :
    AS (kx bx nk cm) p (AK.halfL s u d f) y := as_ite (h _ _ ⟨rfl, rfl, rfl⟩) (as_own fun _ _ e => h _ _ e)
theorem as_boxL (s : AK.LSt K) (q : AK.BQA K) (nf : ∀ u, q ≠ .corruption u) (x : SB K) : AS (kx bx nk cm)
    (fun r y => Lo (whoA q = some ·) x y ∧ Mv (AK.BQA.cost vkLen 0 q) x.1.names.length y.1.names.length s r.2) (AK.boxL s q) x := by
  generalize hA : (whoA q = some ·) = A
  generalize hn : AK.BQA.cost vkLen 0 q = n
  have r0 := Lo.refl A x
  have e0 : Eqv s s := ⟨rfl, rfl, rfl⟩
  have pad : ∀ (t : AK.LSt K) (b : Big) y, Lo A x y → Eqv s t → AS (kx bx nk cm) (fun (r : AK.BAA K × AK.LSt K) y =>
      Lo A x y ∧ Mv n x.1.names.length y.1.names.length s r.2) (AK.lowH .pad fun h => .ret (AK.BAA.adv b h, t)) y :=
    fun t b y g e => as_lowH hb g nofun fun _ _ l _ _ => ⟨l, e.mv⟩
  cases q with
  | corruption u => exact absurd rfl (nf u)
  | adv d =>
    cases d with
    | pub d => exact as_lowB hb r0 rfl fun b z l => pad s b z l e0
    | key v d =>
      simp only [AK.boxL]
      split
      · refine as_named hb r0 fun l z g => as_ite ?_ (as_ite ?_ ?_)
        · refine as_lowH hb g nofun fun _ _ g _ _ => as_low hb g nofun fun a _ g _ => ?_
          cases a <;> first | exact as_fail | skip
          exact as_own fun t _ e => ⟨g, e.mv⟩
        · exact as_lowB hb g rfl fun b z l => pad s b z l e0
        · split <;> exact as_own fun t _ e => pad t _ _ g e
      · exact as_ite (as_own fun t _ e => pad t _ _ r0 e) (as_lowB hb r0 rfl fun b z l => pad s b z l e0)
  | q c =>
    have hq : ∀ u, whoX (.q c) = some u → A u := fun u e => hA ▸ e
    have one : AS (kx bx nk cm) (fun (r : AK.BAA K × AK.LSt K) y => Lo A x y ∧ Mv n x.1.names.length y.1.names.length s r.2)
        (AK.low (.q c) fun a => .ret (.a a, s)) x := as_low hb r0 hq fun _ _ l _ => ⟨l, e0.mv⟩
    cases c with
    | tell h => exact ⟨r0, e0.mv⟩
    | enc sv tk i j u =>
      simp only [AK.boxL]
      refine as_named hb r0 fun l _ g => as_low hb g hq fun a _ g e => as_ask hb g hq fun b _ g l1 _ => as_ask hb g nofun fun d _ g l2 _ => ?_
      cases a <;> cases b <;> cases d <;> first | exact as_fail | skip
      have := e _ rfl
      refine ⟨g, ?_⟩
      dsimp only
      split <;> exact mv_set rfl rfl rfl this.1 (by omega)
    | encTo sv tk i j u =>
      simp only [AK.boxL]
      refine as_named hb r0 fun l _ g => as_own fun t _ z => as_low hb g nofun fun a _ g e => ?_
      cases a <;> first | exact as_fail | skip
      exact ⟨g, mv_set z.1 (congrArg _ z.2.1) z.2.2 (e _ rfl).1 (e _ rfl).2⟩
    | dec u ct =>
      refine as_lowH hb r0 hq fun h _ g a b => as_ask hb g hq fun _ _ g l _ => ?_
      dsimp only
      split
      · exact ⟨g, mv_set rfl rfl rfl a (by omega)⟩
      · exact ⟨g, mv_set rfl rfl rfl a (by omega)⟩
      · exact as_fail
    | pair a b i j cx lo hi =>
      simp only [AK.boxL]
      split
      · exact as_lowH hb r0 (fun _ e => by split at e <;> split at e <;> cases e) fun _ _ g a b => ⟨g, mv_set rfl rfl rfl a b⟩
      · refine as_half fun t _ e => as_half fun t' _ e' => ?_
        have z : Eqv s t' := ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩
        refine as_ite (as_lowH hb r0 nofun fun _ _ g a b => ⟨g, mv_set z.1 (congrArg _ z.2.1) z.2.2 a b⟩) ?_
        split
        · exact as_named hb r0 fun _ _ g => as_lowH hb g nofun fun _ _ g a b => ⟨g, mv_set z.1 (congrArg _ z.2.1) z.2.2 a b⟩
        · exact as_lowH hb r0 nofun fun _ _ g a b => ⟨g, mv_set z.1 (congrArg _ z.2.1) z.2.2 a b⟩
    | vkey th i w l =>
      refine as_low hb r0 hq fun _ _ g _ => as_send hb _ g fun _ g => ⟨g, rfl, .inl rfl, _, rfl, ?_, fun e m => ?_⟩
      · rw [List.length_map, ← hn]; exact List.length_filter_le ..
      · obtain ⟨u, m', rfl⟩ := List.mem_map.1 m
        exact (List.mem_filter.1 m').2
    | _ => exact one

/-- M holds of all parties with a key, and all parties in N have one. -/
structure St (M N : Party → Prop) (x : SB K) (t : Nat) : Prop where
  cool : ∀ e ∈ x.2.L.cold, x.2.L.hot e.x.2 = false
  lt : (∀ h n, look x.2.L.mk' h = some n → h < x.1.names.length) ∧ ∀ e ∈ x.2.L.cold, (look x.2.L.mk' e.x.2).isSome
  fuel : x.2.L.cold.length ≤ t
  up : ∀ q, (x.2.keys q).isSome → M q
  dn : ∀ q, N q → (x.2.keys q).isSome
theorem St.step {M N t} (h : St M N x t) {q : AK.BQA K} (nf : ∀ u, q ≠ .corruption u) (hq : ∀ u, whoA q = some u → M u) {r}
    (hr : (ksA bx nk cm x q).Supp r) : St M N r.2 (t + AK.BQA.cost vkLen 0 q) := by
  obtain ⟨u, hu, rfl⟩ := supp_map hr
  obtain ⟨lo, e1, e2, l, e3, e4, e5⟩ := (as_boxL hb x.2.L q nf x).supp hu
  have old : ∀ a, (look x.2.L.mk' a).isSome → look u.1.2.mk' a = look x.2.L.mk' a := fun a b => by
    rcases e2 with e | ⟨c, v, e, d, _⟩ <;> rw [e]
    obtain ⟨w, b⟩ := Option.isSome_iff_exists.1 b
    have := h.lt.1 a w b
    simp only [look, if_neg (show c ≠ a by omega)]
  have all : ∀ e ∈ u.1.2.cold, (look x.2.L.mk' e.x.2).isSome ∧ x.2.L.hot e.x.2 = false := fun e m => by
    rcases List.mem_append.1 (e3 ▸ m) with m | m
    · exact ⟨h.lt.2 e m, h.cool e m⟩
    · have := e5 e m
      simp only [AK.LSt.shut, Bool.and_eq_true, Bool.not_eq_true'] at this
      refine ⟨?_, this.1⟩
      have b := this.2
      split at b
      · next c => rw [c]; rfl
      · cases b
  refine ⟨fun e m => ?_, ⟨fun a n b => ?_, fun e m => ?_⟩, ?_, fun a b => (lo.keys.2 a b).elim (h.up a) (hq a), fun a b => lo.keys.1 a (h.dn a b)⟩
  · have := (all e m).2
    show u.1.2.hot _ = false
    unfold AK.LSt.hot at this ⊢
    rw [old _ (all e m).1, e1]; exact this
  · have b : look u.1.2.mk' a = some n := b
    show a < u.2.1.names.length
    rcases e2 with e | ⟨c, v, e, _, d⟩ <;> rw [e] at b
    · exact Nat.lt_of_lt_of_le (h.lt.1 a n b) lo.len
    · simp only [look] at b; split at b
      · next z => exact z ▸ d
      · exact Nat.lt_of_lt_of_le (h.lt.1 a n b) lo.len
  · show (look u.1.2.mk' _).isSome
    rw [old _ (all e m).1]; exact (all e m).1
  · show u.1.2.cold.length ≤ _
    have := h.fuel
    rw [e3, List.length_append]; omega

end E2E.AR.Li
