import Quantum.Proof.BuiltSame
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Results on supports, routines under routines, and counts of a host's own calls -/
noncomputable section
namespace Quantum
open Classical Function Common
variable {Q G G' Z α β γ σ τ : Type} {V : Z → Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type}

/-- Each result of p inside the supports of its draws meets P. -/
def Yields (p : Prog Q R α) (P : α → Prop) : Prop := Law.Spends (fun _ => false) p 0 fun a _ => P a
theorem yields_ret {a : α} {P : α → Prop} : Yields (.ret a : Prog Q R α) P ↔ P a := Iff.rfl
theorem yields_draw {p : PMF γ} {k : γ → Prog Q R α} {P} : Yields (.draw p k) P ↔ ∀ b ∈ p.support, Yields (k b) P := Iff.rfl
theorem yields_ask {x : Q} {k : R x → Prog Q R α} {P} : Yields (.ask x k) P ↔ ∀ r, Yields (k r) P := ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩
theorem Yields.imp {p : Prog Q R α} {P P' : α → Prop} (u : Yields p P) (i : ∀ a, P a → P' a) : Yields p P' :=
  Law.Spends.imp u fun a _ => i a
theorem yields_all (p : Prog Q R α) {P : α → Prop} (u : ∀ a, P a) : Yields p P :=
  Law.spends_of_calls (calls_none p) le_rfl fun a _ _ => u a
theorem yields_bind {p : Prog Q R α} {f : α → Prog Q R β} {P} : Yields (p.bind f) P ↔ Yields p fun a => Yields (f a) P := by
  induction p with
  | ret a => exact Iff.rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact yields_ask.trans ((forall_congr' ih).trans yields_ask.symm)
theorem yields_map {p : Prog Q R α} {f : α → β} {P} : Yields (f <$> p) P ↔ Yields p fun a => P (f a) := yields_bind
theorem yields_of_leaves {p : Prog Q R α} {P} (u : Leaves P p) : Yields p P := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b _ => ih b (u b)
  | ask x k ih => exact yields_ask.2 fun r => ih r (u r)
theorem yields_serve {h : (x : G) → τ → Prog G' RG' (RG x × τ)} {Inv : τ → Prop} (keep : ∀ x t, Inv t → Yields (h x t) (Inv ·.2))
    (p : Prog G RG α) {t : τ} (ht : Inv t) : Yields (p.serve h t) (Inv ·.2) := by
  induction p generalizing t with
  | ret a => exact ht
  | draw q k ih => exact fun b _ => ih b ht
  | ask x k ih => exact yields_bind.2 ((keep x t ht).imp fun r hr => ih r.1 hr)
theorem Yields.alike_bind {p : Prog Q R α} {f f' : α → Prog Q R β} (u : Yields p fun a => Alike (f a) (f' a)) :
    Alike (p.bind f) (p.bind f') := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact Alike.draw q fun b hb => ih b (u b hb)
  | ask x k ih => exact .ask x fun r => ih r (yields_ask.1 u r)
/-- Two hosts that agree on the states of an invariant serve alike from such a state. -/
theorem serve_agree {h h' : (x : G) → τ → Prog G' RG' (RG x × τ)} {Inv : τ → Prop} (keep : ∀ x t, Inv t → Yields (h x t) (Inv ·.2))
    (e : ∀ x t, Inv t → h' x t = h x t) (p : Prog G RG α) {t : τ} (ht : Inv t) : Alike (p.serve h t) (p.serve h' t) := by
  induction p generalizing t with
  | ret a => exact .ret _
  | draw q k ih => exact Alike.draw q fun b _ => ih b ht
  | ask x k ih =>
    change Alike ((h x t).bind _) ((h' x t).bind _)
    rw [e x t ht]; exact Yields.alike_bind ((keep x t ht).imp fun r hr => ih r.1 hr)

/-- f with each call answered by the routine r. -/
def through (r : (x : G) → Prog G' RG' (RG x)) (f : Prog G RG β) : Prog G' RG' β :=
  Prod.fst <$> f.serve (fun x _ => (·, ()) <$> r x) ()
@[simp] theorem through_ret (r : (x : G) → Prog G' RG' (RG x)) (b : β) : through r (.ret b) = .ret b := rfl
@[simp] theorem through_ask (r : (x : G) → Prog G' RG' (RG x)) (x : G) (k : RG x → Prog G RG β) :
    through r (.ask x k) = (r x).bind fun y => through r (k y) :=
  (Law.bind_assoc ..).trans (Law.map_bind ..)
theorem through_bind (r : (x : G) → Prog G' RG' (RG x)) (f : Prog G RG α) (g : α → Prog G RG β) :
    through r (f.bind g) = (through r f).bind fun y => through r (g y) := by
  unfold through; rw [Law.serve_bind, Law.map_bind]; exact Law.bind_assoc ..
theorem through_map (r : (x : G) → Prog G' RG' (RG x)) (g : α → β) (f : Prog G RG α) : through r (g <$> f) = g <$> through r f :=
  through_bind r f _
@[simp] theorem through_call (r : (x : G) → Prog G' RG' (RG x)) (x : G) : through r (call x) = r x :=
  (through_ask r x .ret).trans (bind_ret _)
theorem serve_through {a : G → Bool} {r : (x : G) → Prog G' RG' (RG x)} {h : (x : G) → τ → Prog G' RG' (RG x × τ)} {t : τ}
    (e : ∀ x, a x → h x t = (·, t) <$> r x) {f : Prog G RG β} {k : ℕ} (u : Law.Plain a f k) :
    f.serve h t = (·, t) <$> through r f := by
  induction f generalizing k with
  | ret b => rfl
  | draw q g ih => exact u.elim
  | ask x g ih =>
    change (h x t).bind _ = _
    rw [e x u.1, Law.map_bind, through_ask]
    exact (congrArg _ (funext fun y => ih y (u.2.2 y))).trans (Law.bind_assoc ..).symm
theorem plain_through {a : G → Bool} {a' : G' → Bool} {r : (x : G) → Prog G' RG' (RG x)} {j k : ℕ}
    (e : ∀ x, a x → Law.Plain a' (r x) k) {f : Prog G RG β} (u : Law.Plain a f j) : Law.Plain a' (through r f) (j * k) :=
  plain_served (h := fun x (_ : Unit) => (·, ()) <$> r x) (fun x _ hx => ⟨r x, e x hx, rfl⟩) u ()

theorem spends_more {c : G → Bool} {p : Prog G RG α} {n n' : ℕ} {P P' : α → ℕ → Prop} (u : Law.Spends c p n P) (l : n ≤ n')
    (i : ∀ a m m', P a m → m + (n' - n) = m' → P' a m') : Law.Spends c p n' P' := by
  have := (u.add (n' - n)).imp (P' := P') fun a m ⟨j, hj, e⟩ => i a j m hj e.symm
  rwa [Nat.add_sub_cancel' l] at this
theorem spends_yields {c : G → Bool} {p : Prog G RG α} {n : ℕ} {P : α → ℕ → Prop} {E : α → Prop} (u : Law.Spends c p n P)
    (v : Yields p E) : Law.Spends c p n fun a m => E a ∧ P a m := by
  induction p generalizing n with
  | ret y => exact ⟨v, u⟩
  | draw q f ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask y f ih => exact ⟨u.1, fun r => ih r (u.2 r) (yields_ask.1 v r)⟩
theorem spends_alike {c : G → Bool} {p p' : Prog G RG α} (h : Alike p p') {n P} : Law.Spends c p n P ↔ Law.Spends c p' n P := by
  induction h generalizing n with
  | ret a => exact Iff.rfl
  | ask x _ ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
  | map q f _ ih => exact ⟨fun u y hy => by
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact (ih b hb).1 (u b hb),
      fun u b hb => (ih b hb).2 (u _ ((PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩))⟩
  | sure b k => exact ⟨fun u => u b (by simp), fun u y hy => by rw [(PMF.mem_support_pure_iff ..).1 hy]; exact u⟩
  | split q f k => exact ⟨fun u b hb y hy => u y ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hy⟩),
      fun u y hy => let ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; u b hb y hy⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- While host serves p from s, its answers to messages make at most n calls that c marks, each state at a call that o
marks is good, and the end meets Φ with the count that is left. Here a call that o marks gets any answer and leaves the state as it was. -/
def Owns (o : Q → Bool) (c : G → Bool) (good : σ → Prop) (host : (x : Q) → σ → Prog G RG (R x × σ)) :
    Prog Q R α → σ → ℕ → (α → σ → ℕ → Prop) → Prop
  | .ret a, s, n, Φ => Φ a s n
  | .draw p k, s, n, Φ => ∀ b ∈ p.support, Owns o c good host (k b) s n Φ
  | .ask x k, s, n, Φ => if o x then good s ∧ ∀ r, Owns o c good host (k r) s n Φ
      else Law.Spends c (host x s) n fun r m => Owns o c good host (k r.1) r.2 m Φ
variable {o : Q → Bool} {c : G → Bool} {c' : G' → Bool} {good : σ → Prop} {host : (x : Q) → σ → Prog G RG (R x × σ)}
/-- Owns moves along a map of states, to more room and to weaker ends. -/
theorem Owns.move {host' : (x : Q) → τ → Prog G RG (R x × τ)} {good' : τ → Prop} (abs : σ → τ) (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ¬ o x → Yields (host x s) (Inv ·.2))
    (e : ∀ x s, Inv s → ¬ o x → host' x (abs s) = (fun r => (r.1, abs r.2)) <$> host x s) (g : ∀ s, Inv s → good s → good' (abs s))
    {Φ : α → σ → ℕ → Prop} {Φ' : α → τ → ℕ → Prop} {d : ℕ} (i : ∀ a s m, Inv s → Φ a s m → Φ' a (abs s) (m + d))
    {p : Prog Q R α} {s n} (hs : Inv s) (u : Owns o c good host p s n Φ) : Owns o c good' host' p (abs s) (n + d) Φ' := by
  induction p generalizing s n with
  | ret a => exact i a s n hs u
  | draw q k ih => exact fun b hb => ih b hs (u b hb)
  | ask x k ih =>
    rw [Owns] at u ⊢
    split_ifs at u ⊢ with hx
    · exact ⟨g s hs u.1, fun r => ih r hs (u.2 r)⟩
    · rw [e x s hs hx, Law.spends_map]
      exact ((spends_yields u (keep x s hs hx)).add d).imp fun r m ⟨j, hj, e⟩ => e ▸ ih r.1 hj.1 hj.2
theorem Owns.imp {Φ Φ' : α → σ → ℕ → Prop} {d : ℕ} {p : Prog Q R α} {s n} (u : Owns o c good host p s n Φ)
    (i : ∀ a s m, Φ a s m → Φ' a s (m + d)) : Owns o c good host p s (n + d) Φ' :=
  u.move id (fun _ => True) (fun _ _ _ _ => yields_all _ fun _ => trivial) (fun _ _ _ _ => (id_map _).symm) (fun _ _ h => h)
    (fun a s m _ => i a s m) trivial
theorem owns_alike {p p' : Prog Q R α} (h : Alike p p') {s n Φ} : Owns o c good host p s n Φ ↔ Owns o c good host p' s n Φ := by
  induction h generalizing s n with
  | ret a => exact Iff.rfl
  | ask x _ ih =>
    rw [Owns, Owns]; split_ifs
    · exact and_congr_right fun _ => forall_congr' fun r => ih r
    · exact ⟨fun u => u.imp fun r _ => (ih r.1).1, fun u => u.imp fun r _ => (ih r.1).2⟩
  | map q f _ ih => exact ⟨fun u y hy => by
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact (ih b hb).1 (u b hb),
      fun u b hb => (ih b hb).2 (u _ ((PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩))⟩
  | sure b k => exact ⟨fun u => u b (by simp), fun u y hy => by rw [(PMF.mem_support_pure_iff ..).1 hy]; exact u⟩
  | split q f k => exact ⟨fun u b hb y hy => u y ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hy⟩),
      fun u y hy => let ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; u b hb y hy⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
/-- A host whose answer to a message x makes at most (m x) calls, on a program with at most n such messages. -/
theorem owns_of_calls {m : Q → Bool} {j : ℕ} (Inv : σ → Prop) (g : ∀ s, Inv s → good s)
    (cost : ∀ x s, Inv s → ¬ o x → Law.Calls c (host x s) (j * (m x).toNat) ∧ Yields (host x s) (Inv ·.2))
    {Φ : α → σ → ℕ → Prop} {d : ℕ} (i : ∀ a s N, Inv s → d ≤ N → Φ a s N) {p : Prog Q R α} {s n N} (hs : Inv s)
    (u : Law.Calls m p n) (l : j * n + d ≤ N) : Owns o c good host p s N Φ := by
  induction p generalizing s n N with
  | ret a => exact i a s N hs (by omega)
  | draw q k ih => exact fun b hb => ih b hs (u b hb) l
  | ask x k ih =>
    have split : j * (m x).toNat + j * (n - (m x).toNat) = j * n := by rw [← Nat.mul_add, Nat.add_sub_cancel' u.1]
    rw [Owns]; split_ifs with hx
    · exact ⟨g s hs, fun r => ih r hs (u.2 r) (by omega)⟩
    · obtain ⟨v, w⟩ := cost x s hs hx
      have : j * (m x).toNat + j * (n - (m x).toNat) + d ≤ N := by omega
      clear split l
      generalize host x s = f at v w
      generalize j * (m x).toNat = e at v this
      induction f generalizing e N with
      | ret y => exact ih y.1 w (u.2 y.1) (by omega)
      | draw q f ih' => exact fun b hb => ih' b (w b hb) e (v b hb) this
      | ask y f ih' => exact ⟨by have := v.1; omega, fun r => ih' r (yields_ask.1 w r) _ (v.2 r) (by have := v.1; omega)⟩

/-- The host g pays j calls that c' marks for a call that c marks, and its other such calls out of a reserve m. Low t m
says that the reserve m serves from the state t on. It may also hold an invariant. -/
def Pays (c : G → Bool) (c' : G' → Bool) (j : ℕ) (g : (x : G) → τ → Prog G' RG' (RG x × τ)) (Low : τ → ℕ → Prop) : Prop :=
  ∀ x t m, Low t m → Law.Spends c' (g x t) (j * (c x).toNat + m) fun r m' => ∃ l ≤ m', Low r.2 l
variable {j : ℕ} {g : (x : G) → τ → Prog G' RG' (RG x × τ)} {Low : τ → ℕ → Prop}
theorem pays_of_cost (Inv : τ → Prop) (cost : ∀ x t, Inv t → Law.Calls c' (g x t) (j * (c x).toNat) ∧ Yields (g x t) (Inv ·.2)) :
    Pays c c' j g fun t _ => Inv t := fun x t m ht => by
  obtain ⟨v, w⟩ := cost x t ht
  have : j * (c x).toNat ≤ j * (c x).toNat + m := Nat.le_add_right ..
  generalize j * (c x).toNat + m = N at this
  generalize g x t = f at v w
  generalize j * (c x).toNat = e at v this
  induction f generalizing e N with
  | ret y => exact ⟨0, Nat.zero_le _, w⟩
  | draw q f ih => exact fun b hb => ih b _ (w b hb) e (v b hb) this
  | ask y f ih => exact ⟨v.1.trans this, fun r => ih r _ (yields_ask.1 w r) _ (v.2 r) (Nat.sub_le_sub_right this _)⟩
theorem pays_of_own (a : Law.Pointwise c c' j g) : Pays c c' j g fun t m => ∀ p : Prog G RG Unit, Law.Own c c' g p t m :=
  fun x t m ht => by
  cases hx : c x with
  | true =>
    obtain ⟨f, hf, e⟩ := a x t hx
    rw [e, Law.spends_map]
    exact Law.spends_of_calls hf.calls (by simp) fun _ m' l => ⟨m, by simp at l; omega, ht⟩
  | false =>
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add]
    refine (Law.spends_forall (Prog.ret ()) fun p' => ?_).imp fun r m' w => ⟨m', le_rfl, w⟩
    have := ht (.ask x fun _ => p'); rwa [Law.Own, if_neg (by simp [hx])] at this
theorem spends_up {b : Z → Bool} {p : Prog G RG β} {n P} (u : Law.Spends c p n P) :
    Law.Spends (Sum.elim c b) (up p : Prog (G ⊕ Z) (Two RG V) β) n P := by
  induction p generalizing n with
  | ret y => exact u
  | draw q f ih => exact fun y hy => ih y (u y hy)
  | ask x f ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem calls_up {b : Z → Bool} {p : Prog G RG β} {n} (u : Law.Calls c p n) :
    Law.Calls (Sum.elim c b) (up p : Prog (G ⊕ Z) (Two RG V) β) n := Law.calls_iff.2 (spends_up (Law.calls_iff.1 u))
theorem Pays.beside {b : Z → Bool} (u : Pays c c' j g Low) (hj : 1 ≤ j) :
    Pays (Sum.elim c b) (Sum.elim c' b) j (beside (V := V) g) Low
  | .inl x, t, m, h => spends_up (u x t m h)
  | .inr z, t, m, h => by
    have : (b z).toNat ≤ j * (b z).toNat := Nat.le_mul_of_pos_left _ hj
    exact ⟨this.trans (Nat.le_add_right ..), fun _ => ⟨m, by change m ≤ j * (b z).toNat + m - (b z).toNat; omega, h⟩⟩
theorem Pays.spends (u : Pays c c' j g Low) {f : Prog G RG β} {n P} (v : Law.Spends c f n P) {t m N} (h : Low t m)
    (l : j * n + m ≤ N) : Law.Spends c' (f.serve g t) N fun r N' => ∃ n' m', P r.1 n' ∧ Low r.2 m' ∧ j * n' + m' ≤ N' := by
  induction f generalizing n t m N with
  | ret y => exact ⟨n, m, v, h, l⟩
  | draw q f ih => exact fun b hb => ih b (v b hb) h l
  | ask x f ih =>
    have split : j * (c x).toNat + j * (n - (c x).toNat) = j * n := by rw [← Nat.mul_add, Nat.add_sub_cancel' v.1]
    exact Law.spends_bind.2 (spends_more (u x t m h) (by omega) fun r m₁ m₂ ⟨l₁, h₁, h₂⟩ e => ih r.1 (v.2 r.1) h₂ (by omega))
theorem Pays.owns (u : Pays c c' j g Low) {good' : σ × τ → Prop} (i : ∀ s t m, good s → Low t m → good' (s, t))
    {p : Prog Q R α} {s n Φ} (v : Owns o c good host p s n Φ) {t m N} (h : Low t m) (l : j * n + m ≤ N) :
    Owns o c' good' (Law.nest host g) p (s, t) N fun a z N' => ∃ n' m', Φ a z.1 n' ∧ Low z.2 m' ∧ j * n' + m' ≤ N' := by
  induction p generalizing s n t m N with
  | ret a => exact ⟨n, m, v, h, l⟩
  | draw q k ih => exact fun b hb => ih b (v b hb) h l
  | ask x k ih =>
    rw [Owns] at v ⊢
    split_ifs at v ⊢ with hx
    · exact ⟨i s t m v.1 h, fun r => ih r (v.2 r) h l⟩
    · exact Law.spends_map.2 ((u.spends v h l).imp fun r _ ⟨_, _, v', h', l'⟩ => ih r.1.1 v' h' l')
end Quantum
