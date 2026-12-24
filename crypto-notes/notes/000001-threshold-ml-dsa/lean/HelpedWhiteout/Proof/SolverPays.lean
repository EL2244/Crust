import HelpedWhiteout.Statement.Quantum
import HelpedWhiteout.Proof.Base
import Common.Hops.Reduction
/-! # Weighted counts of calls, and the growth of tables, through layers -/
noncomputable section
namespace HelpedWhiteout.Solver
open Common Common.Hop Classical Finset Function
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β σ T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type} {u : Q → ℕ} {v : Q' → ℕ} {a b d k m n : ℕ}

/-! ## Programs -/
/-- On every path the weights of the calls sum to at most the bound. -/
def Pays (u : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ f, m => ∀ b, Pays u (f b) m
  | .ask x f, m => u x ≤ m ∧ ∀ r, Pays u (f r) (m - u x)
theorem Pays.mono {p : Prog Q R α} (h : Pays u p m) (l : m ≤ n) : Pays u p n := by
  induction p generalizing m n with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (h b) l
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Pays.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Pays u p a) (h' : ∀ x, Pays u (f x) b) (l : a + b ≤ m) :
    Pays u (p >>= f) m := by
  induction p generalizing a m with
  | ret x => exact (h' x).mono (by omega)
  | draw q g ih => exact fun c => ih c (h c) l
  | ask x g ih => exact have := h.1; ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
theorem Pays.done {p : Prog Q R α} {f : α → Prog Q R β} (h : Pays u p m) (h' : ∀ x, Pays u (f x) 0) : Pays u (p >>= f) m :=
  h.bind h' le_rfl
theorem Pays.map {p : Prog Q R α} {f : α → β} (h : Pays u p m) : Pays u (f <$> p) m := h.done fun _ => trivial
theorem pays_call (x : Q) (h : u x ≤ m) : Pays u (call x : Prog Q R _) m := ⟨h, fun _ => trivial⟩
theorem pays_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Pays u p m) (h' : Pays u p' m) : Pays u (if c then p else p') m := by
  split_ifs <;> assumption
theorem pays_elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Pays u p m) (h' : ∀ b, Pays u (f b) m) :
    Pays u (x.elim p f) m := by cases x; exacts [h, h' _]
theorem pays_each {f : Fin k → Prog Q R α} (h : ∀ i, Pays u (f i) m) : Pays u (each k f) (k * m) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).bind (fun _ => (ih fun i => h i.succ).done fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem pays_row {W : Type} [Zero W] (J : Finset (Fin k)) {f : Fin k → Prog Q R W} (h : ∀ i, Pays u (f i) m) :
    Pays u (row J f) (k * m) := pays_each fun i => pays_ite (h i) trivial
theorem Pays.serve {p : Prog Q R α} (hp : Pays u p m) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Pays v (h x s) (u x))
    (s : σ) : Pays v (p.serve h s) m := by
  induction p generalizing m s with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact have := hp.1; (hh x s).bind (fun r => ih r.1 (hp.2 r.1) r.2) (by omega)
theorem Pays.via {p : Prog Q R α} (hp : Pays u p m) {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Pays v (h x) (u x)) :
    Pays v (p.via h) m := by
  induction p generalizing m with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact have := hp.1; (hh x).bind (fun r => ih r (hp.2 r)) (by omega)
theorem Pays.right {p : Prog (Q ⊕ Z) (Two R V) α} (h : Pays (Sum.elim u fun _ => k) p m) :
    Pays (Sum.elim u fun _ => k) (right (V₀ := V₀) p) m := by
  induction p generalizing m with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => cases y <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Pays.calls {c : Q → Bool} {p : Prog Q R α} (h : Pays u p m) (e : ∀ x, (c x).toNat = u x) : Law.Calls c p m := by
  induction p generalizing m with
  | ret => trivial
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨e x ▸ h.1, fun r => e x ▸ ih r (h.2 r)⟩
theorem pays_of_calls {c : Q → Bool} {p : Prog Q R α} (h : p.Calls c m) (e : ∀ x, (c x).toNat = u x) : Pays u p m := by
  induction p generalizing m with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨e x ▸ h.1, fun r => e x ▸ ih r (h.2 r)⟩
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ x, P x → P' x) : Leaves P' p :=
  bind_pure p ▸ leaves_bind h i
theorem leaves_map' {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun x => P (f x)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ h => h
theorem leaves_right {P : α → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Leaves P p) : Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => cases y <;> exact fun r => ih r (h r)
theorem leaves_first {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact hp
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact leaves_bind (leaves_true (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem Pays.grows {p : Prog Q R α} (hp : Pays u p m) {size : σ → ℕ∞} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Leaves (fun r => size r.2 ≤ size s + u x) (h x s)) (s : σ) : Leaves (fun r => size r.2 ≤ size s + m) (p.serve h s) := by
  induction p generalizing m s with
  | ret => exact le_self_add
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih =>
    refine leaves_bind (hh x s) fun r hr => leaves_mono (ih r.1 (hp.2 r.1) r.2) fun y hy => hy.trans ((add_le_add hr le_rfl).trans_eq ?_)
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]

/-! ## Layers -/
/-- If calls below weigh `v` and private calls `k`, the first step weighs at most `a`, the answer to `x` at most `u x` and the last step at most `d`. -/
structure Priced (L : Layer I R α I' R' α') (u : Q → ℕ) (v : Q' → ℕ) (k a d : ℕ) : Prop where
  first : ∀ i, Pays (Sum.elim v fun _ => k) (L.first i) a
  host : ∀ x s, Pays (Sum.elim v fun _ => k) (L.host x s) (u x)
  last : ∀ y s, Pays (Sum.elim v fun _ => k) (L.last y s) d
/-- The first step leaves the size 0, and the answer to `x` adds at most `u x`. -/
structure Fills (L : Layer I R α I' R' α') (size : L.σ → ℕ∞) (u : Q → ℕ) : Prop where
  first : ∀ i, Leaves (fun y => size y.2 = 0) (L.first i)
  host : ∀ x s, Leaves (fun y => size y.2 ≤ size s + u x) (L.host x s)
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
theorem Priced.comp {v' : Q'' → ℕ} {a' d' : ℕ} (h : Priced L u v k a d) (h' : Priced L' v v' k a' d') :
    Priced (L.comp L') u v' k (a' + a) (d + d') := by
  have inner (y : Q' ⊕ L.Z) (t : L'.σ) : Pays (Sum.elim v' fun _ => k) (L'.inner L.V y t) (Sum.elim v (fun _ => k) y) := by
    cases y
    exacts [(h'.host ..).right, ⟨le_rfl, fun _ => trivial⟩]
  exact ⟨fun i => (h'.first i).right.bind (fun y => ((h.first _).serve inner _).map) le_rfl, fun x s => ((h.host ..).serve inner _).map,
    fun y s => ((h.last ..).serve inner _).bind (fun _ => (h'.last ..).right) le_rfl⟩
theorem Fills.upper {size : L.σ → ℕ∞} (h : Fills L size u) : Fills (L.comp L') (fun s => size s.1) u :=
  ⟨fun _ => leaves_bind (leaves_true _) fun y _ => leaves_map' (leaves_first (h.first y.1) _ _),
    fun x s => leaves_map' (leaves_first (h.host x s.1) _ _)⟩
theorem Priced.lower {size : L'.σ → ℕ∞} (h : Priced L u v 0 0 d) (h' : Fills L' size v) : Fills (L.comp L') (fun s => size s.2) u := by
  have inner (y : Q' ⊕ L.Z) (t : L'.σ) : Leaves (fun r => size r.2 ≤ size t + (Sum.elim v (fun _ => 0) y : ℕ)) (L'.inner L.V y t) := by
    cases y
    exacts [leaves_right (h'.host ..), fun _ => le_self_add]
  exact ⟨fun i => leaves_bind (leaves_right (h'.first i)) fun y hy => leaves_map'
    (leaves_mono ((h.first y.1).grows inner y.2) fun r hr => by simpa [hy] using hr), fun x s => leaves_map' ((h.host x s.1).grows inner s.2)⟩
theorem fills_zero (L : Layer I R α I' R' α') : Fills L (fun _ => 0) u :=
  ⟨fun _ => leaves_mono (leaves_true _) fun _ _ => rfl, fun _ _ => leaves_mono (leaves_true _) fun _ _ => zero_le⟩
theorem uniform_comp {kinds} (h : Uniform L.ν kinds) (h' : Uniform L'.ν kinds) : Uniform (L.comp L').ν kinds :=
  ⟨fun | .inl z => h.1 z | .inr z => h'.1 z, fun | .inl z => h.2 z | .inr z => h'.2 z⟩
theorem reads_comp {o o' o''} {data : L.σ → T} {data' : L'.σ → T'} {ans ans' c c'} (h : L.Reads o o' data ans c)
    (h' : L'.Reads o' o'' data' ans' c') : (L.comp L').Reads o o'' (fun s => (data s.1, data' s.2))
      (fun t x => (ans t.1 x).via (readsBoth ans' t.2)) fun k => c (c' k) :=
  (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c h).2.1 _ _ _ _ _ L' o'' data' ans' c' h'
theorem reads_recode {o o'} {data : L.σ → T} {ans c} (h : L.Reads o o' data ans c) (f : T → T') (g : T' → T) (e : ∀ t, g (f t) = t) :
    L.Reads o o' (fun s => f (data s)) (fun t => ans (g t)) c := ⟨fun s x hx => by rw [e]; exact h.host s x hx, fun _ => h.weigh _⟩

/-! ## A layer with no oracle of its own -/
def up (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun y => call (Sum.inl y)
theorem Pays.up {p : Prog Q R α} (h : Pays u p m) : Pays (Sum.elim u fun _ => k) (up p) m := h.via fun _ => pays_call _ le_rfl
variable (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ))
def flat : Layer I R α I' R' α :=
  ⟨σ, Empty, Nothing, fun e => e.elim, fun i => up (first i), fun x s => up (host x s), fun y _ => pure y⟩
theorem run_flat (A : I → Prog Q R α) (i : I') :
    (flat first host).run A i = first i >>= fun y => Prod.fst <$> (A y.1).serve host y.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_empty (fun e => e.elim) _)
  simp only [flat, up, Common.via_bind, Common.via_map, Common.via_serve]; rfl
variable {first host}
theorem priced_flat (h : ∀ i, Pays v (first i) a) (h' : ∀ x s, Pays v (host x s) (u x)) : Priced (flat (α := α) first host) u v k a 0 :=
  ⟨fun i => (h i).up, fun x s => (h' x s).up, fun _ _ => trivial⟩
theorem uniform_empty (ν : (z : Empty) → PMF (Nothing z)) (kinds) : Uniform ν kinds := ⟨(·.elim), (·.elim)⟩

/-! ## From counts and growth to a reduction -/
theorem Pays.spends {c : Q → Bool} {P : α → Prop} {p : Prog Q R α} (h : Pays u p m) (l : Leaves P p) (e : ∀ x, (c x).toNat = u x) :
    Law.Spends c p m fun y _ => P y := by
  induction p generalizing m with
  | ret => exact l
  | draw q f ih => exact fun b _ => ih b (h b) (l b)
  | ask x f ih => exact ⟨e x ▸ h.1, fun r => e x ▸ ih r (h.2 r) (l r)⟩
theorem Priced.steps {o : Q → Bool} {size : L.σ → ℕ∞} {g : Q → ℕ} (h : Priced L u (fun _ => 1) 1 a d) (f : Fills L size g)
    (la : a ≤ n) (ld : d ≤ n) (lu : ∀ x, ¬ o x → u x ≤ n) : L.Steps o (Sum.elim (fun _ => true) fun _ => true) (size · < ⊤) n := by
  have e (y : Q' ⊕ L.Z) : (Sum.elim (fun _ => true) (fun _ => true) y).toNat = Sum.elim (fun _ => 1) (fun _ => 1) y := by
    cases y <;> rfl
  exact ⟨fun i => ((h.first i).mono la).spends (leaves_mono (f.first i) fun _ e => e.trans_lt ENat.top_pos) e,
    fun x s hx hs => ((h.host x s).mono (lu x hx)).spends
      (leaves_mono (f.host x s) fun _ l => l.trans_lt (WithTop.add_lt_top.2 ⟨hs, ENat.coe_lt_top _⟩)) e,
    fun y s _ => ((h.last y s).mono ld).calls e⟩
theorem Fills.run {c : Q → Bool} {size : L.σ → ℕ∞} (f : Fills L size fun x => (c x).toNat) {A : I → Prog Q R β}
    (h : ∀ i, (A i).Calls c n) (i : I') : Leaves (fun r => size r.2 ≤ n) (L.first i >>= fun y => (A y.1).serve L.host y.2) :=
  leaves_bind (f.first i) fun y hy => leaves_mono ((pays_of_calls (h y.1) fun _ => rfl).grows f.host y.2) fun r hr => by
    simpa [hy] using hr
theorem small_move {G : Setting} : Small (Move.isAsk (G := G)) Move.Reply := by
  refine small_of_kinds [Out, Dig, Dig × Pad G.b, Fin G.coins → Fin 256, Share G, Tag]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance) fun x hx => ?_
  cases x with
  | ask y => rcases y with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> simp
  | _ => cases hx
theorem solves_of {G : Setting} {w : ℕ} [Nonempty α'] {F : Adversary G w → I' → World.rom.Prog α'} {size : T → ℕ∞} {same}
    {L : Runner G w I' (fun _ : Bytes => Out) α'} {data : L.σ → T} {ans c} {u : Move G → ℕ} (hF : ∀ 𝒜, F 𝒜 = L.run 𝒜)
    (r : L.Reads Move.isAsk (fun _ => true) data ans c) (hc : c 1 = k) (p : Priced L u (fun _ => 1) 1 a d)
    (f : Fills L (fun s => size (data s)) fun x => (!x.isAsk).toNat) (la : a ≤ n) (ld : d ≤ n) (lu : ∀ x, ¬ x.isAsk → u x ≤ n)
    (un : Uniform L.ν (kinds G)) (loc : ∀ x t t', x.isAsk → same x t t' → ans t x = ans t' x) : Solves F size same k n := by
  obtain rfl : F = L.run := funext hF
  exact ⟨L, data, ans, hc ▸ reduces _ _ _ _ _ _ _ _ _ L _ _ data _ ans _ c _ n _ r (p.steps f la ld lu) (fun _ h => h) un small_move
    (small_const _) (.inl le_rfl), fun _ _ _ h i => f.run h i, fun x _ _ => loc x _ _⟩
end HelpedWhiteout.Solver
