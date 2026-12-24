import Refine.OgiveGame.Statement.Keepers
import Ogive.Proof.Shared.Calls
import Ogive.Proof.Shared.Eval
/-! # The front draws nothing, and its calls are counted -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common Common.Hop
open _root_.Ogive (Ora Code H Key Listed picks)
variable {f : Shape} {Y : Setup f} {α β Q : Type} {R : Q → Type} {ok : Q → Prop} {c c' m m' : ℕ}

/-- The program draws nothing, makes at most c calls of oracles, and sends at most m moves, each with the property ok. -/
def Tame (ok : Q → Prop) : Below Y R α → ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw .., _, _ => False
  | .ask (.inl _) k, c, m => 0 < c ∧ ∀ r, Tame ok (k r) (c - 1) m
  | .ask (.inr x) k, c, m => ok x ∧ 0 < m ∧ ∀ r, Tame ok (k r) c (m - 1)
namespace Tame
theorem mono {p : Below Y R α} (h : Tame ok p c m) (hc : c ≤ c') (hm : m ≤ m') : Tame ok p c' m' := by
  induction p generalizing c m c' m' with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih =>
    cases x
    · exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by omega) hm⟩
    · exact ⟨h.1, by have := h.2.1; omega, fun r => ih r (h.2.2 r) hc (by omega)⟩
theorem pure (a : α) : Tame ok (Pure.pure a : Below Y R α) c m := trivial
theorem bind {p : Below Y R α} {k : α → Below Y R β} (h : Tame ok p c m) (hk : ∀ a, Tame ok (k a) c' m') :
    Tame ok (p >>= k) (c + c') (m + m') := by
  show Tame ok (p.bind k) _ _
  induction p generalizing c m with
  | ret a => exact (hk a).mono (by omega) (by omega)
  | draw l k ih => exact h
  | ask x k ih =>
    cases x
    · exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r)).mono (by have := h.1; omega) le_rfl⟩
    · exact ⟨h.1, by have := h.2.1; omega, fun r => (ih r (h.2.2 r)).mono le_rfl (by have := h.2.1; omega)⟩
theorem map {p : Below Y R α} (k : α → β) (h : Tame ok p c m) : Tame ok (k <$> p) c m := bind (c' := 0) (m' := 0) h fun _ => trivial
theorem send {x : Q} (h : ok x) : Tame ok (send x : Below Y R _) 0 1 := ⟨h, Nat.one_pos, fun _ => trivial⟩
theorem oracle (z : Ora f Y.Γ) : Tame ok (call (R := Two Ora.Reply R) (.inl z) : Below Y R _) 1 0 := ⟨Nat.one_pos, fun _ => trivial⟩
theorem openly {p : Code f Y.Γ α} (d : NoDraw p) (h : p.Calls (fun _ => true) c) : Tame ok (openly p : Below Y R α) c 0 := by
  induction p generalizing c with
  | ret a => trivial
  | draw l k ih => exact d
  | ask z k ih =>
    rcases z with y | x | x
    · exact ⟨h.1, fun r => ih r (d r) (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (d r) (h.2 r)⟩
    · exact (ih _ (d _) (h.2 _)).mono (Nat.sub_le ..) le_rfl
theorem onPass {x : Keeper × Step α} {next : Keeper → α → Below Y R (Option Bytes × Keeper)}
    (h : ∀ K y, x = (K, .ok y) → Tame ok (next K y) c m) : Tame ok (onPass x next) c m := by
  rcases x with ⟨K, _ | y⟩
  exacts [trivial, h K y rfl]
theorem onReply {K} {x : Below Y R (Option α)} {next : α → Below Y R (Bytes × Keeper)} (h : Tame ok x c m) (k : ∀ y, Tame ok (next y) c' m') :
    Tame ok (onReply K x next) (c + c') (m + m') := h.bind fun | none => trivial | some y => (k y).map _
theorem oracles {p : Below Y R α} (h : Tame ok p c m) : Law.Calls Sum.isLeft p c := by
  induction p generalizing c m with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih =>
    cases x
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨Nat.zero_le _, fun r => ih r (h.2.2 r)⟩]
theorem moves {p : Below Y R α} (h : Tame ok p c m) : Law.Calls (!·.isLeft) p m := by
  induction p generalizing c m with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih =>
    cases x
    exacts [⟨Nat.zero_le _, fun r => ih r (h.2 r)⟩, ⟨h.2.1, fun r => ih r (h.2.2 r)⟩]
theorem noDraw {σ Z : Type} {V : Z → Type} {h : (x : Ora f Y.Γ ⊕ Q) → σ → Prog Z V (Two Ora.Reply R x × σ)}
    (ho : ∀ z s, NoDraw (h (.inl z) s)) (hm : ∀ x s, ok x → NoDraw (h (.inr x) s)) {p : Below Y R α} (t : Tame ok p c m) (s : σ) :
    NoDraw (p.serve h s) := by
  induction p generalizing c m s with
  | ret a => trivial
  | draw l k ih => exact t.elim
  | ask x k ih =>
    cases x
    exacts [noDraw_bind (ho _ s) fun r => ih r.1 (t.2 _) r.2, noDraw_bind (hm _ s t.1) fun r => ih r.1 (t.2.2 _) r.2]
theorem hash (x : Ogive.Point f Y.Γ) : Tame ok (Play.openly (H x) : Below Y R _) 1 0 := ⟨Nat.one_pos, fun _ => trivial⟩
theorem found (A t l) (coin : Fin f.groups → Key) {n : ℕ} (hn : n < 2 ^ 8) : Tame ok (found A t l coin n : Below Y R _) (17 * 255) 0 := by
  refine map _ (openly (Ogive.noDraw_picks ..) ?_)
  open _root_.Ogive Logic in
  exact (onMap (P' := fun _ => True) (T.any (T.le (onMapM fun _ => umap (onRun (uses_pick (weighs_one _) _ _ _ _ _ _)))
    (by rw [List.length_range']; omega))) : (onCode _).T _ _ _).1
end Tame

/-- Each move of the wire is one move of the model, but for list, which sends two. -/
structure Wire.Tame (ok : Q → Prop) (W : Wire Y R) : Prop where
  commit : ∀ pid a c, Play.Tame ok (W.commit pid a c) 0 1
  «open» : ∀ pid a c cm sum lk, Play.Tame ok (W.open pid a c cm sum lk) 0 1
  take : ∀ pid a c sd, Play.Tame ok (W.take pid a c sd) 0 1
  list : ∀ d r p, Play.Tame ok (W.list d r p) 0 2
theorem tame_lists {W : Wire Y R} (w : W.Tame ok) (k K x) : Tame ok (lists W k K x) 3 2 := by
  refine .onPass fun K ⟨pool, attempts, S⟩ _ => ?_
  refine (Tame.openly (Ogive.noDraw_digest Ogive.noDraw_fips _ _) (Ogive.uses_digest _ _).1).bind
    (c' := 1) (m' := 2) fun mu => (Tame.hash _).bind (c' := 0) (m' := 2) fun d => ?_
  split
  · exact Tame.onReply (c' := 0) (m' := 0) (w.list ..) fun _ => trivial
  · trivial
theorem tame_shared {W : Wire Y R} (w : W.Tame ok) (k K) {after} (h : ∀ x, Tame ok (after x) (2 ^ 13) 2) (x : Request) :
    Tame ok (shared W k K after x) (2 ^ 13) 2 := by
  cases x <;> first | exact h _ | trivial | skip
  · refine .onPass fun K n _ => Tame.mono (c := 0 + 0) (m := 1 + 0) (Tame.onReply (w.commit ..) ?_) (by omega) (by omega)
    exact fun _ => trivial
  · refine .onPass fun K ⟨y, n, S, cm, sum, lk⟩ _ => Tame.mono (c := 0 + 1) (m := 1 + 0) (Tame.onReply (w.open ..) fun _ => ?_) (by omega) (by omega)
    exact ⟨Nat.one_pos, fun _ => trivial⟩
  · refine .onPass fun K ⟨y, n, S, sd, sum, ct⟩ _ => Tame.mono (c := 0 + (4 + 0)) (m := 1 + (0 + 0)) (Tame.onReply (w.take ..) fun _ =>
      Tame.bind (Tame.openly (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) ?_) ?_) (by omega) (by omega)
    swap; · exact fun _ => trivial
    open _root_.Ogive Logic in
    exact (each_le f.places_le (fun _ => umap (uses_H (weighs_one _) _)) : (onCode _).U _ (4 * 1)).1
  · exact .onPass fun K x _ => (tame_lists w k K x).mono (by omega) le_rfl
  · exact .onPass fun K x _ => (tame_lists w k K x).mono (by omega) le_rfl

/-! ## Counts along an adversary -/
theorem calls_served {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} {o o₂ : Q → Bool} {o' : Q' → Bool} {c d : ℕ}
    {h : (x : Q) → σ → Prog Q' V' (V x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (c * (o x).toNat + d * (o₂ x).toNat)) (p : Prog Q V α) :
    ∀ n n₂ s, Law.Calls o p n → Law.Calls o₂ p n₂ → Law.Calls o' (p.serve h s) (c * n + d * n₂) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw l k ih => exact fun n n₂ s a b x hx => ih x n n₂ s (a x hx) (b x hx)
  | ask x k ih =>
    refine fun n n₂ s e e₂ => calls_le (hh x s) (fun r => ih r.1 _ _ r.2 (e.2 r.1) (e₂.2 r.1)) (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' e.1, Nat.add_sub_cancel' e₂.1]
/-- A front that passes calls of oracles on, and answers a move by at most c calls and two moves. -/
theorem counted_of {Q₀ N : Type} {R₀ : Q₀ → Type} {A : Rho × Mat → Prog (Ora f Y.Γ ⊕ Q₀) (Two Ora.Reply R₀) Ogive.Forgery}
    {front : Rho × Mat → (y : Ora f Y.Γ ⊕ Q₀) → N → Below Y R (Two Ora.Reply R₀ y × N)} (n : Rho × Mat → N)
    (ho : ∀ a z s, Tame (fun _ => True) (front a (.inl z) s) 1 0) (hm : ∀ a x s, Tame (fun _ => True) (front a (.inr x) s) c 2) {q M : ℕ}
    (h : ∀ a, Law.Calls Sum.isLeft (A a) q ∧ Law.Calls Sum.isRight (A a) M) :
    _root_.Ogive.Counted (fun a => Prod.fst <$> (A a).serve (front a) (n a)) (q + c * M) (2 * M) := by
  refine ⟨fun a => calls_le (m := 0) (calls_served (c := 1) (d := c) ?_ _ _ _ _ (h a).1 (h a).2) (fun _ => trivial) (by omega),
    fun a => calls_le (m := 0) (calls_served (c := 0) (d := 2) ?_ _ _ _ _ (h a).1 (h a).2) (fun _ => trivial) (by omega)⟩
  · rintro (z | x) s
    exacts [(ho a z s).oracles, by simpa using (hm a x s).oracles]
  · rintro (z | x) s
    exacts [(ho a z s).moves, (hm a x s).moves]
theorem Tame.any {p : Below Y R α} (h : Tame ok p c m) : Tame (fun _ => True) p c m := by
  induction p generalizing c m with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih =>
    cases x
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨trivial, h.2.1, fun r => ih r (h.2.2 r)⟩]
end Refine.Ogive.Play
