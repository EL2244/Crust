import Flurry.Proof.Through
import Flurry.Proof.BaseFrame
import Common.Hops.Proof.Reduction
/-! # Layers with a known shape: a plain layer, a run of the parties' steps, and a host beside H -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Hop
variable {G : Setting} {I Q α I' Q' α' σ τ β T T' J Z Z' φ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
  {V : Z → Type} {W : Z' → Type}

/-! ## Tools -/
theorem Shaped.recode {L : Layer I R α I' R' α'} {data : L.σ → T} {fits c w j} (h : Shaped L o o' data fits c w j False)
    (f : T → T') (g : T' → T) (e : ∀ t, g (f t) = t) {fits' : T' → Prop} (i : ∀ t, fits t → fits' (f t)) :
    Shaped L o o' (fun s => f (data s)) fits' c w j False := by
  obtain ⟨ans, Inv, r, s, k, -⟩ := h
  exact ⟨fun t => ans (g t), Inv, ⟨fun s x hx => by rw [e]; exact r.host s x hx, fun t => r.weigh _⟩, s,
    fun t ht => i _ (k t ht), False.elim⟩
theorem shaped_of_above {L : Layer I R α I' R' α'} {data : L.σ → T} {fits c w m j}
    (h : ShapedAbove L o o' data fits c w m j False) : Shaped L o o' data fits c w j False := by
  obtain ⟨ans, Inv, r, s, -, k, -⟩ := h
  exact ⟨ans, Inv, r, s, k, False.elim⟩
theorem uniform_comp {I'' Q'' α'' : Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {kinds}
    (u : Uniform L.ν kinds) (u' : Uniform L'.ν kinds) : Uniform (L.comp L').ν kinds :=
  ⟨fun | .inl z => u.1 z | .inr z => u'.1 z, fun | .inl z => u.2 z | .inr z => u'.2 z⟩
theorem serve_const (h : τ → (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (t : τ) (s : σ) :
    p.serve (fun x (u : τ × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (t, s) =
      (fun r => (r.1, t, r.2)) <$> p.serve (h t) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    show (_ <$> h t x s) >>= _ = _ <$> (h t x s >>= _)
    rw [_root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem calls_inLayer' {c : Q' ⊕ Empty → Bool} {p : Prog Q' R' β} {n : ℕ} (h : Law.Calls (fun x => c (.inl x)) p n) :
    Law.Calls c (inLayer p) n :=
  calls_via (o := fun x => c (.inl x)) (o' := c) (fun x => call (Sum.inl x)) (fun _ => And.intro le_rfl fun _ => trivial) h

/-! ## A layer with no private oracle that passes calls of oracles on -/
theorem above_layerOf [∀ x, Nonempty (R x)] {first : I' → Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {last : α → σ → Prog Q' R' α'} {w m j : ℕ}
    (fwd : ∀ x, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ ∀ s, host x s = (fun v => (e v, s)) <$> call y)
    (h : ∀ (c : Q' → Bool) (n : ℕ), c = o' ∧ n = w ∨ c = (!o' ·) ∧ n = m → (∀ i, Law.Calls c (first i) n) ∧
      (∀ x s, ¬ o x → Law.Calls c (host x s) n) ∧ ∀ x s, Law.Calls c (last x s) n) :
    ShapedAbove (layerOf first host last) o o' (fun _ => ()) (fun _ => True) id w m j False := by
  choose y e hy E using fwd
  have steps (c : Q' ⊕ Empty → Bool) (n) (k : (fun x => c (.inl x)) = o' ∧ n = w ∨ (fun x => c (.inl x)) = (!o' ·) ∧ n = m) :
      (layerOf first host last).Steps o c (fun _ => True) n :=
    have k := h _ n k
    ⟨fun i => Law.spends_of_calls (calls_inLayer' (k.1 i)) le_rfl fun _ _ _ => trivial,
      fun x s hx _ => Law.spends_of_calls (calls_inLayer' (k.2.1 x s hx)) le_rfl fun _ _ _ => trivial,
      fun x s _ => calls_inLayer' (k.2.2 x s)⟩
  refine ⟨fun _ x => if hx : o x then .ask (.inl (y x hx)) fun v => .ret (e x hx v) else .ret (Classical.arbitrary _),
    fun _ => True, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩, steps _ _ (.inl ⟨rfl, rfl⟩), steps _ _ (.inr ⟨rfl, rfl⟩),
    fun _ _ => trivial, False.elim⟩
  · rw [dif_pos hx]; exact congrArg inLayer (E x hx s)
  · rw [dif_pos hx]; exact ⟨hy x hx, le_rfl, fun _ => trivial⟩
theorem uniform_layerOf (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ))
    (last : α → σ → Prog Q' R' α') (kinds) : Uniform (layerOf first host last).ν kinds := ⟨(·.elim), (·.elim)⟩

/-! ## A host beside H -/
/-- It draws the player's input and a state, passes calls of H on, and draws each other answer. -/
def besideL (l : I' → PMF β) (start : I' → β → I × τ × σ) (h : τ → (x : Q) → σ → PMF (R x × σ)) :
    Layer I (Two (fun _ : Bytes => Out) R) α I' (fun _ : Bytes => Out) α :=
  layerOf (fun i => start i <$> sample (l i)) (fun x (u : τ × σ) => (fun r => (r.1, u.1, r.2)) <$>
    (match x, u.2 with
      | .inl y, s => (·, s) <$> call y
      | .inr x, s => sample (h u.1 x s) : P (Two (fun _ : Bytes => Out) R x × σ))) fun a _ => pure a
theorem run_besideL (l : I' → PMF β) (start : I' → β → I × τ × σ) (h : τ → (x : Q) → σ → PMF (R x × σ)) (D : I → Beside R α)
    (i : I') : (besideL l start h).run D i =
      sample (l i) >>= fun b => beside (h (start i b).2.1) (D (start i b).1) (start i b).2.2 := by
  rw [besideL, run_layerOf]
  rw [around', bind_map_left]
  refine congrArg (sample (l i) >>= ·) (funext fun b => ?_)
  generalize start i b = y
  have := serve_const (fun t (x : Bytes ⊕ Q) (s : σ) => (match x, s with
      | .inl y, s => (·, s) <$> call y
      | .inr x, s => sample (h t x s) : P (Two (fun _ : Bytes => Out) R x × σ))) (D y.1) y.2.1 y.2.2
  refine (congrArg (· >>= fun r => pure r.1) this).trans ?_
  rw [bind_map_left, beside, bind_pure_comp]
  congr 2
theorem shaped_besideL [∀ x, Nonempty (R x)] (l : I' → PMF β) (start : I' → β → I × τ × σ) (h : τ → (x : Q) → σ → PMF (R x × σ))
    (j : ℕ) : Shaped (besideL (α := α) l start h) Sum.isLeft (fun _ => true) (fun _ => ()) (fun _ => True) id 0 j False := by
  have : ∀ x, Nonempty (Two (fun _ : Bytes => Out) R x) := fun | .inl _ => ⟨0⟩ | .inr x => inferInstanceAs (Nonempty (R x))
  refine shaped_of_above (m := 0) (above_layerOf ?_ fun c n k => ⟨fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩)
  · rintro (y | x) hx
    · exact ⟨y, id, rfl, fun _ => rfl⟩
    · cases hx
  · rintro (y | x) s hx
    · exact absurd rfl hx
    · exact fun _ _ => trivial

/-! ## Counts with an invariant -/
/-- From a state that meets I, the act makes at most n marked calls and leaves a state that meets I. -/
def Within (o : Q → Bool) (I : σ → Prop) (n : ℕ) (α : Type) (p : Act σ R α) : Prop :=
  ∀ s, I s → Law.Spends o (p.run s) n fun r _ => I r.2
theorem graded_within (o : Q → Bool) (I : σ → Prop) : Graded (R := R) (Within o I) := by
  refine ⟨fun _ _ _ h => h, fun _ _ p f a b hp hf s hs => ?_, fun _ _ _ _ h l s hs => spends_mono (h s hs) l⟩
  rw [act_run_bind]
  refine Law.spends_bind.2 (((hp s hs).add b).imp ?_)
  rintro ⟨_ | x, s'⟩ m ⟨j, h, rfl⟩
  · exact h
  · exact spends_mono (hf x s' h) (by omega)
section
variable {I : σ → Prop} {n : ℕ}
theorem Within.up {p : Prog Q R α} (h : Law.Calls o p n) : Within o I n α (up p) := fun _ hs => by
  rw [up_run]; exact Law.spends_map.2 (Law.spends_of_calls h le_rfl fun _ _ _ => hs)
theorem Within.modify {f : σ → σ} (h : ∀ s, I s → I (f s)) : Within (R := R) o I 0 _ (modify f) := h
theorem Within.set {s : σ} (h : I s) : Within (R := R) o I 0 _ (set s : Act σ R PUnit) := fun _ _ => h
theorem Within.get {f : σ → Act σ R α} (h : ∀ s, I s → Within o I n α (f s)) : Within o I n α (get >>= f) :=
  fun s hs => by rw [act_run_bind]; exact h s hs s hs
theorem Within.act {p : σ → Prog Q R (α × σ)} (h : ∀ s, I s → Law.Spends o (p s) n fun r _ => I r.2) : Within o I n α (act p) :=
  fun s hs => Law.spends_map.2 (h s hs)
end

/-! ## A run of the parties' steps -/
section
variable (ν : (z : Z') → PMF (W z)) (A : J → Mat) (c : J → Code G σ (Two V W)) (start : J → Prog (Z ⊕ Z') (Two V W) σ)
  (last : J → Last G φ σ (Two V W) α)
def playL : Layer (Rho × Mat) (Call.Reply (G := G)) φ J V α :=
  ⟨(J × Rho) × Mem G × σ, Z', W, ν,
    fun j => do let s ← start j; let rho ← sample (unif _); pure ((rho, A j), (j, rho), .empty, s),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> (step (c s.1.1) s.1.2 (A s.1.1) x).run s.2,
    fun f s => (fun r => r.1 s.2.1 r.2) <$> last s.1.1 s.1.2 f s.2.2⟩
theorem run_playL (𝒜 : Rho × Mat → Prog (Call G) Call.Reply φ) (j : J) : (playL ν A c start last).run 𝒜 j =
    aside ν (start j >>= fun s => play (c j) (A j) s (fun r a => 𝒜 (r, a)) (last j)) := by
  refine congrArg (aside ν) ((LawfulMonad.bind_assoc (start j) _ _).trans (congrArg _ (funext fun s =>
    congrArg (Prog.draw _) (funext fun rho => ?_))))
  show (𝒜 (rho, A j)).serve (fun x (u : (J × Rho) × Mem G × σ) => (fun r => (r.1, u.1, r.2)) <$>
    (step (c u.1.1) u.1.2 (A u.1.1) x).run u.2) ((j, rho), .empty, s) >>= (fun r => (fun y => y.1 r.2.2.1 y.2) <$>
      last r.2.1.1 r.2.1.2 r.1 r.2.2.2) = _
  rw [serve_const (fun (t : J × Rho) x => (step (c t.1) t.2 (A t.1) x).run) _ (j, rho), bind_map_left]
  simp only [map_eq_pure_bind]
  rfl
variable {ν A c start last} {o' : Z → Bool}
theorem steps_playL {m : Z ⊕ Z' → Bool} {I : σ → Prop} {b : Costs} {n : ℕ} (h1 : ∀ j, Law.Spends m (start j) n fun s _ => I s)
    (h2 : ∀ j M, Parts (Within m I) (c j) b M) (hb : ∀ x : Call G, x.isHash = false → b.step x ≤ n)
    (h3 : ∀ j rho f s, Law.Calls m (last j rho f s) n) :
    (playL ν A c start last).Steps Call.isHash m (fun s => I s.2.2) n := by
  refine ⟨fun j => Law.spends_bind.2 ((h1 j).imp fun s k hs _ _ => hs), fun x s hx hs => Law.spends_map.2 ?_,
    fun f s _ => Law.calls_map.2 (h3 _ _ _ _)⟩
  rw [show s.2 = (s.2.1, s.2.2) from rfl, step_run]
  exact Law.spends_map.2 (spends_mono ((graded_within m I).inner (h2 _ _) _ _ x s.2.2 hs) (hb x (by simpa using hx)))
theorem reads_playL (d : σ → T) (ag : T → (x : GIn G) → Prog (Z ⊕ Z') (Two V W) x.Ans) (ah : T → Bytes → Prog (Z ⊕ Z') (Two V W) Out)
    (eg : ∀ j x s, (c j).g x s = ag (d s) x) (eh : ∀ j y s, (c j).h y s = ah (d s) y) {k : ℕ → ℕ}
    (wg : ∀ t x n, Weigh o' n (ag t x) (k n)) (wh : ∀ t y n, Weigh o' n (ah t y) (k n)) :
    (playL ν A c start last).Reads Call.isHash o' (fun s => d s.2.2)
      (fun t x => match x with | .g x => some <$> ag t x | .h y => some <$> ah t y | _ => pure none) k := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · cases x with
    | g x =>
      show _ <$> ((fun v => (some v, s.2)) <$> (c s.1.1).g x s.2.2) = _
      rw [eg, Functor.map_map]; exact (Functor.map_map some (·, s) _).symm
    | h y =>
      show _ <$> ((fun v => (some v, s.2)) <$> (c s.1.1).h y s.2.2) = _
      rw [eh, Functor.map_map]; exact (Functor.map_map some (·, s) _).symm
    | _ => cases hx
  · cases x with
    | g x => exact weigh_map _ (wg t x n)
    | h y => exact weigh_map _ (wh t y n)
    | _ => cases hx
end
end Flurry
