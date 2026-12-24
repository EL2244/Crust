import Common.Channels.Quantum.Proof.SimBridge
/-! # The answers of the worlds over their boxes, written out -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Fixed
set_option linter.unusedSectionVars false
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β Q : Type} {R : Q → Type}

/-- The value that a table holds, or a new draw. -/
def pick {Q Y : Type} {R : Q → Type} (o : Option Y) (p : PMF Y) : Prog Q R Y := o.elim (sample p) pure
theorem lazyHost_pick {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    lazyHost ν z T = (fun v => (v, update T z (some v))) <$> pick (T z) (ν z) := by
  unfold lazyHost
  cases e : T z with
  | none => rfl
  | some v => show pure (v, T) = pure (v, update T z (some v)); rw [← e, update_eq_self]
theorem lookup_pick {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) :
    (lookup T x : Prog Q R _) = (fun v => (v, update T x (some v))) <$> pick (T x) (unif Y) := by
  unfold lookup
  cases e : T x with
  | none => rfl
  | some v => show pure (v, T) = pure (v, update T x (some v)); rw [← e, update_eq_self]
theorem upd_ne {Z : Type} {V : Z → Type} (T : Tab V) {z z' : Z} (h : z' ≠ z) (v) : update T z v z' = T z' := update_of_ne h ..
theorem upd_self {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v) : update T z v z = v := update_self ..
theorem serve_ask {Z σ : Type} {V : Z → Type} (h : (z : Z) → σ → Prog Q R (V z × σ)) (z : Z) (k : V z → Prog Z V β) (s : σ) :
    (Prog.ask z k).serve h s = h z s >>= fun r => (k r.1).serve h r.2 := rfl
theorem serve_ret {Z σ : Type} {V : Z → Type} (h : (z : Z) → σ → Prog Q R (V z × σ)) (a : β) (s : σ) :
    (Prog.ret a : Prog Z V β).serve h s = pure (a, s) := rfl
theorem thru_pick (B : Box Q R) {Y : Type} (o : Option Y) (p : PMF Y) (u) : thru B (pick o p) u = (·, u) <$> pick o p := by
  cases o <;> rfl
theorem pair_pick (k : FSt Γ) (h) : k.pair h = (fun y => (y, { k with own := update k.own h (some y) })) <$> pick (k.own h) (unif Γ.Com) := by
  unfold FSt.pair
  cases e : k.own h with
  | none => rfl
  | some v => show pure (v, k) = pure (v, { k with own := update k.own h (some v) }); rw [← e, update_eq_self]

/-! ## The world whose layer draws the pairs and the openings -/
section
variable (B : Box (Pt Γ) (FReply Γ)) (k : FSt Γ) (u : B.β × Tab B.V)
theorem commitF (a i) : (onBox B meetsF).commit a i (k, u) = (fun y => ((default, y),
    { k with own := update k.own (ρ.ctx a.1, i) (some y) }, u)) <$> pick (k.own (ρ.ctx a.1, i)) (unif Γ.Com) := by
  simp only [onBox, meetsF, pair_pick, thru_map, thru_pick, Functor.map_map]
theorem releaseF (a i r₀) : (onBox B meetsF).release a i r₀ (k, u) = pick (k.own (ρ.ctx a.1, i)) (unif Γ.Com) >>= fun y =>
    (fun r => (r, ⟨update k.own (ρ.ctx a.1, i) (some y), update k.name (ρ.ctx a.1, i) (some r)⟩, u)) <$>
      pick (k.name (ρ.ctx a.1, i)) (unif Γ.Rnd) := by
  simp only [onBox, meetsF, pair_pick, thru_bind, thru_map, thru_pick, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  cases e : k.name (ρ.ctx a.1, i) with
  | none => rfl
  | some r =>
    refine congrArg Prog.ret ?_
    show (r, (⟨_, k.name⟩ : FSt Γ), u) = (r, (⟨_, update k.name _ (some r)⟩ : FSt Γ), u)
    rw [← e, update_eq_self]
theorem getF_hit {x : Pt Γ} {y} (hn : k.name (stem x) = some x.2.2) (ho : k.own (stem x) = some y) :
    (onBox B meetsF).get (k, u) x = pure (y, k, u) := by
  simp only [onBox, meetsF, hn, ho, if_true]; rfl
theorem getF_miss {x : Pt Γ} (h : k.name (stem x) ≠ some x.2.2 ∨ k.own (stem x) = none) :
    (onBox B meetsF).get (k, u) x = (fun r => (r.1, k, r.2)) <$> thru B (.ask x .ret) u := by
  simp only [onBox, meetsF]
  split
  · rename_i r y hn ho
    rw [if_neg]
    rintro rfl
    exact h.elim (· hn) (by simp [ho])
  · rfl
end
theorem thru_pairs (x : Pt Γ) (T) : thru (pairBox Γ false) (.ask x .ret) ((), T) =
    (fun y => (y, (), update T x (some y))) <$> pick (T x) (unif Γ.Com) := by
  show _ <$> (lazyHost (pairBox Γ false).ν x T >>= _) = _
  erw [lazyHost_pick, bind_map_left, _root_.map_bind, map_eq_pure_bind]
  rfl
theorem thru_factored (x : Pt Γ) (T) : thru (pairBox Γ true) (.ask x .ret) ((), T) =
    pick (T (.inl x)) (unif Γ.Fp) >>= fun f => (fun g => ((f, g), (), update (update T (.inl x) (some f)) (.inr (stem x, f)) (some g))) <$>
      pick (T (.inr (stem x, f))) (unif Γ.W) := by
  show _ <$> (lazyHost (pairBox Γ true).ν (.inl x) T >>= _) = _
  erw [lazyHost_pick, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun f => ?_)
  show _ <$> (lazyHost (pairBox Γ true).ν (.inr (stem x, f)) (update T (.inl x) (some f)) >>= _) = _
  erw [lazyHost_pick, bind_map_left, _root_.map_bind, map_eq_pure_bind, upd_ne _ Sum.inr_ne_inl]
  rfl

/-! ## The hiding host in world false -/
section
variable (s : ρ.Cx × τ.Id → Prop) (T : Tab (HCell.Ans (Γ := Γ)))
theorem commitH (b a i) : (onBox (hideBox Γ b) meetsH).commit a i ((), s, T) = (fun y => ((default, y), (), s,
    update T (.own (ρ.ctx a.1) i) (some y))) <$> pick (T (.own (ρ.ctx a.1) i)) (unif Γ.Com) := by
  show _ <$> _ <$> (lazyHost HCell.law (.own (ρ.ctx a.1) i) T >>= _) = _
  erw [lazyHost_pick, bind_map_left, Functor.map_map, _root_.map_bind, map_eq_pure_bind]
  rfl
theorem releaseH (b a i r₀) : (onBox (hideBox Γ b) meetsH).release a i r₀ ((), s, T) =
    pick (T (.own (ρ.ctx a.1) i)) (unif Γ.Com) >>= fun y => (fun r => (r, (), fun h => s h ∨ h = (ρ.ctx a.1, i),
      update (update T (.own (ρ.ctx a.1) i) (some y)) (.name (ρ.ctx a.1) i) (some r))) <$> pick (T (.name (ρ.ctx a.1) i)) (unif Γ.Rnd) := by
  show _ <$> _ <$> (lazyHost HCell.law (.own (ρ.ctx a.1) i) T >>= _) = _
  erw [lazyHost_pick, bind_map_left, Functor.map_map, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  show _ <$> (lazyHost HCell.law (.name (ρ.ctx a.1) i) (update T (.own (ρ.ctx a.1) i) (some y)) >>= _) = _
  erw [lazyHost_pick, bind_map_left, _root_.map_bind, map_eq_pure_bind, update_of_ne (by simp)]
  rfl
theorem getH (b x) : (onBox (hideBox Γ b) meetsH).get ((), s, T) x =
    (fun r => (r.1, (), s, r.2)) <$> ((hideHost (Γ := Γ)).read b s x).serve (lazyHost HCell.law) T := by
  show _ <$> _ <$> (((·, s) <$> (hideHost (Γ := Γ)).read b s x) >>= fun r => pure (r.1, r.2)).serve (lazyHost HCell.law) T = _
  erw [bind_pure, serve_map, Functor.map_map, Functor.map_map]
  rfl
theorem serve_hcell (z : HCell Γ) : (hcell z).serve (lazyHost HCell.law) T = lazyHost HCell.law z T := serve_call ..
end

/-! ## World A' -/
section
variable (T : Tab (nameBox Γ).V)
theorem getA (x) : (onBox (nameBox Γ) meetsA).get ((), (), T) x =
    (fun y => (y, (), (), update T (.inl x) (some y))) <$> pick (T (.inl x)) (unif Γ.Com) := by
  show _ <$> _ <$> (lazyHost (nameBox Γ).ν (.inl x) T >>= _) = _
  erw [lazyHost_pick, bind_map_left, Functor.map_map, _root_.map_bind, map_eq_pure_bind]
  rfl
theorem commitA (a i) : (onBox (nameBox Γ) meetsA).commit a i ((), (), T) = pick (T (.inr (ρ.ctx a.1, i))) (unif Γ.Rnd) >>= fun r =>
    (fun y => ((default, y), (), (), update (update T (.inr (ρ.ctx a.1, i)) (some r)) (.inl (ρ.ctx a.1, i, r)) (some y))) <$>
      pick (T (.inl (ρ.ctx a.1, i, r))) (unif Γ.Com) := by
  show _ <$> _ <$> (lazyHost (nameBox Γ).ν (.inr (ρ.ctx a.1, i)) T >>= _) = _
  erw [lazyHost_pick, bind_map_left, Functor.map_map, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  show _ <$> (lazyHost (nameBox Γ).ν (.inl (ρ.ctx a.1, i, r)) (update T (.inr (ρ.ctx a.1, i)) (some r)) >>= _) = _
  erw [lazyHost_pick, bind_map_left, _root_.map_bind, map_eq_pure_bind, upd_ne _ Sum.inl_ne_inr]
  rfl
theorem releaseA (a i r₀) {r y} (hn : T (.inr (ρ.ctx a.1, i)) = some r) (hy : T (.inl (ρ.ctx a.1, i, r)) = some y) :
    (onBox (nameBox Γ) meetsA).release a i r₀ ((), (), T) = pure (r, (), (), T) := by
  have h1 : lazyHost (nameBox Γ).ν (.inr (ρ.ctx a.1, i)) T = pure (r, T) := by unfold lazyHost; erw [hn]; rfl
  have h2 : lazyHost (nameBox Γ).ν (.inl (ρ.ctx a.1, i, r)) T = pure (y, T) := by unfold lazyHost; erw [hy]; rfl
  show _ <$> _ <$> (lazyHost (nameBox Γ).ν (.inr (ρ.ctx a.1, i)) T >>= _) = _
  erw [h1, pure_bind]
  show _ <$> _ <$> (lazyHost (nameBox Γ).ν (.inl (ρ.ctx a.1, i, r)) T >>= _) = _
  erw [h2]
  rfl
end
end Common.Channels.Quantum
