import Sylvanite.Proof.Math.Passwords.Crowd.Cast
/-! A layer that may call the host more often than the game that it plays, unseen. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model
open Sylvanite.Comp hiding pure
variable {Leak G G' K St SK α β γ δ : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

def Call.silent : Call K St SK → Prop | .oprf _ => False | _ => True

/-- As `Mirror`, with calls that leak nothing on the right. -/
inductive Echo (Φ : α → β → Prop) : Hon K St SK α → Hushed K St SK β → Prop
  | pure {a b} : Φ a b → Echo Φ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Echo Φ (k r) (k' r)) → Echo Φ (.sample p k) (.sample p k')
  | query (c) {k k'} : (∀ r, c.fit r → Echo Φ (k r) (k' r)) → Echo Φ (.query c k) (.query (.inl c) k')
  | again (pk kref) {k} {k' : Option K → Option K → _} : (∀ r, Echo Φ (k r) (k' r r)) →
      Echo Φ (.query (.oprf (.validate pk kref)) k)
        (.query (.inl (.oprf (.validate pk kref))) fun r => .query (.inr (pk, kref)) (k' r))
  | extra (c : Call K St SK) {p k'} : c.silent → (∀ r, c.fit r → Echo Φ p (k' r)) → Echo Φ p (.query (.inl c) k')

/-- The same between two parties. -/
inductive Pad (Φ : α → β → Prop) : Hon K St SK α → Hon K St SK β → Prop
  | pure {a b} : Φ a b → Pad Φ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Pad Φ (k r) (k' r)) → Pad Φ (.sample p k) (.sample p k')
  | query (c) {k k'} : (∀ r, c.fit r → Pad Φ (k r) (k' r)) → Pad Φ (.query c k) (.query c k')
  | extra (c : Call K St SK) {p k'} : c.silent → (∀ r, c.fit r → Pad Φ p (k' r)) → Pad Φ p (.query c k')

namespace Echo
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Hon K St SK α} {c' : Hushed K St SK β}

theorem bind (h : Echo Φ c c') {f : α → Hon K St SK γ} {f' : β → Hushed K St SK δ}
    (hf : ∀ a b, Φ a b → Echo Ψ (f a) (f' b)) : Echo Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query q _ ih => exact .query q ih
  | again pk kref _ ih => exact .again pk kref (k' := fun r r' => _ >>= f') ih
  | extra q e _ ih => exact .extra q e ih

theorem map (h : Echo Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Echo Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem and {P w n} (h : Echo Φ c c') (s : SP w Call.fit P c n) : Echo (fun a b => Φ a b ∧ P a) c c' := by
  induction h generalizing n with
  | pure h => exact .pure ⟨h, s⟩
  | sample p _ ih => exact .sample p fun r e => ih r e (s r e)
  | query q _ ih => exact .query q fun r e => ih r e (s.2 r e)
  | again pk kref _ ih => exact .again pk kref fun r => ih r (s.2 r trivial)
  | extra q e _ ih => exact .extra q e fun r x => ih r x s

theorem mono {Φ' : α → β → Prop} (h : Echo Φ c c') (hΦ : ∀ a b, Φ a b → Φ' a b) : Echo Φ' c c' := by
  simpa using h.map (Ψ := Φ') (f := id) (f' := id) hΦ
end Echo

namespace Pad
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Hon K St SK α} {c' : Hon K St SK β}

theorem bind (h : Pad Φ c c') {f : α → Hon K St SK γ} {f' : β → Hon K St SK δ}
    (hf : ∀ a b, Φ a b → Pad Ψ (f a) (f' b)) : Pad Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query q _ ih => exact .query q ih
  | extra q e _ ih => exact .extra q e ih

theorem map (h : Pad Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Pad Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem mono {Φ' : α → β → Prop} (h : Pad Φ c c') (hΦ : ∀ a b, Φ a b → Φ' a b) : Pad Φ' c c' := by
  simpa using h.map (Ψ := Φ') (f := id) (f' := id) hΦ

theorem of_bis (h : Bis Φ c c') : Pad Φ c c' := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query q fun r _ => ih r
  | sample p _ ih => exact .sample p fun r _ => ih r

theorem self {P : α → Prop} {w n} (h : SP w Call.fit P c n) : Pad (fun a b => a = b ∧ P a) c c := by
  induction c generalizing n with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q k ih => exact .query q fun r e => ih r (h.2 r e)
  | sample p k ih => exact .sample p fun r e => ih r (h r e)

theorem and {P w n} (h : Pad Φ c c') (s : SP w Call.fit P c' n) : Pad (fun a b => P b ∧ Φ a b) c c' := by
  induction h generalizing n with
  | pure h => exact .pure ⟨s, h⟩
  | sample p _ ih => exact .sample p fun r e => ih r e (s r e)
  | query q _ ih => exact .query q fun r e => ih r e (s.2 r e)
  | extra q e _ ih => exact .extra q e fun r x => ih r x (s.2 r x)

theorem echo (h : Pad Φ c c') : Echo Φ c (aloud c') := by
  induction h with
  | pure h => exact .pure h
  | sample p _ ih => exact .sample p ih
  | query q _ ih => exact .query q ih
  | extra q e _ ih => exact .extra q e ih

theorem tallied (h : Pad Φ c c') (m) : Pad (fun a b => Φ a b.1) c (c'.sim tally m) := by
  induction h generalizing m with
  | pure h => exact .pure h
  | sample p _ ih => exact .sample p fun r e => ih r e _
  | query q _ ih => exact .query q fun r e => ih r e _
  | extra q e _ ih => exact .extra q e fun r e => ih r e _
end Pad

section
variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

theorem lift_right {Φ : α → β → Prop} {p : PMF α} {ι} {μ : PMF ι} {k : ι → PMF β}
    (h : ∀ i ∈ μ.support, Lift Φ 0 p (k i)) : Lift Φ 0 p (μ.bind k) := by
  have := Lift.bind_same (Ψ := Φ) μ (k := fun _ => p) (k' := k) h
  rwa [PMF.bind_const] at this

theorem Echo.lift {Φ : α → β → Prop} {c c'} (h : Echo Φ c c') (hd : Steady T) (O l) :
    Lift (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) 0 ((c.sim (world T hard) l).eval O) ((c'.sim (hush T hard) l).eval O) := by
  induction h generalizing l with
  | pure h => exact .pure ⟨h, rfl⟩
  | sample p _ ih => exact .bind_same _ fun o e => ih o e l
  | query q _ ih =>
    simp only [sim_query, eval_bind, hush]
    exact .bind_same _ fun o e => ih _ (world_fit T hard O q l o e) _
  | again pk kref _ ih =>
    obtain ⟨x, e⟩ := hd O pk kref
    simp only [sim_query, eval_bind, hush, world, scheme, eval_map, e, PMF.pure_map, PMF.pure_bind]
    exact ih _ _
  | extra q s _ ih =>
    rw [sim_query, eval_bind]
    refine lift_right fun o e => ?_
    have : o.2 = l := by
      rcases q with _ | _ | _ | _
      · simp only [hush, world, eval_map, PMF.mem_support_map_iff] at e; obtain ⟨_, -, rfl⟩ := e; rfl
      · simp only [hush, world, eval_map, PMF.mem_support_map_iff] at e; obtain ⟨_, -, rfl⟩ := e; rfl
      · simp only [hush, world] at e; erw [eval_pure, PMF.mem_support_pure_iff] at e; rw [e]
      · exact s.elim
    rw [this]
    exact ih _ (world_fit T hard O q l o e) _

/-- The layer over `g` plays `m`, and `g` is won whenever `m` is. -/
structure Cast.Echoes (C : Cast G RG G' RG') (m : Game G' RG' α) (g : Game G RG α) (K St SK : Type) where
  R : m.σ K St SK → C.ω K St SK → g.σ K St SK → Prop
  init : ∃ s t, m.init = pure s ∧ g.init = pure t ∧ R s C.init t
  step : ∀ q s w t, R s w t → Echo (fun o o' => o.1 = o'.1.1 ∧ R o.2 o'.1.2 o'.2) (m.step q s)
    ((C.step q w).sim (Act.over g) t)
  tick : ∀ n (s : m.σ K St SK), m.tick n s = s
  judge : ∀ a s w t, R s w t → m.judge a s → g.judge a t

theorem Cast.Echoes.play {C : Cast G RG G' RG'} {m : Game G' RG' α} {g : Game G RG α}
    (P : C.Echoes m g T.CK T.St T.SK) (hd : Steady T) {ok} (hM : M.Pointwise ok)
    (A : Adv M Leak G' RG' α) : m.play T hard A true ≤ g.still.play T hard (C.adv T hard A) true := by
  have e : g.still.play T hard (C.adv T hard A) = g.still.play T hard (C.raw T hard A) := Game.play_pruned ..
  rw [e, Game.play_whole, Game.play_whole, ← pr_true_eq, ← pr_true_eq]
  refine (hM.pr_le (ε := 0) fun O _ τ e t₀ => ?_).trans_eq (add_zero _)
  have hF : (M.at O e t₀).Fixed O := Fixed.at e t₀
  rw [run_map', run_map']
  refine Lift.pr_le (Φ := fun x y => x = true → y = true) (Lift.map_iff ((run_lift_of
    (Ψ := fun o o' => o.1 = o'.1 ∧ ∃ w, P.R o.2.1 w o'.2.1) fun t => ?_).mono
    (fun a b ⟨x, w, y⟩ h => x ▸ P.judge _ _ _ _ y h) le_rfl)) fun _ _ h => h
  obtain ⟨s, s', e₁, e₂, r⟩ := P.init
  simp only [Game.whole, e₁, e₂, pure_def, sim_pure, hon_pure, pure_bind']
  generalize ([] : List Leak) = l
  have e₀ : (C.raw T hard A).sim (g.still.replies T hard) (s', l) = Prod.map Prod.fst id <$>
      (A.sim (C.handler T hard) (C.init, l, l.length)).sim (g.still.replies T hard) (s', l) := by
    simp only [Cast.raw, sim_bind, sim_ask, sim_map]; rfl
  rw [e₀, sim_sim, run_map, run_map, run_sim, run_sim]
  simp only [PMF.map_comp]
  refine Lift.map_iff ((Comp.run_lift_zero (fun x y => P.R x.1.1 y.1.1.1 y.1.2.1 ∧ y.1.1.2 = (x.1.2, y.1.2.2.length) ∧
    x.2 = y.2) ?_ A ⟨r, rfl, rfl⟩).mono (fun _ _ x => ⟨x.1, _, x.2.1⟩) le_rfl)
  rintro (q | q | q) ⟨⟨s, L⟩, t⟩ ⟨⟨⟨w, z⟩, s', l⟩, t'⟩ ⟨r, hz, ht⟩ <;> dsimp only at r hz ht <;> subst hz ht
  · simp only [Comp.compose, Cast.handler, Game.replies, sim_map, sim_ask, run_map, run_ask, PMF.map_comp, P.tick]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, r, rfl, rfl⟩
  · simp only [Comp.compose, Cast.handler, sim_map, run_map, PMF.map_comp]
    have a := hF.lift_hon ((P.step q s w s' r).lift T hard hd O L) t
    have b := bis_lift (bis_symm (acts_bis T hard (M := M) g (C.step q w) L s' l)) (M.at O e t₀).step t
    rw [Game.replies, hon_map, run_map, PMF.map_comp]
    refine Lift.map_iff ((a.trans b).mono ?_ (by simp))
    rintro x z ⟨y, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
    exact ⟨h1.trans (congrArg Prod.fst h5).symm, by rw [← h5, ← h7] at h2; exact h2, h3 ▸ h6, h4.trans h8⟩
  · simp only [Comp.compose, Cast.handler, Game.replies, pure_def, sim_pure, map_def, pure_bind', run_pure, PMF.pure_map]
    exact Lift.pure ⟨rfl, r, rfl, rfl⟩
end

/-! ### Rules -/

/-- `c` against the layer's program `p` over the game `g` in state `t`. -/
def Over (g : Game G RG γ) (Φ : α → β → g.σ K St SK → Prop) (c : Hon K St SK α) (p : Acts G RG K St SK β)
    (t : g.σ K St SK) : Prop := Echo (fun a o => Φ a o.1 o.2) c (p.sim (Act.over g) t)

namespace Over
variable {g : Game G RG γ} {Φ : α → β → g.σ K St SK → Prop} {c : Hon K St SK α} {p : Acts G RG K St SK β} {t}
  {α' β' : Type} {Ψ : α' → β' → g.σ K St SK → Prop}

theorem pure {a b} (h : Φ a b t) : Over g Φ (Pure.pure a) (Pure.pure b) t := Echo.pure h
theorem bind (h : Over g Φ c p t) {f f'} (hf : ∀ a b u, Φ a b u → Over g Ψ (f a) (f' b) u) :
    Over g Ψ (c >>= f) (p >>= f') t := by
  unfold Over; rw [sim_bind]; exact Echo.bind h fun a o e => hf a o.1 o.2 e
theorem map (h : Over g Φ c p t) {f f'} (hf : ∀ a b u, Φ a b u → Ψ (f a) (f' b) u) :
    Over g Ψ (f <$> c) (f' <$> p) t := h.bind fun a b u e => pure (hf a b u e)
theorem mono {Φ' : α → β → g.σ K St SK → Prop} (h : Over g Φ c p t) (hf : ∀ a b u, Φ a b u → Φ' a b u) :
    Over g Φ' c p t := Echo.mono h fun a o => hf a o.1 o.2
theorem own {c' : Hon K St SK β} (h : Pad (fun a b => Φ a b t) c c') : Over g Φ c (Acts.own c') t := by
  unfold Over; rw [over_own]; simpa using h.echo.map (f := id) (f' := (·, t)) (Ψ := fun a (o : β × g.σ K St SK) => Φ a o.1 o.2) fun _ _ e => e
theorem game {q} {Φ : α → RG q × ℕ → g.σ K St SK → Prop} (h : Pad (fun a o => ∀ n, Φ a (o.1, n) o.2) c (g.step q t)) :
    Over g Φ c (Acts.game q) t := by
  unfold Over; rw [over_game]
  simpa using (h.tallied 0).echo.map (f := id) (Ψ := fun a (o : (RG q × ℕ) × g.σ K St SK) => Φ a o.1 o.2)
    (f' := fun o => ((o.1.1, o.2), o.1.2)) fun _ o e => e o.2
theorem mapL {f : α' → α} {c : Hon K St SK α'} (h : Over g (fun a => Φ (f a)) c p t) : Over g Φ (f <$> c) p t := by
  simpa using h.map (Ψ := Φ) (f := f) (f' := id) fun _ _ _ e => e
theorem mapR {f : β' → β} {p : Acts G RG K St SK β'} (h : Over g (fun a b => Φ a (f b)) c p t) : Over g Φ c (f <$> p) t := by
  simpa using h.map (Ψ := Φ) (f := id) (f' := f) fun _ _ _ e => e
end Over

/-- A call of the game in pieces. -/
def Via (Φ : α → β → Prop) (c : Hon K St SK α) (p : Hon K St SK γ) (k : γ → Hushed K St SK β) : Prop :=
  ∀ m, Echo Φ c (aloud (p.sim tally m) >>= fun o => k o.1)

theorem Via.bind {ε} {Φ : α → β → Prop} {Ψ : δ → ε → Prop} {c p} (x : Pad Ψ c p) {f : δ → Hon K St SK α}
    {f' : ε → Hon K St SK γ} {k} (y : ∀ a b, Ψ a b → Via Φ (f a) (f' b) k) : Via Φ (c >>= f) (p >>= f') k := fun m => by
  rw [sim_bind, aloud, subst_bind, bind_assoc]
  exact (x.tallied m).echo.bind fun a b z => y a b.1 z b.2

theorem Over.via {g : Game G RG γ} {Φ : α → β → g.σ K St SK → Prop} {c q t} {k : RG q → Acts G RG K St SK β}
    (x : Via (fun a o => Φ a o.1 o.2) c (g.step q t) fun o => (k o.1).sim (Act.over g) o.2) :
    Over g Φ c ((Prod.fst <$> Acts.game q) >>= k) t := by
  rw [Over, bind_map_left, sim_bind, over_game, bind_map_left]
  exact x 0

end Sylvanite.Pw
