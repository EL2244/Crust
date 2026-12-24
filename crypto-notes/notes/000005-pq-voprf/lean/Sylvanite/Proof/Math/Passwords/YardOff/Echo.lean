import Sylvanite.Proof.Math.Passwords.YardOff.Defs
import Sylvanite.Proof.Math.Passwords.Aided.Mid
import Sylvanite.Proof.Math.Passwords.Aided.Aid
/-! From the charged game in the ideal world to the world between, for a layer that may call the host more often than the game that it plays. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

/-- `Slack`, with coins on the right that the left does not draw. -/
inductive Surplus {Q : Type} {R : Q → Type} {N : Model Q R} {α β : Type} (Φ : α → β → Prop) : N.Prog α → N.Prog β → Prop
  | pure {a b} : Φ a b → Surplus Φ (.pure a) (.pure b)
  | query (q : N.E ⊕ Q) {k : SumR N.RE R q → N.Prog α} {k' : SumR N.RE R q → N.Prog β} :
      (∀ r, Surplus Φ (k r) (k' r)) → Surplus Φ (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k : γ → N.Prog α} {k' : γ → N.Prog β} :
      (∀ r ∈ p.support, Surplus Φ (k r) (k' r)) → Surplus Φ (.sample p k) (.sample p k')
  | extra (q) {c} {k' : R q → N.Prog β} : (∀ r, Surplus Φ c (k' r)) → Surplus Φ c (.query (.inr q) k')
  | coin {γ : Type} (p : PMF γ) {c} {k' : γ → N.Prog β} : (∀ r ∈ p.support, Surplus Φ c (k' r)) → Surplus Φ c (.sample p k')

namespace Surplus
variable {Q : Type} {R : Q → Type} {N : Model Q R} {α β γ δ σ τ : Type} {Φ : α → β → Prop} {Ψ : γ → δ → Prop}
  {c : N.Prog α} {c' : N.Prog β}

theorem bind (h : Surplus Φ c c') {f f'} (hf : ∀ a b, Φ a b → Surplus Ψ (f a) (f' b)) : Surplus Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
  | extra q _ ih => exact .extra q ih
  | coin p _ ih => exact .coin p ih

theorem map (h : Surplus Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Surplus Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem self {P : α → Prop} (h : Leaves P c) : Surplus (fun a b => a = b ∧ P a) c c := by
  induction c with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q k ih => exact .query q fun r => ih r (h.2 r trivial)
  | sample p k ih => exact .sample p fun r e => ih r (h r e)

theorem sim {Q' : Type} {R' : Q' → Type} {h : ∀ q : Q', σ → N.Prog (R' q × σ)} {h' : ∀ q, τ → N.Prog (R' q × τ)}
    (I : σ → τ → Prop) (step : ∀ q s t, I s t → Surplus (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp Q' R' α) {s t} (hs : I s t) : Surplus (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q k ih => exact (step q s t hs).bind fun a b e => by rw [e.1]; exact ih _ e.2
  | sample p k ih => exact .sample p fun r _ => ih r hs

theorem lift (h : Surplus Φ c c') {k : ∀ q, σ → PMF (SumR N.RE R q × σ)} {F : ∀ q, R q}
    (hk : ∀ q s, k (.inr q) s = PMF.pure (F q, s)) (t : σ) :
    Lift (fun o o' => Φ o.1 o'.1) 0 (c.run k t) (c'.run k t) := by
  induction h generalizing t with
  | pure h => exact Lift.pure (a := (_, t)) (b := (_, t)) h
  | query q _ ih => exact .bind_same _ fun o _ => ih o.1 o.2
  | sample p _ ih => exact .bind_same _ fun o e => ih o e t
  | extra q _ ih => rw [run_query, hk, PMF.pure_bind]; exact ih _ _
  | coin p _ ih => exact lift_right fun o e => ih o e t

theorem run_le {ok} (p : N.Pointwise ok) {c c' : N.Prog Bool} (h : Surplus (fun x y : Bool => x = true → y = true) c c') :
    N.run c true ≤ N.run c' true := by
  rw [← pr_true_eq, ← pr_true_eq]
  refine (p.pr_le (ε := 0) fun F _ _ e t => ?_).trans_eq (add_zero _)
  exact Lift.pr_le (run_lift_of (M := N.at F e t) (h.lift (F := F) fun _ _ => rfl)) fun _ _ => id
end Surplus

variable {α β γ δ Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} (hard : Stretch → Bytes → Bytes → Bytes)
  (S : Scheme Bytes H Leak) {X : Simulator M W Leak} (ver : Bool)

theorem one_echo {Χ : α → β → _ → Prop} {Ψ : β × HS X → γ → Prop} {T c k c₀ b s μ} (h : Lin Χ T (.query c k) c₀)
    (m : b = true → c.mine) (d : Diag X T s μ) {f : c.Ans × Mid X → W.M.Prog γ}
    (next : ∀ r T' c₁ s' μ', c.flagged b r → Lin Χ T' (k r) c₁ → Diag X T' s' μ' → Latest X c r μ' →
      Surplus Ψ (c₁.sim (hcall hard S X ver) s') (f (r, μ'))) :
    Surplus Ψ (c₀.sim (hcall hard S X ver) s) (midCall hard S X ver b c μ >>= f) := by
  obtain ⟨s₀, l⟩ := μ
  obtain rfl : s₀ = s := d.eq
  cases h with
  | block x h =>
    simp only [sim_query, midCall, bind_map_left]
    refine (Surplus.self (Leaves.map' (P := fun o : _ × HS X => o.2 = s₀) _ fun _ => rfl)).bind ?_
    rintro ⟨r, _⟩ _ ⟨rfl, rfl⟩
    exact next _ _ _ _ _ trivial (h r) d trivial
  | rand n h =>
    simp only [sim_query, midCall, bind_map_left]
    refine (Surplus.self (Leaves.map (T := fun o : Bytes × HS X => o.1.length = n ∧ o.2 = s₀) (SP.coin _)
      fun _ e => ⟨length_bytes e, rfl⟩)).bind ?_
    rintro ⟨r, _⟩ _ ⟨rfl, e, rfl⟩
    exact next _ _ _ _ _ e (h r) d trivial
  | hard x y z h => exact (next (hard x y z) _ _ s₀ (s₀, l) trivial (h _) d trivial :)
  | gen h =>
    obtain rfl : b = false := Bool.eq_false_iff.2 m
    simp only [sim_query, midCall, bind_map_left, Bool.false_eq_true, if_false]
    refine (Surplus.self (gen_ends hard S X ver s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g, e⟩
    have x : r.map (fun o => (T.sks.length, o.2)) = r := by
      rcases r with _ | ⟨_, _⟩
      exacts [rfl, by cases e _ rfl; rw [d.sks]; rfl]
    have := h r
    rw [x] at this
    refine next _ _ _ _ _ trivial this ⟨rfl, by simpa [Tab.addSK, d.sks] using g.1.symm, d.ks.trans g.2.1.symm,
      d.sts.trans g.2.2.symm, fun a j y => (get_snoc y).elim (d.sk a j) fun ⟨v, z⟩ => ?_, d.k, d.st⟩ trivial
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 z
    exact (e o ho).trans (d.sks.symm.trans v.symm)
  | corrupt i h =>
    obtain rfl : b = false := Bool.eq_false_iff.2 m
    cases d.sk _ _ i
    simp only [sim_query, midCall, bind_map_left, Bool.false_eq_true, if_false]
    refine (Surplus.self (corrupt_ends hard S X ver _ s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g⟩
    exact next _ _ _ _ _ trivial (h r) (d.same g) trivial
  | evaluate t q i h =>
    obtain rfl : b = false := Bool.eq_false_iff.2 m
    cases d.sk _ _ i
    simp only [sim_query, midCall, bind_map_left, Bool.false_eq_true, if_false]
    refine (Surplus.self (eval_ends hard S X ver _ _ _ s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g⟩
    exact next _ _ _ _ _ trivial (h r) (d.same g) trivial
  | validate pk q h =>
    simp only [sim_query, midCall, bind_map_left]
    refine (Surplus.self (load_ends hard S X ver _ _ s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g, e, z⟩
    have x : r.map (fun _ => T.ks.length) = r := by
      rcases r with _ | _
      exacts [rfl, by cases e _ rfl; rw [d.ks]; rfl]
    have := h r
    rw [x] at this
    exact next _ _ _ _ _ trivial this ⟨rfl, d.sks.trans g.1.symm, by simpa [Tab.addK, d.ks] using g.2.1.symm,
      d.sts.trans g.2.2.symm, d.sk, fun a j y => (get_snoc y).elim (d.k a j) fun ⟨y, u⟩ =>
        (e a u).trans (d.ks.symm.trans y.symm), d.st⟩ (z _)
  | blind t x i h =>
    cases d.k _ _ i
    simp only [sim_query, midCall, bind_map_left]
    refine (Surplus.self (start_ends hard S X ver _ _ _ s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g, e⟩
    have y : (r.map fun y => (y.1, y.2, b)).map (fun o => (o.1, T.sts.length)) = r := by
      rcases r with _ | ⟨_, _⟩
      exacts [rfl, by cases e _ rfl; rw [d.sts]; rfl]
    have := h (r.map fun y => (y.1, y.2, b))
    rw [y] at this
    refine next _ _ _ _ _ (by simp +contextual [Call.flagged]) this ⟨rfl, d.sks.trans g.1.symm, d.ks.trans g.2.1.symm,
      by simpa [Tab.addSt, d.sts] using g.2.2.symm, d.sk, d.k, fun a j y => (get_snoc y).elim
        (fun y => (d.st a j y).imp_right fun u v => ?_) fun ⟨w, z⟩ => ?_⟩ trivial
    · dsimp only; split
      exacts [.tail _ (u v), u v]
    · rcases r with _ | o <;> cases z
      have : j = s₀.2.2.sessions.length := w.trans d.sts
      exact ⟨(e o rfl).trans this.symm, fun v => by dsimp only at v ⊢; rw [if_pos v, this]; exact .head _⟩
  | finalize q i h =>
    obtain ⟨rfl, u⟩ := d.st _ _ i
    simp only [sim_query, midCall]
    rw [if_neg fun x => x.2 (u (m x.1)), bind_map_left]
    refine (Surplus.self (fin_ends hard S X ver _ _ s₀)).bind ?_
    rintro ⟨r, s'⟩ _ ⟨rfl, g⟩
    have z := d.same g
    refine next _ _ _ _ _ trivial (h r) ⟨rfl, z.sks, z.ks, by simpa [Tab.close] using z.sts, z.sk, z.k,
      fun a j y => z.st a j ?_⟩ trivial
    simp only [Tab.IsSt, Tab.close, List.getElem?_set] at y
    split at y
    · split at y <;> cases y
    · exact y

theorem echoed {Φ : α → γ → Prop} {Ψ : γ → δ → Prop} {Χ : α → β → _ → Prop} {c h} (m : Echo Φ c h) :
    ∀ {l T c₀ s μ}, Fb Ψ h l → Lin Χ T c c₀ → Diag X T s μ →
      Surplus (fun o o' => ∃ a a' T', Χ a o.1 T' ∧ Φ a a' ∧ Ψ a' o'.1 ∧ Diag X T' o.2 o'.2)
        (c₀.sim (hcall hard S X ver) s) (l.sim (lab hard S X ver) μ) := by
  induction m with
  | pure x => intro l T c₀ s μ f y d; cases f; cases y; exact .pure ⟨_, _, _, ‹_›, x, ‹_›, d⟩
  | sample p _ ih =>
    intro l T c₀ s μ f y d
    cases f with | sample _ f => cases y with | sample _ y => exact .sample p fun r e => ih r e (f r e) (y r) d
  | query c _ ih =>
    intro l T c₀ s μ f y d
    cases f with | query b _ x f =>
    exact one_echo hard S ver y x d fun r T' c₁ s' μ' e y d _ => ih r e.fit (f r e) y d
  | again pk kref _ ih =>
    intro l T c₀ s μ f y d
    cases f with | query b _ x f =>
    refine one_echo hard S ver y x d fun r T' c₁ s' μ' e y d z => ?_
    obtain ⟨k, x, f⟩ := (f r e).of_again
    cases z
    dsimp only
    rw [x]
    exact (ih _ (f _) y d :)
  | extra c v _ ih =>
    intro l T c₀ s μ f y d
    cases f with | query b _ x f =>
    rcases c with z | n | ⟨p, q, r⟩ | z
    · exact .extra _ fun r => ih r trivial (f r trivial) y d
    · exact .coin _ fun r e => ih r (length_bytes e) (f r (length_bytes e)) y d
    · exact (ih (hard p q r) trivial (f _ trivial) y d :)
    · exact v.elim

theorem mid_echo : EchoGoal := by
  rintro Leak O G G' α RG RG' M W ok hard S X ver C soft fee mild m g τ P p hτ l ⟨L⟩ ⟨F⟩ A
  obtain ⟨R, li, ls, lt, lj⟩ := l ℕ Tagged ℕ
  let I (x : m.σ ℕ ℕ ℕ × HS X) (y : C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X) : Prop :=
    ∃ s T u, R s x.1 T ∧ P.R s y.1 u ∧ L.E 0 u y.2.1 ∧ F.I y.1 ∧ Diag X T x.2 y.2.2
  unfold hybrid hybProg Cast.mid
  refine Surplus.run_le p ?_
  rw [map_bind, ← lab_theirs]
  have i : Echo (fun s t => P.R s C.init t) m.init (aloud g.init) := by
    obtain ⟨s, t, a, b, r⟩ := P.init
    rw [a, b]; exact .pure r
  refine (echoed hard S ver i (μ := (([], X.init, {}), [])) (Fb.of_sp L.init) li
    ⟨rfl, rfl, rfl, rfl, nofun, nofun, nofun⟩).bind ?_
  rintro x y ⟨s, u, T, a, b, ⟨rfl, c⟩, d⟩
  refine (Surplus.sim I ?_ A ⟨s, T, _, a, b, c, F.init, d⟩).map ?_
  swap
  · rintro x y ⟨e, s, T, u, a, b, c, -, -⟩
    rw [← lj _ _ _ _ a, ← e]
    exact fun j => L.judge _ c (P.judge x.1 _ _ _ b j)
  rintro (q | q | q) ⟨s₀, h⟩ ⟨w, t, h', mine⟩ ⟨s, T, u, a, b, c, i, d⟩ <;> obtain rfl : h' = h := d.eq
  · refine (Surplus.self (sim_same X (.inl q) h'.2)).map ?_
    rintro o _ ⟨rfl, e⟩
    exact ⟨rfl, _, T, _, lt _ _ _ _ a, hτ _ _ _ _ b, L.pay _ (L.charge _ c), i,
      d.same ⟨congrArg _ e.1, congrArg _ e.2.1, congrArg _ e.2.2⟩⟩
  · dsimp only [hybStep]
    rw [mid_lab, Functor.map_map]
    refine (echoed hard S ver (P.step q _ w _ (hτ (fee q) _ _ _ b)) (paying L F q w i c) (ls q _ _ T a) d).map ?_
    rintro x y ⟨z, z', T', ⟨e₁, a⟩, ⟨e₂, b⟩, ⟨e₃, i, c⟩, d⟩
    exact ⟨e₁.symm.trans (e₂.trans (congrArg Prod.fst e₃)), _, T', _, a, e₃ ▸ b, c, e₃ ▸ i, d⟩
  · exact .pure ⟨rfl, s, T, u, a, b, c, i, d⟩

/-- The charged game in the ideal world is won no more often than the game under the layer, with the shadow. -/
theorem echo_le {G G' RG RG' ok} {hard} {S : Scheme Bytes H Leak} {X : Simulator M W Leak} {ver} (Z : Shadow hard S X ver)
    {C : Cast G RG G' RG'} {soft fee mild junk} {m : Game G' RG' α} {g : Game G RG α}
    {τ : ∀ {K St SK}, ℕ → m.σ K St SK → m.σ K St SK} (P : C.Echoes m g ℕ Tagged ℕ) (p : W.M.Pointwise ok)
    (tick : ∀ n s w t, P.R s w t → P.R (τ n s) w (g.tick n t)) (many : (m.charged τ fee).Linear) (one : g.Linear)
    (lag : g.Lag mild fun x y => x → y) (fair : C.Fair soft fee mild) (idle : g.Junk junk) (A) :
    hybrid hard S X ver (m.charged τ fee) A true ≤ hybrid hard S Z.Y ver g (C.helped hard soft fee junk A) true := by
  have := mid_eq_aided hard S X ver Z C soft fee g id junk p one ⟨idle⟩ A
  rw [id_map] at this
  exact this ▸ mid_echo hard S X ver C soft fee mild m g τ P p tick many ⟨lag⟩ ⟨fair⟩ A

end Sylvanite.Pw
