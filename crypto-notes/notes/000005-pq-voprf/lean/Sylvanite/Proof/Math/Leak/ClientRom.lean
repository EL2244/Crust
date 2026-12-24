import Sylvanite.Proof.Math.Leak.ClientNear
import Sylvanite.Proof.Math.Final.Via
import Sylvanite.Proof.Math.Final.SimTyped
/-! Closeness in the classical random-oracle model. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy Bridge
open Sylvanite.Comp hiding pure bind

section
variable {Q : Type} {R : Q → Type}

/-- From every table of at most `TL` entries, before every test of at most `TK` queries. -/
noncomputable def Near.rom (Q : Type) (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] : Near Q R where
  rel {α} δ TL TK c c' := ∀ L : Log Q R, L.length ≤ TL → ∀ D : α → Comp Q R Bool,
    (∀ a, (D a).QBound TK) → Close δ (((c >>= D).run (ro (unif R)) L).map Prod.fst)
      (((c' >>= D).run (ro (unif R)) L).map Prod.fst)
  ofRC h L _ D _ := by simpa using ((h.bind (δ := 0) fun a => RC.refl (D a)) _ _ L).map Prod.fst
  trans h h' L hL D hD := (h L hL D hD).trans (h' L hL D hD)
  mono h e a b L hL D hD := (h L (hL.trans a) D fun x => (hD x).mono b).mono e
  left h hf L hL D hD := by
    rw [bind_assoc', bind_assoc']; exact h L hL _ fun a => (hf a).bind hD
  right ha h L hL D hD := by
    rw [bind_assoc', bind_assoc', run_bind, run_bind, PMF.map_bind, PMF.map_bind]
    refine Close.bind_left fun o ho => h o.1 o.2 ?_ D hD
    obtain ⟨E, e, hE⟩ := Comp.run_ro_log ha ho
    rw [e, List.length_append]; omega

/-- A hybrid argument over the calls of an adversary whose other queries are answered by `k`. -/
theorem Near.hybrid {𝒩 : Near Q R} {X G σ α : Type} {RX : X → Type} {RG : G → Type}
    {k : ∀ x, σ → Comp Q R (RX x × σ)} {h h' : ∀ g, σ → Comp Q R (RG g × σ)} {δ : ℝ≥0∞}
    {v : X → ℕ} {w wS : G → ℕ} {B : ℕ} (hk : ∀ x s, (k x s).QBound (v x))
    (hh : ∀ g s, (h g s).QBound (w g)) (hh' : ∀ g s, (h' g s).QBound (w g))
    (e : ∀ g s, 𝒩.rel (wS g * δ) B B (h g s) (h' g s))
    {a a' : ∀ q : X ⊕ G, σ → Comp Q R (SumR RX RG q × σ)}
    (al : ∀ x, a (.inl x) = k x) (al' : ∀ x, a' (.inl x) = k x)
    (ar : ∀ g, a (.inr g) = h g) (ar' : ∀ g, a' (.inr g) = h' g)
    (A : Comp (X ⊕ G) (SumR RX RG) α) : ∀ n m TL s, A.Cost (Sum.elim v w) n →
      A.Cost (Sum.elim (fun _ => 0) wS) m → TL + n ≤ B →
      𝒩.rel (m * δ) TL 0 (A.sim a s) (A.sim a' s) := by
  have ca : ∀ q s, (a q s).QBound (Sum.elim v w q) := by
    rintro (x | g) s
    · rw [al]; exact hk x s
    · rw [ar]; exact hh g s
  induction A with
  | pure x => intros; exact Near.of_eq rfl
  | sample p f ih =>
    intro n m TL s h1 h2 h3
    exact 𝒩.right (a := coin p) (m := 0) (.coin _ _) fun b =>
      ih b n m _ s (h1.of_sample b) (h2.of_sample b) h3
  | query q f ih =>
    intro n m TL s h1 h2 h3
    obtain ⟨h1a, h1⟩ := h1.of_query
    obtain ⟨h2a, h2⟩ := h2.of_query
    rw [sim_query, sim_query]
    rcases q with x | g
    · rw [al, al']
      simp only [Sum.elim_inl] at h1a h1 h2
      exact 𝒩.right (hk x s) fun o => ih o.1 _ m _ o.2 (h1 _) (h2 _) (by omega)
    · rw [ar, ar']
      simp only [Sum.elim_inr] at h1a h1 h2a h2
      refine 𝒩.mono (𝒩.trans (𝒩.left (m := n - w g) (TK := 0)
        (𝒩.mono (e g s) le_rfl (TL' := TL) (by omega) (by omega))
        fun o => Cost.sim ca (h1 _) _) (𝒩.right (hh' g s) fun o =>
          ih o.1 _ _ _ o.2 (h1 _) (h2 _) (by omega))) (le_of_eq ?_) le_rfl le_rfl
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' h2a]
end

section
variable {S : Suite} {Z : Seeding S} {α : Type}

variable (Z) in
/-- The tables of all typed oracles but that of the client's proofs. -/
abbrev Others := Log S.HQ S.HR × S.pk.L × Log Z.XQ Z.XR

noncomputable def downZ : ∀ q : Z.Q, Others Z → Comp S.cl.Q S.cl.R (Z.R q × Others Z)
  | .inl (.inl q), u => (fun o => (o.1, o.2, u.2)) <$> coin (ro (unif S.HR) q u.1)
  | .inl (.inr (.inl q)), u => (·, u) <$> ask q
  | .inl (.inr (.inr q)), u => (fun o => (o.1, u.1, o.2, u.2.2)) <$> coin (S.pk.ro q u.2.1)
  | .inr q, u => (fun o => (o.1, u.1, u.2.1, o.2)) <$> coin (ro (unif Z.XR) q u.2.2)

theorem cost_downZ (q : Z.Q) (u) : (downZ q u).QBound 1 := by
  rcases q with (q | q | q) | q
  exacts [(Cost.coin _ _).map _, (Cost.ask _).map _, (Cost.coin _ _).map _, (Cost.coin _ _).map _]

theorem run_downZ (c : Z.M α) : ((c.sim downZ ([], [], [])).run S.cl.ro []).map (·.1.1) =
    (c.run Z.rom Z.noLogs).map Prod.fst := by
  rw [run_sim, ← run_map_state' (h := Z.rom) (h' := compose downZ S.cl.ro)
    (fun x => ((x.1.1, x.1.2.2, x.2), x.1.2.1)) _ c Z.noLogs, PMF.map_comp, PMF.map_comp]; · rfl
  rintro ((q | q | q) | q) ⟨⟨a, b, p⟩, x⟩ <;>
    simp [Seeding.rom, Suite.rom, sumH, compose, downZ, PMF.map_comp, Function.comp_def]

variable (β : Bridge Bytes Block Z.Q Z.R)

noncomputable def downT (q : Bytes ⊕ Z.Q) (t : β.Tab × Others Z) :
    Comp S.cl.Q S.cl.R (SumR (RB Bytes Block) Z.R q × (β.Tab × Others Z)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (β.raise q t.1).sim downZ t.2

theorem cost_downT (q t) : (downT β q t).QBound 1 := by
  refine Cost.map (Cost.sim (w := fun _ => 1) cost_downZ ?_ _) _
  rcases q with b | q
  · simp only [Bridge.raise]
    split
    · exact .query' (fun _ => .sample _ _ 0 fun _ => .pure _ _) le_rfl
    · exact .sample _ _ _ fun _ => .pure _ _
  · exact .query' (fun _ => .pure _ 0) le_rfl

theorem own_downT (c : Comp S.cl.Q S.cl.R α) (t) :
    (liftR (Z.lift (liftCl c))).sim (downT β) t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem romT_down (c : (romT β).Prog α) : (romT β).run c =
    (((flat β c).sim (downT β) (([], []), [], [], [])).run S.cl.ro []).map (·.1.1) := by
  rw [romT_typed, ← run_downZ, sim_map, sim_sim, run_map, run_map, PMF.map_comp, PMF.map_comp]
  rfl

variable {G σ : Type} {RG : G → Type}

/-- The calls of an adversary, answered over the client's oracle. -/
noncomputable def served (h : ∀ g, σ → Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) (RG g × σ)) :
    ∀ q : (Empty ⊕ (Bytes ⊕ Z.Q)) ⊕ G, σ × β.Tab × Others Z → Comp S.cl.Q S.cl.R
      (SumR (SumR Empty.elim (SumR (RB Bytes Block) Z.R)) RG q × σ × β.Tab × Others Z)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (fun o => (o.1, s.1, o.2)) <$> downT β q s.2
  | .inr g, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (h g s.1).sim (downT β) s.2

theorem serve_down (h) (A : (romT β).Adv G RG α) (s : σ) (t) :
    (flat β (Model.serve h A s)).sim (downT β) t =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> A.sim (served β h) (s, t) := by
  induction A generalizing s t with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s t)
  | query q k ih =>
    simp only [Model.serve] at ih
    rcases q with (e | q) | g
    · exact e.elim
    · simp only [Model.serve, sim_query, flat_bind, sim_bind, bind_map_left, ih]
      refine Eq.trans (congrArg (· >>= _) (sim_ask (h := downT β) q t)) (Eq.symm ?_)
      erw [sim_query, show served β h (.inl (.inr q)) (s, t) =
        (fun o => (o.1, s, o.2)) <$> downT β q t from rfl, _root_.map_bind, bind_map_left]
    · simp only [Model.serve, sim_query, flat_bind, flat_hon, sim_bind, ih]
      erw [sim_query, served, _root_.map_bind, bind_map_left]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The classical model, seen from the oracle of the client's proofs. -/
noncomputable def Focus.rom (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) :
    Focus (romT β) (Near.rom N.cl.Q N.cl.R) where
  τ := β.Tab × Others (C.seeding N)
  down := downT β
  cost := cost_downT β
  own := own_downT β
  close {G σ α RG h h' δ w wS B} hh hh' e A qH n m hH hn hm hB s := by
    have c (h : ∀ g, σ → Comp (TQ C N) (TR C N) (RG g × σ)) (hh : ∀ g s, (h g s).QBound (w g)) g s :
        (served β h (.inr g) s).QBound (w g) := Cost.map (Cost.sim (cost_downT β) (hh g _) _) _
    have := Near.hybrid (𝒩 := Near.rom N.cl.Q N.cl.R) (k := fun x => served β h (.inl x))
      (v := Sum.elim (romT β).cost fun _ => 1) (δ := δ) (wS := wS) (B := B)
      (by rintro (x | q) s; exacts [x.elim, (cost_downT β q _).map _]) (c h hh) (c h' hh')
      (fun g s => Near.map (e g s.1 s.2) _) (a := served β h) (a' := served β h')
      (fun _ => rfl) (by rintro (x | q); exacts [x.elim, rfl]) (fun _ => rfl) (fun _ => rfl)
      A (qH + n) m 0 (s, ([], []), [], [], [])
      ((Cost.add hH hn).mono_weight (by rintro (q | q); exacts [le_rfl, (zero_add _).ge])) hm (by omega)
    rw [romT_down, romT_down, serve_down, serve_down]
    refine Suite.close_of_decide fun f => ?_
    have := this [] le_rfl (fun o => pure (f (o.1, o.2.1))) fun _ => .pure _ _
    simp only [bind_pure_comp, run_map, PMF.map_comp, Function.comp_def] at this ⊢
    exact this

/-- One attempt: real against simulated, and simulated against dummy. -/
theorem attemptNear_rom {S : Suite} {X : S.cl.Sim} {Good cp cvk δ εpk ε₁ ε₂ εx εT}
    (H : S.ClientHyp X Good cp cvk δ εpk ε₁ ε₂ εx εT) :
    AttemptNear S Good (Near.rom S.cl.Q S.cl.R) fun T => 2 * (δ T + ε₂) + ε₁ := by
  intro T ck tag inputs h x w hw hg hh hx L hL D hD
  have a := attempt_close H.zk H.view H.short hw hg hh hx tag inputs L hL D hD
  have b := Dummy.attempt_close (ck := ck) H.zk H.short hh tag L hL
    (fun o => coin S.Dsel >>= fun sel => D (o.map fun r =>
      (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel)))
    fun o => .sample _ _ _ fun _ => hD _
  simp only [coin_bind, run_sample, PMF.map_bind] at b
  refine (a.trans ?_).mono (le_of_eq (by ring : δ T + ε₁ + ε₂ + (δ T + ε₂) = _))
  simp only [bind_assoc', pure_bind']
  exact b.symm

end Sylvanite.Leak
