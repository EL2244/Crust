import SeedEngine.Setup.Proof.Hedged
/-! The coupling with uniform salts and coins, and the two claims. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask)
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Hedge

variable {G : Setting} {W : G.Wiring} {α : Type}

section Wired
variable (k : G.H → W.κ.EK × W.κ.DK)
/-- A table of pair keys, beside the empty state. -/
abbrev Low (G : Setting) := (Tab fun _ : G.Pairing Key => G.K) × Env.closed.σ
/-- The KEM with fresh coins and the hash for pair keys. -/
def outer : (q : Outer W) → Low G → PMF (q.Ans × Low G) :=
  under (fun q s => lawWith Env.closed.answer (Net.live Slot.host k q) s) (keeps fun _ => unif G.K)
/-- The honest parties over them. -/
abbrev lower := under (outer k) underBytes
/-- The layer over these. -/
abbrev upper := under (lower k) (layer (onBytes fun j => (k j).1))

theorem outer_link (x : G.Slot) (T : Low G) : outer k (.inl (.link x)) T = (W.κ.encaps (k x.host).1).map (·, T) := by
  rw [outer, under_keeps_inl (s := T.2) (T := T.1), Net.live, lawWith_sample, PMF.map_comp]; rfl
theorem outer_open (j c) (T : Low G) : outer k (.inl (.open j c)) T = .pure (W.κ.decaps (k j).2 c, T) := by
  rw [outer, under_keeps_inl (s := T.2) (T := T.1), Net.live, lawWith_pure, PMF.pure_map]
theorem outer_hash (z) (T : Low G) : outer k (.inr z) T = (ro (fun _ => unif G.K) z T.1).map fun r => (r.1, r.2, T.2) :=
  under_keeps_inr (s := T.2) (T := T.1) ..

theorem lower_ask (c : G.Call G.K) (s T) : lawWith (lower k) (.ask (.inl c) .ret) (s, T) =
    (lawWith (outer k) ((honest c s).via fun y : G.K × G.Plain => pure (W.F y.1 y.2.label)) T).map fun r => (r.1.1, r.1.2, r.2) :=
  lawWith_call ..
theorem upper_idle {m i τ t s T} (a : ¬ Acts s (.inl (.start m i τ))) : upper k (.inl (.start m i τ)) (t, s, T) = .pure (none, t, s, T) := by
  simp only [upper, under, layer, onBytes, lawWith_map]
  erw [lower_ask, honest_idle a]
  simp only [via_pure, lawWith_pure, PMF.pure_map, refusal]
theorem upper_start {m i τ t s T} (a : Acts s (.inl (.start m i τ))) : upper k (.inl (.start m i τ)) (t, s, T) =
    (unif G.Dg).map fun x => (some x, t, update s m (.salted i τ x), T) := by
  simp only [upper, under, layer, onBytes, lawWith_map]
  erw [lower_ask, honest_start a.1 a.2.1 a.2.2]
  simp only [via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl
theorem upper_mute {m x t s T} (a : ¬ Acts s (.inl (.name m x))) : upper k (.inl (.name m x)) (t, s, T) = .pure (none, t, s, T) := by
  simp only [upper, under, layer, onBytes, lawWith_seq]
  erw [lower_ask, honest_idle a]
  simp only [via_pure, lawWith_pure, PMF.pure_map, refusal, PMF.pure_bind]
theorem upper_name {m salts i τ t s T} (e : s m = .salted i τ (salts i)) : upper k (.inl (.name m salts)) (t, s, T) =
    (eachOf fun l => if l ∈ (G.holders τ).erase i then
      (W.κ.encaps (if l ∈ G.corrupt then W.ek τ l else (k l).1)).map some else pure none).map fun out =>
      (some (⟨i, τ, G.hashName (naming τ salts)⟩, fun l => (out l).map Prod.fst),
        update t m (some (⟨i, τ, G.hashName (naming τ salts)⟩, fun l => (out l).map Prod.snd)),
        update s m (.named i (naming τ salts)), T) := by
  simp only [upper, under, layer, onBytes, lawWith_seq]
  erw [lower_ask]
  simp only [honest, steps_name e, via_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith_seq]
  rw [lawWith_draws (μ := fun l => if l ∈ (G.holders τ).erase i then
      (W.κ.encaps (if l ∈ G.corrupt then W.ek τ l else (k l).1)).map some else pure none) fun l => ?_]
  · simp only [PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]; rfl
  · split_ifs with a b
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · rw [lawWith_map, show Prog.ask (R := Two Call.Ans Outer.Ans) (.inr (.inl (.link (m, ⟨l, b⟩)))) .ret = call _ from rfl, lawWith_call]
      simp only [lower, under, underBytes, lawWith, outer_link, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map,
        PMF.map_comp]
      rfl
    · exact (PMF.pure_map (·, (update s m (Run.named i (naming τ salts)), T)) none).symm

theorem wired_eq (A : Network W Prop) : wired A = (mean (eachOf fun _ : G.H => W.κ.keygen) fun k => mean Env.closed.start fun e =>
    mean (lawWith (upper k) A (fun _ => none, blank G _, fun _ => none, e)) fun r => ind r.1).toReal := by
  rw [wired, Env.Pr, GyreHelped.Links.Kem.law_sample]
  refine congrArg _ (mean_congr _ fun k _ => ?_)
  refine (congrArg (fun h => Env.closed.law (Prog.via h _) True) (show _ = Net.live Slot.host k from
    funext fun q => by cases q <;> rfl)).trans ?_
  rw [Env.law_true]
  refine mean_congr _ fun e _ => ?_
  rw [lawWith_via, client, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  rfl
end Wired

variable (D : Hedging W) (d : G.H → D.Seed) (u : G.Id → D.Fresh)

/-- The state of the game with uniform salts and coins. -/
abbrev Plain := Tab (Derive.Ans D) × G.Kept Key × G.State G.K × Low G
/-- That game. -/
abbrev even : (c : Cl D) → Plain D → PMF (An D c × Plain D) := under (upper (keys D d)) (keeps (Derive.law D))
/-- A call has held the bytes of a run. -/
def Hit (v : Plain D) : Prop := ∃ m z, v.1 z ≠ none ∧ fresh D z = u m
/-- Both games agree. -/
structure Same (w : St D × Tab (Both D)) (v : Plain D) : Prop where
  kept : w.1.2.1 = v.2.1
  state : w.1.2.2 = v.2.2.1
  pairs : ∀ z, w.2 (.inl z) = v.2.2.2.1 z
  unused : ∀ m, v.2.2.1 m = .unused → ∀ z, fresh D z = u m → w.2 (.inr z) = none
  salted : ∀ m i τ a, v.2.2.1 m = .salted i τ a → w.1.1 m = some (u m) ∧ ∀ y, y.2.1 = u m → w.2 (.inr (.inr y)) = none
  other : ∀ z, (∀ m, fresh D z ≠ u m) → w.2 (.inr z) = v.1 z

theorem ro_pair {Z Z' : Type} {V : Z → Type} (f : Z' → Z) (ν : (z : Z) → PMF (V z)) (T : Tab V) (T' : Tab fun z => V (f z)) (x : Z')
    (e : T (f x) = T' x) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = update T (f x) (some r.1) ∧ r'.2 = update T' x (some r.1)) 1 0
      (ro ν (f x) T) (ro (V := fun z => V (f z)) (fun z => ν (f z)) x T') := by
  cases c : T' x with
  | some v =>
    rw [ro_some _ c, ro_some _ (e.trans c)]
    exact .pure ⟨rfl, by rw [← e.trans c, update_eq_self], by rw [← c, update_eq_self]⟩
  | none =>
    rw [ro_none _ c, ro_none _ (e.trans c)]
    exact .map ((Coupled.refl _).mono (fun _ _ k => k ▸ ⟨rfl, rfl, rfl⟩) le_rfl le_rfl)

theorem route_run (p : Prog (Outer W) Outer.Ans α) (T : Tab (Both D)) (L : Low G) (h : ∀ z, T (.inl z) = L.1 z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, r.2 (.inl z) = r'.2.1 z) ∧ ∀ z, r.2 (.inr z) = T (.inr z)) 1 0
      (lawWith (ro (both D)) (p.via (route D d)) T) (lawWith (outer (keys D d)) p L) := by
  rw [lawWith_via]
  refine Marking.run_rel (Inv := fun (T' : Tab (Both D)) (L' : Low G) => (∀ z, T' (.inl z) = L'.1 z) ∧ ∀ z, T' (.inr z) = T (.inr z)) ?_ p ⟨h, fun _ => rfl⟩
  rintro ((x | ⟨j, c⟩) | z) T' L' i
  · rw [outer_link, route, lawWith_sample]
    exact .map ((Coupled.refl _).mono (fun _ _ k => ⟨k, i⟩) le_rfl le_rfl)
  · rw [outer_open]; exact .pure ⟨rfl, i⟩
  · rw [outer_hash, route, show Prog.ask (R := Both D) (.inl z) .ret = call _ from rfl, lawWith_call, ← PMF.map_id (ro (both D) _ _)]
    refine .map ((ro_pair Sum.inl (both D) T' L'.1 z (i.1 z)).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨a, b, c⟩
    refine ⟨a, fun y => ?_, fun y => ?_⟩ <;> dsimp only [id]
    · rw [b, c]
      by_cases e : y = z
      · subst e; rw [update_self, update_self]
      · rw [update_of_ne e, update_of_ne (Sum.inl_injective.ne e), i.1]
    · rw [b, update_of_ne Sum.inr_ne_inl, i.2]

variable {u}
theorem step (inj : Injective u) (c : Cl D) (w v) (i : Same D u w v) :
    Coupled (fun r r' => Hit D u r'.2 ∨ r.1 = r'.1 ∧ Same D u r.2 r'.2) 1 0 (under (ro (both D)) (ahead D d u) c w) (even D d c v) := by
  obtain ⟨⟨f, t, s⟩, T⟩ := w
  obtain ⟨T₂, t', s', L⟩ := v
  obtain ⟨e₁, e₂, i0, i1, i2, i3⟩ := i
  dsimp only at e₁ e₂ i0 i1 i2 i3
  subst e₁ e₂
  rcases c with c | z
  · rw [even, under_keeps_inl]
    rcases late_or c with l | ⟨m, j, τ, rfl⟩ | ⟨m, x, rfl⟩
    · have b := lawWith_leaves (h := outer (keys D d)) (core_back D d l t s) L
      simp only [under, ahead_late D d l, hedging_late D d l, lawWith_map, PMF.map_comp]
      have e : (lawWith (lower (keys D d)) (layer (onBytes fun j => (keys D d j).1) c t) (s, L)) =
          (lawWith (outer (keys D d)) (core D d c t s) L).map fun r => (r.1.1, r.1.2, r.2) := ext_mean fun φ => by
        rw [mean_map, mean_lawWith_serve]
      rw [e, PMF.map_comp]
      refine Coupled.map fun F F' h1 hF => ?_
      refine (route_run D d (core D d c t s) T L i0 F (fun r' => if Back s r'.1.2 then F' r' else 1) h1 fun r r' k => ?_).trans_eq ?_
      · split_ifs with q
        · refine hF r r' (.inr ⟨congrArg (·.1.1) k.1, congrArg (·.1.2) k.1, congrArg (·.2) k.1, k.2.1, fun m e z hz => ?_,
            fun m j τ a e => ?_, fun z hz => (k.2.2 z).trans (i3 z hz)⟩)
          · exact (k.2.2 z).trans (i1 m ((q m).1 e) z hz)
          · exact (i2 m j τ a ((q m).2 _ _ _ e)).imp_right fun g y hy => (k.2.2 _).trans (g y hy)
        · exact h1 r
      · rw [mean_congr _ fun r hr => if_pos (b r hr)]
    · by_cases a : Acts s (.inl (.start m j τ))
      · simp only [under, ahead, if_pos a, upper_start _ a, begin, lawWith, ro_none _ (i1 m a.1 (.inl (u m)) rfl), PMF.bind_map,
          PMF.map_bind, comp_def, lawWith_pure, PMF.pure_map, PMF.map_comp]
        refine Coupled.map (p := unif G.Dg) (p' := unif G.Dg) ((Coupled.refl _).mono ?_ le_rfl le_rfl)
        rintro a' _ rfl
        have off {z n} (e : fresh D z = u n) (ne : n ≠ m) : (.inr z : G.Pairing Key ⊕ Derive D) ≠ .inr (.inl (u m)) := fun k => by
          cases k; exact ne (inj e).symm
        refine .inr ⟨rfl, rfl, rfl, fun z => (update_of_ne Sum.inl_ne_inr ..).trans (i0 z), fun n e z hz => ?_, fun n j' τ' b e => ?_,
          fun z hz => (update_of_ne (fun k => by cases k; exact hz m rfl) ..).trans (i3 z hz)⟩ <;> dsimp only at e ⊢
        · have ne : n ≠ m := fun k => by rw [k, update_self] at e; cases e
          rw [update_of_ne ne] at e
          exact (update_of_ne (off hz ne) ..).trans (i1 n e z hz)
        · by_cases k : n = m
          · subst k
            exact ⟨update_self .., fun y hy => (update_of_ne (by simp) ..).trans (i1 n a.1 (.inr y) hy)⟩
          · rw [update_of_ne k] at e
            exact ⟨(update_of_ne k ..).trans (i2 n j' τ' b e).1, fun y hy => (update_of_ne (by simp) ..).trans ((i2 n j' τ' b e).2 y hy)⟩
      · simp only [under, ahead, if_neg a, upper_idle _ a, lawWith_pure, PMF.pure_map]
        exact .pure (.inr ⟨rfl, rfl, rfl, i0, i1, i2, i3⟩)
    · have ah : ahead D d u (.inl (.inl (.name m x))) (f, t, s) = hedging D d (.inl (.inl (.name m x))) (f, t, s) := rfl
      by_cases a : Acts s (.inl (.name m x))
      · obtain ⟨j, τ, e⟩ := a
        obtain ⟨g1, g2⟩ := i2 m _ _ _ e
        simp only [under, ah, hedging_name D d (w := (f, t, s)) e g1, upper_name _ e, lawWith_map, PMF.map_comp]
        have enc : (fun l => if l ∈ (G.holders τ).erase j then
            (W.κ.encaps (if l ∈ G.corrupt then W.ek τ l else (keys D d l).1)).map some else pure none) =
            fun l => if l ∈ (G.holders τ).erase j then (unif D.Coins).map fun c => some (D.enc (toward D d τ l) c) else pure none := by
          funext l; rw [D.encaps, PMF.map_comp]; rfl
        rw [enc]
        refine .map ((fresh_loop (both D) (· ∈ (G.holders τ).erase j)
          (fun l => .inr (.inr (d j, u m, G.hashName (naming τ x), j, l))) (fun _ _ k => by simpa using k)
          (fun l c => some (D.enc (toward D d τ l) c)) none fun l => g2 _ rfl).mono ?_ le_rfl le_rfl)
        rintro r out ⟨rfl, k⟩
        have off {z} (ne : fresh D z ≠ u m) : r.2 (.inr z) = T (.inr z) := k _ fun l c => by cases c; exact ne rfl
        refine .inr ⟨rfl, rfl, rfl, fun z => (k _ fun _ => Sum.inl_ne_inr).trans (i0 z), fun n e' z hz => ?_, fun n j' τ' a e' => ?_,
          fun z hz => (off (hz m)).trans (i3 z hz)⟩ <;> dsimp only [comp_def] at e' ⊢
        all_goals
          have ne : n ≠ m := fun k => by rw [k, update_self] at e'; cases e'
          rw [update_of_ne ne] at e'
        · exact (off fun c => ne (inj (hz.symm.trans c))).trans (i1 n e' z hz)
        · rw [update_of_ne ne]
          exact (i2 n j' τ' a e').imp_right fun g y hy => (off (z := .inr y) fun c => ne (inj (hy.symm.trans c))).trans (g y hy)
      · simp only [under, ah, hedging_idle D d (w := (f, t, s)) a, upper_mute _ a, lawWith_pure, PMF.pure_map]
        exact .pure (.inr ⟨rfl, rfl, rfl, i0, i1, i2, i3⟩)
  · rw [even, under_keeps_inr]
    by_cases hit : ∃ m, fresh D z = u m
    · refine .of_forall _ fun b hb _ => .inl ?_
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      obtain ⟨m, e⟩ := hit
      exact ⟨m, z, by dsimp only; rw [(mem_ro _ hy).1, update_self]; simp, e⟩
    · push Not at hit
      have a : under (ro (both D)) (ahead D d u) (.inr z) ((f, t, s), T) =
          (ro (both D) (.inr z) T).map fun r => (r.1, (f, t, s), r.2) := by
        simp only [under, ahead, hedging, lawWith, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
      rw [a]
      refine .map ((ro_pair Sum.inr (both D) T T₂ z (i3 z hit)).mono ?_ le_rfl le_rfl)
      rintro r r' ⟨a, b, c⟩
      have off {y n} (e : fresh D y = u n) : r.2 (.inr y) = T (.inr y) := by
        rw [b, update_of_ne fun k => by cases k; exact hit n e]
      refine .inr ⟨a, rfl, rfl, fun y => ?_, fun n e y hy => (off hy).trans (i1 n e y hy),
        fun n j τ x e => (i2 n j τ x e).imp_right fun g y hy => (off (y := .inr y) hy).trans (g y hy), fun y hy => ?_⟩ <;> dsimp only
      · rw [b, update_of_ne Sum.inl_ne_inr, i0]
      · rw [b, c]
        by_cases e : y = z
        · subst e; rw [update_self, update_self]
        · rw [update_of_ne e, update_of_ne (Sum.inr_injective.ne e), i3 y hy]

theorem even_grows (c : Cl D) (v) : ∀ r ∈ (even D d c v).support,
    (∀ z, v.1 z ≠ none → r.2.1 z ≠ none) ∧ Tab.size r.2.1 ≤ Tab.size v.1 + (1 * c.isRight.toNat : ℕ) := by
  obtain ⟨T, v⟩ := v
  intro r hr
  rcases c with c | z
  · rw [even, under_keeps_inl] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨fun _ => id, le_self_add⟩
  · rw [even, under_keeps_inr] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun x hx => ?_, ro_size _ hy⟩
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 hx
    dsimp only; rw [ro_grows _ hy x a e]; simp

/-- For fixed seeds. -/
theorem seeds_le (A : Caller D Prop) {q : ℕ} (hA : A.Calls Sum.isRight q) (e : Env.closed.σ) :
    mean (lawWith (under (ro (both D)) (hedging D d)) A ((fun _ => none, fun _ => none, blank G _), fun _ => none)) (fun r => ind r.1) ≤
      mean (lawWith (upper (keys D d)) (unhedged D A) (fun _ => none, blank G _, fun _ => none, e)) (fun r => ind r.1) +
        ((q + Fintype.card G.Id) * Fintype.card G.Id : ℕ) * (Fintype.card D.Fresh : ℝ≥0∞)⁻¹ := by
  rw [hedging_ahead, unhedged, aside, mean_lawWith_map, mean_lawWith_serve]
  refine (mean_mono _ (g' := fun u => mean (lawWith (even D d) A (fun _ => none, fun _ => none, blank G _, fun _ => none, e))
    fun r => ind r.1 + ind ((∃ m, u m ∈ fresh D '' Tab.dom r.2.1) ∨ ¬ Injective u)) fun u _ => ?_).trans ?_
  · by_cases inj : Injective u
    · refine (run_until (Bad := Hit D u) (E := fun a _ => a) (E' := fun a _ => a)
        (fun c v ⟨m, z, a, b⟩ r hr => ⟨m, z, (even_grows D d c v r hr).1 z a, b⟩) (step D d inj) A (fun _ _ _ _ => id)
        ⟨rfl, rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩).trans (mean_mono _ fun r _ =>
          (ind_or_le ..).trans (add_le_add le_rfl (ind_mono fun ⟨m, z, a, b⟩ => .inl ⟨m, z, a, b⟩)))
    · exact (mean_ind_le_one ..).trans (le_mean _ fun r _ => (ind_pos (.inr inj)).ge.trans le_add_self)
  · rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    rw [mean_add, mean_const]
    refine add_le_add le_rfl (values_rare _ ((Set.encard_image_le ..).trans ?_))
    have := lawWith_grows (μ := fun v : Plain D => Tab.size v.1) (fun c v r hr => (even_grows D d c v r hr).2) hA.law _ r hr
    simpa [Tab.size, Tab.dom] using this

theorem keygen_all (φ) : mean (eachOf fun _ : G.H => W.κ.keygen) φ = mean (unif (G.H → D.Seed)) fun d => φ (keys D d) := by
  have k (n : ℕ) : (each n fun _ => W.κ.keygen) = (unif (Fin n → D.Seed)).map fun v i => D.gen (v i) := by
    rw [unif_pi, D.keygen]
    induction n with
    | zero => exact (congrArg PMF.pure (Subsingleton.elim _ _)).trans (PMF.pure_map _ _).symm
    | succ n ih =>
      rw [each_succ, each_succ, ih]
      simp only [Bind.bind, Pure.pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
      refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg _ (funext fun i => ?_)))
      cases i using Fin.cases <;> rfl
  rw [eachOf, mean_map', k, mean_map]
  exact mean_unif_congr (Equiv.arrowCongr (Fintype.equivFin G.H).symm (Equiv.refl _)) fun d => φ (keys D d)
end Hedge
open Hedge

theorem hedged : Hedged := fun G W D A q hA => by
  have b : Setting.hedged D A = (Env.random (both D)).Pr (do
      let d ← sample (unif (G.H → D.Seed))
      Prod.fst <$> A.serve (hedging D d) (fun _ => none, fun _ => none, fun _ => .unused)) :=
    congrArg (fun ν => (Env.random ν).Pr _) (funext fun z => by cases z <;> rfl)
  have real : ((q + Fintype.card G.Id) * Fintype.card G.Id / Fintype.card D.Fresh : ℝ) =
      (((q + Fintype.card G.Id) * Fintype.card G.Id : ℕ) * (Fintype.card D.Fresh : ℝ≥0∞)⁻¹).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; push_cast; rw [div_eq_mul_inv]
  rw [b, wired_eq, real, Env.pr_eq_mean, keygen_all D]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) ?_
  refine (mean_pure ..).trans_le ?_
  refine (mean_lawWith_sample_seq (ro (both D)) _ _ _ _).trans_le ?_
  rw [← mean_add_const]
  refine mean_mono _ fun d _ => ?_
  refine ((mean_lawWith_map (ro (both D)) _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)).trans_le ?_
  rw [← mean_add_const]
  exact le_mean _ fun e _ => seeds_le D d A hA e

theorem fromFresh (h : Hedged) (h' : FromKem) : FromFresh := fun G ok W D A q q' hq hq' => by
  have c : (unhedged D A).Calls Wire.isHash q := by
    refine (Nat.one_mul q ▸ Prog.Calls.serve (k := 1) (fun x T => ?_) hq _).map
    rcases x with x | z
    · exact (Nat.one_mul _).symm ▸ (Prog.Calls.call x).map
    · simp only [keeps]; split
      · trivial
      · exact (Prog.Calls.sample _ _).map
  linarith [h G W D A q' hq', h' G ok W _ q c]

end SeedEngine.Setup.Proof
