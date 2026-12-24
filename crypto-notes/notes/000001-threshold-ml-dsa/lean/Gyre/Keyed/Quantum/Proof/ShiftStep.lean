import Gyre.Keyed.Quantum.Proof.ShiftParts
import Gyre.Keyed.Quantum.Proof.Facts
/-! # One step of a process in the two runs

Each step reads hidden values only through tags, checks of tags, shares of pads, a test, or the mask of an answer. An answer
to an honest member never passes its check unless the list clashes, and a disclosure of moved keys opens the address. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l₀ : Log p π}

theorem Shift.state_set (δ : Shift p) (s : State p π) (n : ℕ) (dk fs) {y' y : Proc p π} (h : y' = δ.proc y) :
    ({ δ.state s with procs := (δ.state s).procs.set n y', disk := dk, first := fs } : State p π) =
      δ.state { s with procs := s.procs.set n y, disk := dk, first := fs } := by
  subst h; simp only [Shift.state, List.map_set]
theorem Shift.state_ite (δ : Shift p) (c : Prop) {d d' : Decidable c} {a' b' a b : State p π} (ha : a' = δ.state a) (hb : b' = δ.state b) :
    @ite _ c d' a' b' = δ.state (@ite _ c d a b) := by
  by_cases h : c
  · rw [if_pos h, if_pos h, ha]
  · rw [if_neg h, if_neg h, hb]
theorem Sim.ite₂ {T' : Table p π} {z z' : Seeds p.N π} {m' : Mem p π} {P : Book p.N π → Log p π → Prop}
    {Q : β → α → Book p.N π → Log p π → Prop} {c : Prop} {d' d : Decidable c} {x' y' : Code p π β} {x y : Code p π α}
    (hx : c → Sim T T' z z' ν inlaid m m' P x' x Q) (hy : ¬ c → Sim T T' z z' ν inlaid m m' P y' y Q) :
    Sim T T' z z' ν inlaid m m' P (@_root_.ite _ c d' x' y') (@_root_.ite _ c d x y) Q := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact hx h
  · rw [if_neg h, if_neg h]; exact hy h
theorem ite_or {c : Prop} {d' d : Decidable c} {a' a e : α} {O : α → Prop} (h : a' = a ∨ O a') :
    @ite _ c d' a' e = @ite _ c d a e ∨ O (@ite _ c d' a' e) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h
  · rw [if_neg hc, if_neg hc]; exact .inl rfl
theorem PlainC.sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) : PlainC (sharing (p := p) (π := π) locked shown sid V v) :=
  (PlainC.hash _).bind fun _ => PlainC.hash _
theorem PlainC.allowed (approved : Option Digest) (key : Digest × Digest) (t : Bytes) (σ : Option (Sigs p π)) :
    PlainC (allowed enc approved key t σ) := by
  cases σ with
  | none => exact (PlainC.hash _).map _
  | some σ => exact (PlainC.hash _).bind fun _ => (PlainC.each fun _ => PlainC.check ..).map _
/-- An objection of an honest member to an honest dealer passes only with a clash. -/
theorem Sound.objects (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (he : Function.Injective enc) {c : Record p π} {i j : Party p} {s}
    {l : Log p π} (hr : m.state.record = some c) (hp : m.state.procs ≠ []) (hi : i ∉ p.C) (hj : j ∉ p.C) (hl : l₀ <:+ l)
    (hA : (Node.objection (c.keys i).2 (c.keys j).1, T.hash (.objection (c.keys i).2 (c.keys j).1)) ∈ l)
    (h : checkedV (withU z₀ u) enc m.book i .objection (T.hash (.objection (c.keys i).2 (c.keys j).1)) s) : Clash l := by
  by_contra hc
  obtain ⟨c', hc', j', hj', hm⟩ := S.passes he hi h
  obtain ⟨c'', hc'', inj⟩ := S.record hp
  cases hr.symm.trans hc'; cases hr.symm.trans hc''
  obtain ⟨-, e⟩ := Node.objection.inj (same hc (hl.subset hm) hA)
  exact hj (inj e ▸ hj')
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem sim_step (he : Function.Injective enc) (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hL : δ.Live m) {c : Record p π} {n : ℕ}
    {x : Proc p π} {b : Batch p π} (hr : m.state.record = some c) (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (mv : Move p π) (hn : mv.proc = n)
    (ht : ∀ D h w t a, Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m) (fun bk l => bk = m.book ∧ l₀ <:+ l)
      (test enc mat c (δ.proc x) b D h w t a) (test enc mat c x b D h w t a) fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m) (fun bk l => bk = m.book ∧ l₀ <:+ l)
      (step enc mat Γ H E c n (δ.proc x) b mv (δ.state m.state)) (step enc mat Γ H E c n x b mv m.state)
      fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r'.1) := by
  have tg := fun y => sim_tagsOn (δ := δ) (P := Any) S hL hx hb y
  have vd := fun y τ => sim_valid (δ := δ) S hx hb y τ
  have pt := fun G hG k hk d a => sim_part (δ := δ) (P := Any) S hL hx hb (G := G) hG (k := k) hk d a
  have F := S.procs n x hx
  have hj := F.honest.1
  have sn := F.seen
  have hxm : x ∈ m.state.procs := List.mem_of_getElem? hx
  have mem {l} (h : δ.D b.sid x.party l ≠ 0) : l ∉ p.C := Live.member hL (.inl h) hxm rfl (by rw [hb]; rfl)
  have same {P} (o : Sent p π) : Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m) P
      (pure (o, δ.state m.state)) (pure (o, m.state)) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r'.1) :=
    Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  have go {P} {g' g : Digest → Proc p π} (y : Node p π) (h : ∀ d, g' d = δ.proc (g d)) :
      Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m) P
        ((fun y => (({} : Sent p π), ({ δ.state m.state with procs := (δ.state m.state).procs.set n y } : State p π))) <$> g' <$> hash y)
        ((fun y => (({} : Sent p π), ({ m.state with procs := m.state.procs.set n y } : State p π))) <$> g <$> hash y)
        fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r'.1) :=
    Sim.map (Q := fun y' y _ _ => y' = δ.proc y) (eqM (plainE (PlainC.hash y)) fun d _ _ => h d)
      fun _ _ _ _ q => ⟨δ.state_set _ _ _ _ q, .inl rfl⟩
  have hp : place Γ H E (δ.proc x) = place Γ H E x := by rw [δ.proc_of_some hb]; rfl
  have hpl : (δ.proc x).plan Γ H E b = x.plan Γ H E b := by rw [δ.proc_of_some hb]; rfl
  clear F
  obtain ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩ := x
  obtain rfl : batch = some b := hb
  dsimp only [Shift.proc] at tg vd pt hj sn mem ht hp hpl ⊢
  unfold step
  rw [hp, hpl]
  clear hp hpl
  generalize place Γ H E _ = pl
  generalize Proc.plan Γ H E _ b = pn
  obtain ⟨cc, locked⟩ := pl
  cases mv with
  | answer k l t =>
    dsimp only
    generalize own.bind (·.2 l) = ow
    generalize b.M l = bm
    cases ow with
    | none => exact same _
    | some w =>
      cases bm with
      | none => exact same _
      | some a =>
        dsimp only
        by_cases hD : δ.D b.sid j l = 0
        · rw [hD, add_zero]
          refine eqB (plainE (PlainC.signed ..)) fun ok => Sim.ite₂ (fun _ => same _) fun _ => ?_
          refine eqB (P' := Any) (eqM (Sim.dask (x' := .mask true (π.wrap a.2 (coins l)).2 (π.wrap a.2 (coins l)).1 b.sid j l w.kappa)
            (x := .mask true (π.wrap a.2 (coins l)).2 (π.wrap a.2 (coins l)).1 b.sid j l w.kappa) (R := Eq) trivial trivial fun _ _ _ => ?_)
            fun _ _ _ => ⟨rfl, trivial⟩) fun k => same _
          have U0 : δ.U z₀ true l (π.wrap a.2 (coins l)).1 = 0 := if_neg (by simp)
          rw [rd_move_mask δ z₀ T u ν inlaid m (δ.mem m) (K := (π.wrap a.2 (coins l)).2) (by rw [U0, add_zero])
            (fun h => (h.elim (· U0) (· hD) : False).elim), hD, add_zero]
        · refine Sim.bind_plain (PlainC.signed ..) (R := fun ok _ l' => ok → Clash l') (fun bk l₁ hp => ?_) fun ok bk l' q =>
            Sim.ite₂ (fun _ => same _) fun h => Sim.dead fun _ _ e => e.2 ▸ q (not_not.1 h)
          obtain ⟨rfl, hl⟩ := hp
          exact W.last (gives_signedBy enc _ _ _ _) fun l' af h =>
            S.objects he hr (List.ne_nil_of_mem hxm) (mem hD) hj (hl.trans af.1) (af.2.1 _ rfl) h
  | attest k y =>
    dsimp only
    exact Sim.ite₂ (fun _ => eqM (plainE (PlainC.use (by trivial))) fun _ _ _ => ⟨rfl, .inl rfl⟩) fun _ => same _
  | vote k =>
    dsimp only
    exact eqB (plainE (PlainC.hash _)) fun y => Sim.ite₂ (fun _ => same _) fun _ =>
      eqM (tg y) fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
  | disclose k τ =>
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => eqB (vd _ _) fun A => Sim.pure fun _ _ _ => ⟨rfl, ?_⟩
    refine ite_or ?_
    by_cases hd : ∃ l, δ.dk (b.sid, j) l ≠ 0
    · obtain ⟨l, hl⟩ := hd
      refine .inr ⟨⟨k, τ, rfl⟩, fun e => ?_, _, b, hn ▸ hx, rfl, l, hl⟩
      have := l.pos
      have := congrArg List.length e
      simp only [List.length_append, List.length_ofFn, List.length_nil] at this
      omega
    · have e : (fun l => out l + δ.D b.sid j l) = out := funext fun l => by
        rw [show δ.D b.sid j l = 0 from not_not.1 fun h => hd ⟨l, h⟩, add_zero]
      rw [e]; exact .inl rfl
  | test k D h w t a =>
    dsimp only
    exact Sim.ite₂ (fun _ => same _) fun _ => (ht D h w t a).map fun _ _ _ _ q => ⟨δ.state_set _ _ _ _ q.2, .inl q.1⟩
  | parts k g =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    rename_i V
    refine eqB (plainE (PlainC.mapM (fun k => ?_) _)) fun d => ?_
    · cases g k
      · exact PlainC.pure _
      · exact PlainC.hash _
    cases cc with
    | sum v kk =>
      refine Sim.ite₂ (fun _ => same _) fun h => ?_
      obtain ⟨-, h⟩ := not_not.1 h
      refine eqB (P' := Any) ((Sim.dmapM (R := Eq) _ fun k hk => ?_).mono (fun _ _ h => h)
        fun _ _ _ _ q => ⟨List.forall₂_eq_eq_eq ▸ q.1, q.2⟩) fun o => same _
      have hk := List.mem_range.1 hk
      cases hg : g k with
      | none => exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
      | some G =>
        refine Sim.ite₂ (fun _ => pt G (fun i hi ne => ?_) k ?_ _ _) fun _ => Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
        · exact Option.isSome_iff_exists.1 ((sn V rfl i ((h k hk G hg).1 hi)).resolve_left ne)
        · have := V.D.card_le_univ
          rw [Fintype.card_fin] at this
          omega
    | _ => exact same _
  | sums k o =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    cases cc with
    | sum v kk => exact Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | coin k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    cases cc with
    | coin kk => exact eqB (plainE (PlainC.ask (by trivial))) fun _ => go _ fun _ => rfl
    | _ => exact same _
  | vouch k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => ?_
    cases cc with
    | echo kk => exact eqM (tg y) fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
    | _ => exact same _
  | pass k τ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => ?_
    cases cc with
    | echo kk => exact eqB (vd _ _) fun A => Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | message k t σ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.allowed ..)) fun ok => ?_
    cases cc with
    | ask kk => exact Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | release k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.sharing ..)) fun y => ?_
    cases cc with
    | «show» v note kk => exact eqB (tg y) fun _ => Sim.pure fun _ _ _ =>
        ⟨δ.state_ite _ (δ.state_set _ _ _ _ (by rfl)) (δ.state_set _ _ _ _ (by rfl)), .inl rfl⟩
    | tell v kk =>
      simp only [bind_map_left]
      exact eqB (plainE (PlainC.hash _)) fun _ => Sim.pure fun _ _ _ =>
        ⟨δ.state_ite _ (δ.state_set _ _ _ _ (by rfl)) (δ.state_set _ _ _ _ (by rfl)), .inl rfl⟩
    | _ => exact same _
  | take k P τ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.each fun _ => PlainC.sharing ..)) fun y => ?_
    cases cc with
    | «show» v note kk =>
      refine eqB (vd _ _) fun A => Sim.ite₂ (fun _ => same _) fun _ => ?_
      simp only [bind_map_left]
      refine eqB (plainE (PlainC.hash _)) fun d => ?_
      generalize kk (P.map (· 0)) = ko
      cases ko with
      | store rho t s => exact eqB (plainE (PlainC.hash _)) fun _ => eqB (plainE (PlainC.hash _)) fun _ => Sim.pure fun _ _ _ =>
          ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
      | _ => exact Sim.pure fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
    | _ => exact same _
  | _ => cases halted <;> cases seen <;> exact same _
/-- Each step of a process that has dealt runs alike on both tables. -/
theorem stepSim (ht : TestSim) : StepSim := fun p π δ z₀ T u ω enc mat Γ H E m l₀ mv c x b he S hL hr hx hb =>
  sim_step mat Γ H E he S hL hr hx hb mv rfl fun D h w t a => ht p π δ z₀ T u ω enc mat m l₀ c _ x b D h w t a he S hL hr hx hb
end Gyre.Keyed.Typed.Lifted
