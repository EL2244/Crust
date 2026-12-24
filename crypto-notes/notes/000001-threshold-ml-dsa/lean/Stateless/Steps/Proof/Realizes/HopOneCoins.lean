import Stateless.Steps.Proof.Realizes.HopChain
/-! # The coins of a chain under a hidden salt

Under a hidden salt each hash of the prover's chain is a new point, whatever the level, so the chain runs in step with the
simulator's own chain until a new hash meets an old value. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64 LevelVals)
open Nunatak.Engine.Tools (Extends extends_refl extends_ro replayGrows)

variable {P : Setup} {α α' γ γ' : Type} (Cl : Table P → B64 → Inst P → Prop)
/-- One level of the simulator's chain. -/
def levOne (VP : B64) (i : Fin 5) : OnBase P P.F.Point := do let h ← pt (.hs VP i.succ); pub (.point h)
/-- The simulator's chain: its first hash, weights and points. -/
def coinsOne (held : Held P) (VP : B64) : OnBase P (B64 × (ℕ → P.F.E) × (Fin 5 → P.F.Point)) := do
  let h₀ ← pt (.hs VP 0)
  let w ← weightsAt (open' held) VP h₀
  let pts ← each 5 (levOne VP)
  pure (h₀, w, pts)

/-! ## What the simulator's chain touches -/
/-- The program changes the record of the proof alone, and not its last draw. -/
def Spares (VP : B64) (q : OnBase P α) : Prop := ∀ β, ∀ r ∈ (lawWith (base Cl) q β).support,
  InTabs (· = .proof VP) β r.2 ∧ r.2.T (.vh VP) = β.T (.vh VP)
variable {Cl}
theorem Spares.pure {VP : B64} (a : α) : Spares Cl VP (pure a) := fun β r hr => by
  rw [mem_lawWith_pure.1 hr]; exact ⟨.refl β, rfl⟩
theorem Spares.bind {VP : B64} {q : OnBase P α} {f : α → OnBase P γ} (a : Spares Cl VP q) (b : ∀ x, Spares Cl VP (f x)) :
    Spares Cl VP (q >>= f) := fun β r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  exact ⟨(a β x hx).1.trans (b _ _ r hr).1, (b _ _ r hr).2.trans (a β x hx).2⟩
theorem Spares.each {VP : B64} {n : ℕ} {f : Fin n → OnBase P α} (a : ∀ i, Spares Cl VP (f i)) : Spares Cl VP (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => .pure _
theorem Spares.pub {VP : B64} (x : Call P) : Spares Cl VP (pub x) := fun β r hr => by
  have := pub_in Cl (A := fun _ => False) (call x) β r (by rwa [via_call])
  exact ⟨this.mono fun _ => False.elim, this.offT _ _ rfl id⟩
theorem hs_off {VP : B64} {i : Fin 6} {T : Table P} {r} (hr : r ∈ (lawWith (ro (Pt.law P)) (Pt.hs VP i).step T).support)
    {y : Pt P} (h : y ≠ .hs VP i) (h' : ∀ x, y ≠ .pub x) : r.2 y = T y := by
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at ha
  refine Eq.trans ?_ (ro_off _ ha h)
  split_ifs at hr <;> obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr <;> rw [lawWith_call] at hb <;>
    rw [mem_lawWith_pure.1 hr] <;> exact ro_off _ hb (h' _)
theorem Spares.hs {VP : B64} (i : Fin 6) : Spares Cl VP (pt (.hs VP i)) := fun β r hr => by
  rw [lawWith_pt, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  refine ⟨⟨replayGrows _ _ _ a ha, extends_refl _, fun y r e n => hs_off ha ?_ ?_, fun _ _ => rfl, fun _ _ => rfl⟩,
    hs_off ha (by simp) (by simp)⟩
  · rintro rfl; cases e; exact n rfl
  · rintro x rfl; exact nomatch e
theorem spares_coins (held : Held P) (VP : B64) : Spares Cl VP (coinsOne held VP) :=
  (Spares.hs 0).bind fun _ => ((Spares.pub _).bind fun _ => .pure _).bind fun _ =>
    (Spares.each (f := levOne VP) fun i => (Spares.hs i.succ).bind fun h => .pub (.point h)).bind fun _ => .pure _

/-! ## Level by level -/
section Levels
variable {N : Salts} {s : B32} {VP : B64} {C : Tab (Cell.Reply P)}
/-- No call names a new value as the last hash of a chain. -/
theorem fresh_chain {U : CTab P} {T : Table P} (h : Pub N U T C) {v : B64} (hv : v ∉ Names T) (m : LevelVals P.F) :
    U (.chain s v m) = none := by
  rw [h]
  · by_contra e
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 e
    exact hv ⟨_, w, hw, .inr rfl⟩
  · rintro ⟨s', nm, -, ⟨y, V, sh, e, -⟩ | ⟨VP', e, -⟩ | ⟨h', m', VP', i, e, e', -⟩⟩
    · exact nomatch e
    · exact nomatch e
    · cases e; exact hv ⟨.hs VP' i, v, e', .inl rfl⟩
variable (N s VP C) in
/-- After hash `j` of both chains, with the value `h`. -/
structure Mid (j : Fin 6) (h : B64) (U : CTab P) (T : Table P) : Prop where
  pub : Pub N U T C
  fresh : ∀ m, U (.chain s h m) = none
  last : T (.hs VP j) = some h
  later : ∀ j', j < j' → T (.hs VP j') = none
/-- A new hash on both sides. -/
theorem mid_put {U : CTab P} {T : Table P} (h : Pub N U T C) {x : Call P} (hx : Covered N T C x) {j : Fin 6}
    (hj : ∀ j', j ≤ j' → T (.hs VP j') = none) {v : B64} (hv : ¬ Dup T (.hs VP j) v) (w : Call.Reply P x)
    (hw : ∀ h m, x = .chain s h m → h ∈ Names T) : Mid N s VP C j v (put U x w) (put T (.hs VP j) v) := by
  have hv' : v ∉ Names T := fun e => hv ⟨hj j le_rfl, v, rfl, .inl e⟩
  have ex := extends_put (hj j le_rfl) v
  refine ⟨h.more (fun _ _ => id) ex (extends_refl _) fun y hy => ⟨put_ne _ ?_ _, put_ne _ (by simp) _⟩, fun m => ?_, put_self ..,
    fun j' hj' => (put_ne _ (by simpa using hj'.ne') _).trans (hj j' hj'.le)⟩
  · rintro rfl; exact hy (hx.mono (fun _ _ => id) ex (extends_refl _))
  · rw [put_ne _ fun e => hv' (hw _ _ e.symm)]; exact fresh_chain h hv' m
/-- A coin on both sides. -/
theorem mid_coin {j : Fin 6} {h : B64} {U : CTab P} {T : Table P} (M : Mid N s VP C j h U T) {y : Call P}
    (hy : ¬ Covered N T C y) (hy' : ∀ m, .chain s h m ≠ y) :
    Cp (fun r r' => r.1 = r'.1 ∧ Mid N s VP C j h r.2 r'.2) (ro (Call.law P) y U) (ro (Pt.law P) (.pub y) T) :=
  (ro_pub M.pub hy).weaken fun _ hr _ hr' e => ⟨e.1, e.2, fun m => (ro_off _ hr (hy' m)).trans (M.fresh m),
    extends_ro _ hr' _ _ M.last, fun j' hj' => (ro_off _ hr' (by simp)).trans (M.later j' hj')⟩
/-- Steps in turn, until the run is marked bad. -/
theorem bad_bind {p : OnCalls P α} {q : OnBase P α'} {f : α → OnCalls P γ} {k : α' → OnBase P γ'} {U : CTab P} {β : Tabs P}
    {Rel : α × CTab P → α' × Tabs P → Prop} {Rel₂ : γ × CTab P → γ' × Tabs P → Prop}
    (c : Cp (fun r r' => r'.2.bad ∨ Rel r r') (lawWith pubHost p U) (lawWith (base Cl) q β))
    (h : ∀ r r', Rel r r' → Cp (fun r r' => r'.2.bad ∨ Rel₂ r r') (lawWith pubHost (f r.1) r.2) (lawWith (base Cl) (k r'.1) r'.2)) :
    Cp (fun r r' => r'.2.bad ∨ Rel₂ r r') (lawWith pubHost (p >>= f) U) (lawWith (base Cl) (q >>= k) β) := by
  rw [lawWith_seq, lawWith_seq]
  exact c.bind fun r _ r' _ e => e.elim (fun b => Cp.right _ fun z hz _ => .inl ((base_le Cl _ _ z hz).bad b)) (h r r')
/-- The relation after hash `j`. -/
def AtMid (N : Salts) (s : B32) (VP : B64) (C : Tab (Cell.Reply P)) (j : Fin 6) (h : B64) (U : CTab P) (β : Tabs P) : Prop :=
  Mid N s VP C j h U β.T ∧ β.C = C
theorem coin_step {j : Fin 6} {h : B64} {U : CTab P} {β : Tabs P} (M : AtMid N s VP C j h U β) {y : Call P}
    (hy : ¬ Covered N β.T C y) (hy' : ∀ m, .chain s h m ≠ y) (e : along call y = call y) (e' : (Pt.pub y).step = call (Pt.pub y)) :
    Cp (fun r r' => r'.2.bad ∨ (r.1 = r'.1 ∧ AtMid N s VP C j h r.2 r'.2)) (lawWith pubHost (call y) U)
      (lawWith (base Cl) (pub y) β) := by
  rw [lawWith_call, pubHost, e, lawWith_call, pub, lawWith_pt, e', lawWith_call]
  exact Cp.map_right ((mid_coin M.1 hy hy').imp fun _ _ h => .inr ⟨h.1, h.2, M.2⟩)
variable {nm : Salt} (hN : N (.inr VP) = some nm) (hC : C (.salt nm) = some s)
include hN hC
theorem start_step {U : CTab P} {β : Tabs P} (h : Pub N U β.T C) (hβ : β.C = C) (hU : U (.start s VP) = none)
    (hT : ∀ j, β.T (.hs VP j) = none) :
    Cp (fun r r' => r'.2.bad ∨ (r.1 = r'.1 ∧ AtMid N s VP C 0 r.1 r.2 r'.2)) (lawWith pubHost (call (.start s VP)) U)
      (lawWith (base Cl) (pt (.hs VP 0)) β) := by
  rw [lawWith_call, pubHost, lawWith_pt]
  refine Cp.map_right ?_
  simp only [along, Pt.step, if_true, lawWith_call_seq, ro_new _ hU, ro_new _ (hT 0), PMF.bind_map]
  refine Cp.binds _ fun v => ?_
  by_cases hv : Dup β.T (.hs VP 0) v
  · refine Cp.right _ fun r hr _ => .inl (.inr (.inl ?_))
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rwa [mem_lawWith_pure.1 hr]
  · have M := mid_put (s := s) h ⟨s, nm, hC, .inr (.inl ⟨VP, rfl, hN⟩)⟩ (fun j _ => hT j) hv v fun _ _ e => nomatch e
    exact (mid_coin M (not_covered_weights VP v) (by simp)).bind fun _ _ _ _ e => Coupled.pure (.inr ⟨rfl, e.2, hβ⟩)
theorem chain_step (i : Fin 5) {h : B64} {U : CTab P} {β : Tabs P} (M : AtMid N s VP C i.castSucc h U β) (m : LevelVals P.F) :
    Cp (fun r r' => r'.2.bad ∨ (r.1 = r'.1 ∧ AtMid N s VP C i.succ r.1 r.2 r'.2)) (lawWith pubHost (call (.chain s h m)) U)
      (lawWith (base Cl) (pt (.hs VP i.succ)) β) := by
  rw [lawWith_call, pubHost, lawWith_pt]
  refine Cp.map_right ?_
  simp only [along, Pt.step, if_neg i.succ_ne_zero, lawWith_call_seq, ro_new _ (M.1.fresh m),
    ro_new _ (M.1.later _ i.castSucc_lt_succ), PMF.bind_map]
  refine Cp.binds _ fun v => ?_
  by_cases hv : Dup β.T (.hs VP i.succ) v
  · refine Cp.right _ fun r hr _ => .inl (.inr (.inl ?_))
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rwa [mem_lawWith_pure.1 hr]
  · have M' := mid_put (s := s) M.1.pub ⟨s, nm, hC, .inr (.inr ⟨h, m, VP, _, rfl, M.1.last, hN⟩)⟩
      (fun j hj => M.1.later j (i.castSucc_lt_succ.trans_le hj)) hv v fun _ _ e => by cases e; exact ⟨.hs VP i.castSucc, h, M.1.last, .inl rfl⟩
    exact (mid_coin M' (not_covered_point v) (by simp)).bind fun _ _ _ _ e => Coupled.pure (.inr ⟨rfl, e.2, M.2⟩)
theorem level_step (i : Fin 5) {h : B64} {U : CTab P} {β : Tabs P} (M : AtMid N s VP C i.castSucc h U β) (m : LevelVals P.F) :
    Cp (fun r r' => r'.2.bad ∨ (r.1.2 = r'.1 ∧ AtMid N s VP C i.succ r.1.1 r.2 r'.2)) (lawWith pubHost (link call s h m) U)
      (lawWith (base Cl) (levOne VP i) β) := by
  refine bad_bind (chain_step hN hC i M m) fun r r' e => ?_
  rw [← e.1, ← bind_pure (pub _)]
  exact bad_bind (coin_step e.2 (not_covered_point _) (by simp) rfl rfl) fun _ _ e' => Coupled.pure (.inr e')
/-- **The two chains run in step**, whatever the rule for the levels. -/
theorem coins_run (held : Held P) {lv : Rule P} (c : Causal lv) {U : CTab P} {β : Tabs P} (h : Pub N U β.T C) (hβ : β.C = C)
    (hU : U (.start s VP) = none) (hT : ∀ j, β.T (.hs VP j) = none) :
    Cp (fun r r' => r'.2.bad ∨ (r.1.2 = ((r'.1.1, fun i => (r'.1.2.2 i).1), r'.1.2.1) ∧ Pub N r.2 r'.2.T r'.2.C))
      (lawWith pubHost (chain (onCalls held) s VP lv) U) (lawWith (base Cl) (coinsOne held VP) β) := by
  have e : coinsOne held VP = (do
      let h₀ ← pt (.hs VP 0)
      let w ← pub (.weights VP h₀)
      let a₀ ← levOne VP 0; let a₁ ← levOne VP 1; let a₂ ← levOne VP 2; let a₃ ← levOne VP 3; let a₄ ← levOne VP 4
      pure (h₀, weightSeq w, ![a₀, a₁, a₂, a₃, a₄])) := by
    simp only [coinsOne, weightsAt_eq, each_succ, each_zero, bind_assoc, pure_bind, bind_map_left]
    rfl
  rw [e, chain_eq _ _ _ c]
  refine bad_bind (start_step hN hC h hβ hU hT) fun r r' ⟨e₀, M⟩ => ?_
  rw [← e₀]
  refine bad_bind (coin_step M (not_covered_weights _ _) (by simp) rfl rfl) fun w w' ⟨ew, M⟩ => ?_
  refine bad_bind (level_step hN hC 0 M _) fun a₀ b₀ ⟨e₀, M⟩ => ?_
  refine bad_bind (level_step hN hC 1 M _) fun a₁ b₁ ⟨e₁, M⟩ => ?_
  refine bad_bind (level_step hN hC 2 M _) fun a₂ b₂ ⟨e₂, M⟩ => ?_
  refine bad_bind (level_step hN hC 3 M _) fun a₃ b₃ ⟨e₃, M⟩ => ?_
  refine bad_bind (level_step hN hC 4 M _) fun a₄ b₄ ⟨e₄, M⟩ => ?_
  refine Coupled.pure (.inr ⟨?_, M.2 ▸ M.1.pub⟩)
  rw [← ew, ← e₀, ← e₁, ← e₂, ← e₃, ← e₄]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  fin_cases i <;> rfl
end Levels
end Stateless.Steps.Ops.Hop
