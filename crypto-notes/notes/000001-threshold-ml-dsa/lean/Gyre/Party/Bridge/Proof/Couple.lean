import Gyre.Party.Bridge.Proof.Mirror
import Gyre.Party.Proof.AlgebraLists
import Gyre.Keyed.Proof.Frame
/-! # From one move to the whole run -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset MeasureTheory
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In)

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem fixed_bind'' (g : (x : Q') → R' x) (p : Prog Q' R' α) (f : α → Prog Q' R' β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
/-- A program served by programs that call nothing, as a run of the hosts that they make. -/
theorem fixed_serve' (g : (x : Q') → R' x) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact (congrArg l.bind (funext fun b => ih b s))
  | ask x f ih =>
    show fixed g (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [fixed_bind'']
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Two hosts whose moves couple with equal answers and related states, unless the second state is bad, which stays. -/
theorem run_or_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : τ → Prop}
    (hh : ∀ x s t, Inv s t → ¬ Bad t → Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) 1 0 (h x s) (h' x t))
    (stay : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t ∨ Bad t) :
    Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) 1 0 (lawWith h p s) (lawWith h' p t) := by
  have bad : ∀ (q : Prog Q R α) t, Bad t → ∀ r ∈ (lawWith h' q t).support, Bad r.2 := fun q t ht =>
    lawWith_inv (Inv := Bad) (fun x u hu r hr => stay x u hu r hr) q ht
  induction p generalizing s t with
  | ret a => exact Coupled.pure (hs.elim (fun i => .inr ⟨rfl, i⟩) .inl)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2))
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
    simpa [lawWith] using this
  | ask x k ih =>
    by_cases bt : Bad t
    · exact Coupled.of_forall _ fun r hr a => .inl (bad _ t bt r hr)
    rcases hs with hs | hs
    swap; · exact absurd hs bt
    have := (hh x s t hs bt).bind (Rel₂ := fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2))
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact Coupled.of_forall _ fun y hy a => .inl (bad _ _ e y hy)
        · rw [e1]; exact ih r'.1 (.inl e2)
    simpa [lawWith] using this
end General

section Runs
variable {Q Q' Q'' α σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- A host of programs under a host, as the served program sees it. -/
theorem lawWith_under (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith (under g k) p (s, t) = (lawWith g (p.serve k s) t).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [lawWith_serve, PMF.map_comp]
  exact (PMF.map_id _).symm.trans rfl
end Runs

variable {p : Setup} (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- The host of the game with drawn secrets. -/
def hostL (g : Table) (ids : Fin p.N → Seed) (x : Party.Move) (s : Drawn.State p) : PMF (x.Reply × Drawn.State p) :=
  fixed (fun _ => ()) (Drawn.answer κ g H E Ends wd ids x s)
/-- The host of the translator beside the parties with typed inputs. -/
def hostR (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (x : Party.Move) (u : Desk p × TState p κ × TBook p κ) :
    PMF (x.Reply × Desk p × TState p κ × TBook p κ) :=
  (rightMove κ H E Ends gt gp z x u.1 u.2.1 u.2.2).map fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)
theorem tRun_law (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (𝒜 : Party.Adversary) :
    lawWith (fixedN gt (realSvc z)) (tRun κ H E Ends gp z 𝒜) .empty =
      (lawWith (hostR κ H E Ends gt gp z) (𝒜 ((upTo p.N).map fun i => if Honest p i then
        ((Drawn.party p i).map fun j => (show Bytes from (z.public j).1)).getD [] else []))
        (.empty, ⟨∅, none, [], [], [], [], false⟩, .empty)).map fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  unfold tRun inner
  rw [via_serve, lawWith_serve, lawWith_serve, PMF.map_comp]
  rw [lawWith_congr (h' := hostR κ H E Ends gt gp z) (Inv := fun _ => True) (fun x u _ => ?_) (fun _ _ _ _ _ => trivial) _ trivial]
  · rfl
  · simp only [hostR, rightMove, lawWith_serve, PMF.map_comp]
    rfl
theorem fixed_sample' {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {α : Type} (l : PMF α) : fixed g (sample l : Prog Q R α) = l :=
  PMF.bind_pure l
/-- A win of the game with drawn secrets, at its end. -/
def WinL (NG N : ℕ) (r : (Bytes × Bytes × Sig) × Drawn.State p) : Prop :=
  r.2.Clash ∨ ∃ h ∈ r.2.disk.find? (·.2.sharing.name = r.1.1), Gyre.Keyed.Typed.Accepts H E h.2.sharing.rho h.2.sharing.t r.1.2.1 r.1.2.2 ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (h.2.sharing.rho, h.2.sharing.t), r.1.2.1) ∈ r.2.approved} < p.T ∧ r.2.born.length ≤ NG ∧
      (r.2.opens.map (·.2.2.2)).sum ≤ N
def keysL (ids : Fin p.N → Seed) : List Bytes := (upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else []
theorem drawn_law (g : Table) (NG N : ℕ) (𝒜 : Party.Adversary) :
    mean (Env.closed.law (Drawn.run (p := p) κ H E Ends g NG N 𝒜)) (fun r => Common.ind r) =
      mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin p.N → Seed)) fun kem =>
      mean (unif (Fin p.N → Fin p.N → Seed32)) fun coins =>
      mean (lawWith (hostL κ H E Ends g ids) (𝒜 (keysL κ ids)) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩) fun r => Common.ind (WinL H E NG N r) := by
  rw [Env.closed, Env.law_fixed]
  simp only [Drawn.run, fixed_bind'', fixed_sample', mean_bind]
  refine congrArg _ (funext fun ids => congrArg _ (funext fun kem => congrArg _ (funext fun coins => ?_)))
  rw [fixed_serve']
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨name, m, σ⟩, s⟩ := r
  dsimp only
  by_cases hc : s.Clash
  · rw [if_pos hc]
    show mean (PMF.pure True) _ = _
    rw [mean_pure]; exact congrArg Common.ind (propext ⟨fun _ => .inl hc, fun _ => trivial⟩)
  · rw [if_neg hc]
    rcases hf : List.find? (fun x => decide (x.2.sharing.name = name)) s.disk with _ | h
    · simp only [hf]
      show mean (PMF.pure False) _ = _
      rw [mean_pure]; exact congrArg Common.ind (propext ⟨False.elim, fun h => by
        rcases h with h | ⟨h', e, -⟩
        · exact hc h
        · exact absurd (hf.symm.trans e) (by simp)⟩)
    · obtain ⟨v, hv, hacc⟩ := Gyre.Keyed.Typed.accepts_fixed H E h.2.sharing.rho h.2.sharing.t m σ
      simp only [hf]
      rw [fixed_bind'', hv, PMF.pure_bind]
      show mean (PMF.pure _) _ = _
      rw [mean_pure]
      refine congrArg Common.ind (propext ⟨fun h' => .inr ⟨h, hf, hacc.2 h'.1, h'.2⟩, fun h' => ?_⟩)
      rcases h' with h' | ⟨h'', e, a, b⟩
      · exact absurd h' hc
      · have := hf.symm.trans e; cases this; exact ⟨hacc.1 a, b⟩
def keysR (z : Seeds p.N (prims κ)) : List Bytes :=
  (upTo p.N).map fun i => if Honest p i then ((Drawn.party p i).map fun j => (show Bytes from (z.public j).1)).getD [] else []
theorem keys_eq (ids kem : Fin p.N → Seed) (coins : Fin p.N → Fin p.N → Seed32) (u : Fin p.N → Fin p.N → Key) :
    keysL κ ids = keysR κ (seedsOf κ ids kem coins u) := by
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨pos, le⟩ := mem_upTo.1 hi
  split_ifs
  · simp only [Drawn.party, dif_pos (show 0 < i ∧ i ≤ p.N from ⟨pos, le⟩), Option.map_some, Option.getD_some, identity]
    simp only [Circuit.nth, dif_pos (show i - 1 < p.N by omega)]
    rfl
  · rfl
section Serve
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem pbind_assoc {γ : Type} (p : Prog Q' R' α) (f : α → Prog Q' R' β) (g : β → Prog Q' R' γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_bind'' (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve k s = p.serve k s >>= fun r => (f r.1).serve k r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l g ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x g ih =>
    show (k x s >>= fun r => (g r.1 >>= f).serve k r.2) = (k x s >>= fun r => (g r.1).serve k r.2) >>= _
    rw [pbind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
end Serve
/-- The translator's mark of twins stays once set. -/
theorem twin_stays (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (x : Party.Move) (u : Desk p × TState p κ × TBook p κ)
    (hu : u.1.twin = true) : ∀ r ∈ (hostR κ H E Ends gt gp z x u).support, r.2.1.twin = true := by
  intro r hr
  simp only [hostR, rightMove, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have e : (answerM κ wd H E Ends z.public x).run u.1 = ((answerB κ wd H E Ends z.public x).run { u.1 with signed := [] }) >>=
      fun r => pure (r.1, { r.2 with twin := r.2.twin || u.1.twin }) := rfl
  rw [e, via_bind, serve_bind'', lawWith_seq] at hy
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  change y ∈ (PMF.pure _).support at hw
  rw [PMF.mem_support_pure_iff] at hw
  subst hw
  simp [hu]
theorem forged_code (keys) (x) (s : TState p κ) (h : s.forged = true) :
    Leaves (fun r => r.2.forged = true) (Gyre.Keyed.Typed.answer enc (mat E) su H E keys x s) := by
  have st (c n x b mv) : Leaves (fun r => r.2.forged = true) (Gyre.Keyed.Typed.step enc (mat E) su H E c n x b mv s) := by
    unfold Gyre.Keyed.Typed.step
    generalize Gyre.Keyed.Typed.place su H E x = pl
    obtain ⟨pl, locked⟩ := pl
    simp only [bind_map_left, Functor.map_map]
    repeat' first
      | exact h
      | with_reducible first | apply Gyre.Keyed.lv_seq | apply Gyre.Keyed.lv_map | apply Gyre.Keyed.lv_pure | intro _
      | split
      | dsimp only
  rcases x with x | mv
  · cases x <;> first | exact h | exact Gyre.Keyed.lv_map _ fun _ => h
  show Leaves _ (Gyre.Keyed.Typed.drive enc (mat E) su H E keys mv s)
  unfold Gyre.Keyed.Typed.drive
  split
  · split; exacts [Gyre.Keyed.lv_map _ fun _ => h, h]
  · split; exacts [Gyre.Keyed.lv_map _ fun _ => h, h]
  · exact Gyre.Keyed.lv_map _ fun _ => h
  · cases s.stored _ _; exacts [h, Gyre.Keyed.lv_seq _ fun _ => Gyre.Keyed.lv_seq _ fun _ => h]
  · refine Gyre.Keyed.lv_seq _ fun _ => ?_
    have h' {P : Prop} [Decidable P] : decide (s.forged = true ∨ P) = true := decide_eq_true (.inl h)
    dsimp only; split
    · split; exact h'; exact Gyre.Keyed.lv_seq _ fun _ => Gyre.Keyed.lv_seq _ fun _ => Gyre.Keyed.lv_seq _ fun _ => Gyre.Keyed.lv_seq _ fun _ => h'
    · exact h'
  · exact h
  · split; exacts [Gyre.Keyed.lv_map _ fun _ => h, h]
  · exact Gyre.Keyed.lv_map _ fun _ => h
  · cases Gyre.Keyed.Typed.Proc.batch _; exacts [h, st ..]
  · exact h
section Firm
open Gyre.Keyed (lv_seq lv_map lv_map' lv_pure lv_mono)
open Gyre.Keyed.Typed (test deal drive place Proc)
/-- A typed process keeps its party, and its batch once it has one. -/
def Firm (x y : TProc p κ) : Prop := y.party = x.party ∧ ∀ b ∈ x.batch, y.batch = some b
def Stays (s t : TState p κ) : Prop :=
  t.procs = s.procs ∨ (∃ n x y, s.procs[n]? = some x ∧ t.procs = s.procs.set n y ∧ Firm κ x y) ∨ ∃ y, t.procs = s.procs ++ [y]
theorem Stays.twin {s t : TState p κ} (h : Stays κ s t) (w : Twin κ s) : Twin κ t := by
  have k : ∀ n : ℕ, ∀ x ∈ s.procs[n]?, ∃ y ∈ t.procs[n]?, Firm κ x y := fun n x hx => by
    rcases h with h | ⟨m, a, y, ha, h, f⟩ | ⟨y, h⟩
    · exact ⟨x, h ▸ hx, rfl, fun _ e => e⟩
    · by_cases e : m = n
      · subst e; cases ha.symm.trans hx
        exact ⟨y, h ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, f⟩
      · exact ⟨x, by rw [h, Option.mem_def, List.getElem?_set_ne e]; exact hx, rfl, fun _ e => e⟩
    · exact ⟨x, by rw [h, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx, rfl, fun _ e => e⟩
  obtain ⟨n, m, ne, x, hx, y, hy, e, b, hb, c, hc, q⟩ := w
  obtain ⟨x', hx', f⟩ := k n x hx; obtain ⟨y', hy', g⟩ := k m y hy
  exact ⟨n, m, ne, x', hx', y', hy', by rw [f.1, g.1, e], b, f.2 b hb, c, g.2 c hc, q⟩
theorem firm_test (c) (x : TProc p κ) (b D h w s a) : Leaves (fun r => Firm κ x r.2) (test enc (mat E) c x b D h w s a) := by
  unfold Gyre.Keyed.Typed.test
  repeat' first
    | exact ⟨rfl, fun _ e => e⟩
    | with_reducible first | apply lv_seq | apply lv_map | apply lv_pure | intro _
    | split
    | dsimp only
theorem firm_deal (c) (x : TProc p κ) (M a o) : Leaves (fun r => Firm κ x r.2) (deal enc c x M a o) := by
  unfold Gyre.Keyed.Typed.deal
  refine lv_seq _ fun v => ?_
  dsimp only; split
  · exact ⟨rfl, fun _ e => e⟩
  rename_i h1
  have none' := (not_not.1 h1).1
  repeat' first
    | exact ⟨rfl, fun _ e => e⟩
    | exact ⟨rfl, fun _ e => by rw [none'] at e; cases e⟩
    | with_reducible first | apply lv_seq | apply lv_map | apply lv_pure | intro _
    | split
    | dsimp only
theorem stays_code (keys) (x) (s : TState p κ) : Leaves (fun r => Stays κ s r.2) (Gyre.Keyed.Typed.answer enc (mat E) su H E keys x s) := by
  have st (c n x b mv) (hx : s.procs[n]? = some x) : Leaves (fun r => Stays κ s r.2) (Gyre.Keyed.Typed.step enc (mat E) su H E c n x b mv s) := by
    unfold Gyre.Keyed.Typed.step
    generalize place su H E x = pl
    obtain ⟨pl, locked⟩ := pl
    simp only [bind_map_left, Functor.map_map]
    repeat' first
      | exact .inl rfl
      | exact .inr (.inl ⟨n, x, _, hx, rfl, rfl, fun _ e => e⟩)
      | exact lv_map' (lv_mono (firm_test κ E ..) fun _ h => .inr (.inl ⟨n, x, _, hx, rfl, h⟩))
      | with_reducible first | apply lv_seq | apply lv_map | apply lv_pure | intro _
      | split
      | dsimp only
  rcases x with x | mv
  · cases x <;> first | exact .inl rfl | exact lv_map _ fun _ => .inl rfl
  show Leaves _ (drive enc (mat E) su H E keys mv s)
  unfold Gyre.Keyed.Typed.drive
  split
  · split; exacts [lv_map _ fun _ => .inl rfl, .inl rfl]
  · split; exacts [lv_map _ fun _ => .inl rfl, .inl rfl]
  · exact lv_map _ fun _ => .inl rfl
  · cases s.stored _ _; exacts [.inl rfl, lv_seq _ fun _ => lv_seq _ fun _ => .inl rfl]
  · refine lv_seq _ fun _ => ?_
    dsimp only; split
    · split; exact .inl rfl; exact lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => .inr (.inr ⟨_, rfl⟩)
    · exact .inl rfl
  · exact .inl rfl
  · next hx => split; exacts [lv_map _ fun _ => .inr (.inl ⟨_, _, _, hx, rfl, rfl, fun _ e => e⟩), .inl rfl]
  · next hx => exact lv_map' (lv_mono (firm_deal κ ..) fun _ h => .inr (.inl ⟨_, _, _, hx, rfl, h⟩))
  · next hx => cases Proc.batch _; exacts [.inl rfl, st _ _ _ _ _ hx]
  · exact .inl rfl
end Firm
theorem leaves_support {α : Type} {P : α → Prop} {gt z} (c : Gyre.Keyed.Typed.Code p (prims κ) α) (l : Leaves P c) (b) :
    ∀ y ∈ (lawWith (fixedN gt (realSvc z)) c b).support, P y.1 := by
  induction c generalizing b with
  | ret a => intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact l
  | draw d k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a (l a) b y ha
  | ask x k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a.1 (l a.1) a.2 y ha
/-- Two processes of a party under one name of a batch stay so. -/
theorem twinned_stays (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (x : Party.Move) (u : Desk p × TState p κ × TBook p κ)
    (hu : Twin κ u.2.1) : ∀ r ∈ (hostR κ H E Ends gt gp z x u).support, Twin κ r.2.2.1 := by
  intro r hr
  simp only [hostR, rightMove, PMF.mem_support_map_iff, lawWith_serve] at hr
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hr
  refine lawWith_inv (Inv := fun v : TState p κ × TBook p κ => Twin κ v.1) (fun x v hv r hr => ?_) _ hu y hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (leaves_support κ _ (stays_code κ H E _ x v.1) _ w hw).twin κ hv
/-- A false link key that passed stays marked. -/
theorem forged_stays (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (x : Party.Move) (u : Desk p × TState p κ × TBook p κ)
    (hu : u.2.1.forged = true) : ∀ r ∈ (hostR κ H E Ends gt gp z x u).support, r.2.2.1.forged = true := by
  intro r hr
  simp only [hostR, rightMove, PMF.mem_support_map_iff, lawWith_serve] at hr
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hr
  refine lawWith_inv (Inv := fun v : TState p κ × TBook p κ => v.1.forged = true) (fun x v hv r hr => ?_) _ hu y hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have key {α : Type} {P : α → Prop} (c : Gyre.Keyed.Typed.Code p (prims κ) α) (l : Leaves P c) (b) :
      ∀ y ∈ (lawWith (fixedN gt (realSvc z)) c b).support, P y.1 := by
    induction c generalizing b with
    | ret a => intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact l
    | draw d k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a (l a) b y ha
    | ask x k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a.1 (l a.1) a.2 y ha
  exact key _ (forged_code κ H E _ x v.1 hv) _ w hw
/-- From one move to the whole run. -/
theorem couples_of (hM : ∀ (p : Setup) κ H E Ends mv, p.Ok → CodedFor wd p → Sizes κ → MoveMirrors (p := p) κ H E Ends mv) (hS : Starts)
    (hE : Seeded) (hW : Wins) : CouplesD := by
  intro p κ H E Ends 𝒜 NG N Q a F G gt gp hp hc hk _
  rw [drawn_law, hE]
  refine mean_mono _ fun ids _ => mean_mono _ fun kem _ => mean_mono _ fun coins _ => ?_
  rw [← mean_const (unif (Fin p.N → Fin p.N → Key)) (mean _ _)]
  refine mean_mono _ fun u _ => ?_
  set z := seedsOf κ ids kem coins u
  rw [tRun_law, mean_map, keys_eq κ ids kem coins u]
  have c := run_or_bad (h := hostL κ H E Ends (glued κ wd gt gp) ids) (h' := hostR κ H E Ends gt gp z)
    (Inv := fun s u => Mirror κ H E Ends gt gp z s u.1 u.2.1 u.2.2) (Bad := fun u => (u.1.twin = true ∨ u.2.1.forged = true) ∨ Twin κ u.2.1)
    (fun x s u hs _ => ?_) (fun x u hu r hr => hu.imp (fun hu => hu.imp (twin_stays κ H E Ends gt gp z x u · r hr)
      (forged_stays κ H E Ends gt gp z x u · r hr)) (twinned_stays κ H E Ends gt gp z x u · r hr)) (𝒜 (keysR κ z))
    (s := ⟨[], none, [], [], [], ⟨kem, coins⟩⟩) (t := (.empty, ⟨∅, none, [], [], [], [], false⟩, .empty))
    (.inl (hS p κ H E Ends gt gp ids kem coins u))
  · let G : (Bytes × Bytes × Sig) × Desk p × TState p κ × TBook p κ → ℝ≥0∞ := fun b =>
      Common.ind (Gyre.Keyed.Typed.Won H E NG N (digestOf b.1.1, b.1.2) b.2.2.1 ∨ Twin κ b.2.2.1 ∨ b.2.1.twin = true)
    refine (c (fun a => Common.ind (WinL H E NG N a)) G (fun _ => ind_le_one _) fun l r hr => ?_).trans (le_of_eq ?_)
    swap; · rw [one_mul, add_zero]; rfl
    rcases hr with hr | ⟨e, hr⟩
    · exact ind_le_one _ |>.trans (by rcases hr with (hr | hr) | hr <;> simp [G, Common.ind, hr, Gyre.Keyed.Typed.Won])
    · refine ind_mono fun w => ?_
      have := hW p κ H E Ends gt gp z l.2 r.2.1 r.2.2.1 r.2.2.2 NG N l.1 hr w
      rw [e] at this
      exact this
  · have m := hM p κ H E Ends x hp hc hk gt gp ids z s u.1 u.2.1 u.2.2 (fun _ => rfl) hs
    rw [hostL, ← Env.law_fixed, ← Env.closed, hostR, ← PMF.map_id (Env.closed.law _)]
    refine Coupled.map (m.mono (fun l r h => ?_) le_rfl le_rfl)
    exact h
end Gyre.Party.Bridge
