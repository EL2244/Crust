import Graupel.Proof.Resharing.LiveRename
import Graupel.Proof.Resharing.LiveStep
open Common.Hop Graupel.Proof Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing: cells of their own for runs and shares that are not live -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg)
open Common (via_call via_ite via_sample)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_then then_map then_assoc)
open Graupel.Out (leaves_fixed note serve_onto)
open Graupel.Reshare.Out Graupel.Reshare.Relabel
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z Z' τ σ α : Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
attribute [local irreducible] rings

/-! ## The game with flags, over any stores -/
section
variable (ora : (z : Oracles) → Prog Z V z.Ans) (box : Flags L → Box L kem.CT V τ) (first : Prog Z V (Issued L kem × τ))
def flagging : (x : Move (scheme F)) → Players F × τ × Flags L → Prog Z V (x.Reply × Players F × τ × Flags L)
  | .oracle z, w => (·, w) <$> ora z
  | .step i r x, w => if Allowed F w.1.log i r x then
      (fun y => (some (y.1.1, notes w.1.log.pub.1.pk y.1.1), after F w.1 i r x y.1 y.2.1, y.2.2,
        w.2.2.after C (w.1.core i) r x y.1)) <$> stepping F ora (box w.2.2) (w.1, w.2.1) i r x
    else pure (none, w)
  | .corrupt _, w => pure (none, w)
  | .ideal _ x, _ => x.elim
def flagged (A : Adversary F) : Prog Z V (Forgery (types L kem.EK) × Players F × τ × Flags L) :=
  Out.opening F C ora first >>= fun y => (A y.1).serve (flagging F C ora box) (y.2.1, y.2.2, ⟨[], [], []⟩)
theorem flagged_via (ρ : (z : Z) → Prog Z' V' (V z)) (A) : (flagged F C ora box first A).via ρ =
    flagged F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) (first.via ρ) A := by
  have host (x w) : (flagging F C ora box x w).via ρ =
      flagging F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) x w := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact Hop.via_map ..
    · simp only [flagging, via_ite, Hop.via_map, Hop.via_pure, stepping, Hop.via_serve, served_via]
    · rfl
    · exact x.elim
  simp only [flagged, Hop.via_bind, opening_via, Hop.via_serve, host]
theorem flagged_plain (b : Box L kem.CT V τ) (A) :
    (fun r => (r.1, r.2.1, r.2.2.1)) <$> flagged F C ora (fun _ => b) first A = stage F C ora b first A := by
  rw [flagged, stage, then_map]
  refine congrArg _ (funext fun y => serve_onto (fun w : Players F × τ × Flags L => (w.1, w.2.1)) (fun x w => ?_) _ _)
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact map_twice ..
  · simp only [flagging, Out.hosting]
    split_ifs; exacts [map_twice .., rfl]
  · rfl
  · exact x.elim
theorem flagged_serve (H : (z : Z) → σ → Prog Z V (V z × σ)) (kept : ∀ z s, (ora z).serve H s = (·, s) <$> ora z) (s : σ) (A) :
    (flagged F C ora box first A).serve H s = (fun r => ((r.1, r.2.1, r.2.2.1.1, r.2.2.2), r.2.2.1.2)) <$> flagged F C ora
      (fun f => Law.nest (box f) H) ((fun y => (y.1.1, y.1.2, y.2)) <$> first.serve H s) A := by
  have code (f i) (x : Ask E L kem.CT) (u : Trace E L × τ × σ) : (fun y => (y.1, (y.2.1, y.2.2.1), y.2.2.2)) <$>
      Out.served F ora (Law.nest (box f) H) i x u = Law.nest (Out.served F ora (box f) i) H x ((u.1, u.2.1), u.2.2) := by
    cases x <;> simp only [Out.served, Law.nest, Text.serve_map, kept, map_twice]
    rfl
  have host (x : Move (scheme F)) (w : Players F × (τ × σ) × Flags L) : (fun y => (y.1, (y.2.1, y.2.2.1.1, y.2.2.2), y.2.2.1.2)) <$>
      flagging F C ora (fun f => Law.nest (box f) H) x w =
      Law.nest (flagging F C ora box) H x ((w.1, w.2.1.1, w.2.2), w.2.1.2) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · simp only [flagging, Law.nest, Text.serve_map, kept, map_twice]
    · simp only [flagging, Law.nest]
      split_ifs; swap; rfl
      have := serve_onto (fun u : Trace E L × τ × σ => ((u.1, u.2.1), u.2.2)) (code w.2.2 i) ((w.1.core i).step n x) (w.1.trace, w.2.1)
      rw [Law.serve_serve] at this
      have := congrArg ((fun y => ((some (y.1.1, notes w.1.log.pub.1.pk y.1.1) : (Move.step i n x).Reply),
        (after F w.1 i n x y.1 y.2.1.1, y.2.1.2, w.2.2.after C (w.1.core i) n x y.1), y.2.2)) <$> ·) this
      simp only [map_twice] at this
      simp only [stepping, Text.serve_map, map_twice]
      exact this
    · rfl
    · exact x.elim
  simp only [flagged, Out.opening, serve_then, then_assoc, map_then, then_map]
  refine congrArg _ (funext fun k => ?_)
  rw [Text.serve_via, serve_kept (r := fun z => ora (.inl z)) fun z => kept .., map_then]
  refine congrArg _ (funext fun d => ?_)
  have := serve_onto (fun w : Players F × (τ × σ) × Flags L => ((w.1, w.2.1.1, w.2.2), w.2.1.2)) host (A (begun F C k.1.1 d).1)
    ((begun F C k.1.1 d).2, (k.1.2, k.2), ⟨[], [], []⟩)
  rw [Law.serve_serve] at this
  have := congrArg ((fun y => ((y.1, y.2.1), y.2.2)) <$> ·) this
  simp only [map_twice] at this
  exact (id_map _).symm.trans this.symm
theorem flagged_good (G : (z : Z) → V z) (Good : Players F × τ × Flags L → Prop)
    (start : ∀ k ∈ (fixed G first).support, ∀ d, Good ((begun F C k.1 d).2, k.2, ⟨[], [], []⟩))
    (step : ∀ w i r x, Good w → Allowed F w.1.log i r x → ∀ y ∈ (fixed G (stepping F ora (box w.2.2) (w.1, w.2.1) i r x)).support,
      Good (after F w.1 i r x y.1 y.2.1, y.2.2, w.2.2.after C (w.1.core i) r x y.1)) (A) :
    ∀ r ∈ (fixed G (flagged F C ora box first A)).support, Good r.2 := by
  have run (p : Prog (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) : ∀ w, Good w →
      ∀ r ∈ (fixed G (p.serve (flagging F C ora box) w)).support, Good r.2 := by
    induction p with
    | ret a => intro w g r m; cases (PMF.mem_support_pure_iff ..).1 m; exact g
    | draw q k ih => intro w g r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b w g r m
    | ask x k ih =>
      intro w g r m
      obtain ⟨y, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m :)
      refine ih y.1 y.2 ?_ r m
      rcases x with z | ⟨i, c, x⟩ | i | ⟨_, x⟩
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ n :); exact g
      · by_cases ok : Allowed F w.1.log i c x
        · rw [flagging, if_pos ok, fixed_map] at n
          obtain ⟨z, n', rfl⟩ := (PMF.mem_support_map_iff ..).1 n
          exact step w i c x g ok z n'
        · rw [flagging, if_neg ok] at n; cases (PMF.mem_support_pure_iff ..).1 n; exact g
      · cases (PMF.mem_support_pure_iff ..).1 n; exact g
      · exact x.elim
  intro r m
  rw [flagged, fixed_bind] at m
  obtain ⟨y, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [Out.opening, fixed_bind] at n
  obtain ⟨k, mk, n⟩ := (PMF.mem_support_bind_iff ..).1 n
  rw [fixed_map] at n
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n
  exact run _ _ (start k mk d) r m
end

/-! ## The stores, where each read names the key, its place and the cell that the flags give -/
abbrev Label (L : Line) (CT : Type) := Name L CT ⊕ Option (Site L)
abbrev Entry (L : Line) (CT : Type) := PrfIn CT × (Name L CT × Option (Site L)) × Label L CT
abbrev Looks (L : Line) (CT : Type) := Look.Ans Oracles.Ans (PrfIn.Ans (CT := CT)) ((Name L CT × Option (Site L)) × Label L CT)
def sited (x : PrfIn CT) : Bool := x matches .base _ | .point ..
def src (e : Entry L CT) : Label L CT := if sited e.1 then .inr e.2.1.2 else .inl e.2.1.1
def dst (e : Entry L CT) : Label L CT := if sited e.1 then e.2.2 else .inl e.2.1.1
def look (f : Flags L) (s : Seat L) (n : Name L CT) (o : Option (Site L)) (x : PrfIn CT) : Prog _ (Looks L CT) x.Ans :=
  if x matches .base (.coins ..) | .draw .. then sample x.dist else call (Sum.inr (x, (n, o), f.route (CT := CT) s (.inr o, x)))
def looking (f : Flags L) : Box L kem.CT (Looks L kem.CT) (Out.Lasting L kem) := fun x t =>
  (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (look f x.1)) x t.2
def judging (r : Forgery (types L kem.EK) × Players F × Out.Lasting L kem × Flags L) : Prog _ (Looks L kem.CT) Bool :=
  (sound · r.2.2.1.2) <$> (strictly F moment (Both F) r.1 r.2.1).via cell
theorem routed (lab : Entry L kem.CT → Label L kem.CT) (use : Flags L → Seat L → Name L kem.CT → Option (Site L) →
      (x : PrfIn kem.CT) → Prog _ (Cells L kem.CT) x.Ans)
    (same : ∀ f s a o x, (look f s a o x).via (by' lab) = use f s a o x) (A : Adversary F) :
    (flagged F C cell (looking F C) (starting C 6) A >>= judging F moment).via (by' lab) =
      flagged F C cell (fun f x t => (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (use f x.1)) x t.2)
        (starting C 6) A >>= fun r => judged F (strictly F moment (Both F)) (r.1, r.2.1, r.2.2.1) := by
  have e₁ : (fun z => (cell z : Prog _ (Looks L kem.CT) _).via (by' lab)) = cell := rfl
  have e₃ : (fun f x t => (looking F C f x t).via (by' lab)) =
      fun f x t => (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (use f x.1)) x t.2 :=
    funext fun f => funext fun x => funext fun t => (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans
      (congrArg (fun u => vault F C 6 true (means t.1 u) x t.2) (funext fun a => funext fun o => funext (same f x.1 a o)))))
  have e₄ : (starting C 6 : Prog _ (Looks L kem.CT) _).via (by' lab) = starting (kem := kem) C 6 :=
    (Hop.via_map ..).trans (congrArg _ (closed_via ..))
  rw [Hop.via_bind, flagged_via, e₁, e₃, e₄]
  exact congrArg _ (funext fun r => by rw [judging, judged, Hop.via_map, via_twice, e₁])

/-! ## The log of reads -/
abbrev logged (f : Flags L) : Box L kem.CT (Looks L kem.CT) (Out.Lasting L kem × List (Entry L kem.CT)) :=
  Law.nest (looking F C f) (note (mark sited))
theorem leaves_served {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (H : (z : Z) → σ → Prog Z V (V z × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (h r.1) r.2
variable {F C}
theorem logged_reads (G) (f s x) (t : Out.Lasting L kem × List (Entry L kem.CT)) :
    ∀ y ∈ (fixed G (logged F C f (s, x) t)).support, ∀ e ∈ y.2.2, e ∈ t.2 ∨
      Reading s (t.1.2.ring s) x (e.1, e.2.1) ∧ e.2.2 = f.route s (.inr e.2.1.2, e.1) := by
  have ev (k : Hidden L kem.CT) (o) {x} (h : sited x = false) : Law.Calls (fun z => (mark sited z).isSome)
      (k.elim (fun k => pure (F.prf k x)) (look f s · o x) : Prog _ (Looks L kem.CT) _) 0 := by
    cases k; exacts [calls_pure _, calls_ite (calls_sample _) (calls_call _ (by simp [mark, h]))]
  have one {β : Type} (k : Hidden L kem.CT) (o x') (g : PrfIn.Ans x' → β) : Leaves (fun y => ∀ e ∈ y.2, e ∈ t.2 ∨
      (e.1 = x' ∧ k = .inr e.2.1.1 ∧ e.2.1.2 = o) ∧ e.2.2 = f.route s (.inr e.2.1.2, e.1)) ((g <$> (k.elim (fun k => pure (F.prf k x'))
        (look f s · o x') : Prog _ (Looks L kem.CT) _)).serve (note (mark sited)) t.2) := by
    cases k; exact fun _ => .inl
    simp only [Sum.elim_inr, look]
    split_ifs; exact fun _ _ => .inl
    intro v e m
    rcases List.mem_append.1 m with m | m
    · simp only [mark] at m
      split_ifs at m <;> simp at m
      exact .inr (m ▸ ⟨⟨rfl, rfl, rfl⟩, rfl⟩)
    · exact .inl m
  intro y m
  unfold logged Law.nest looking at m
  rw [Text.serve_map, map_twice, fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases x
  case sign | point => exact leaves_fixed G (one _ _ _ _) y my
  all_goals
    refine fun e m => .inl (note_none (mark sited) ?_ G _ y my ▸ m)
    clear m e
    simp only [vault, means]
  case link r me k tid got =>
    cases ((t.1.2.ring s).sent r k).filter fun _ => s ∉ C
    · exact calls_pure _
    · refine Law.calls_map.2 (calls_ite (calls_pure _) (calls_ite ?_ ?_)) <;>
        refine calls_add (n := 0) (m := 0) (calls_pure _) fun _ => calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => ?_ <;>
        exact calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => calls_pure _
  case keep =>
    refine Law.calls_map.2 (calls_each (n := 0) fun j => calls_ite (calls_ite (calls_pure _)
      (Law.calls_map.2 (ev _ _ rfl))) ?_)
    split; exacts [calls_pure _, Law.calls_map.2 (ev _ _ rfl)]
  case send => exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (calls_sample _)) (Law.calls_map.2 (ev _ _ rfl)))
  case test => exact calls_ite (calls_pure _) (Law.calls_map.2 (ev _ _ rfl))
  all_goals exact Law.calls_map.2 (ev _ _ rfl)
theorem logged_vault (G) (f x) (t : Out.Lasting L kem × List (Entry L kem.CT)) {P}
    (h : Leaves P (vault F C 6 true (means t.1.1 (look f x.1)) x t.1.2)) :
    ∀ y ∈ (fixed G (logged F C f x t)).support, P (y.1, y.2.1.2) := fun y m => by
  unfold logged Law.nest looking at m
  rw [Text.serve_map, map_twice, fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact leaves_fixed G (leaves_served h _ _) y my
/-- The state, with the reads that are not in l. -/
def since (l : List (Entry L kem.CT)) (u : Trace E L × Out.Lasting L kem × List (Entry L kem.CT)) : Now E L kem.CT :=
  ⟨u.1, u.2.1.2, (u.2.2.filter (· ∉ l)).map fun e => (e.1, e.2.1)⟩
theorem paths_logged (G) (f l) {s : Seat L} (hs : s ∉ C) {P} (p : Steps E L kem.CT α) : ∀ u, Hid C u.2.1.2 →
    (∀ e ∈ u.2.2, e ∈ l ∨ e.2.2 = f.route s (.inr e.2.1.2, e.1)) → Paths F C s p (since l u) P →
    ∀ y ∈ (fixed G (p.serve (Out.served F cell (logged F C f) s) u)).support, P y.1 (since l y.2) ∧ Hid C y.2.2.1.2 ∧
      ∀ e ∈ y.2.2.2, e ∈ l ∨ e.2.2 = f.route s (.inr e.2.1.2, e.1) := by
  induction p with
  | ret a => intro u hid lab h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨h, hid, lab⟩
  | draw q k ih => intro u hid lab h y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b u hid lab (h b n) y m
  | ask x k ih =>
    intro u hid lab h y m
    obtain ⟨r, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m :)
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 n; exact ih _ u hid lab (h _ _ rfl) y m
    | hash x => cases (PMF.mem_support_pure_iff ..).1 n; exact ih _ (hashed u.1 x, u.2) hid lab (h _ _ ⟨rfl, rfl⟩) y m
    | key x =>
      obtain ⟨z, n', rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ n :)
      have new := logged_reads G f s x _ z n'
      refine ih _ (Out.drawn u.1 x z.1, z.2) (logged_vault G _ _ _ (hid_vault F (by decide) _ _ _ hid) z n')
        (fun e m => (new e m).elim (lab e) fun h => .inr h.2)
        (h _ _ ⟨rfl, logged_vault G _ _ _ (acts_vault _ hs hid x) z n', fun e m => ?_⟩) y m
      obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
      obtain ⟨i', off⟩ := List.mem_filter.1 m'
      exact (new e' i').imp (fun i => List.mem_map.2 ⟨e', List.mem_filter.2 ⟨i, off⟩, rfl⟩) (·.1)

/-! ## Which steps read which values -/
/-- Lacks says that the code makes no call of the key store that c marks. -/
def marks (c : KeyCall L kem.CT → Bool) : Ask E L kem.CT → Bool | .key x => c x | _ => false
abbrev Lacks (c : KeyCall L kem.CT → Bool) (p : Steps E L kem.CT α) : Prop := Law.Calls (marks c) p 0
theorem Lacks.paths {c s} {p : Steps E L kem.CT α} (h : Lacks c p) (a : Now E L kem.CT) : ∀ b, (∀ e ∈ b.reads, e ∈ a.reads ∨
    ∃ g x, ¬ c x ∧ Reading s g x e) → Paths F C s p b fun _ b => ∀ e ∈ b.reads, e ∈ a.reads ∨ ∃ g x, ¬ c x ∧ Reading s g x e := by
  induction p with
  | ret => exact fun _ i => i
  | draw _ _ ih => exact fun b i y m => ih y (h y m) b i
  | ask x _ ih =>
    refine fun b i y b' e => ih y (by simpa [Lacks] using h.2 y) b' ?_
    cases x with
    | oracle => exact e ▸ i
    | hash => rw [e.2]; exact i
    | key x => exact fun z m => (e.2.2 z m).elim (i z) fun r => .inr ⟨_, x, by simpa [marks] using h.1, r⟩
theorem lacks_whenever {c n} {p : Fin n → Prop} {f : Fin n → Steps E L kem.CT α} (h : ∀ k, Lacks c (f k)) : Lacks c (whenever p f) :=
  calls_each (n := 0) fun k => calls_ite (Law.calls_map.2 (h k)) (calls_pure _)
theorem lacks_links {c} {caps : Number → Option kem.CT} {f : Number → kem.CT → Steps E L kem.CT Unit} (h : ∀ k y, Lacks c (f k y)) :
    Lacks c (each 256 fun k => (caps k).elim (pure ()) (f k)) :=
  calls_each (n := 0) fun k => by cases caps k; exacts [calls_pure _, h _ _]
theorem lacks_advance (c : Core E L) (r) (x : Msg kem.CT) (pt : Bool) (h : pt → ∃ o t u, c.runs r = .greeted o t u) :
    Lacks (fun x => x matches .sign .. || (pt && x matches .point ..)) (advance c r x) := by
  have key {x : KeyCall L kem.CT} (h : (x matches .sign .. || (pt && x matches .point ..)) = false) :
      Lacks (E := E) (fun x => x matches .sign .. || (pt && x matches .point ..)) (keys x) := calls_call _ (by simp only [marks, h]; rfl)
  have off {o d} (e : c.runs r = .joined o d) : pt = false := by
    cases pt; rfl; obtain ⟨_, _, _, z⟩ := h rfl; cases z.symm.trans e
  unfold advance Role.tags Role.heard
  dsimp only
  repeat' first
    | with_reducible exact calls_pure _
    | (refine key ?_; simp; done)
    | (refine key ?_; rw [off (by assumption)]; rfl)
    | exact calls_call _ le_rfl
    | with_reducible refine lacks_whenever fun _ => ?_
    | with_reducible refine Law.calls_map.2 ?_
    | with_reducible refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
    | with_reducible refine calls_ite ?_ ?_
    | with_reducible refine lacks_links fun _ _ => ?_
    | split
theorem lacks_greet (c : Core E L) (r q me) : Lacks (fun x => x matches .sign .. | .point ..) (greet (CT := kem.CT) c r q me) := by
  unfold greet
  refine calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => ?_
  refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => ?_
  exact calls_add (n := 0) (m := 0) (lacks_whenever fun _ => calls_call _ le_rfl) fun _ => calls_pure _
/-- A holder reads values at the places of its sharing, and streams are read after round 2. -/
theorem step_reads {s} (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (a : Now E L kem.CT) :
    Paths F C s (c.step r x) a fun _ b => ∀ e ∈ b.reads, e ∈ a.reads ∨
      c.held.isSome ∧ (∃ j x, Reading s (a.vault.ring s) (.sign j x) e) ∨
      (∃ d lo hi pad, e.1 = .point d lo hi pad) ∧ ∀ o t u, c.runs r ≠ .greeted o t u := by
  unfold Core.step
  dsimp only
  split
  · exact fun _ => .inl
  · cases h : c.held with
    | none => exact fun _ => .inl
    | some st =>
      exact (paths_signing _ (even_step ..) (step_secrets ..) a ⟨rfl, rfl, List.Subset.refl _, fun _ _ => .inl, fun _ => .inl⟩).map
        fun _ _ z e m => (z.2.reads e m).imp id fun u => .inl ⟨rfl, u⟩
  · refine paths_ite (fun _ => ?_) fun _ _ => .inl
    cases c.role _ with
    | none => exact fun _ => .inl
    | some me =>
      refine ((lacks_greet c r _ me).paths a a fun _ => .inl).map fun _ _ z e m => (z e m).imp id ?_
      rintro ⟨g, x, no, rd⟩
      cases x <;> first | exact rd.elim | exact (no rfl).elim
  · refine ((lacks_advance c r _ (decide (∃ o t u, c.runs r = .greeted o t u)) of_decide_eq_true).paths a a fun _ => .inl).map
      fun _ _ z e m => (z e m).imp id ?_
    rintro ⟨g, x, no, rd⟩
    cases x <;> first | exact rd.elim | exact (no rfl).elim | exact .inr ⟨⟨_, _, _, _, rd.1⟩, fun o t u i => no (by simp [i])⟩

/-! ## The hop -/
variable (C) in
/-- The cell of a read is the one that the status of its share or of its run gives. -/
def Fine (f : Flags L) (P : Past L) (core : Seat L → Core E L) (v : Vault L kem.CT) (e : Entry L kem.CT) : Prop :=
  (∃ s ∉ C, (core s).held.isSome ∧ ∃ x i j, e.1 = .base x ∧ e.2.1.2 = some (s.1, (v.ring s).rid, i, j) ∧
    e.2.2 = if f.Holds s then .inr e.2.1.2 else .inl (ownCell e.2.1.2)) ∨
  ∃ d lo hi pad s r o, e.1 = .point d lo hi pad ∧ P.joined s r = some (o, d) ∧
    e.2.2 = if d ∈ f.lives then .inr e.2.1.2 else .inl (ownCell e.2.1.2)
theorem Fine.after {f f' : Flags L} {P P' core core'} {v v' : Vault L kem.CT} {e} (h : Fine (E := E) C f P core v e)
    (a : After P core v P' core' v') (st : Steady f P core f') : Fine C f' P' core' v' e := by
  rcases h with ⟨s, hs, held, x, i, j, t, o, b⟩ | ⟨d, lo, hi, pad, s, r, o, t, j, b⟩
  · obtain ⟨z, m⟩ := Option.isSome_iff_exists.1 held
    obtain ⟨z', m', -⟩ := a.stay s z m
    exact .inl ⟨s, hs, Option.isSome_iff_exists.2 ⟨_, m'⟩, x, i, j, t, by rwa [(a.kept s held).2], by
      rw [b]; exact if_congr (st.holds s held).symm rfl rfl⟩
  · exact .inr ⟨d, lo, hi, pad, s, r, o, t, (a.later.joined _ _ _ j).1, by rw [b]; exact if_congr (st.lives _ _ _ _ j).symm rfl rfl⟩
theorem cell_iff {o o' : Option (Site L)} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : o = o' → (p ↔ q)) :
    (Sum.inr o : Label L CT) = .inr o' ↔ (if p then .inr o else .inl (ownCell o) : Label L CT) = if q then .inr o' else .inl (ownCell o') := by
  refine ⟨fun e => by cases e; exact if_congr (h rfl) rfl rfl, fun e => ?_⟩
  split_ifs at e
  · exact e
  · rcases o with _ | ⟨_, _, _, _⟩ <;> rcases o' with _ | ⟨_, _, _, _⟩ <;> cases e <;> rfl
theorem fine_matched {f : Flags L} {P core l} {v : Vault L kem.CT} (A : Alive F C f P core l v) {log : List (Entry L kem.CT)}
    (h : ∀ e ∈ log, Fine C f P core v e) : Matched src dst log := by
  rintro ⟨x, ⟨n, o⟩, b⟩ m ⟨x', ⟨n', o'⟩, b'⟩ m' (rfl : x = x')
  rcases h _ m with ⟨s, hs, held, y, i, j, t, site, lab⟩ | ⟨d, lo, hi, pad, -, -, -, t, -, lab⟩ <;>
    rcases h _ m' with ⟨s', hs', held', y', i', j', t', site', lab'⟩ | ⟨d', lo', hi', pad', -, -, -, t', -, lab'⟩ <;>
    dsimp only at * <;> subst t lab lab' <;> cases t'
  · refine cell_iff fun e => ?_
    rw [site, site'] at e
    exact A.same hs hs' held held' (congrArg (·.1) (Option.some.inj e)) (congrArg (·.2.1) (Option.some.inj e))
  · exact cell_iff fun _ => .rfl
variable (F C) in
def Good (w : Players F × (Out.Lasting L kem × List (Entry L kem.CT)) × Flags L) : Prop := (∀ s ∈ C, w.1.log.Corrupt s) ∧
  Hid C w.2.1.1.2 ∧ (Both F w.1.trace → ∃ P table, Book F C P w.1.core w.1.trace w.2.1.1.2 table
    (fun s r => ∃ t, w.1.log.Started s r t) ∧ Alive F C w.2.2 P w.1.core w.1.trace w.2.1.1.2 ∧
    ∀ e ∈ w.2.1.2, Fine C w.2.2 P w.1.core w.2.1.1.2 e)
theorem good_step (G) (w : Players F × (Out.Lasting L kem × List (Entry L kem.CT)) × Flags L) (i r x) (good : Good F C w)
    (ok : Allowed F w.1.log i r x) : ∀ y ∈ (fixed G (stepping F cell (logged F C w.2.2) (w.1, w.2.1) i r x)).support,
      Good F C (after F w.1 i r x y.1 y.2.1, y.2.2, w.2.2.after C (w.1.core i) r x y.1) := fun y m => by
  have hs : i ∉ C := fun c => ok.1 (good.1 i c)
  have all {P} (h : Paths F C i ((w.1.core i).step r x) (since w.2.1.2 (w.1.trace, w.2.1)) P) :=
    paths_logged G w.2.2 w.2.1.2 hs _ (w.1.trace, w.2.1) good.2.1 (fun _ => .inl) h y m
  obtain ⟨grown, hid, lab⟩ := all (paths_more (l := w.1.trace) _ _ (.refl _))
  refine ⟨fun s c => List.mem_cons_of_mem _ (good.1 s c), hid, fun both => ?_⟩
  obtain ⟨P, table, B, A, fine⟩ := good.2.2 (grown.both both)
  have once (h new aux) (e : x = .inl (.reshare h new aux)) : ¬ ∃ t, w.1.log.Started i r t := fun ⟨t, h⟩ => ok.2.2 (e ▸ rfl) t h
  obtain ⟨P', B', later, near, same, fair⟩ := (all (Book.step (a := since w.2.1.2 (w.1.trace, w.2.1))
    (Begun' := fun s n => ∃ t, (after F w.1 i r x y.1 y.2.1).log.Started s n t) B (fun _ _ ⟨t, h⟩ => ⟨t, started_add h⟩) hs x
    fun h new aux e => ⟨once h new aux e, by subst e; exact ⟨_, _, _, List.mem_cons_self ..⟩⟩)).1.2 both
  obtain ⟨A', steady⟩ := (all (living E L kem F C _ P _ (since w.2.1.2 (w.1.trace, w.2.1)) table _ _ i r x B A hs once)).1 both P' B'
    later near same.2
  refine ⟨P', table, B', A', fun e n => ?_⟩
  by_cases old : e ∈ w.2.1.2
  · exact (fine e old).after later steady
  have new : (e.1, e.2.1) ∈ (since w.2.1.2 y.2).reads := List.mem_map.2 ⟨e, List.mem_filter.2 ⟨n, decide_eq_true old⟩, rfl⟩
  have none {z} : z ∉ (since w.2.1.2 (w.1.trace, w.2.1)).reads := fun m => by
    obtain ⟨e, m, -⟩ := List.mem_map.1 m
    exact of_decide_eq_true (List.mem_filter.1 m).2 (List.mem_filter.1 m).1
  have lab := (lab e n).resolve_left old
  rcases ((all (step_reads _ r x _)).1 _ new).resolve_left none with ⟨held, j, z, t, -, site⟩ | ⟨⟨d, lo, hi, pad, t⟩, late⟩
  · exact Fine.after (.inl ⟨i, hs, held, z, _, _, t, site, by rw [lab, show e.1 = _ from t]; rfl⟩) later steady
  rcases (fair _ new).resolve_left none with ⟨_, _, _, _, _, t', _⟩ | ⟨d', _, _, _, s, n', o, t', -, j, -⟩
  · cases t.symm.trans t'
  cases t.symm.trans t'
  refine .inr ⟨d, _, _, _, s, n', o, t, j, ?_⟩
  have lives : (w.2.2.after C (w.1.core i) r x y.1).lives = w.2.2.lives := by
    obtain ⟨-, ⟨calm, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, _, was, -⟩ | ⟨_, _, _, _, _, _, _, -, -, e, -⟩⟩ :=
      (all (B.form (a := since w.2.1.2 (w.1.trace, w.2.1)) hs x once)).1
    · rw [calm]
    · rw [e]; unfold Flags.after; dsimp only; rw [show ((w.1.core i).put r _).runs r = _ from update_self ..]; dsimp only; split_ifs <;> rfl
    · exact (late _ _ _ was).elim
    · rw [e]; unfold Flags.after; split <;> first | rfl | (split_ifs <;> rfl) | simp_all
  rw [lab, show e.1 = _ from t, lives]; rfl
theorem sorted_ge : Sorted := fun E L kem F C moment A _ => by
  have left : (ideal F C moment).chance A = (lazy Cells.law ((flagged F C cell (looking F C) (starting C 6) A >>=
      judging F moment).via (by' src)) (fun _ => none) true).toReal := by
    rw [ideal, named_chance, routed F C moment src (fun _ _ => hidden 3 spot) (fun f s a o x => by
      rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl), ← flagged_plain, map_then]
    rfl
  have right : (sorted F C moment).chance A = (lazy Cells.law ((flagged F C cell (looking F C) (starting C 6) A >>=
      judging F moment).via (by' dst)) (fun _ => none) true).toReal := by
    rw [sorted, chance_on, routed F C moment dst (fun f s => steered f s spot) (fun f s a o x => by
      rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)]
    have host : sortedHost F C = flagging F C cell (sorting F C) := funext fun x => funext fun w => by cases x <;> rfl
    simp only [play, flagged, then_assoc, map_then, host]
    rfl
  refine left.trans_le (le_of_le_of_eq ?_ right.symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (Relabel.relabelled sited src dst Cells.law (fun _ _ _ => rfl)
    (fun e h => by simp [src, dst, h]) _ [] (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + 0) : a ≤ b := by simpa using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  let G : (y : Oracles ⊕ Entry L kem.CT) → Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (src e, e.1))
  have pull (q : Prog _ (Looks L kem.CT) Bool) : fixed g (q.via (by' src)) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  have kept (z : Oracles) (l) : (cell z : Prog _ (Looks L kem.CT) _).serve (note (mark sited)) l = (·, l) <$> cell z := rfl
  have noted := flagged_serve F C cell (looking F C) (starting C 6) (note (mark sited)) kept [] A
  have last (r l) : (judging F moment r).serve (note (mark sited)) l = (·, l) <$> judging F moment r := by
    rw [judging, Text.serve_map, Text.serve_via, serve_kept (r := cell) fun z => kept z l, map_twice, map_twice]
  have all := flagged_good F C cell (logged F C) ((fun y => (y.1.1, y.1.2, y.2)) <$> (starting C 6).serve (note (mark sited)) [])
    G (Good F C) (fun k m d => ?_) (good_step G) A
  · rw [pull, pull, one_mul, add_zero]
    refine le_add_right ?_
    conv_lhs => rw [← fst_note (mark sited) (flagged F C cell (looking F C) (starting C 6) A) []]
    rw [serve_then, noted, map_twice, map_then, map_then, then_map]
    simp only [last, map_twice]
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_le_avg fun r m => ?_
    by_cases both : Both F r.2.1.trace
    · obtain ⟨P, table, -, A, fine⟩ := (all r m).2.2 both
      simp only [fine_matched A fine, decide_true, Bool.and_true, id_map', le_refl]
    · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
      have := leaves_fixed G (P := (· = false)) (p := judging F moment (r.1, r.2.1, r.2.2.1.1, r.2.2.2)) (by
        rw [judging, strictly]
        refine Text.leaves_then (P := (· = false)) (Text.leaves_via ?_ _) fun _ e => by simp [sound, e]
        refine leaves_bind (P := (· = false)) (leaves_map _ fun _ => by simp [both]) fun _ e => ?_
        exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by simp [e]; rfl) _ m
      cases this
  · rw [fixed_map] at m
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have e : y.2 = [] := note_none (mark sited) (Law.calls_map.2 (calls_via (k := 0) (Out.calls_none _) fun e => e.elim)) G _ y my
    obtain ⟨k, u⟩ : ∃ k, y.1 = (issued C k, k, .start C 6 k.2) :=
      leaves_fixed G (leaves_served (P := fun z => ∃ k, z = (issued C k, k, Vault.start C 6 k.2)) (leaves_map _ fun k => ⟨k, rfl⟩) _ _) y my
    rw [u, e]
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, d.1, ?_, alive_start d.2 k.2, nofun⟩⟩
    exact { book_start (F := F) (C := C) d.2 k.2 with begun := nofun }
end Graupel.Reshare.Runs
