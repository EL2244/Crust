import Graupel.Flat.Proof.Mirror.Rel
/-! # Flat Graupel: the relation between both games, and their last step -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

variable (F T N C) in
def leftGame (g : Tables) := (ideal F T N C true).fix g
variable (F T N C) in
def rightGame (g : Tables) := (low F T C g).under (toSteps F T N C) fun e => e.elim
/-- The other messages on which an honest party ran R1. -/
def others (w : Log (scheme F T N)) (msg : Bytes) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.keyShares _) _ => if r.msg = msg then none else some r.msg | _ => none
namespace Ground
variable (G : Ground F T N C) (w : Log (scheme F T N)) (s : Party → State E) (num : Party → ℕ → ℕ) (l : Seen E) (cl : Closed)
  (u : Lots) (o : Owners)
/-- What holds of the log, the parties' states, the numbers of their runs and the state below. -/
structure Rel : Prop where
  pub : w.pub = G.d.table
  corrupt : ∀ i : Party, w.Corrupt i ↔ i ∈ C
  noted : ∀ i r x y n, Event.step i r x y n ∈ w.events → n = notes y
  once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t'
  released : ∀ i r m, w.Noted i r m → ∃ rid I μ S, G.Signs w.events i r rid I μ S
  fresh : ∀ h, blocks F T N .own w ≤ h.2.val → u h = .new
  members : ∀ i : Party, i ∉ C → G.Member w.events u o i (s i) (num i)
  entered : ∀ e ∈ cl, G.Entered w.events e
def leftState : (leftGame F T N C G.g).σ := ((w, s), G.d.κ, l)
def rightState : (rightGame F T N C G.g).σ := (((w, fun i => bare (G.d.z i) (s i)), num), under F T C G.g G.d l cl u)
abbrev shake (y : Bytes) : Out := G.g (.inl (.inl (.inner (.inl (.H y)))))
/-- What a win of the ideal game means. -/
def Wins (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf G.shake w.pub.pk
  (((Sign.Valid G.shake f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧ (model F T N).Protects w (strictAt 4) f.origin) ∧
    ∀ y : Mark, y.Holds G.d.κ → (model F T N).New w (w.Released y) true 4 f) ∧ Apart F l ∧ μ f.msg ∉ (others w f.msg).map μ
variable {G w s num l cl u o}
theorem Rel.origin (h : G.Rel w s num cl u o) {f : Forgery types} (p : (model F T N).Protects w (strictAt 4) f.origin) :
    f.origin = ⟨G.d.table.pk, committee T N⟩ := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, o, n, ev, m⟩
  · exact e.trans (congrArg (fun T' : Table => (⟨T'.pk, committee T N⟩ : Threshold.Holding types)) h.pub)
  · have none (o : Output) (k : PK) : Note.key k ∉ notes o := by cases o <;> simp [notes]
    exact (none o _ (h.noted _ _ _ _ _ ev ▸ m)).elim
theorem Rel.unfreed (h : G.Rel w s num cl u o) {f : Forgery types} (origin : f.origin = ⟨G.d.table.pk, committee T N⟩)
    (new : ∀ y : Mark, y.Holds G.d.κ → (model F T N).New w (w.Released y) true 4 f)
    (strict : G.mu f.msg ∉ (others w f.msg).map G.mu) : G.mu f.msg ∉ Notes.freed C (⟨l, cl⟩ : Notes E) G.d.κ := fun m => by
  obtain ⟨⟨i, S, y⟩, v, mu⟩ := List.mem_map.1 m
  obtain ⟨m, all⟩ := List.mem_filter.1 v
  obtain ⟨holds, all⟩ := of_decide_eq_true all
  obtain ⟨-, ⟨takes, -⟩, -⟩ := h.entered _ m
  let r : Request types := ⟨⟨G.d.table.pk, committee T N⟩, S, f.msg, .inr (y.rid, y.attempts)⟩
  have did (j : Party) (mem : j ∈ S) (hon : j ∉ C) : w.Released y j r := by
    obtain ⟨run, ⟨-, msg, k, ev, mu'⟩, noted⟩ := h.entered _ (all j (mem_sdiff.2 ⟨mem, hon⟩))
    obtain rfl : msg = f.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, mu'.symm.trans mu⟩)
    exact ⟨j, rfl, run, ⟨_, _, ev⟩, noted⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest w f.origin j :=
    fun z => z.2 ⟨j, rfl, (h.corrupt j).2 mem, fun y => y.1⟩
  refine new _ holds f.origin .first ⟨r, ⟨origin.symm, rfl⟩, ?_, fun j mem hon => did j mem fun z => bad j z hon,
    fun _ j _ ⟨_, _, e, run, st, noted⟩ => ⟨?_, nofun⟩⟩
  swap
  · obtain rfl : _ = j := e
    obtain ⟨_, _, _, _, takes', _, _, ev, -⟩ := h.released _ _ _ noted
    have same := congrArg Request.signers (Command.sign.inj (h.once _ _ _ _ st ⟨_, _, ev⟩))
    exact same.symm ▸ takes'.1
  unfold Model.Enough
  refine le_trans (b := #S) (by rw [origin]; exact takes.2.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
  · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2.2 j mem⟩
  · by_cases z : j ∈ C
    exacts [.inr (bad j z), .inl (did j mem z)]
/-- The tables, for code that has no game below it. -/
def cells (g : Tables) : (z : Empty ⊕ Cell) → Two Nothing Cell.Ans z | .inl _ => () | .inr c => g c
theorem fixed_raise (g : Tables) (p : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) α) : fixed g (raise p) = fixed (cells g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]
theorem fixed_ora (g : Tables) (p : Prog Oracle Oracle.Ans α) :
    fixed (cells g) (p.via fun z => call (Sum.inr (Sum.inl z))) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem left_fin (f : Forgery types) :
    (leftGame F T N C G.g).fin f (G.leftState w s l) = PMF.pure (decide (G.Wins w l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed (fun z : Oracle => G.g (.inl z)) : Prog _ _ δ → _)
    (call (Sum.inl (Top.inner (.inl (.H y))))) (G.shake y) := fun _ => rfl
  have cell (y) : Yields (fixed (cells G.g) : Prog _ _ Bool → _)
    (call (Sum.inr (Sum.inl (Sum.inl (Top.inner (.inl (.H y))))))) (G.shake y) := fun _ => rfl
  have test : fixed (cells G.g) ((goal F T N f ⟨w, s, G.d.κ⟩).via fun z => call (Sum.inr (Sum.inl z))) = .pure
      (((Sign.Valid G.shake f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
        (model F T N).Protects w (strictAt 4) f.origin) ∧ ∀ y : Mark, y.Holds G.d.κ → (model F T N).New w (w.Released y) true 4 f) :=
    (fixed_ora ..).trans (Yields.fixed (yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _))
  refine congrArg (· true) ((fixed_raise ..).trans (Yields.fixed ?_))
  refine Yields.bind ((Yields.of_fixed test).map _) ?_
  refine Yields.bind (Sign.yields_digest cell _ _) ?_
  refine Yields.bind (yields_loop (Sign.yields_digest cell _) _ []) fun k => congrArg (fun b => fixed (cells G.g) (k b)) ?_
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
theorem low_fin (a : Signer.Output) : (low F T C G.g).fin a (under F T C G.g G.d l cl u) = PMF.pure
    (Sign.forgesOf G.shake G.d.table.pk a (Notes.freed C (⟨l, cl⟩ : Notes E) G.d.κ) && decide (Apart F l)) true := by
  have : Gives (base G.g) u (ending F C G.d askTop a ⟨l, cl⟩)
      (Sign.forgesOf G.shake G.d.table.pk a (Notes.freed C (⟨l, cl⟩ : Notes E) G.d.κ) && decide (Apart F l)) := fun _ _ => by
    refine .map _ ?_
    cases a
    exacts [.pure _, (Sign.yields_verify (fun _ => gives_top _ _ _) _ _ _).bind
      (yields_then (Sign.yields_digest (fun _ => gives_top _ _ _) _ _) _)]
  exact (this.val _).trans (Up.fin_on ..)
/-- A forgery that wins the ideal game wins the game below. -/
theorem last_le (h : G.Rel w s num cl u o) (f : Forgery types) :
    (leftGame F T N C G.g).fin f (G.leftState w s l) ≤ (rightGame F T N C G.g).fin f (G.rightState w s num l cl u) := by
  rw [left_fin]
  by_cases win : G.Wins w l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.origin prot
  rw [h.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((low_fin _).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf G.shake G.d.table.pk (some (f.msg, f.sig)) (Notes.freed C (⟨l, cl⟩ : Notes E) G.d.κ) = true :=
    decide_eq_true ⟨valid, h.unfreed origin new strict⟩
  rw [yes]
  simp [apart]
end Ground
end Graupel.Flat.Mirror
