import Graupel.Proof.LastMessage.MirRight
import Graupel.Proof.Top.MirLastAll
open Graupel.LastMessage Graupel.Proof
/-! # Graupel: a message that the record holds as finished counts as signed -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
open Graupel.Proof.Up (beside avg_under)
open Graupel.LastMessage (Watched Tracks waveOf)
variable (F) in
/-- The view on which a signing run opens its commitments. -/
def viewOf (w : SigningRun) : Digest := F.hash (.request (F.hash (.bodies w.rid w.reply)) w.tries w.mu)
namespace Ground
/-- The last message d stands for steps W1, W2 and W3 of one run in the log. -/
def Shown (G : Ground F T N C) (events : List (Event (scheme F T N))) (d : Party × Last) : Prop := ∃ run msg k k' z z',
  Event.step (S := scheme F T N) d.1 run (.inl (.sign ⟨⟨G.table.pk, committee T N⟩, d.2.1.task.set, msg, .inr (d.2.1.rid, d.2.1.tries)⟩))
    (Output.openers (viewOf F d.2.1) k k') [.release (viewOf F d.2.1)] ∈ events ∧ G.mu msg = d.2.1.mu ∧
  Event.step (S := scheme F T N) d.1 run (.inr (Input.openers d.2.2.1)) (Output.valueShares z) [] ∈ events ∧
  Event.step (S := scheme F T N) d.1 run (.inr (Input.values d.2.2.2.1)) (Output.responseShares z') [] ∈ events
structure Late (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (H : Holding F T N) (s : Watched)
    (w : Under E T N C) : Prop where
  (rel : G.Rel c l H w) (began : G.Began c l) (tracks : Tracks G.low.R G.low.N G.mu s w.mem)
  shown : ∀ d ∈ s.closed, G.Shown c.log.events d
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H H' : Holding F T N} {s : Watched} {w : Under E T N C}
theorem Shown.mono {a b d} (h : G.Shown a d) (sub : a ⊆ b) : G.Shown b d :=
  let ⟨run, msg, k, k', z, z', u, v, x, y⟩ := h; ⟨run, msg, k, k', z, z', sub u, v, sub x, sub y⟩
theorem Late.added (h : G.Late c l H s w) (apart : Apart F l) (sub : H.log.events ⊆ H'.log.events) {d} (a : Added H H' s d) :
    G.Shown H'.log.events d := by
  obtain ⟨i, run, v', z, t, rid, v, live, a, e, hon, told, alive, lv, ev, wv, rfl⟩ := a
  rw [h.rel.log] at hon sub
  obtain ⟨bare, m⟩ := h.rel.members i fun m => hon ((h.rel.corrupt i).2 m)
  rw [bare] at told alive
  replace told : (State.run (c.state i) run).bare = .told t rid v live := told
  obtain ⟨live₀, was, rfl⟩ : ∃ y, State.run (c.state i) run = .told t rid v y ∧
      live = fun a => (y a).map fun v => (v.1.shown, v.2) := by
    cases q : State.run (c.state i) run <;> rw [q] at told <;> cases told
    exact ⟨_, rfl, rfl⟩
  rcases m with m | m
  swap; · cases (m.2.2.2.1 run).symm.trans was
  have tie := m.runs run
  rw [was] at tie
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · obtain ⟨_, _, _, _, u⟩ := alive
    cases (congrArg (Option.map Batch.bare) q).symm.trans u
  obtain ⟨y, hy⟩ : ∃ y, live₀ a = some y := by cases q : live₀ a; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  have try' := (tries a y hy).1
  cases wv.symm.trans (h.tracks.wave _ _ _ W (by rw [try']; rfl)).1
  rw [h.tracks.seeds _ _ o (by rw [try']; rfl)]
  obtain ⟨v₁, o', z', ⟨I, msg, v₀, k, k', first, hv₁, seen⟩, second, hv, seen'⟩ := h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at first hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, rfl, mu⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm)
  refine ⟨run, msg, k, k', z', z, sub ?_, mu, sub second, ev⟩
  have task : W.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  show Event.step i run (.inl (.sign ⟨_, W.task.set, msg, .inr (W.rid (links F T N C), W.tries)⟩)) _ _ ∈ _
  rw [task, ← waved.2.1.2.1]
  exact waved.2.1.2.1 ▸ first
theorem Late.unfinished (h : G.Late c l H s w) (apart : Apart F l) {f : Forgery types}
    (origin : f.origin = ⟨G.table.pk, committee T N⟩) (new : Unsigned F T N .answered c.log f)
    (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) : ¬ s.Finished G.low.R (G.mu f.msg) := by
  rintro ⟨e, m, mu, d, md, rid, mem, all⟩
  have named {j run hd S msg a v k k' n} (ev : Event.step (S := scheme F T N) j run (.inl (.sign ⟨hd, S, msg, a⟩))
      (Output.openers v k k') n ∈ c.log.events) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, u⟩)
  rw [h.tracks.opened] at m
  obtain ⟨⟨j, W⟩, hj, rfl⟩ := List.mem_map.1 m
  obtain ⟨t, msg, run, o, k, ev, mu', b, -⟩ := h.rel.logged _ hj
  obtain rfl := named ev (mu'.symm.trans mu)
  obtain ⟨value, W', m', wave, mem'⟩ := h.tracks.closed d md
  obtain ⟨t', -, -, -, -, -, -, b', takes⟩ := h.rel.logged _ m'
  have task : W.task = d.2.1.task := by
    rw [wave] at rid ⊢
    obtain ⟨⟨L, coin, p⟩, -, p₁, p₂, p₃⟩ := b; obtain ⟨⟨L', coin', q⟩, -, q₁, q₂, q₃⟩ := b'
    have := apart _ p₂ _ q₂ (HashInput.blocks.inj (apart _ p₃ _ q₃ rid.symm)).1
    dsimp only at p q this
    rw [p, q] at this
    exact congrArg Wide.Fixed.task (p.trans ((batch_inj apart p₁ q₁ this).trans q.symm))
  have set : d.2.1.task.set = t'.signers := by rw [wave]; exact congrArg Wide.Task.set b'.task
  have own : d.2.1.mu = G.mu f.msg := by
    obtain ⟨_, msg', _, _, _, _, u, v, -⟩ := h.shown _ (all j (task ▸ h.tracks.logged _ hj))
    rw [show d.2.1.rid = W.rid (links F T N C) from rid] at u
    rw [← v, h.began.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev u _ mem (wave ▸ mem')]
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.2.1.task.set, f.msg, .inr (d.2.1.rid, d.2.1.tries)⟩
  have did (j : Party) (mem : j ∈ d.2.1.task.set) (hon : j ∉ C) :
      Finished F T N c.log (viewOf F d.2.1, d.2.2.1, d.2.2.2.1) j r := by
    obtain ⟨run, msg, k, k', z, z', u, v, x, y⟩ := h.shown _ (all j (mem_sdiff.2 ⟨mem, hon⟩))
    obtain rfl := named u (v.trans own)
    exact ⟨⟨_, value⟩, run, z, z', ⟨_, _, u⟩, ⟨_, _, _, u, List.mem_singleton_self _⟩, x, y⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest c.log f.origin j :=
    fun z => z.2 ⟨j, rfl, (h.rel.corrupt j).2 mem, fun y => y.1⟩
  refine new _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, ?_, fun j mem hon => did j mem fun z => bad j z hon,
    fun _ j _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  swap
  · obtain rfl : _ = j := e
    obtain ⟨r', rfl, mem⟩ := h.rel.released _ _ _ _ _ _ ev m
    cases h.rel.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
  unfold Model.Enough
  refine le_trans (b := #t'.signers) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
  · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
  · by_cases z : j ∈ C
    exacts [.inr (bad j z), .inl (did j (set ▸ mem) z)]
end Ground

/-! ## The last step -/
theorem Low.blind_fin {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S) (w : Floor C S) (o)
    (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) :
    G.blind.fin o (G.up w) = PMF.pure (Sign.forgesOf (hashOf G.top) G.keys.table.pk o []) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  have value (pk mus) : fixed G.top (Up.Held.forging o pk mus) = .pure (Sign.forgesOf (hashOf G.top) pk o mus) := by
    have hash (y) : Yields (fixed G.top : Prog _ _ Bool → _) (Up.hashing call y) (hashOf G.top y) := fun _ => rfl
    refine Yields.fixed ?_
    cases o
    exacts [.pure _, (Sign.yields_verify hash _ _ _).bind (yields_then (Sign.yields_digest hash _ _) _)]
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (value ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {s : Watched} {w : Under E T N C}
def WinsLate (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧ (model F T N).Protects c.log (strictAt 4) f.origin) ∧
    Unsigned F T N .answered c.log f) ∧ Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem late_fin (f : Forgery types) : G.finLate f (c, l) = PMF.pure (decide (G.WinsLate c l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Oracle.H y)) (hashOf G.low.top y) := fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((goal F T N .answered f c).via fun z => call (Sum.inl z)) = .pure
      (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
        (model F T N).Protects c.log (strictAt 4) f.origin) ∧ Unsigned F T N .answered c.log f) :=
    (fixed_inl ..).trans (Yields.fixed (yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed (((Yields.of_fixed test).map _).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A forgery that wins the ideal game passes the record and wins the game below. -/
theorem late_last (d : G.Dealt) (h : G.Late c l H s w) (f : Forgery types) :
    G.finLate f (c, l) ≤ G.rightLate.fin f (H, (G.pk, s), G.low.up w) := by
  rw [late_fin]
  by_cases win : G.WinsLate c l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.rel.origin prot
  rw [h.rel.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ?_))
  rw [if_pos light]
  refine (gives_mu G.pk f.msg _ _ _ _).trans ((val_pure ..).trans ?_)
  refine (congrArg (G.low.blind.fin · _) (if_neg (h.unfinished apart origin new strict))).trans ((G.low.blind_fin w _
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig)) [] = true :=
    decide_eq_true ⟨valid, List.not_mem_nil⟩
  rw [yes]
  simp
end Ground
end Graupel.Mirror
