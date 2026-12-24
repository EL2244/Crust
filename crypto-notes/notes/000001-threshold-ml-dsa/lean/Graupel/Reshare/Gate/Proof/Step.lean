import Graupel.Proof.Resharing.LiveStep
import Graupel.Proof.Resharing.OutCount
import Graupel.Proof.Resharing.TopLog
import Graupel.Reshare.Gate.Statement
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing: what a step does with the tags on a dealing -/
noncomputable section
namespace Graupel.Reshare.Gate
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Reshare.Out Graupel.Reshare.Runs
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {CT α : Type} {s : Seat L}
  {a : Now E L kem.CT} {r : ℕ}

def dealing : Ask E L CT → Bool | .key (.tag _ ⟨_, _, _, .dealt, _, _⟩) => true | _ => false
/-- No tag on a dealing was sent between a and b. -/
def Calm (a b : Now E L kem.CT) : Prop := ∀ e ∈ b.vault.sent, e ∈ a.vault.sent ∨ e.2.name ≠ .dealt
theorem paths_calm {p : Steps E L kem.CT α} (h : Law.Calls dealing p 0) : ∀ b, Calm a b → Paths F C s p b fun _ b => Calm a b := by
  induction p with
  | ret => exact fun _ => id
  | draw _ _ ih => exact fun b u y m => ih y (h y m) b u
  | ask x _ ih =>
    refine fun b u y b' e => ih y (by simpa using h.2 y) b' ?_
    have same (z : b'.vault.sent = b.vault.sent) : Calm a b' := fun e m => u e (z ▸ m)
    rcases x with z | x | x
    · exact e ▸ u
    · exact same (by rw [e.2])
    · have acts := e.2.1
      cases x
      case tag ref x _ =>
        refine fun t m => (acts.2.2 t m).elim (u t) fun z => .inr fun n => ?_
        have one := h.1
        rw [z.2] at n
        clear * - one n
        obtain ⟨_, _, _, name, _, _⟩ := x
        cases n
        exact absurd one (by simp [dealing])
      case test => exact same (by rw [acts.1])
      case send => exact same acts.1
      case link => exact same acts.1
      case keep => exact same acts.1
      all_goals exact same (by rw [show b'.vault = b.vault from acts])
variable (F) in
/-- What a step of the run r of s shows. -/
structure Did (s : Seat L) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (a : Now E L kem.CT)
    (y : Moved E L kem.CT) (b : Now E L kem.CT) : Prop where
  tags : ∀ e ∈ b.vault.sent, e ∈ a.vault.sent ∨ e.2.name ≠ .dealt ∨
    ∃ o p t, c.runs r = .joined o e.2.rid ∧ o.me = e.2.sender ∧ y.1 = .inr (.points p t)
  bytes : ∀ z, y.1 = .inr (.bytes z) → ∃ o d, c.runs r = .joined o d ∧ 128 ≤ o.me.val ∧ ∀ k, o.q.Old k → k ≠ o.me → ∀ n,
    (a.vault.ring s).key (o.ref r k) = .inr n → (n, o.tagIn d .dealt d k k) ∈ a.vault.sent
  join : ∀ u caps t, x = .inr (.inr (.greetings u caps)) → y.1 = .inr (.tags t) →
    ∃ o tid d, y.2.runs r = .joined o d ∧ Listed F b.trace (.run tid u) d
  role : ∀ o tid n, y.2.runs r = .greeted o tid n → c.runs r = .greeted o tid n ∨ x = .inl (asking c.table.pk o.q)
theorem Calm.refl : Calm a a := fun _ => .inl
theorem calm_bind {β : Type} {p : Steps E L kem.CT α} {f : α → Steps E L kem.CT β} {b Q} (u : Calm a b) (h : Law.Calls dealing p 0)
    (k : ∀ y b', Calm a b' → Paths F C s (f y) b' Q) : Paths F C s (p >>= f) b Q := (paths_calm h b u).bind k
theorem calm_map {β : Type} {p : Steps E L kem.CT α} {f : α → β} {b} {Q : β → Now E L kem.CT → Prop} (u : Calm a b)
    (h : Law.Calls dealing p 0) (k : ∀ y b', Calm a b' → Q (f y) b') : Paths F C s (f <$> p) b Q := (paths_calm h b u).map k
theorem did_advance (c : Core E L) (x : Msg kem.CT) :
    Paths F C s (advance c r x) a fun y b => Did F s c r (.inr (.inr x)) a (.inr y.1, y.2) b := by
  have tags (o : Role L) (P rid name view) (h : name ≠ .dealt) :
      Law.Calls (dealing (E := E) (CT := kem.CT)) (o.tags r P rid name view) 0 :=
    free_whenever fun _ => free_call (by cases name <;> first | rfl | exact (h rfl).elim)
  have heard (o : Role L) (P rid name view t) : Law.Calls (dealing (E := E) (CT := kem.CT)) (o.heard r P rid name view t) 0 :=
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
  have links (caps : Number → Option kem.CT) (me tid) : Law.Calls (dealing (L := L))
      (each 256 fun j => (caps j).elim (pure ()) fun got => keys (E := E) (.link r me j tid got)) 0 :=
    calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call rfl]
  have put (z : Stage L) : (c.put r z).runs r = z := update_self ..
  have calm {x b out} {c' : Core E L} (u : Calm a b) (h : ∀ z, out ≠ .bytes z) (h' : ∀ v caps t, x = .greetings v caps → out ≠ .tags t)
      (h'' : ∀ o tid n, c'.runs r = .greeted o tid n → c.runs r = .greeted o tid n) : Did F s c r (.inr (.inr x)) a (.inr out, c') b :=
    ⟨fun e m => (u e m).imp id .inl, fun z e => (h z (Sum.inr.inj e)).elim,
      fun v caps t e e' => (h' v caps t (Sum.inr.inj (Sum.inr.inj e)) (Sum.inr.inj e')).elim, fun o tid n e => .inl (h'' o tid n e)⟩
  have stop {x b} (u : Calm a b) : Did F s c r (.inr (.inr x)) a (.inr .dropped, c.put r .idle) b :=
    calm u nofun nofun fun _ _ _ e => nomatch (put _).symm.trans e
  have still {b G} (u : Still a b G) : Calm a b := fun e m => .inl (u.2.1 ▸ m)
  have late {z : Stage L} (h : ∀ o tid n, z ≠ .greeted o tid n) (o tid n) (e : (c.put r z).runs r = .greeted o tid n) :
      c.runs r = .greeted o tid n := (h _ _ _ ((put z).symm.trans e)).elim
  cases h : c.runs r <;> cases x <;> simp only [advance, h]
  case greeted.greetings o tid n u caps =>
    refine paths_ite (fun _ => ?_) fun _ => stop .refl
    refine (paths_hash _).bind fun d a₁ ⟨hd, e₁⟩ => ?_
    have u₁ : Calm a a₁ := by rw [e₁]; exact fun _ => .inl
    refine ((paths_calm (links ..) a₁ u₁).and (paths_more (l := a₁.trace) _ _ (.refl _))).bind fun _ a₂ g => ?_
    refine ((paths_calm (tags o _ d .joined d nofun) a₂ g.1).and (paths_more _ _ g.2)).map fun t b g => ?_
    refine ⟨fun e m => (g.1 e m).imp id .inl, nofun, ?_, fun _ _ _ e => nomatch (put _).symm.trans e⟩
    rintro _ _ _ ⟨⟩ -
    exact ⟨o, tid, d, put _, g.2.2.subset (by rw [e₁]; exact List.mem_cons_self), hd⟩
  case joined.tags o d t =>
    refine paths_ite (fun _ => stop .refl) fun _ => calm_bind .refl (heard ..) fun _ a₁ u => paths_ite (fun _ => ?_) fun _ => stop u
    refine calm_bind u (by exact free_call rfl) fun _ a₂ u => calm_bind u (by exact free_whenever fun _ => free_call rfl)
      fun _ a₃ u => paths_tags.map fun _ b g => ?_
    refine ⟨fun e m => ?_, nofun, nofun, fun _ _ _ e => nomatch (put _).symm.trans e⟩
    rcases g.2.2.2 e m with z | ⟨k, -, -, -, z⟩
    · exact (u e z).imp id .inl
    · exact .inr (.inr ⟨o, _, _, by rw [z]; exact h, by rw [z]; rfl, rfl⟩)
  case joined.points o d x t =>
    refine paths_ite (fun ok => (paths_heard fun _ => False).bind fun y a₁ ⟨u, got⟩ =>
      paths_ite (fun pass => ?_) fun _ => stop (still u)) fun _ => stop .refl
    refine calm_bind (still u) (by exact free_whenever fun _ => free_call rfl) fun _ a₂ u =>
      calm_bind u (by exact free_call rfl) fun _ b u => ?_
    exact ⟨fun e m => (u e m).imp id .inl, fun _ _ => ⟨o, d, h, ok.1, got pass⟩, nofun, fun _ _ _ e => nomatch (put _).symm.trans e⟩
  case added.bytes =>
    refine paths_ite (fun _ => ?_) fun _ => stop .refl
    refine calm_bind .refl (by exact free_call rfl) fun _ a₁ u => calm_bind u (by exact free_call rfl) fun _ a₂ u =>
      calm_map u (by exact tags _ _ _ _ _ nofun) fun _ b u => ?_
    exact calm u nofun nofun (late nofun)
  case weighed.tags =>
    refine calm_bind .refl (heard ..) fun _ b u => paths_ite (fun _ => ?_) fun _ => stop u
    exact calm u nofun nofun (late nofun)
  case listed.lists =>
    refine paths_ite (fun _ => ?_) fun _ => stop .refl
    refine calm_bind .refl (by exact free_call rfl) fun _ a₁ u => calm_bind u (by exact free_call rfl) fun _ a₂ u =>
      calm_bind u (by exact free_call rfl) fun _ a₃ u => calm_map u (by exact tags _ _ _ _ _ nofun) fun _ b u => ?_
    exact calm u nofun nofun (late (z := .idle) nofun)
  all_goals exact calm .refl nofun nofun fun _ _ _ => id
theorem did_step (c : Core E L) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Paths F C s (c.step r x) a (Did F s c r x a) := by
  have same : Did F s c r x a (.inr .refused, c) a := ⟨fun _ => .inl, nofun, nofun, fun _ _ _ => .inl⟩
  unfold Core.step
  dsimp only
  split
  · exact same
  · cases c.held
    · exact same
    exact (paths_calm (Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun y => by
      cases y <;> exact calls_call _ le_rfl) (Nat.zero_le _)) a .refl).map fun _ b u =>
        ⟨fun e m => (u e m).imp id .inl, nofun, nofun, fun _ _ _ => .inl⟩
  next q e =>
    refine paths_ite (fun _ => ?_) fun _ => same
    cases c.role q
    · exact same
    refine Paths.map (P := fun (y : Reply kem.CT × Core E L) b => Calm a b ∧ ∃ u caps me z tid,
      y = (.greeting u caps, c.put r (.greeted ⟨q, me, z⟩ tid u))) (fun _ _ => ?_) ?_
    · show Paths F C s (digestOf _ >>= _) a _
      refine calm_bind .refl (by exact free_call rfl) fun _ a₁ u => calm_bind u (by exact free_call rfl) fun _ a₂ u =>
        calm_bind u (by exact free_whenever fun _ => free_call rfl) fun _ b u => ?_
      exact ⟨u, _, _, _, _, _, rfl⟩
    · rintro _ b ⟨u, _, _, _, _, _, rfl⟩
      refine ⟨fun e m => (u e m).imp id .inl, nofun, nofun, fun o tid n z => .inr ?_⟩
      cases (update_self ..).symm.trans z
      exact Mirror.action_order e
  next m e =>
    obtain rfl := action_msg e
    exact (did_advance c m).map fun _ _ => id
def Late : Stage L → Prop | .added .. | .weighed .. | .listed .. => True | _ => False
/-- A run is past round 4 only from the step that sends the bytes. -/
theorem step_late (c : Core E L) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Leaves (fun y =>
    (Late (y.2.runs r) ∨ ∃ z, y.1 = .inr z ∧ Goes z) → Late (c.runs r) ∨ ∃ b, y.1 = .inr (.bytes b)) (c.step r x) := by
  have same {o : Output ⊕ Reply kem.CT} {c' : Core E L} (e : c'.runs r = c.runs r) (no : ∀ z, o = .inr z → ¬ Goes z) :
      (Late (c'.runs r) ∨ ∃ z, o = .inr z ∧ Goes z) → Late (c.runs r) ∨ ∃ b, o = .inr (.bytes b) :=
    fun u => .inl (u.elim (e ▸ ·) fun ⟨z, a, b⟩ => (no z a b).elim)
  have early {o : Reply kem.CT} {z : Stage L} (h : ¬ Late z) (no : ¬ Goes o) :
      (Late ((c.put r z).runs r) ∨ ∃ y, (Sum.inr o : Output ⊕ _) = .inr y ∧ Goes y) →
        Late (c.runs r) ∨ ∃ b, (Sum.inr o : Output ⊕ _) = .inr (.bytes b) := by
    rintro (u | ⟨_, ⟨⟩, u⟩)
    exacts [(h (by simpa [Core.put] using u)).elim, (no u).elim]
  unfold Core.step
  dsimp only
  split
  · exact same rfl (by rintro _ ⟨⟩; exact id)
  · cases c.held
    exacts [same rfl (by rintro _ ⟨⟩; exact id), leaves_map _ fun _ => same rfl nofun]
  · split_ifs; swap; · exact same rfl (by rintro _ ⟨⟩; exact id)
    cases c.role _; · exact same rfl (by rintro _ ⟨⟩; exact id)
    refine Text.leaves_then (P := fun y => ∃ a b o t, y = (.greeting a b, c.put r (.greeted o t a))) ?_ ?_
    · unfold greet
      iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact ⟨_, _, _, _, rfl⟩
    · rintro _ ⟨a, b, o, t, rfl⟩
      exact early id id
  refine Text.leaves_then (P := fun y : Reply kem.CT × Core E L => (Late (y.2.runs r) ∨ ∃ z, (Sum.inr y.1 : Output ⊕ _) = .inr z ∧ Goes z) →
    Late (c.runs r) ∨ ∃ b, (Sum.inr y.1 : Output ⊕ _) = .inr (.bytes b)) ?_ fun _ => id
  unfold advance
  dsimp only
  split
  case h_7 => exact same rfl (by rintro _ ⟨⟩; exact id)
  case h_4 | h_5 | h_6 => exact Graupel.Out.leaves_mono (leaves_true _) fun _ _ _ => .inl (by rw [‹c.runs r = _›]; trivial)
  all_goals repeat' first
    | exact early id id | exact leaves_map _ fun _ => early id id | exact fun _ => .inr ⟨_, rfl⟩
    | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
end Graupel.Reshare.Gate
