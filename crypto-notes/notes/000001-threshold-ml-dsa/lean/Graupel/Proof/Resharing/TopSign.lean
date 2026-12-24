import Graupel.Proof.Resharing.LiveStep
import Graupel.Proof.Resharing.SigAll
import Graupel.Proof.Resharing.TopHost
import Graupel.Proof.Resharing.TopLog
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a step of signing keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}

theorem bad_iff {p : L.Place} {j : Party} : j ∈ bad C p.val ↔ (p, j) ∈ C := by
  simp only [bad, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨q, e, m⟩ => Fin.ext e ▸ m, fun m => ⟨p, rfl, m⟩⟩
theorem kept_bad {p : L.Place} {j : Party} (m : j ∈ kept C p.val) : (p, j) ∈ C := by
  unfold kept at m
  split_ifs at m with a b
  exacts [bad_iff.1 (a ▸ m), bad_iff.1 (mem_filter.1 m).1, (notMem_empty _ m).elim]
theorem kept_iff {p : L.Place} {j : Party} (few : Tolerated C p.val) (lt : j.val < L.n p) : j ∈ kept C p.val ↔ (p, j) ∈ C := by
  refine ⟨kept_bad, fun m => ?_⟩
  unfold kept
  split_ifs with a
  exacts [a ▸ bad_iff.2 m, mem_filter.2 ⟨bad_iff.2 m, lt⟩]
theorem global_more {B : Base' F C} {l l' : Seen E} {w} (h : B.Global l w) (sub : l ⊆ l') : B.Global l' w :=
  ⟨h.e, h.cap, h.fresh, h.lots, h.spaced, fun n U m => let ⟨k, t, a, b⟩ := h.tasks n U m; ⟨k, t, a, sub b⟩,
    fun x m => ⟨(h.inputs x m).1, fun y z => sub ((h.inputs x m).2 y z)⟩⟩
theorem after_sign (f : Flags L) (c c' : Core E L) (r) (x : In L kem) (out) : f.after C c r x (.inl out, c') = f :=
  after_calm (y := (.inl out, c')) nofun nofun nofun f
theorem fixed_steered (t : (c : Spot L kem.CT) → c.Ans) (f : Flags L) (s n o) (x : PrfInput) :
    fixed t (steered f s call n o (.base x)) = match x with
      | .coins a b c d => PrfInput.dist (.coins a b c d)
      | x => .pure (t (if f.Holds s then .inr o else .inl (ownCell o), .base x)) := by
  unfold steered
  cases x
  case coins => rw [hidden_coins]; exact PMF.bind_pure _
  all_goals
    rw [hidden_base]
    exacts [rfl, nofun]
theorem apart_base {l : Trace E L} (h : Both F l) : Graupel.Apart F.base l.base := fun x a y b e =>
  Sum.inl.inj (h.1 _ (mem_hashed' a) _ (mem_hashed' b) e)
section
variable {P : Past L} {core : Seat L → Core E L} {l l' : Trace E L} {v : Vault L kem.CT} {table : Table}
  {Begun Begun' : Seat L → ℕ → Prop} {s : Seat L}
/-- The stored keys of an honest machine are hidden but for those with corrupt parties. -/
theorem held_hidden (B : Book F C P core l v table Begun) (hs : s ∉ C) {st} (h : st ∈ (core s).held) (j : Party)
    (lt : j.val < L.n s.1) : ((v.ring s).held j).getLeft? = none ↔ (s.1, j) ∉ C := by
  rw [Sum.getLeft?_eq_none_iff]
  obtain ⟨-, -, -, -, -, ⟨z, -, -, all⟩ | ⟨r, o, w, k, ls, jn, me, -, -, -, -, st⟩⟩ := B.held s hs _ h
  · have := all j
    rw [z]
    split_ifs at this with c
    · simpa [c] using this
    · simp [this, c]
  by_cases e : j = s.2
  · subst e; simp [st.1, hs]
  have seat : s = (o.q.new, s.2) := by
    have := (B.joined _ _ _ _ jn).1.2.2.1
    rwa [me, seat_new _ (new_ge _), party_new] at this
  have hid := (B.joined _ _ _ _ jn).2.2 (newNo j) ⟨fun u => e (new_inj (u.trans me)),
    .inl ⟨new_ge _, by rw [party_new]; rwa [seat] at lt⟩⟩
  rw [seat_new _ (new_ge _), party_new, show o.q.new = s.1 by rw [seat]] at hid
  rw [← hid]
  cases m : (v.ring s).made r (newNo j) with
  | inl y => simpa using (st.2 j e).2 (by rw [m]; rfl)
  | inr n => simp [(st.2 j e).1 n m]
theorem book_signed (B : Book F C P core l v table Begun) (begun : ∀ s r, Begun s r → Begun' s r) (hs : s ∉ C) {st st' : State E}
    (held : (core s).held = some st) (same : st'.secrets = st.secrets) (runs : l'.runs = l.runs) (base : l.base ⊆ l'.base)
    (tasks : ∀ h t, .task h t ∈ l'.base → .task h t ∈ l.base ∨ h = st.secrets.handle) :
    Book F C P (update core s { core s with held := some st' }) l' v table Begun' :=
  (B.turn (fresh := fun _ _ _ _ m => runs ▸ m) (c' := { core s with held := some st' }) (l' := l') (s := s) (r := 0) .refl (.same rfl)
    (runs ▸ List.Subset.refl _) base begun ⟨rfl, rfl⟩ (fun _ _ => rfl) (.inl rfl) (B.idle _ _) (.inl ⟨rfl, rfl⟩) (.inl rfl)
    (fun _ => .inl) (fun l t => (B.stage s 0).later l t (runs ▸ List.Subset.refl _) rfl rfl rfl rfl)
    (.inl ⟨by rw [held]; exact congrArg some same, rfl, rfl⟩) fun k t m => (tasks k t m).imp id fun e =>
      ⟨hs, st', rfl, by rw [same, e]⟩).1
theorem alive_signed {f : Flags L} (A : Alive F C f P core l v) {st st' : State E} (held : (core s).held = some st)
    (same : st'.secrets = st.secrets) (runs : l'.runs = l.runs) :
    Alive F C f P (update core s { core s with held := some st' }) l' v := by
  have some (s') : (update core s { core s with held := some st' } s').held.isSome = (core s').held.isSome := by
    by_cases e : s' = s
    · subst e; rw [update_self, held]; rfl
    · rw [update_of_ne e]
  have stay : Stay core (update core s { core s with held := .some st' }) := fun s' z m => by
    by_cases e : s' = s
    · subst e; rw [update_self]; cases held.symm.trans m; exact ⟨st', rfl, same⟩
    · rw [update_of_ne e]; exact ⟨z, m, rfl⟩
  refine ⟨fun x q j m => some _ ▸ A.olds x q j m, fun s' r o tid x e => A.greeted s' r o tid x ?_, fun s' r o d j m =>
    (A.dealer s' r o d j m).imp_left (·.stay stay), fun s' r o d y j ran => A.lives s' r o d y j (ran.mono (runs ▸ List.Subset.refl _)),
    A.listed, fun s' => some s' ▸ A.holders s'⟩
  by_cases z : s' = s
  · subst z; rwa [update_self] at e
  · rwa [update_of_ne z] at e
end
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {f : Flags L} {a : Players F} {v : Vault L kem.CT} {H : Holding F}
  {d : Deep E C} {site : Digest → ℕ × Digest × ℕ} {w w' : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L}
theorem Handed.signed {table core l u n n' s} {st st' : State E} {base} {numbers} (h : g.Handed κ table f P core l u d n) (le : n ≤ n')
    (held : (core s).held = some st) (same : st'.secrets = st.secrets) :
    g.Handed κ table f P (update core s { core s with held := some st' }) { l with base := base } { u with numbers := numbers } d n' := by
  refine ⟨h.next.trans le, h.drew, h.drawn, h.named, fun s' r => ?_, h.echo, h.lists, h.reads, fun s' hs e => ?_⟩
  · have := h.process s' r
    by_cases e : s' = s
    · subst e
      have share : (update core s' { core s' with held := some st' } s').held.elim 0 (·.secrets.share) =
          (core s').held.elim 0 (·.secrets.share) := by rw [update_self, held]; exact congrArg Secrets.share same
      rw [show (update core s' { core s' with held := some st' } s').runs r = (core s').runs r by rw [update_self]]
      revert this
      cases (core s').runs r <;> first
        | exact id
        | exact fun z b => (z b).trans (congrArg (fun y => ite _ (Offsets.Proc.old _ _ y) _) share.symm)
    · rw [show (update core s { core s with held := some st' } s').runs r = (core s').runs r by rw [update_of_ne e]]
      revert this
      cases (core s').runs r <;> simp only [Process, update_of_ne e] <;> exact id
  · by_cases z : s' = s
    · subst z; rw [update_self] at e; cases e
    · rw [update_of_ne z] at e; exact h.disk s' hs e
/-- The state of both games after a step that signs. -/
theorem Rel.signed (h : g.Rel κ f a v H d site w P) {s r} {x : In L kem} (ok : Allowed F a.log s r x) {st st' : State E}
    (held : (a.core s).held = some st) (same : st'.secrets = st.secrets) (signs : Signs st') {base : Seen E} (sub : a.trace.base ⊆ base)
    (tasks : ∀ h t, .task h t ∈ base → .task h t ∈ a.trace.base ∨ h = st.secrets.handle) {out : Output} {n : Numbers}
    (opens : ∀ v a k, out = .openers v a k → ∃ q, x = .inl (.sign q) ∧ s ∈ q.signers)
    (next : w'.mem.next ≤ blocks (a.log.add (.step s r x (Sum.inr Reply.refused) [])))
    (global : (g.at' κ d site).Global base w') (frame : Frame w w' (s.1.val, s.2))
    (me : f.Holds s → (g.holder κ s v d site st).Sound s.2 ∧ (g.holder κ s v d site st).Member base w' s.2 st' n ∨
      s.1 = 0 ∧ Outside (L.n 0) s.2 st')
    (logs : ∀ e ∈ w'.mem.log, e ∈ w.mem.log ∨ Logged (g.at' κ d site)
      (a.log.add (.step s r x (Sum.inl out) (notes a.log.pub.1.pk (Sum.inl out : Output ⊕ Reply kem.CT)))) base e) :
    g.Rel κ f (Out.after F a s r x (.inl out, { a.core s with held := some st' }) { a.trace with base := base }) v
      ⟨H.log.add (.step s r x (Sum.inl out) (notes H.log.pub.1.pk (Sum.inl out : Output ⊕ Reply kem.CT))),
        update H.core s (Core.veil f { a.core s with held := some st' }),
        { H.ghost with numbers := update H.ghost.numbers s n }, v, f⟩ d site w' P := by
  have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
  have calm : f.after C (a.core s) r x (.inl out, { a.core s with held := some st' }) = f := after_sign ..
  have key := h.after (d' := d) (site' := site) (w' := w') (P' := P) (l' := { a.trace with base := base }) (v' := v)
    (u := { H.ghost with numbers := update H.ghost.numbers s n }) ok (y := (.inl out, { a.core s with held := some st' }))
    ⟨fun _ _ => rfl, fun _ => .inl, nofun, fun _ m => by cases m; exact signs⟩ ⟨rfl, rfl, fun _ _ => rfl, .inl, nofun, rfl⟩ rfl
  rw [calm] at key
  refine key (fun _ _ => rfl) (fun _ _ _ e => opens _ _ _ (Sum.inl.inj e)) nofun rfl
    next ⟨book_signed h.ties.book (fun _ _ => began_add _ _ _ _ _ _) hs held same rfl sub tasks, global, h.ties.short,
      fun s' hs' z m live => ?_, h.ties.handed.signed ((Nat.le_add_right ..).trans (requests_add ..).ge) held same,
      alive_signed h.ties.alive held same rfl⟩ fun e m => ?_
  · by_cases e : s' = s
    · subst e
      rw [update_self] at m
      cases m
      refine ⟨same ▸ (h.ties.members _ hs st held live).1, ?_⟩
      have me := me live
      unfold holder at me ⊢
      dsimp only
      rw [update_self, same]
      exact me
    · rw [update_of_ne e] at m
      obtain ⟨at', u⟩ := h.ties.members s' hs' z m live
      refine ⟨at', u.imp (fun u => ⟨u.1, ?_⟩) id⟩
      dsimp only
      rw [update_of_ne e]
      refine u.2.frame sub fun n q => frame n _ q fun c => e ?_
      have c₁ : (site z.secrets.handle).1 = s.1.val := congrArg Prod.fst c
      rw [at'] at c₁
      exact Prod.ext (Fin.ext c₁) (Prod.ext_iff.1 c).2
  · exact (logs e m).elim (fun u => (h.logged e u).later (l' := { a.trace with base := base }) _ sub rfl fun _ _ _ => rfl) id
abbrev Slim (E : Evaluator) (L : Line) (kem : Kem) := (Output ⊕ Reply kem.CT) × Core E L × Ghost L
/-- What a step must give: the values after the step are bounded on all related states. -/
def Next (g : Tables F C) (κ : Up.Keys engine) (f : Flags L) (a : Players F) (H : Holding F) (s : Seat L) (r : ℕ) (x : In L kem)
    (X : Out.Moved E L kem.CT → Trace E L × Vault L kem.CT → ℝ≥0∞)
    (Y : Slim E L kem → Vault L kem.CT × (g.bare κ).low.beneath.σ → ℝ≥0∞) : Prop :=
  ∀ y l' v' u d' site' w' P', let f' := f.after C (a.core s) r x y
    g.Rel κ f' (Out.after F a s r x y l') v' ⟨H.log.add (.step s r x y.1 (notes H.log.pub.1.pk y.1)),
      update H.core s (y.2.veil f'), u, v', f'⟩ d' site' w' P' → X y (l', v') ≤ Y (y.1, y.2.veil f', u) (v', g.up κ d' w')
theorem Next.signed {s r x X Y} (h : g.Next κ f a H s r x X Y) {out c l' u} (rel : g.Rel κ f (Out.after F a s r x (.inl out, c) l') v
    ⟨H.log.add (.step s r x (Sum.inl out) (notes H.log.pub.1.pk (Sum.inl out : Output ⊕ Reply kem.CT))),
      update H.core s (c.veil f), u, v, f⟩ d site w P) : X (.inl out, c) (l', v) ≤ Y (.inl out, c.veil f, u) (v, g.up κ d w) := by
  have := h (.inl out, c) l' v u d site w P
  rw [show f.after C (a.core s) r x (.inl out, c) = f from after_sign ..] at this
  exact this rel

/-! ## The code of signing -/
/-- On a live share, the ideal game reads the member's cells. -/
theorem ask_signing {s : Seat L} (live : k.2.Holds s) {name} {p : Secrets} (id : p.id = s.2) (a : (site name).1 = s.1)
    (b : (site name).2.1 = (v.ring s).rid) {α : Type} (c : Code E α) (X) : ∀ l : Trace E L,
    Hop.val (g.leftAsk κ k s) X (c.via signing) (l, v) = Hop.val ((g.member κ d.store d.reads site name s (v.ring s)).left p)
      (fun x l' => X x ({ l with base := l' }, v)) c l.base := by
  induction c with
  | ret x => intro l; rw [val_ret]; exact val_pure ..
  | draw q f ih => intro l; rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun y => ih y l))
  | ask x f ih =>
    intro l
    rw [val_ask]
    rcases x with z | x | ⟨j, x⟩
    · rw [Ground.left, avg_pure, ← g.cells_ora κ d.store d.reads site κ]
      exact (val_ask ..).trans ((avg_pure ..).trans (ih _ l))
    · rw [Ground.left, avg_pure]; exact (val_ask ..).trans ((avg_pure ..).trans (ih _ _))
    refine (val_ask ..).trans ((Hyb.avg_map ..).trans (Eq.trans ?_ (Hyb.avg_map ..).symm))
    have e : g.leftKey κ k s (.sign j x) v = ((g.member κ d.store d.reads site name s (v.ring s)).key p j x).map (·, v) := by
      rw [leftKey, Keys.vault_sign, fixed_map]
      refine congrArg (PMF.map _) ?_
      simp only [Ground.key, id]
      cases (v.ring s).held j with
      | inl y => rfl
      | inr n =>
        refine (fixed_steered _ k.2 s n _ x).trans ?_
        rw [if_pos live]
        cases x
        case coins => rfl
        all_goals exact congrArg PMF.pure (g.cells_member κ d.store d.reads site κ a b j _)
    exact (congrArg (avg · _) e).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun y => ih y l)))
/-- On any other share, both games read the layer's own cells. -/
theorem own_signing {s : Seat L} (junk : ¬ k.2.Holds s) {α : Type} (c : Code E α) {X Y t} (le : ∀ x l, X x (l, v) ≤ Y x (v, t)) :
    ∀ l, Hop.val (g.leftAsk κ k s) X (c.via signing) (l, v) ≤ Hop.val (g.rightAsk κ k s) Y (own (c.via signing)) (v, t) := by
  induction c with
  | ret x => exact fun l => (val_pure ..).trans_le ((le x l).trans_eq (val_pure ..).symm)
  | draw q f ih => exact fun l => (val_draw ..).trans_le ((avg_le_avg fun y _ => ih y l).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro l
    rcases x with z | x | ⟨j, x⟩
    iterate 2
      refine ((val_ask ..).trans (avg_pure ..)).trans_le (le_of_le_of_eq ?_ ((val_ask ..).trans (avg_pure ..)).symm)
      exact ih _ _
    refine ((val_ask ..).trans (Hyb.avg_map ..)).trans_le (le_of_le_of_eq ?_ ((val_ask ..).trans (Hyb.avg_map ..)).symm)
    have e : ∃ q : PMF x.Ans, g.leftKey κ k s (.sign j x) v = q.map (·, v) ∧ g.rightKey k s (.sign j x) v = q.map (·, v) := by
      rw [leftKey, rightKey, Keys.vault_sign, Keys.vault_sign, fixed_map, fixed_map]
      refine ⟨_, rfl, congrArg (PMF.map _) ?_⟩
      cases (v.ring s).held j with
      | inl y => rfl
      | inr n =>
        refine (congrArg _ (if_neg fun u => junk u.2)).trans ?_
        refine (fixed_steered _ k.2 s n _ x).trans (Eq.trans ?_ (fixed_steered _ k.2 s n _ x).symm)
        rw [if_neg junk]
        cases x <;> rfl
    obtain ⟨q, e, e'⟩ := e
    rw [e, e', Hyb.avg_map, Hyb.avg_map]
    exact avg_le_avg fun y _ => ih _ _
theorem sign_le (fits : Fits C) (h : g.Rel κ k.2 a v H d site w P) {s r} {x : In L kem} (ok : Allowed F a.log s r x) {y}
    (e : action (a.core s) x = some (.sign y)) {st} (held : (a.core s).held = some st) {X Y}
    (dead : ∀ y l' v', ¬ Both F l' → X y (l', v') = 0) (next : g.Next κ k.2 a H s r x X Y) :
    Hop.val (g.leftAsk κ k s) X ((a.core s).step r x) (a.trace, v) ≤
      Hop.val (g.rightAsk κ k s) Y (steer F C k.2 ((a.core s).veil k.2) (v.ring s) H.ghost r x) (v, g.up κ d w) := by
  have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
  have seat := h.ties.book.seat s
  have e' : action ((a.core s).veil k.2) x = some (.sign y) := e
  have size := blocks_action a.log s r (Sum.inr Reply.refused) [] e
  have paths := (paths_signing (F := F) (C := C) (s := s) (a := ⟨a.trace, v, []⟩) _ (even_step st r y)
    (step_secrets ..) _ ⟨rfl, rfl, List.Subset.refl _, fun _ _ => .inl, fun _ => .inl⟩).and
    (paths_leaves (Text.leaves_via (step_signs (h.signs s st held) r y) _) _)
  have boxed : Boxed k.2 ((a.core s).veil k.2) r x ↔ k.2.Holds s := by
    simp only [Boxed, e']; rw [show ((a.core s).veil k.2).seat = s from seat.1]
  by_cases live : k.2.Holds s
  swap
  · have held' : ((a.core s).veil k.2).held = some st := by simp only [Core.veil, held, Option.map_some, seat.1, if_neg live]
    have veil (z : State E) : Core.veil k.2 { a.core s with held := some z } = { (a.core s).veil k.2 with held := some z } := by
      simp only [Core.veil, Option.map_some, seat.1, if_neg live]
    rw [steer, if_neg (mt boxed.1 live)]
    simp only [Core.step, e, e', held, held', Option.elim, own, Hop.via_map]
    rw [val_map, val_map, val_map]
    refine (g.val_paths κ k s hs _ _ _ _ h.ties.book.hid (paths.and (paths_leaves
      (Text.leaves_via (Graupel.Mirror.step_opens st r y) _) _))).trans
      (own_signing live _ (fun z l' => ?_) _)
    dsimp only
    split_ifs with c
    swap; · exact zero_le
    have := next.signed (h.signed (base := l'.base) (n := H.ghost.numbers s) (out := z.1) ok held c.1.1.1 c.1.2 c.1.1.2.base c.1.1.2.tasks
      (fun _ _ _ q => by
        obtain ⟨t, _, _, _, rid, _, _, rfl, q⟩ := c.2 _ _ _ q
        exact ⟨_, action_sign e, mem_image.2 ⟨s.2, (h.ties.book.held s hs st held).1 ▸ (h.signs s st held).batch rid t
          (fun _ => none) (.inr ⟨_, _, _, q⟩), by rw [seat.1]⟩⟩)
      (h.next.trans (blocks_le ..)) (global_more h.ties.global c.1.1.2.base) (fun _ _ _ _ => .refl ..) (fun z => (live z).elim) fun _ => .inl)
    rwa [veil, update_eq_self, show ({ a.trace with base := l'.base } : Trace E L) = l' from
      congrArg (Trace.mk _) c.1.1.2.runs.symm] at this
  have held' : ((a.core s).veil k.2).held = some st.bare := by simp only [Core.veil, held, Option.map_some, seat.1, if_pos live]
  have veil (z : State E) : Core.veil k.2 { a.core s with held := some z } = { (a.core s).veil k.2 with held := some z.bare } := by
    simp only [Core.veil, Option.map_some, seat.1, if_pos live]
  rw [steer, if_pos (boxed.2 live)]
  simp only [Core.step, slim, e, e', held, held', Option.elim]
  rw [val_map, val_map, show ((a.core s).veil k.2).seat = s from seat.1]
  have fix (z) : (⟨s, ((a.core s).veil k.2).table, ((a.core s).veil k.2).names, z, ((a.core s).veil k.2).runs⟩ : Core E L) =
      { (a.core s).veil k.2 with held := z } :=
    congrArg (Core.mk · _ _ _ _) seat.1.symm
  simp only [fix]
  obtain ⟨at', m | m⟩ := h.ties.members s hs st held live
  swap
  · have no := m.2.refuses (F := F.base) (T := L.t 0) (C := bad C 0) (H.ghost.numbers s) r y
    rw [no.1, no.2]
    refine ((val_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
    exact veil st ▸ next.signed (h.signed (out := .refused) (n := H.ghost.numbers s) ok held rfl (h.signs s st held) (List.Subset.refl _)
      (fun _ _ => .inl) nofun (h.next.trans (blocks_le ..)) h.ties.global (fun _ _ _ _ => .refl ..) (fun _ => .inr m) fun _ => .inl)
  let G := g.holder κ s v d site st
  have target : G.target = s.1.val := congrArg (·.1) at'
  have hides : G.Hides s.2 := ⟨by rw [Ground.bad, target]; exact mt kept_bad hs,
    Sum.getLeft?_eq_none_iff.2 (h.ties.book.hid s hs).2, fun j lt => by
      rw [Ground.bad, target]; rw [target] at lt
      exact (held_hidden h.ties.book hs held j lt).trans
        (not_congr (kept_iff (h.ties.alive.tolerated h.ties.book fits live) lt).symm)⟩
  have keeps := Ground.Sim.leaves (Graupel.Mirror.step_opens ..) (G.keeps st r y s.2 _ _ w m.1 hides h.ties.global m.2
    (((Nat.add_le_add_right h.next _).trans size).trans ok.2.1.1)).grown
  have table : st.bare.secrets.table = (g.at' κ d site).table := congrArg Secrets.table m.2.secrets
  refine (g.val_paths κ k s hs _ _ _ _ h.ties.book.hid paths).trans (le_of_le_of_eq ?_ (g.right_val κ k s _
    (fun (z : (Output × State E × Numbers) × _) t => Y (.inl z.1.1, { (a.core s).veil k.2 with held := some z.1.2.1 },
      { H.ghost with numbers := update H.ghost.numbers s z.1.2.2 }) (z.2, t)) ..))
  refine (ask_signing (d := d) (site := site) (name := st.secrets.handle) (p := G.secrets s.2) live rfl (congrArg (·.1) at')
    (congrArg (·.2.1) at') ..).trans_le (le_of_le_of_eq ?_
    (g.right_signing (κ := κ) (store := d.store) (reads := d.reads) (site := site) (name := st.secrets.handle) (p := G.secrets s.2)
      (q := st.bare.secrets) (congrArg Secrets.id m.2.secrets :) (table ▸ at') (fun _ => rfl) (fun _ => rfl) (fun j x => ?_)
      (fun _ => rfl) ..).symm)
  swap
  · refine congrArg (_ <$> ·) ?_
    cases (v.ring s).held j
    exacts [rfl, if_pos ⟨rfl, live⟩]
  refine keeps _ _ (fun z l' u => ?_) fun z l' b w' ⟨u, op⟩ => ?_
  · dsimp only
    rw [dead _ { a.trace with base := l' } _ fun b => u (apart_base b), ite_self]
  dsimp only
  split_ifs with c
  swap; · exact zero_le
  have := next.signed (h.signed ok held c.1.1 c.2 u.2.1 c.1.2.tasks (n := b.2.2) (out := z.1)
    (fun _ _ _ q => by
      obtain ⟨t, _, _, _, rid, _, _, rfl, q⟩ := op _ _ _ q
      exact ⟨_, action_sign e, mem_image.2 ⟨s.2, (m.2.batches rid _ q).1.2.1, by rw [seat.1]⟩⟩)
    (u.1.next.trans ((Nat.add_le_add_right h.next _).trans size)) u.1.global (target ▸ u.1.frame) (fun _ => .inl ⟨m.1, u.1.member⟩)
    fun f q => (u.1.logs f q).imp id fun ⟨i, t, msg, o, z', b₁, b₂, mu, bat, takes⟩ =>
      ⟨s.1, st.secrets.handle, t, msg, r, o, z', congrArg (·.1) at', List.mem_cons.2 (.inl (by
        subst b₁; rw [action_sign e, b₂, i, seat.1, seat.2]; rfl)), Out.line_add (h.lined.line live), mu, bat, takes⟩)
  rw [veil] at this
  rwa [u.1.out, u.1.bare]
end Tables
end Graupel.Reshare.Mirror
