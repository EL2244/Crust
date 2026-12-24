import Graupel.Keygen.Joins.Statement.Resharing
import Graupel.Keygen.Joins.Proof.Staged.Plan
import Graupel.Proof.IdealKeygen.Seeds
/-! # Resharing after key generation: a step reads neither the seed nor a key outside the first committee -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Links.Trim
open IdealKeygen (Blind seeded)
open IdealKeygen.Seeding (liftState step_seed step_secrets plain_step Plain)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK : Type} {s : Key} {n : ℕ}

/-! ## Programs whose calls and results are bounded -/
section
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {G G' : Q → Prop} {P P' : α → Prop}
theorem near_both {p : Prog Q R α} (h : Near G P p) (h' : Near G' P' p) : Near (fun x => G x ∧ G' x) (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact ⟨⟨h.1, h'.1⟩, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem near_mono {p : Prog Q R α} (h : Near G P p) (a : ∀ x, G x → G' x) (b : ∀ x, P x → P' x) : Near G' P' p := by
  induction p with
  | ret a => exact b _ h
  | draw _ _ ih => exact fun v => ih v (h v)
  | ask _ _ ih => exact ⟨a _ h.1, fun r => ih r (h.2 r)⟩
theorem near_bind {β : Type} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Near G P p) (h' : ∀ a, P a → Near G P' (f a)) :
    Near G P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun v => ih v (h v)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem near_leaves {p : Prog Q R α} (h : Leaves P p) : Near (fun _ => True) P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun v => ih v (h v)
  | ask _ _ ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem near_via {H : Q' → Prop} {p : Prog Q R α} (h : Near G P p) {g : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, G x → Calm H (g x)) :
    Near H P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun v => ih v (h v)
  | ask x _ ih => exact Near.seq (p := g x) (e x h.1) fun r => ih r (h.2 r)
theorem near_serve {H : Q' → Prop} {p : Prog Q R α} (h : Near G P p) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x u, G x → Calm H (g x u)) (u : σ) : Near H (fun r => P r.1) (p.serve g u) := by
  induction p generalizing u with
  | ret a => exact h
  | draw _ _ ih => exact fun v => ih v (h v) u
  | ask x _ ih => exact Near.seq (p := g x u) (e x u h.1) fun r => ih r.1 (h.2 r.1) r.2
theorem serve_near {p : Prog Q R α} (h : Near G P p) (abs : σ → τ) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {g' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x u, G x → g' x (abs u) = (fun r => (r.1, abs r.2)) <$> g x u) (u : σ) :
    p.serve g' (abs u) = (fun r => (r.1, abs r.2)) <$> p.serve g u := by
  induction p generalizing u with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun v => ih v (h v) u)
  | ask x k ih =>
    show g' x (abs u) >>= _ = _ <$> (g x u >>= _)
    rw [e x u h.1, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 (h.2 r.1) r.2
end
theorem calm_plain {α : Type} {p : Graupel.Code E α} (h : Luck.Some.Only Plain p) : Calm Plain p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact fun v => ih v (h v)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-! ## The other seed -/
variable (s) in
def liftCore (c : Core E L) : Core E L := { c with table := seeded s c.table, held := c.held.map (liftState s none) }
variable (s) in
/-- The call, with the seed s in a group key. -/
def reseat : (x : Ask E L CT) → Reshare.Steps E L CT x.Ans
  | .hash (.inr (.group p T N h)) => call (Ask.hash (.inr (.group { p with seed := s } T N h)))
  | x => call x
theorem step_lift (blind : Blind E) (u : State E) (r x) :
    Graupel.step (liftState s none u) r x = (fun y => (y.1, liftState s none y.2)) <$> Graupel.step u r x := by
  obtain ⟨p, run, batch⟩ := u
  show Graupel.step ⟨{ p with table := seeded s p.table }, run, batch⟩ r x = _
  rw [step_seed blind, step_secrets p, Functor.map_map, Functor.map_map]
  rfl
theorem signing_reseat (x : Graupel.Call E) : (signing x : Reshare.Steps E L CT _).via (reseat s) = signing x := by
  cases x <;> exact via_call ..
theorem keys_reseat (x : KeyCall L CT) : (Reshare.keys x : Reshare.Steps E L CT _).via (reseat s) = Reshare.keys x := via_call ..
theorem whenever_reseat {α : Type} {m : ℕ} (p : Fin m → Prop) {f : Fin m → Reshare.Steps E L CT α} (h : ∀ k, (f k).via (reseat s) = f k) :
    (whenever p f).via (reseat s) = whenever p f := by
  simp only [whenever, via_each, via_ite, via_map, via_pure, h]
theorem tags_reseat (o : Role L) (r P rid name view) : (o.tags r P rid name view : Reshare.Steps E L CT _).via (reseat s) = o.tags r P rid name view :=
  whenever_reseat _ fun _ => keys_reseat _
theorem heard_reseat (o : Role L) (r P rid name view t) :
    (o.heard r P rid name view t : Reshare.Steps E L CT _).via (reseat s) = o.heard r P rid name view t :=
  (via_map ..).trans (congrArg _ (whenever_reseat _ fun _ => keys_reseat _))
theorem seq_via {α β : Type} {p p' : Reshare.Steps E L CT α} {k k' : α → Reshare.Steps E L CT β} {f : β → β} (h : p.via (reseat s) = p')
    (h' : ∀ a, k a = f <$> k' a) : p' >>= k = f <$> (p.via (reseat s) >>= k') := h ▸ seq_map h'
theorem advance_lift (c : Core E L) (r) (x : Msg CT) :
    advance (liftCore s c) r x = (fun y => (y.1, liftCore s y.2)) <$> (advance c r x).via (reseat s) := by
  have share : (liftCore s c).held.elim 0 (·.secrets.share) = c.held.elim 0 (·.secrets.share) := by
    obtain ⟨_, _, _, _ | _, _⟩ := c <;> rfl
  have none : (liftCore s c).held.isNone = c.held.isNone := Option.isNone_map
  have list : listOf (liftCore s c).table = listOf c.table := rfl
  have link (caps : Number → Option CT) (me tid k) : ((caps k).elim (pure ()) fun got => Reshare.keys (.link r me k tid got) : Reshare.Steps E L CT _).via
      (reseat s) = (caps k).elim (pure ()) fun got => Reshare.keys (.link r me k tid got) := by
    cases caps k; exacts [rfl, keys_reseat _]
  have dig (x : RunInput L) : (digestOf x : Reshare.Steps E L CT _).via (reseat s) = reseat s (.hash (.inr x)) := via_call ..
  unfold advance
  rw [show (liftCore s c).runs = c.runs from rfl, share, none, list]
  dsimp only
  split
  all_goals
    simp only [via_ite, via_bind, via_map, via_pure, via_each, via_call, tags_reseat, heard_reseat, link, dig]
    repeat' first
      | with_reducible refine ite_map ?_ ?_
      | with_reducible refine map_map fun _ => ?_
      | with_reducible refine seq_map fun _ => ?_
      | refine seq_via (whenever_reseat _ fun _ => keys_reseat _) fun _ => ?_
      | refine seq_via (keys_reseat _) fun _ => ?_
      | rfl
      | refine seq_map fun _ => ?_
theorem greet_lift (c : Core E L) (r q me) :
    greet (liftCore s c) r q me = (fun y => (y.1, liftCore s y.2)) <$> (greet (CT := CT) c r q me).via (reseat s) := by
  simp only [greet, via_bind, via_pure, via_sample]
  refine seq_map fun _ => seq_map fun _ => seq_via (keys_reseat _) fun _ => ?_
  exact seq_via (whenever_reseat _ fun _ => keys_reseat _) fun _ => rfl
theorem core_lift (blind : Blind E) (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    (liftCore s c).step r x = (fun y => (y.1, liftCore s y.2)) <$> (c.step r x).via (reseat s) := by
  have role (q) : (liftCore s c).role q = c.role q := by obtain ⟨_, _, _, _ | _, _⟩ := c <;> rfl
  have act : action (liftCore s c) x = action c x := by unfold action; split <;> rfl
  unfold Core.step
  rw [act]
  dsimp only
  split
  · rfl
  · obtain ⟨a, b, d, _ | u, e⟩ := c
    · rfl
    show _ <$> (Graupel.step (liftState s none u) r _).via signing = _ <$> Prog.via _ (_ <$> _)
    simp only [step_lift blind, via_map, via_via, signing_reseat, Functor.map_map]; rfl
  · rw [role, via_ite]
    refine ite_map ?_ rfl
    cases c.role _
    · rfl
    simp only [Option.elim, greet_lift, via_map, Functor.map_map]; rfl
  · rw [advance_lift, via_map, Functor.map_map, Functor.map_map]; rfl

/-! ## The keys that a machine reads -/
variable (n) in
def cutRing (g : Ring kem) : Ring kem := { g with held := fun j => if j.val < n then g.held j else 0 }
variable (n) in
/-- The call reads no stored key of a place from n on. -/
def KeyLow : KeyCall L CT → Prop
  | .sign j _ | .tag (.held j) _ | .test (.held j) _ _ => j.val < n | .keep .. => n = 128 | _ => True
variable (s n) in
def Tame : Ask E L CT → Prop
  | .oracle (.inl z) => NoHalves z | .hash (.inr (.group p ..)) => spread p.ρ p.seed = s | .key x => KeyLow n x | _ => True
variable (n) in
def RoleLow (o : Role L) : Prop := o.me.val < 128 → ∀ j ∈ o.q.signers, j.val < n
variable (n) in
def StageLow : Stage L → Prop
  | .idle => True | .greeted o .. | .joined o _ | .added o .. | .weighed o .. | .listed o .. => RoleLow n o
/-- The number of places whose stored keys the machine m may read. -/
def places (m : Seat L) : ℕ := if m.1 = 0 then L.n 0 else 128
variable (s) in
/-- The machine m knows a table with the seed that s stands for. In committee 0 it holds its share and names no party outside. -/
structure Fine (m : Seat L) (c : Core E L) : Prop where
  (seat : c.seat = m) (seed : spread c.table.ρ c.table.seed = s) (low : m.2.val < places m) (runs : ∀ r, StageLow (places m) (c.runs r))
  (held : m.1 = 0 → ∃ u ∈ c.held, Inside (L.n 0) m.2 u)
variable {m : Seat L} {c : Core E L}
theorem Fine.put (h : Fine s m c) (r) {x} (hx : StageLow (places m) x) : Fine s m (c.put r x) :=
  ⟨h.seat, h.seed, h.low, fun r' => by
    show StageLow _ (update c.runs r x r')
    rw [update_apply]; split_ifs
    exacts [hx, h.runs r'], h.held⟩
theorem tame_whenever {α : Type} {k : ℕ} {p : Fin k → Prop} {f : Fin k → Reshare.Steps E L CT α} (h : ∀ j, p j → Calm (Tame s n) (f j)) :
    Calm (Tame s n) (whenever p f) := Near.each fun j => Near.ite (fun u => Near.map (h j u) fun _ => trivial) fun _ => trivial
theorem ref_low {o : Role L} (h : RoleLow n o) {P : Number → Prop} (hP : ∀ k, P k → o.q.Old k ∨ o.q.New k) (r) {k} (u : P k ∧ k ≠ o.me) :
    ∀ j, o.ref r k = .held j → j.val < n := by
  unfold Role.ref; split_ifs with e
  · nofun
  · rintro _ ⟨⟩
    rcases hP k u.1 with a | a
    · exact h (not_le.1 fun b => e ⟨u.2, .inr ⟨a, b⟩⟩) _ a.2
    · exact (e ⟨u.2, .inl a⟩).elim
theorem tame_tags {o : Role L} (h : RoleLow n o) {P} (hP : ∀ k, P k → o.q.Old k ∨ o.q.New k) (r rid name view) :
    Calm (Tame (E := E) (CT := CT) s n) (o.tags r P rid name view) := tame_whenever fun k u => Near.call (by
  have := ref_low h hP r u
  cases e : o.ref r k; exacts [this _ e, trivial])
theorem tame_heard {o : Role L} (h : RoleLow n o) {P} (hP : ∀ k, P k → o.q.Old k ∨ o.q.New k) (r rid name view t) :
    Calm (Tame (E := E) (CT := CT) s n) (o.heard r P rid name view t) := Near.map (tame_whenever fun k u => Near.call (by
  have := ref_low h hP r u
  cases e : o.ref r k; exacts [this _ e, trivial])) fun _ => trivial
theorem tame_advance (h : Fine s m c) (r) (x : Msg CT) : Near (Tame s (places m)) (fun y => Fine s m y.2) (advance c r x) := by
  have stop : Fine s m (c.put r .idle) := h.put r trivial
  have hr := h.runs r
  have old {o : Role L} : ∀ k, o.q.Old k → o.q.Old k ∨ o.q.New k := fun _ => .inl
  have new {o : Role L} : ∀ k, o.q.New k → o.q.Old k ∨ o.q.New k := fun _ => .inr
  unfold advance
  dsimp only
  split
  all_goals try rw [‹c.runs r = _›] at hr
  · refine Near.ite (fun _ => Near.seq (Near.call trivial) fun _ => Near.seq (Near.each fun k => ?_) fun _ =>
      Near.map (tame_tags hr old ..) fun _ => h.put r hr) fun _ => stop
    cases ‹Number → Option CT› k; exacts [trivial, Near.call trivial]
  · refine Near.ite (fun _ => stop) fun _ => Near.seq (tame_heard hr (fun _ => id) ..) fun _ => Near.ite (fun _ =>
      Near.seq (Near.call trivial) fun _ => Near.seq (tame_whenever fun _ _ => Near.call trivial) fun _ => ?_) fun _ => stop
    first | exact Near.map (tame_tags hr new ..) fun _ => stop | exact stop
  · refine Near.ite (fun _ => ?_) fun _ => stop
    try refine Near.seq (tame_heard hr old ..) fun _ => Near.ite (fun _ => ?_) fun _ => stop
    exact Near.seq (tame_whenever fun _ _ => Near.call trivial) fun _ => Near.seq (Near.call trivial) fun _ => h.put r hr
  · exact Near.ite (fun _ => Near.seq (Near.call trivial) fun _ => Near.seq (Near.call trivial) fun _ =>
      Near.map (tame_tags hr new ..) fun _ => h.put r hr) fun _ => stop
  · exact Near.seq (tame_heard hr new ..) fun _ => Near.ite (fun _ => h.put r hr) fun _ => stop
  · refine Near.ite (fun u => ?_) fun _ => stop
    have far : m.1 ≠ 0 := fun e => by obtain ⟨_, a, -⟩ := h.held e; rw [a] at u; cases u.2.2.2
    exact Near.seq (Near.call trivial) fun _ => Near.seq (Near.call (if_neg far :)) fun _ => Near.seq (Near.call h.seed) fun _ =>
      Near.map (tame_tags hr new ..) fun _ => ⟨stop.seat, stop.seed, stop.low, stop.runs, fun e => (far e).elim⟩
  · exact h
theorem tame_step (h : Fine s m c) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    Near (Tame s (places m)) (fun y => Fine s m y.2) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact h
  · rename_i x _
    rcases e : c.held with _ | u
    · exact h
    have low : Near (Low (places m)) (fun y => m.1 = 0 → Inside (L.n 0) m.2 y.2) (Graupel.step u r x) := by
      by_cases z : m.1 = 0
      · obtain ⟨_, a, b⟩ := h.held z
        cases e.symm.trans a
        have l := h.low
        rw [places, if_pos z] at l ⊢
        exact near_mono (step_near b l r x) (fun _ => id) fun _ a _ => a
      · rw [places, if_neg z]
        exact near_mono (near_leaves (leaves_all _)) (fun | .oracle _, _ | .hash _, _ => trivial | .prf j _, _ => j.2) fun _ _ a => (z a).elim
    refine near_bind (near_via (near_both low (calm_plain (plain_step u r x))) ?_) fun y v =>
      ⟨h.seat, h.seed, h.low, h.runs, fun z => ⟨_, rfl, v.1 z⟩⟩
    rintro (z | y | ⟨j, y⟩) a
    · exact Near.call (by cases z <;> first | trivial | exact a.2)
    exacts [Near.call trivial, Near.call a.1]
  · rename_i q _
    refine Near.ite (fun ok => ?_) fun _ => h
    rcases e : c.role q with _ | me
    · exact h
    have low (fresh) : RoleLow (places m) ⟨q, me, fresh⟩ := fun lt j hj => by
      unfold places; split_ifs with z
      swap; · exact j.2
      unfold Core.role at e
      split_ifs at e with a b <;> cases e
      · have e : q.old = 0 := (h.seat ▸ a.1).symm.trans z
        simpa [e] using ok.1 j hj
      · exact absurd lt (not_lt.2 (Nat.le_add_right ..))
    exact near_bind (P := fun y : Reply CT × Core E L => Fine s m y.2) (Near.seq (Near.sample _) fun _ => Near.seq (Near.call trivial) fun _ =>
      Near.seq (Near.call trivial) fun _ => Near.seq (tame_whenever fun _ _ => Near.call trivial) fun _ => Near.pure (h.put r (x := .greeted ..) (low _))) fun _ => id
  · exact near_bind (tame_advance h r _) fun _ => id

/-! ## A step of the scheme -/
variable (F : Prims E L kem.CT)
theorem answer_cut (ek) {i : Party} (hi : i.val < n) (x : Ask E L kem.CT) (g : Ring kem) (h : Tame s n x) :
    (reseat s x).serve (answer F ek i) (cutRing n g) = (fun r => (r.1, cutRing n r.2)) <$> answer (rehashed F) ek i x g := by
  have own : (cutRing n g).held i = g.held i := if_pos hi
  rcases x with z | (y | y) | x
  · rfl
  · rfl
  · cases y
    case group p T N d => obtain rfl : spread p.ρ p.seed = s := h; rfl
    all_goals rfl
  refine (serve_call ..).trans (congrArg pure ?_)
  cases x with
  | sign j y => exact congrArg (fun k => (F.prf k (.base y), cutRing n g)) (if_pos h)
  | draw | send => simp only [Ring.answer, own]; rfl
  | link r me k => simp only [Ring.answer, show (cutRing n g).sent = g.sent from rfl]; cases g.sent r k <;> rfl
  | point => rfl
  | tag k y => cases k; exacts [congrArg (fun k => (F.prf k (.tag y), cutRing n g)) (if_pos h), rfl]
  | test k y t => cases k; exacts [congrArg (fun k => (decide (F.prf k (.tag y) = t), cutRing n g)) (if_pos h), rfl]
  | keep =>
    obtain rfl : n = 128 := h
    exact congrArg (fun k => ((), { g with held := k })) (funext fun j => (if_pos j.2).symm)
abbrev Machine (E : Evaluator) (L : Line) (kem : Kem) := Core E L × Ring kem × (Seat L → kem.EK)
variable (s) in
def lift (m : Seat L) (u : Machine E L kem) : Machine E L kem := (liftCore s u.1, cutRing (places m) u.2.1, u.2.2)
/-- The code of a step, before it is put among the calls of the game. -/
def running (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (u : Machine E L kem) :
    Prog Oracles Oracles.Ans (((Output ⊕ Reply kem.CT) × List (Note (types L kem.EK))) × Machine E L kem) :=
  (fun y => ((y.1.1, notes u.1.table.pk y.1.1), y.1.2, y.2, u.2.2)) <$> (u.1.step r x).serve (answer F u.2.2 u.1.seat.2) u.2.1
variable {u : Machine E L kem}
theorem running_lift (blind : Blind E) (h : Fine s m u.1) (r x) :
    running F r x (lift s m u) = (fun y => (y.1, lift s m y.2)) <$> running (rehashed F) r x u := by
  have := serve_near (tame_step h r x) (cutRing (places m)) (answer_cut F u.2.2 (h.seat.symm ▸ h.low : u.1.seat.2.val < _)) u.2.1
  simp only [running, lift, core_lift blind, serve_map, serve_via, Functor.map_map]
  exact (congrArg (_ <$> ·) this).trans (Functor.map_map ..)
theorem running_near (h : Fine s m u.1) (r x) :
    Near (Sum.elim NoHalves fun _ => True) (fun y => Fine s m y.2.1) (running F r x u) := by
  refine near_bind (near_serve (tame_step h r x) ?_ _) fun _ => id
  rintro ((z | z) | y | y) g a
  exacts [⟨a, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial, trivial]
end Graupel.Reshare.Joins
