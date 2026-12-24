import MoulinMajority.Sealed.Adaptive.Moves.Witness.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
import MoulinMajority.Sealed.Witness.Eval
/-! # A step of a machine as code over the oracles -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Common.Hop (noDraw_bind noDraw_map noDraw_each noDraw_via noDraw_serve fixed_eval fixed_bind fixed_map)
open MoulinMajority.Sessions (Still)
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i : Party G}

/-! ## Steps draw nothing -/
theorem noDraw_list {f : α → Prog Q R β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_oracle (T : Site) (pk cx) (z : Oracle G) : NoDraw (T.oracle pk cx z) := by
  have dr (f h) : NoDraw (drawnAt (G := G) f h) := by cases f; exacts [trivial, fun _ => trivial]
  have one (x : Spot G) : NoDraw ((T.input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
    cases T.input pk x <;> exact fun _ => trivial
  have two (x : More G) : NoDraw ((further pk cx x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
    cases further pk cx x <;> exact fun _ => trivial
  rcases z with (z | x) | x
  · exact fun _ => trivial
  · cases x
    case streams => exact fun _ => noDraw_bind (noDraw_list (fun u => noDraw_bind (noDraw_map _ (dr ..)) fun _ => noDraw_map _ (dr ..)) _) fun _ => trivial
    case dither =>
      show NoDraw (if _ then _ else _)
      split
      exacts [noDraw_each fun _ _ => trivial, fun _ => trivial]
    all_goals exact one _
  · cases x
    case wide => exact noDraw_each fun _ _ => trivial
    case pad => exact fun _ => noDraw_bind (dr ..) fun _ => noDraw_bind (dr ..) fun _ => trivial
    exacts [two (.half ..), two (.coins ..), two (.source ..), two (.context ..)]
theorem noDraw_want (keys hedge) (x : Want G) : NoDraw (x.real i keys hedge) := by
  have a (x : Point G) : NoDraw (at' x) := fun _ => trivial
  cases x with
  | close l v s last b =>
    refine noDraw_bind (noDraw_list (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => noDraw_bind (noDraw_list (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => ?_
    cases last
    exacts [fun _ => trivial, noDraw_bind (noDraw_list (fun _ => by exact a (.markHash ..)) _) fun _ _ => trivial]
  | due => exact noDraw_map _ (noDraw_list (fun _ => by exact a (.keyed _ (.mark ..))) _)
  | nonce => exact fun _ _ => trivial
  | seeds => exact fun _ _ _ => trivial
  | _ => exact fun _ => trivial
theorem noDraw_key (spare j h) : NoDraw (keyOf i spare j h) := by
  cases h
  exacts [trivial, fun _ _ _ _ => trivial]
theorem noDraw_wish (spare hedge) (x : Wish G) : NoDraw (x.real i spare hedge) := by
  cases x with
  | old κ x => exact noDraw_bind (noDraw_list (fun j => noDraw_map _ (noDraw_key ..)) _) fun _ => noDraw_via (noDraw_want ..) fun z => by cases z <;> exact fun _ => trivial
  | flow j h rid out R => exact noDraw_bind (noDraw_key ..) fun _ _ _ _ => trivial
  | cts | context => exact fun _ => trivial
  | send => exact fun _ _ _ _ => trivial
  | wide => exact fun _ _ _ _ _ => trivial
theorem noDraw_use (W : Gear G) (x b) : NoDraw (Purse.use W i x b) := by
  rcases x with z | _ | _
  exacts [fun _ => trivial, trivial, trivial]
theorem noDraw_running (W : Gear G) (s x) : NoDraw (running W i s x) := noDraw_map _ (noDraw_serve (noDraw_via (still_desk i W s.2 x).1 (noDraw_wish _ _)) (noDraw_use W) _)
theorem noDraw_hash (key) : NoDraw (keyHash (G := G) key) := fun _ _ _ => trivial
theorem noDraw_start (pk p parts s key joins ρ ρ') : NoDraw (startOn pk i p parts s key joins ρ ρ') := by
  unfold startOn; split
  · split
    exacts [trivial, noDraw_map _ (noDraw_hash _), noDraw_map _ (noDraw_hash _), trivial]
  · trivial
theorem noDraw_order (pk cx l b) : NoDraw (order pk cx i l b) := by
  rcases b with _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _
  · exact noDraw_start ..
  all_goals first | trivial | exact fun _ => trivial
/-- The order for an input. -/
def ordered (cx : ℕ → Bytes) (i : Party G) (s : Machine G) (c : Command (types G Unit) ⊕ Bid) : Octets G (Command (types G Unit) ⊕ Order G) :=
  c.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk cx i (s.2.named.map fun y => (y.1, y.2.1)) b
theorem via_on {Ask : Type} {Ans : Ask → Type} (p : Octets G α) {r} (h : ∀ z, r (.inl z) = .ask z .ret) : (onOracles (Ask := Ask) (Ans := Ans) p).via r = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg (Prog.bind · _) (h x)).trans (congrArg _ (funext ih))
theorem machine_eq (s c) : machine T K i s c = T.cohorts s.1.2.pk >>= fun cx => ordered cx i s c >>= fun y => (running (gear K G) i s y).via (T.oracle s.1.2.pk cx) := by
  refine (congrArg _ (via_on _ fun _ => rfl)).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun cx => ?_)
  rw [_root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [Functor.map_map]; exact LawfulFunctor.id_map _
theorem noDraw_machine (s c) : NoDraw (machine T K i s c) := by
  rw [machine_eq]
  refine noDraw_bind (noDraw_map _ (noDraw_each fun _ _ => trivial)) fun cx => noDraw_bind ?_ fun _ => noDraw_via (noDraw_running ..) (noDraw_oracle _ _ _)
  cases c
  exacts [trivial, noDraw_map _ (noDraw_order ..)]
theorem fixed_machine (s c) : fixed o (machine T K i s c) = .pure (stepAt T K o i s c) := fixed_eval o (noDraw_machine ..)
theorem step_on (run c) (s : Machine G) : (onBytes T K G).step i run c () s = onOracles ((fun y => ((y.1, []), y.2)) <$> machine T K i s c) := by
  rw [machine_eq, _root_.map_bind]
  exact congrArg onOracles (congrArg _ (funext fun cx => (_root_.map_bind ..).symm))
theorem serve_on (bad) (p : Octets G α) (z : (onBytes T K G).Shared) : (onOracles p).serve ((onBytes T K G).link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- A step of the game is the step of the machine. -/
theorem fixed_step {g : Board T K G} {run c} : fixed o ((modelOnBytes T K G).answer (.step i run c) g) = .pure
    (if ¬ g.log.Corrupt i ∧ (c.isLeft → ∀ r, ¬ g.log.Started i run r) then (some ((stepAt T K o i (g.state i) c).1, []),
      ⟨g.log.add (.step i run c (stepAt T K o i (g.state i) c).1 []), update g.state i (stepAt T K o i (g.state i) c).2, g.shared⟩) else (none, g)) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, fixed_bind]
    show (PMF.bind (PMF.bind (PMF.pure ()) _) _) = _
    rw [PMF.pure_bind]
    show (PMF.bind (PMF.pure ()) _) = _
    rw [PMF.pure_bind, fixed_bind, step_on, serve_on, fixed_map, fixed_map, fixed_machine, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (by congr; exact Subsingleton.elim ..)
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem eval_of {g : (z : Q) → R z} {p : Prog Q R α} {a} (h : fixed g p = .pure a) : eval g p = a := by
  have := MoulinMajority.Sealed.Seen.eval_mem g p
  rwa [h, PMF.mem_support_pure_iff] at this
theorem answer_step (g : Board T K G) (run c) : eval o ((modelOnBytes T K G).answer (.step i run c) g) =
    if ¬ g.log.Corrupt i ∧ (c.isLeft → ∀ r, ¬ g.log.Started i run r) then (some ((stepAt T K o i (g.state i) c).1, []),
      ⟨g.log.add (.step i run c (stepAt T K o i (g.state i) c).1 []), update g.state i (stepAt T K o i (g.state i) c).2, g.shared⟩) else (none, g) := eval_of fixed_step
/-- Each play starts from an opening state. -/
theorem play_opening {A : Threshold.Adversary (onBytes T K G) α} {z} : z ∈ (fixed o ((modelOnBytes T K G).play ∅ A)).support ↔
    ∃ S h x, z ∈ outcomes o (A (([], ()), fun _ => none)) (opening T K S h x) := by
  rw [Model.play, fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨fun ⟨z, ms, m⟩ => ?_, fun ⟨S, h, x, m⟩ => ⟨(([], ()), (opening T K S h x).state, (opening T K S h x).shared), ?_, by rw [toList_empty]; exact m⟩⟩
  · obtain ⟨S, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨h, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨x, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    cases (PMF.mem_support_pure_iff ..).1 ms
    rw [toList_empty] at m
    exact ⟨S, h, x, m⟩
  · exact (PMF.mem_support_bind_iff ..).2 ⟨S, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨h, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_bind_iff ..).2 ⟨x, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
theorem lead_hash (l u) : lead o 64 (hashIn l u) = o (.inr (.inl (hashIn l u))) := funext fun k => dif_pos k.2
theorem lead_read (l u) : Stream.read (o (.inr (.inl (xofIn l u)))) 0 64 = List.ofFn (lead o 64 (xofIn l u)) :=
  List.ext_getElem (by simp [Stream.read]) fun n _ _ => by simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add]; rfl

/-! ## Programs whose calls meet a test -/
def Asks (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ y, Asks P (k y)
namespace Asks
variable {P : Q → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Asks P p) (h' : ∀ a, Asks P (f a)) : Asks P (p >>= f) := by
  show Asks P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem map (f : α → β) (h : Asks P p) : Asks P (f <$> p) := h.bind fun _ => trivial
theorem one {x : Q} (h : P x) : Asks P (.ask x .ret : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem via {P' : Q' → Prop} {r : (x : Q) → Prog Q' R' (R x)} (h : Asks P p) (h' : ∀ x, P x → Asks P' (r x)) : Asks P' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (h' x h.1).bind fun y => ih y (h.2 y)
theorem any (p : Prog Q R α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem mapM {f : α → Prog Q R β} (h : ∀ a, Asks P (f a)) (l : List α) : Asks P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ a, Asks P (f a)) : Asks P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun a => h a.succ).bind fun _ => trivial
theorem serve {o : (x : Q') → R' x} {g : (x : Q) → R x} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} {s} (h : Asks P p) (e : ∀ x, P x → eval o (r x s) = (g x, s)) :
    eval o (p.serve r s) = (eval g p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => exact (eval_bind ..).trans (by rw [e x h.1]; exact ih _ (h.2 _))
end Asks

/-! ## The purse -/
variable (K i) in
/-- Code of machine i at the values ω of the points, from the purse b. -/
def usedBy (ω : (z : Oracle G) → Oracle.Ans G z) (p : Real G α) (b : Purse G) : α × Purse G := eval ω (p.serve (Purse.use (gear K G) i) b)
theorem usedBy_bind (ω) (p : Real G α) (f : α → Real G β) (b) : usedBy K i ω (p >>= f) b = usedBy K i ω (f (usedBy K i ω p b).1) (usedBy K i ω p b).2 := by
  unfold usedBy; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem stepAt_eq (s c) : stepAt T K o i s c =
    let y := usedBy K i (pointAt T o s.1.2.pk) ((s.2.step (gear K G) i (eval o (ordered (eval o (T.cohorts s.1.2.pk)) i s c))).via (Wish.real i s.1.1.1 s.1.1.2)) s.1.2
    (y.1.1, (s.1.1, y.2), y.1.2) := by
  rw [stepAt, machine_eq, eval_bind, eval_bind, eval_via, running, eval_map]; rfl
def Reads : Oracle G ⊕ Kem G → Prop | .inr (.encaps ..) => False | _ => True
def Unsent : Wish G → Prop | .send .. => False | _ => True
theorem reads_serve {p : Real G α} (h : Asks Reads p) (b : Purse G) : usedBy K i (pointAt T o b.pk) p b = (eval (realAt T K o i b) p, b) :=
  h.serve fun x u => by rcases x with x | _ | _; exacts [rfl, u.elim, rfl]
theorem reads_key (spare j h) : Asks Reads (keyOf i spare j h) := by
  cases h
  exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩]
theorem reads_wish (spare hedge) {x : Wish G} (h : Unsent x) : Asks Reads (x.real i spare hedge) := by
  cases x with
  | old κ x => exact Asks.bind (.mapM (fun j => (reads_key _ _ _).map _) _) fun _ => (Asks.any _).via fun z _ => by cases z; exacts [.one trivial, ⟨trivial, fun _ => trivial⟩]
  | cts | context => exact .one trivial
  | send => exact h.elim
  | flow j h rid out => exact (reads_key ..).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  | wide => exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩
theorem used_unsent {p : Acts G α} (h : Asks Unsent p) (s : Store G) :
    usedBy K i (pointAt T o s.2.pk) (p.via (Wish.real i s.1.1 s.1.2)) s.2 = (eval (answers T K o i s) p, s.2) := by
  rw [reads_serve (h.via fun _ => reads_wish _ _), eval_via]; rfl

/-! ## Fed steps encapsulate nothing -/
theorem unsent_old (κ : Ring G) (p : Steps G α) : Asks Unsent (old κ p) := (Asks.any p).via fun _ _ => .one trivial
theorem unsent_needs (W : Gear G) (a : Seat G) (u) (p : Code G α) : Asks Unsent (p.via (a.needs W i u)) := (Asks.any p).via fun x _ => by
  cases x with
  | stream => exact .one trivial
  | _ => exact unsent_old ..
theorem unsent_take (W : Gear G) (a : Seat G) (armed x) : Asks Unsent (a.take W i armed x) := by
  have ite {γ} {c : Prop} [Decidable c] {p q : Acts G γ} (h : Asks Unsent p) (h' : Asks Unsent q) : Asks Unsent (if c then p else q) := by split_ifs; exacts [h, h']
  cases x with
  | layer x =>
    unfold Seat.take; dsimp only
    refine ite ((unsent_old ..).map _) ?_
    split
    · refine ite ?_ trivial
      have due (sum : Option Mark) (s) : Asks Unsent (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by cases sum; exacts [trivial, unsent_old ..]
      have tags (f v b) : Asks Unsent (a.tags W i f v b) := ite (.each fun _ => unsent_old ..) trivial
      have wd (s th) : Asks Unsent (wish (G := G) (.wide s th)) := .one trivial
      unfold Seat.reply Seat.drop Seat.ends
      dsimp only
      repeat' first | trivial | exact unsent_old .. | exact due .. | exact unsent_needs .. | exact tags .. | exact wd .. | refine Asks.bind ?_ fun _ => ?_ | split
    exacts [ite trivial trivial, trivial]
  | greet =>
    unfold Seat.take; dsimp only
    refine ite (Asks.bind (.one trivial) fun _ => ite trivial ?_) trivial
    exact (unsent_old ..).bind fun _ => (unsent_old ..).bind fun _ => Asks.bind (ite (.one trivial) trivial) fun _ => (unsent_needs ..).bind fun _ => trivial
theorem unsent_give (W : Gear G) (d : Desk G) (p x) : Asks Unsent (d.give W i p x) := by
  unfold Desk.give; split
  swap; · trivial
  refine (unsent_take ..).bind fun y => ?_
  split <;> trivial
theorem unsent_feed (W : Gear G) (d : Desk G) (p y) : Asks Unsent (d.step W i (.inr (.feed p y))) := by
  refine Asks.bind ?_ fun _ => (unsent_give ..).bind fun _ => trivial
  cases d.procs p
  · trivial
  show Asks _ (Seat.reads ..)
  unfold Seat.reads; dsimp only; split
  exacts [(unsent_old ..).map _, trivial]
theorem step_feed (s : Machine G) (p u) : stepAt T K o i s (.inr (.feed p (.reply u))) =
    let z := eval (answers T K o i s.1) (s.2.step (gear K G) i (.inr (.feed p (.reply u)))); (z.1, s.1, z.2) := by
  rw [stepAt_eq, show eval o (ordered _ i s (.inr (.feed p (.reply u)))) = .inr (.feed p (.reply u)) from rfl, used_unsent (unsent_feed ..)]
theorem step_copy (s : Machine G) (p p') : stepAt T K o i s (.inr (.copy p p')) = ({}, s.1, if s.2.procs p' = none then { s.2 with procs := update s.2.procs p' (s.2.procs p) } else s.2) := by
  rw [stepAt_eq]; rfl
theorem step_sign (s : Machine G) (r) : stepAt T K o i s (.inl (.sign r)) = ({}, s.1, { s.2 with armed := r :: s.2.armed }) := by
  rw [stepAt_eq]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
