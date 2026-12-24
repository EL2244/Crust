import MoulinMajority.Sealed.OnBytes.Keys.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Keys.Statement
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # Records that differ in the inputs of the network alone, and what a step keeps -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {W : Wire G} {K : MoulinMajority.Kem}
/-- The two records hold the same public value, corruptions, commands and answers, and no input that is read. -/
structure Like (w w' : Log (layered W)) : Prop where
  (pub : w.pub = w'.pub) (bad : w.Corrupt = w'.Corrupt) (started : w.Started = w'.Started) (ran : Ran w = Ran w') (ages : ages w = ages w')
  (stored : Stored w = Stored w') (fed : Fed w ∧ Fed w')
variable {w w' : Log (layered W)}
theorem Like.approved (h : Like w w') : w.Approved = w'.Approved := by funext c r; simp only [Log.Approved, Log.Party, h.started]
theorem Like.budget (h : Like w w') : Budget w = Budget w' := by simp only [Budget, Good, h.ran, h.bad, h.ages]
theorem Like.capped (h : Like w w') : Capped w = Capped w' := by simp only [Capped, Caps, h.ran, h.fed.1, h.fed.2]
def blankEvent : Event (RealKem.real K W) → Event (RealKem.real K W)
  | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i
/-- The state with the inputs of the network struck from its record. -/
def blank (c : Config (RealKem.real K W)) : Config (RealKem.real K W) := ⟨⟨c.log.pub, c.log.events.map blankEvent⟩, c.state, c.shared⟩
theorem mem_plain {c : Config (RealKem.real K W)} {i r x y n} : .step i r x y n ∈ (RealKem.plain c).log.events ↔ .step i r x y n ∈ c.log.events := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem mem_blank {c : Config (RealKem.real K W)} {i r x y n} : .step i r x y n ∈ (blank c).log.events ↔
    ∃ x', x = x'.map id (fun _ => .copy 0 0) ∧ .step i r x' y n ∈ c.log.events := by
  refine ⟨fun u => ?_, fun ⟨_, e, u⟩ => e ▸ List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact ⟨_, rfl, m⟩
theorem plain_bad (c : Config (RealKem.real K W)) (i) : (RealKem.plain c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem blank_bad (c : Config (RealKem.real K W)) (i) : (blank c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem blank_started (c : Config (RealKem.real K W)) (i run t) : (blank c).log.Started i run t ↔ c.log.Started i run t :=
  ⟨fun ⟨o, n, u⟩ => let ⟨x, e, m⟩ := mem_blank.1 u; by cases x <;> cases e; exact ⟨o, n, m⟩, fun ⟨o, n, u⟩ => ⟨o, n, mem_blank.2 ⟨_, rfl, u⟩⟩⟩
theorem blank_like (c : Config (RealKem.real K W)) (h : Fed (RealKem.plain c).log) : Like (RealKem.plain (blank c)).log (RealKem.plain c).log := by
  refine ⟨rfl, funext fun i => propext (by rw [plain_bad, plain_bad, blank_bad]), funext fun i => funext fun run => funext fun t => propext ?_,
    funext fun t => funext fun rid => propext ?_, ?_, funext fun key => propext ?_, fun i run p x y n u => ?_, h⟩
  · simp only [Log.Started, mem_plain]; exact blank_started c i run t
  · simp only [Ran, mem_plain, mem_blank]
    exact ⟨fun ⟨i, r, _, y, n, o, ⟨x, _, m⟩, e⟩ => ⟨i, r, x, y, n, o, m, e⟩, fun ⟨i, r, x, y, n, o, m, e⟩ => ⟨i, r, _, y, n, o, ⟨x, rfl, m⟩, e⟩⟩
  · funext j rid
    simp only [Keys.ages, RealKem.plain, blank, List.filterMap_map]
    refine congrArg (List.filterMap · _) (funext fun e => ?_)
    rcases e with ⟨_, _, _, ⟨_, _, _ | _, _, _⟩, _⟩ | _ <;> rfl
  · simp only [Stored, mem_plain, mem_blank]
    exact ⟨fun ⟨i, r, _, y, o, ⟨x, _, m⟩, e⟩ => ⟨i, r, x, y, o, m, e⟩, fun ⟨i, r, x, y, o, m, e⟩ => ⟨i, r, _, y, o, ⟨x, rfl, m⟩, e⟩⟩
  · obtain ⟨x, e, -⟩ := mem_blank.1 (mem_plain.1 u)
    cases x <;> cases e
/-- The goal calls H and ExpandA alone, reads no input of the network, and needs a stored share. -/
structure Seemly (win : Goal (layered W) α) : Prop where
  calls : ∀ a c, ∃ p : X Prop, win a c = p.via fun z => .ask (.inl (.inl z)) .ret
  same : ∀ a (c c' : Config (layered W)), Like c.log c'.log → c.state = c'.state → win a c = win a c'
  dead : ∀ a (c : Config (layered W)), (∀ key, ¬ Stored c.log key) → (∀ i, (c.state i).2.records = []) → Leaves (¬ ·) (win a c)
theorem seemly_forged : Seemly (forged (W := W)) := by
  refine ⟨fun f c => ⟨(fun b => b ∧ Stored c.log f.1 ∧ ¬ Excused c.log f.1 f.2.1 ∧ Budget c.log ∧ Capped c.log) <$> _, (Hop.via_map ..).symm⟩, fun f c c' h _ => ?_,
    fun f c s _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ v => s _ v.2.1⟩
  simp only [forged, Excused, h.stored, h.approved, h.budget, h.capped]
theorem seemly_here : Seemly (forgedHere (W := W)) := by
  refine ⟨fun f c => ⟨(fun b => b ∧ Stored c.log f.1 ∧ ¬ ExcusedHere c.log f.1 f.2.1 ∧ Budget c.log ∧ Capped c.log) <$> _, (Hop.via_map ..).symm⟩, fun f c c' h _ => ?_,
    fun f c s _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ v => s _ v.2.1⟩
  simp only [forgedHere, ExcusedHere, h.stored, h.approved, h.budget, h.capped]
theorem seemly_exposed : Seemly (RealKem.exposed W) := by
  refine ⟨fun a c => ?_, fun a c c' h e => ?_, fun a c s r => ?_⟩
  · cases a with
    | key k s => exact ⟨.ask (Ora.a k.rho) fun A => .ret ((Stored c.log k ∧ Box.Finds A k.t s) ∧ Budget c.log ∧ Capped c.log), rfl⟩
    | modP i k x => exact ⟨.ret _, rfl⟩
    | modQ i k x => exact ⟨.ret _, rfl⟩
  · cases a <;> simp only [RealKem.exposed, found, Keeps, h.stored, h.budget, h.capped, h.bad, e]
  · cases a with
    | key k x => exact fun _ v => s _ v.1.1
    | modP i k x => exact fun v => by obtain ⟨-, y, m, -⟩ := v.1; rw [r] at m; cases m
    | modQ i k x => exact fun v => by obtain ⟨-, y, m, -⟩ := v.1; rw [r] at m; cases m

/-- The names and public parts that a machine holds. -/
def namesOf (d : Desk G) : List (Bytes × KeyInfo) := d.named.map fun y => (y.1, y.2.1)
theorem give_names (i : Party G) (d : Desk G) (p x) :
    Leaves (fun y => namesOf y.2 = namesOf d ++ (y.1.stored.map (y.1.name, ·)).toList) (d.give i W p x) := by
  unfold Desk.give
  cases d.procs p with
  | none => exact (List.append_nil _).symm
  | some a =>
    refine Rule.leaves_bind (Rule.leaves_true _) fun r _ => ?_
    rcases r with _ | ⟨w, b, _ | y⟩
    exacts [(List.append_nil _).symm, congrArg (List.map _) (List.append_nil _) |>.trans (List.append_nil _).symm, List.map_append]
theorem step_names (i : Party G) (d : Desk G) (o) :
    Leaves (fun y => namesOf y.2 = namesOf d ++ (y.1.stored.map (y.1.name, ·)).toList) (d.step i W o) := by
  rcases o with c | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> exact (List.append_nil _).symm
  · simp only [Desk.step]
    split
    · split_ifs
      · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => (List.append_nil _).symm
      · exact (List.append_nil _).symm
    · exact (List.append_nil _).symm
  · show _ = _; split_ifs <;> exact (List.append_nil _).symm
  · exact give_names i d p x
  · exact Rule.leaves_bind (Rule.leaves_true _) fun x _ => Rule.leaves_bind (give_names i d p x) fun _ h => h
/-- The step of machine i on the order o. -/
def acting (K : MoulinMajority.Kem) (W : Wire G) (i : Party G) (s : (RealKem.real K W).State) (o : Command (types G Unit) ⊕ Order G) :
    Prog (Oracle G) (Oracle.Ans G) ((Said G × Desk G) × RealKem.Purse G) :=
  ((s.1.2.step i W o).via (Wish.real i s.1.1.1 s.1.1.2)).serve (RealKem.Purse.use K i) s.2
theorem leaves_first {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (H : (x : Q') → τ → Prog Q R (R' x × τ)) {p : Prog Q' R' β}
    (hp : Leaves P p) (t : τ) : Leaves (fun r => P r.1) (p.serve H t) := by
  induction p generalizing t with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) t
  | ask x k ih => exact Rule.leaves_bind (Rule.leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun b => P b ∧ P' b) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem acting_keeps (i : Party G) (s : (RealKem.real K W).State) (o) : Leaves (fun y => y.2.pk = s.2.pk ∧
    namesOf y.1.2 = namesOf s.1.2 ++ (y.1.1.stored.map (y.1.1.name, ·)).toList) (acting K W i s o) := by
  refine leaves_and (Hop.leaves_serve (Inv := fun b : RealKem.Purse G => b.pk = s.2.pk) _ (fun x b h => ?_) _ _ rfl)
    (leaves_first _ (leaves_via (step_names i s.1.2 o) _) _)
  rcases x with z | _ | _
  exacts [fun _ => h, h, h]
end MoulinMajority.Sealed.OnBytes.Keys.Making
