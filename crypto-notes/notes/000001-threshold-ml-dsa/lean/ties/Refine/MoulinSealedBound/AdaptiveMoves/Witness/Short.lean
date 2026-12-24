import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Base
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Forms
import MoulinMajority.Sealed.Adaptive.Moves.Witness.StepsParts
/-! # The network of the witness on bytes sends short bids, so it drives the code -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Kind bytesIn tell toEach cohortOf replying greeting turn turns falls fall acting machine fieldsAt slots piece commonIn ownIn opened points Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MeasureTheory
open scoped ENNReal
open MoulinMajority (encode text)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

theorem up_inj : Injective (upBidden (G := G) (C := ∅)) := (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same.oneToOne G ∅).1.1
theorem up_back (x) : upBidden (G := G) (C := ∅) (invFun upBidden x) = x := invFun_eq ((MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same.oneToOne G ∅).1.2 x)
theorem short_open {p task period seed} {joins : Option KeyInfo} (a : task.length < 2 ^ 60) (b : joins.isSome → (Refine.Moulin.part task 5).length = 64) :
    Short (G := G) (invFun upBidden (.inr (.open p task period seed joins))) := by
  have : (.inr (.open p task period seed joins) : Command (types G Unit) ⊕ Bid) = upBidden (C := ∅) (.inr (.open p task period seed (joins.map (·.down)))) := by cases joins <;> rfl
  rw [this, leftInverse_invFun up_inj]; exact ⟨a, fun u => b (by simpa using u)⟩
theorem short_reply {p} {y : Bytes} (a : y.length < 2 ^ 60) : Short (G := G) (invFun upBidden (.inr (.feed p (.reply y)))) := by
  rw [show (.inr (.feed p (.reply y)) : Command (types G Unit) ⊕ Bid) = upBidden (C := ∅) (.inr (.feed p (.reply y))) from rfl, leftInverse_invFun up_inj]; exact a
theorem short_copy {p p'} : Short (G := G) (invFun upBidden (.inr (.copy p p'))) := by
  rw [show (.inr (.copy p p') : Command (types G Unit) ⊕ Bid) = upBidden (C := ∅) (.inr (.copy p p')) from rfl, leftInverse_invFun up_inj]; trivial

/-- The move passes to the code and back with no change. -/
def Passes : Threshold.Move (onBytes T K G) → Prop | .step _ _ x => Short (invFun upBidden x) | .ideal c _ => c = none | _ => True
/-- The first word of a process has at most 64 bytes. -/
def Fair : (x : Threshold.Move (onBytes T K G)) → x.Reply → Prop
  | .step _ _ (.inr (.open ..)), y => ∀ r ∈ y, (bytesIn r.1).length ≤ 64 | _, _ => True
/-- On fair replies all moves pass, and the result meets Q. -/
def Sent : Net T K G α → (α → Prop) → Prop
  | .ret a, Q => Q a | .draw _ k, Q => ∀ b, Sent (k b) Q | .ask x k, Q => Passes x ∧ ∀ r, Fair x r → Sent (k r) Q
section
variable {p : Net T K G α} {P : α → Prop} {Q : β → Prop}
theorem Sent.bind {f : α → Net T K G β} (h : Sent p P) (h' : ∀ a, P a → Sent (f a) Q) : Sent (p >>= f) Q := by
  show Sent (p.bind f) Q
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r u => ih r (h.2 r u)⟩
theorem Sent.map {f : α → β} (h : Sent p P) (h' : ∀ a, P a → Q (f a)) : Sent (f <$> p) Q := h.bind h'
theorem Sent.each {n : ℕ} {f : Fin n → Net T K G α} {P : Fin n → α → Prop} (h : ∀ i, Sent (f i) (P i)) : Sent (each n f) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun _ a => (ih fun i => h i.succ).bind fun _ b i => by cases i using Fin.cases; exacts [a, b _]
theorem Sent.mapM {f : β → Net T K G α} (h : ∀ i, Sent (f i) P) (l : List β) : Sent (l.mapM f) fun v => v.length = l.length ∧ ∀ a ∈ v, P a := by
  induction l with
  | nil => exact ⟨rfl, nofun⟩
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ u => ih.bind fun _ v => ⟨congrArg (· + 1) v.1, List.forall_mem_cons.2 ⟨u, v.2⟩⟩
theorem Sent.look {p : Octets G α} (h : Leaves P p) : Sent (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.look T K p) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨trivial, fun r _ => ih r (h r)⟩
theorem leaves_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem Sent.seen (p : Octets G α) : Sent (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.look T K p) fun _ => True := .look (leaves_true p)
end
section
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α}
theorem leaves_via (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun b => ih b (h b)
theorem leaves_serve (h : Leaves P p) (r : (z : Z) → σ → Prog Z' V' (V z × σ)) : ∀ s, Leaves (P ·.1) (p.serve r s) := by
  induction p with
  | ret a => exact fun _ => h
  | draw q k ih => exact fun s b => ih b (h b) s
  | ask z k ih => exact fun s => MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun b => ih b.1 (h b.1) b.2
theorem leaves_eval (h : Leaves P p) (g) : P (Hop.eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
end
theorem start_leaves (pk) (i : Party G) (p parts s key joins ρ ρ') : Leaves (fun o => (∃ p t u y, o = .start p t u y) ∨ o = .copy p p) (startOn pk i p parts s key joins ρ ρ') := by
  unfold startOn
  split_ifs
  swap; · exact .inr rfl
  split
  · exact .inl ⟨_, _, _, _, rfl⟩
  · refine MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun y => ?_
    show (_ ∨ _); beta_reduce; split_ifs; exacts [.inl ⟨_, _, _, _, rfl⟩, .inr rfl]
  · refine MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun y => ?_
    show (_ ∨ _); beta_reduce; split_ifs; exacts [.inl ⟨_, _, _, _, rfl⟩, .inr rfl]
  · exact .inr rfl
theorem machine_open (i s p task period seed joins) : Leaves (fun y => (bytesIn y.1).length ≤ 64) (machine T K (G := G) i s (.inr (.open p task period seed joins))) := by
  rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.machine_eq]
  refine MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun cx => MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_after (P := fun o => (∃ p t u y, o = .inr (.start p t u y)) ∨ o = .inr (.copy p p)) ?_ fun o h => leaves_via ?_ _
  · exact MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_after (start_leaves ..) fun o h => h.imp (fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, congrArg _ e⟩) (congrArg _)
  · refine MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_after (leaves_serve (leaves_via (P := fun y : Said G × Desk G => (bytesIn y.1).length ≤ 64) ?_ _) _ _) fun _ h => h
    rcases h with ⟨p, t, u, y, rfl⟩ | rfl
    swap; · exact Nat.zero_le _
    rw [Desk.step]
    repeat' first | exact Nat.zero_le _ | exact List.length_ofFn.le | split | refine MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.leaves_any _ fun _ => ?_
theorem Sent.acting {p : Net T K G α} {P} (h : Sent p P) : ∀ d, Sent (p.serve (acting T K) d) (P ·.1) := by
  induction p with
  | ret a => exact fun _ => h
  | draw q k ih => exact fun d b => ih b (h b) d
  | ask x k ih =>
    intro d
    refine Sent.bind (P := fun r => Fair x r.1) ?_ fun r u => ih r.1 (h.2 r.1 u) r.2
    cases x with
    | step i run x =>
      rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.acting]
      rcases d i with _ | s
      · exact ⟨h.1, fun _ u => u⟩
      rcases x with x | _ | _ | _ | _
      case inr.open => exact Sent.map (.look (machine_open ..)) fun y u r m => by cases m; exact u
      all_goals exact (Sent.seen _).map fun _ _ => trivial
    | _ => exact ⟨h.1, fun _ _ => trivial⟩
/-- One move, through the code's calls and back. -/
theorem lower_one (x : Threshold.Move (onBytes T K G)) (h : Passes x) (o c) :
    fixed o (((lower x).via (passed T K)).serve (modelOnBytes T K G).answer c) = fixed o ((modelOnBytes T K G).answer x c) ∧ ∀ r ∈ (fixed o ((modelOnBytes T K G).answer x c)).support, Fair x r.1 := by
  cases x with
  | oracle z => exact ⟨by rcases z with z | z | z <;> rfl, fun _ _ => trivial⟩
  | ideal u j =>
    obtain rfl : u = none := h
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [lower, passed, Prog.via, Prog.serve, Model.answer]; rw [if_pos nofun]; rfl
  | corrupt i =>
    refine ⟨?_, fun _ _ => trivial⟩
    refine (Hop.fixed_bind ..).trans ?_
    rw [Model.answer]; split_ifs <;> exact PMF.pure_bind ..
  | step i run x =>
    refine ⟨?_, fun r m => ?_⟩
    · obtain ⟨x, rfl⟩ := (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same.oneToOne G ∅).1.2 x
      have s : Short (invFun upBidden (upBidden x)) := h
      rw [lower]
      rw [leftInverse_invFun up_inj] at s ⊢
      simp only [passed, Prog.via, if_pos s]
      refine (Hop.fixed_bind ..).trans ?_
      rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fixed_step, PMF.pure_bind]; split_ifs <;> rfl
    · rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fixed_step] at m
      cases (PMF.mem_support_pure_iff ..).1 m
      rcases x with x | _ | _ | _ | _ <;> try trivial
      split_ifs
      · intro r m; cases m; exact leaves_eval (machine_open ..) o
      · nofun
theorem lowered {p : Net T K G α} {P} (h : Sent p P) (o) : ∀ c, fixed o (((p.via lower).via (passed T K)).serve (modelOnBytes T K G).answer c) = fixed o (p.serve (modelOnBytes T K G).answer c) ∧
    ∀ z ∈ (fixed o (p.serve (modelOnBytes T K G).answer c)).support, P z.1 := by
  induction p with
  | ret a => exact fun c => ⟨rfl, fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact h⟩
  | draw q k ih =>
    refine fun c => ⟨congrArg q.bind (funext fun b => (ih b (h b) c).1), fun z m => ?_⟩
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih b (h b) c).2 z m
  | ask x k ih =>
    intro c
    obtain ⟨a, b⟩ := lower_one x h.1 o c
    have e : fixed o ((Prog.ask x k).serve (modelOnBytes T K G).answer c) = _ := Hop.fixed_bind ..
    refine ⟨?_, fun z m => ?_⟩
    · refine (congrArg (fun u => fixed o (Prog.serve _ u c)) (Hop.via_bind ..)).trans ((congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ?_))
      rw [e, a]
      refine PMF.ext fun z => ?_
      simp only [PMF.bind_apply]
      refine tsum_congr fun r => ?_
      by_cases m : r ∈ (fixed o ((modelOnBytes T K G).answer x c)).support
      · rw [(ih r.1 (h.2 _ (b r m)) r.2).1]
      · rw [not_not.1 (mt (PMF.mem_support_iff ..).2 m), zero_mul, zero_mul]
    · rw [e] at m
      obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact (ih r.1 (h.2 _ (b r u)) r.2).2 z m
/-- An end of the network on bytes is an end of its calls on the code. -/
theorem drives {p : Net T X.K G α} {P} (h : Sent p P) {w c z} (b : Beside T X e w c) (m : z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes (spared X e) p c) (n : ¬ Twice (asRead z.2)) :
    P z.1 ∧ ∃ w', (z.1, w') ∈ outcomes T X e (p.via lower) w ∧ Beside T X e w' z.2 :=
  ⟨(lowered h _ c).2 z m, follows _ w c b z (by unfold MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes; rw [(lowered h _ c).1]; exact m) n⟩
theorem lower_calls (o : Threshold.Move (onBytes T K G) → Bool) (o' : Call G → Bool) (h₁ : ∀ z, o' (.ora z) = o (.oracle (.inl z))) (h₂ : ∀ f, o' (.fn f) = o (.oracle (.inr (.inl f))))
    (h₃ : ∀ i run x, o' (.step i run x) = o (.step i run (upBidden x))) (h₄ : ∀ c j, o' (.key j) = o (.ideal c j)) (h₅ : ∀ i, o' (.fall i) = o (.corrupt i))
    (h₆ : ∀ x, o' (.spare x) = o (.oracle (.inr (.inr x)))) (p : Net T K G α) : ∀ n, Law.Calls o p n → Law.Calls o' (p.via lower) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n u b m => ih b n (u b m)
  | ask x k ih =>
    intro n u
    rcases x with (z | f | x) | ⟨i, run, x⟩ | i | ⟨c, j⟩
    · exact ⟨h₁ z ▸ u.1, fun r => h₁ z ▸ ih r _ (u.2 r)⟩
    · exact ⟨h₂ f ▸ u.1, fun r => h₂ f ▸ ih r _ (u.2 r)⟩
    · exact ⟨h₆ x ▸ u.1, fun r => h₆ x ▸ ih r _ (u.2 r)⟩
    · have v := (h₃ i run (invFun upBidden x)).trans (congrArg (fun y => o (.step i run y)) (up_back x))
      exact ⟨v ▸ u.1, fun r => v ▸ ih _ _ (u.2 _)⟩
    · exact ⟨h₅ i ▸ u.1, fun r => h₅ i ▸ ih _ _ (u.2 _)⟩
    · exact ⟨h₄ c j ▸ u.1, fun r => h₄ c j ▸ ih _ _ (u.2 _)⟩
theorem lower_paced {p : Net T K G α} {M r} (h : Making.Paced (fun _ => p) M r) : Paced (fun _ => p.via lower) M r := by
  let y : Start (gear K G) := (([], ()), fun _ => none)
  refine ⟨fun _ => lower_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h.1 y),
    fun i => lower_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ x => ?_) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h.2 y i)⟩
  rcases x with _ | _ | _ | _ | _ <;> rfl
end Refine.MoulinSealedBound.AdaptiveMoves
