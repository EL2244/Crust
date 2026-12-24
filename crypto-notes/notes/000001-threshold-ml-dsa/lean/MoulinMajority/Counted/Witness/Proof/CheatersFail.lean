import Cost.Proof.Table
import MoulinMajority.Counted.Witness.Proof.CheatersPath
import MoulinMajority.Counted.Witness.Proof.CheatersWin
import MoulinMajority.Proof.Approvals.JoinPath
import MoulinMajority.Proof.RealXHost
import MoulinMajority.Witness.Bytes.Meet
open Common.Hop MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Cheaters.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.ByteMove.Run
open Cost.Data (code)
open Common.Hop (raise)
open MoulinMajority.OnBytes (Aim meet)
variable {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {tab : Wit.Tab kit}

theorem leaves_then {T : α → Prop} {U : β → Prop} {f : α → Prog Q R β} (h : ∀ a, T a → Leaves U (f a)) :
    ∀ {p : Prog Q R α}, Leaves T p → Leaves U (p.bind f)
  | .ret a, u => h a u
  | .draw .., u => fun b => leaves_then h (u b)
  | .ask .., u => fun r => leaves_then h (u r)
theorem leaves_via {T : α → Prop} (h : (x : Q) → Prog Q' R' (R x)) : ∀ {p : Prog Q R α}, Leaves T p → Leaves T (p.via h)
  | .ret _, u => u
  | .draw .., u => fun b => leaves_via h (u b)
  | .ask x k, u => leaves_after (f := fun r => (k r).via h) (fun r => leaves_via h (u r)) (h x)
theorem leaves_served {T : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    ∀ {p : Prog Q R α} (s), Leaves T p → Leaves (fun r => T r.1) (p.serve h s)
  | .ret _, _, u => u
  | .draw .., s, u => fun b => leaves_served h s (u b)
  | .ask x k, s, u => leaves_after (f := fun r : R x × σ => (k r.1).serve h r.2) (fun r => leaves_served h r.2 (u r.1)) (h x s)
theorem leaves_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {T : α → Prop} :
    ∀ {p : Prog (Q ⊕ Z) (Two R V) α}, Leaves T p → Leaves T (right (V₀ := V₀) p)
  | .ret _, u => u
  | .draw .., u => fun b => leaves_right (u b)
  | .ask (.inl _) _, u | .ask (.inr _) _, u => fun r => leaves_right (u r)
theorem leaves_fixed (g : (x : Q) → R x) {T : α → Prop} : ∀ {p : Prog Q R α}, Leaves T p → ∀ a ∈ (fixed g p).support, T a
  | .ret _, u, _, e => (PMF.mem_support_pure_iff _ _).1 e ▸ u
  | .draw .., u, a, e => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e; leaves_fixed g (u b) a e
  | .ask x _, u, a, e => leaves_fixed g (u (g x)) a e
open MoulinMajority.Counted.Witness (relast relast_comp core_relast) in
theorem bytes_leaves {G : Setup} (k : Kit G) (last : α → State G → Box.X Bool) : ∃ l, onBytes k last = relast (Wit.Γ k) l ∧
    ∀ a (s : Wit.St k), Leaves (· = true) (last a s.1.2.2.2) → Leaves (· = true) (l a s) := by
  have w : wire k α = relast (wire k Unit) fun a _ => pure a := rfl
  have v : vault (G := G) false (Party G → Bytes) α = relast (vault false _ Unit) fun a _ => pure a := rfl
  have z : (safe k true).comp (kemGame k) = relast ((safe k true).comp (kemGame k)) ((safe k true).comp (kemGame k)).last := rfl
  refine ⟨_, by unfold onBytes above; rw [core_relast, w, v, relast_comp, relast_comp, z, relast_comp]; rfl, fun a s e => ?_⟩
  show Leaves _ (Prog.bind (Prog.serve _ (right (right (Prog.via _ (last a s.1.2.2.2)))) _) _)
  exact leaves_then (fun r e => e) (leaves_served _ _ (leaves_right (leaves_right (leaves_via _ e))))

theorem below_answers {x s y s'} (h : Below (oAt tab) (hAt tab) (mvAt tab) x s y s') : Wit.Answers kit tab s x y s' := by
  rcases x with z | (f | _ | _) | _ | _ | _ | _ | _ | _ | _
  · obtain ⟨rfl, rfl⟩ := h
    unfold Wit.Answers; rw [host_ora]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  · obtain ⟨rfl, rfl⟩ := h
    unfold Wit.Answers; rw [host_fun _ _ (.hash f) fun _ _ => nofun]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  all_goals exact h
theorem way_support : ∀ {p : Prog (ByteMove Tri) ByteMove.Reply α} {s a s'}, Way (Below (oAt tab) (hAt tab) (mvAt tab)) p s a s' →
    (a, s') ∈ (fixed tab (p.serve (fun x t => raise ((Wit.Γ kit).host x t)) s)).support
  | .ret _, _, _, _, ⟨e, e'⟩ => (PMF.mem_support_pure_iff _ _).2 (Prod.ext e e')
  | .ask x k, s, _, _, ⟨y, s₁, t, u⟩ => by
    show _ ∈ (fixed tab (raise ((Wit.Γ kit).host x s) >>= fun r => (k r.1).serve (fun x t => raise ((Wit.Γ kit).host x t)) r.2)).support
    rw [fixed_bind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(y, s₁), below_answers t, way_support u⟩
def tells (a : OnBytes.Aim) : List Step → Prog (Call Tri) Reply OnBytes.Aim | [] => .ret a | x :: l => .ask x.call fun _ => tells a l
theorem Trail.way (z) (n : ℕ) (a : OnBytes.Aim) {d s l d' s'} (p : Trail tab d s l d' s') (log) : ∃ o, o.1 = a ∧
    Way (Below (oAt tab) (hAt tab) (mvAt tab)) ((meet kit ((tells a l).via (Call.read z)) (coordinator n) log).serve (Approvals.answer kit) d) s (o, d') s' := by
  induction p generalizing log with
  | nil => exact ⟨_, rfl, rfl, rfl⟩
  | @cons d s x d₁ s₁ l d' s' t _ ih =>
    have e : (tells a (x :: l)).via (Call.read z) = .ask (.inl x.duty) fun _ => (tells a l).via (Call.read z) := by
      rcases x with (_ | _ | _) | _ <;> rfl
    have free : links (coordinator (G := Tri) n) = [] := rfl
    obtain ⟨y, t⟩ := t
    obtain ⟨o, e₁, u⟩ := ih (log.after kit x.duty y)
    rw [e, Witness.passed Tri kit x.duty _ (coordinator n) log fun w _ => by rw [free]; cases w <;> simp [ByteBlame.Holds]]
    exact ⟨o, e₁, way_bind.2 ⟨(y, d₁), s₁, t, u⟩⟩
theorem way_pos {Γ : Game (Sit → Bytes) (ByteMove.Reply (G := Tri)) α} {l} (e : Γ = Witness.relast (Wit.Γ kit) l)
    (post : α → Γ.σ → Bool → Bool) (hp : ∀ a s, post a s true = true) {B : (Sit → Bytes) → Prog (ByteMove Tri) ByteMove.Reply α} {pk s₀ a s}
    (fair : Wit.Fair kit tab) (f : (pk, s₀) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support)
    (w : Way (Below (oAt tab) (hAt tab) (mvAt tab)) (B pk) s₀ a s) (won : Leaves (· = true) (l a s)) :
    0 < Game.chance { Γ with last := fun a s => post a s <$> Γ.last a s } B := by
  subst e
  rw [chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff]
  refine Wit.lift_fixed_sub_lazy (V := (Wit.Γ kit).V) tab fair _ _ (fun _ _ h => by simp at h) ?_
  show true ∈ (fixed tab (raise ((Wit.Γ kit).first ()) >>= fun y =>
    (B y.1).serve (fun x t => raise ((Wit.Γ kit).host x t)) y.2 >>= fun r => raise (post r.1 r.2 <$> l r.1 r.2))).support
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(pk, s₀), f, ?_⟩
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(a, s), way_support w, ?_⟩
  obtain ⟨b, hb⟩ := (fixed tab (raise (post a s <$> l a s))).support_nonempty
  have u : Leaves (· = true) (post a s <$> l a s) := leaves_then (fun _ e => e ▸ hp a s) won
  exact leaves_fixed tab (leaves_via _ u) b hb ▸ hb
theorem fail_pos (z n level) {pk s₀ l d s} (fair : Wit.Fair kit tab) (f : (pk, s₀) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support)
    {x : Vec 5 Fq} (p : Trail tab { pk := pk } s₀ l d s) (e : adversaryWins false (.shareModQ 0 x) s.1.2.2.2 = pure true) :
    0 < Game.chance ((approvalLayer kit fun o => OnBytes.tested o.1).comp (OnBytes.game kit level))
      (met kit n (rival z fun _ => tells (.inl (.shareModQ 0 x)) l)) := by
  obtain ⟨⟨_, o⟩, rfl, w⟩ := p.way z n (.inl (.shareModQ 0 x)) {}
  obtain ⟨last, e₁, e₂⟩ := bytes_leaves kit (lost (G := Tri) level)
  unfold Game.chance
  rw [Hop.run_comp]
  unfold OnBytes.game
  refine way_pos e₁ _ (fun _ _ => rfl) fair f (a := ((.inl (.shareModQ 0 x), o), (true, .shareModQ 0 x), d)) ?_ (e₂ _ s ?_)
  · rw [Join.gate_run]; exact way_bind.2 ⟨_, s, w, rfl, rfl⟩
  · refine leaves_after (fun _ => ?_) _
    show Leaves _ (Prog.bind (adversaryWins false (.shareModQ 0 x) s.1.2.2.2) _)
    rw [e]
    show Leaves _ (Prog.bind (inconsistent () s.1.2.2.2) _)
    exact leaves_after (fun _ => by rfl) _

end MoulinMajority.Counted.Cheaters.Witness
