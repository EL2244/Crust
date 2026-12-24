import Ml87.Glaze.Game.Proof.Untested.Plan
import Common.Threshold.Proof.Serve
-- A copy of `Glaze.Game.Proof.Untested.RelayFrame` at the constants of ML-DSA-87.
/-! # A step on one pool leaves the other pools and the key -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Relay
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {κ : Duties} {Q α β σ : Type} {R : Q → Type}

theorem inv_only {h : (x : Q) → σ → PMF (R x × σ)} {ok : Q → Prop} {I : σ → Prop}
    (keep : ∀ x s, ok x → I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Q R α} (hp : Only ok p) {s} (hs : I s) :
    ∀ r ∈ (lawWith h p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, m, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b m) hs r hb
  | ask x k ih => intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp.2 _) (keep x s hp.1 hs y hy) r hb
theorem only_mono {ok ok' : Q → Prop} (e : ∀ x, ok x → ok' x) {p : Prog Q R α} (hp : Only ok p) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (hp b m)
  | ask x k ih => exact ⟨e x hp.1, fun r => ih r (hp.2 r)⟩
theorem only_map {ok : Q → Prop} {p : Prog Q R α} (f : α → β) (h : Only ok p) : Only ok (f <$> p) := by
  rw [← bind_pure_comp]; exact only_bind h fun _ => trivial
theorem only_all {ok : Q → Prop} {n} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_members {ok : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ l ∈ S, Only ok (f l)) :
    Only ok (forMembers S d f) := only_all fun l => by split_ifs with e; exacts [h l e, trivial]
theorem left {Rel : α → β → Prop} {p : PMF α} {q : PMF β} {P : α → Prop} (c : Cpl Rel p q) (h : ∀ a ∈ p.support, P a) :
    Cpl (fun a b => Rel a b ∧ P a) p q := ((Cpl.self p).trans c).imp fun _ _ ⟨_, ⟨e, m⟩, r⟩ => ⟨e ▸ r, h _ (e ▸ m)⟩

/-- The pool that an input, an operation or a call names. -/
def inPool : In Γ → B32 | .join id .. | .ready id | .commit id _ | .reveal id .. | .score id .. | .prove id .. | .answer id _ => id
def OpOn (id : B32) : Op Γ → Prop
  | .join id' .. | .tag id' | .commit id' .. | .score id' .. | .prove id' .. | .check id' _ => id' = id
  | _ => True
def AskOn (id : B32) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inl _ => True | .inr x => x.pool = id

theorem only_op {ok : Op Γ → Prop} {x : Op Γ} (h : ok x) : Only ok (op x) := ⟨h, fun _ => trivial⟩
theorem only_steer (id t k mu x) : Only (OpOn (Γ := Γ) id) (steer t k mu x) :=
  only_bind (only_all fun _ => only_op trivial) fun _ => only_bind (only_all fun _ => only_map _ (only_op trivial)) fun _ => trivial
theorem control_only (k i run) (x : In Γ) (l : Ledger Γ) : Only (OpOn (inPool x)) (control k i run (.inr x) l) := by
  have dg (m) : Only (OpOn (Γ := Γ) (inPool x)) (digest (fun x => op (.hash x)) k.pk m) :=
    only_bind (only_op trivial) fun _ => only_bind (only_op trivial) fun _ => trivial
  cases x with
  | score id b seeds =>
    simp only [control]
    split; split
    · refine only_bind (only_members fun _ _ => only_op trivial) fun _ => ?_
      split_ifs
      · refine only_bind (dg _) fun _ => only_bind (only_all fun _ => only_bind (only_members fun _ _ => only_op trivial) fun _ =>
          only_bind (only_steer ..) fun c => only_map _ ?_) fun _ => trivial
        cases c; exacts [trivial, only_op rfl]
      · trivial
    all_goals trivial
  | reveal id b cms sums =>
    simp only [control]
    split
    · split_ifs
      · exact only_bind (dg _) fun _ => only_bind (only_op trivial) fun _ => only_bind (only_op trivial) fun _ => trivial
      · trivial
    · trivial
  | answer id b =>
    simp only [control]
    split; split
    · refine only_bind (only_members fun _ _ => only_op rfl) fun _ => ?_
      split_ifs
      · exact only_bind (only_op trivial) fun _ => trivial
      · trivial
    all_goals trivial
  | _ => simp only [control]; repeat' first | split | refine only_bind (only_op rfl) fun _ => ?_ | exact trivial
theorem control_leaves (k i run) (x : In Γ) (l : Ledger Γ) {id} (ne : id ≠ inPool x) :
    Leaves (fun r => r.2.approved = l.approved ∧ r.2.pools id = l.pools id) (control k i run (.inr x) l) := by
  cases x <;> simp only [control] <;>
    repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, update_of_ne ne ..⟩ | split | refine leaves_bind _ _ (leaves_all _ fun _ => ?_)
theorem duties_only (k i run) (x : In Γ) (l : Ledger Γ) : Only (OpOn (inPool x)) (κ.control k i run (.inr x) l) := by
  cases x with
  | prove id b n os =>
    simp only [Duties.control]
    repeat' first | exact trivial | exact only_op rfl | split | refine only_bind ?_ fun _ => ?_
  | reveal id b cms sums => exact control_only k i run (.reveal id b cms sums) _
  | _ => exact control_only k i run _ l
theorem duties_leaves (k i run) (x : In Γ) (l : Ledger Γ) {id} (ne : id ≠ inPool x) :
    Leaves (fun r => r.2.approved = l.approved ∧ r.2.pools id = l.pools id) (κ.control k i run (.inr x) l) := by
  cases x with
  | prove id' b n os =>
    simp only [Duties.control]
    repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, update_of_ne ne ..⟩ | split | refine leaves_bind _ _ (leaves_all _ fun _ => ?_)
  | reveal id' b cms sums =>
    have e (l' : Ledger Γ) (a : l'.approved = l.approved) (p : l'.pools id = l.pools id) :
        Leaves (fun r => r.2.approved = l.approved ∧ r.2.pools id = l.pools id) (control k i run (.inr (.reveal id' b cms sums)) l') :=
      a ▸ p ▸ control_leaves k i run _ l' ne
    refine e _ ?_ ?_ <;> cases l.pools id' <;> simp only [Option.elim] <;> (try split_ifs) <;> first | rfl | exact update_of_ne ne ..
  | _ => exact control_leaves k i run _ l ne
theorem operate_only (k i) {id} (x : Op Γ) (h : OpOn id x) (v) : Only (AskOn id) (operate k i x v) := by
  have a (y : Ask Γ) (e : y.pool = id) : Only (AskOn id) (ask y) := ⟨e, fun _ => trivial⟩
  have o (y : Ora Γ) : Only (AskOn id) (ora y) := ⟨trivial, fun _ => trivial⟩
  have s {β : Type} (p : PMF β) : Only (AskOn (Γ := Γ) id) (sample p : Calls Γ β) := fun _ _ => trivial
  cases x <;> simp only [operate, masks] <;>
    repeat' first | exact trivial | exact a _ h | exact o _ | exact s _ | exact ⟨trivial, fun _ => trivial⟩ | split
                  | refine only_bind ?_ fun _ => ?_ | refine only_members fun _ _ => ?_ | refine only_all fun _ => ?_ | refine only_map _ ?_
theorem operate_leaves (k i) (x : Op Γ) (v : Vault Γ) : Leaves (fun r => r.2.key = v.key ∧ r.2.pair = v.pair) (operate k i x v) := by
  cases x <;> simp only [operate] <;>
    repeat' first | exact ⟨rfl, rfl⟩ | split | refine leaves_bind _ _ (leaves_all _ fun _ => ?_) | refine leaves_map _ _ (leaves_all _ fun _ => ?_)
theorem dutiesOp_only (k i) {id} (x : Op Γ) (h : OpOn id x) (v) : Only (AskOn id) (κ.operate k i x v) := by
  cases x with
  | check id' y => simp only [Duties.operate]; split_ifs; exacts [operate_only k i _ h v, trivial]
  | _ => exact operate_only k i _ h v
theorem dutiesOp_leaves (k i) (x : Op Γ) (v : Vault Γ) : Leaves (fun r => r.2.key = v.key ∧ r.2.pair = v.pair) (κ.operate k i x v) := by
  cases x with
  | check id' y => simp only [Duties.operate]; split_ifs; exacts [operate_leaves k i _ v, ⟨rfl, rfl⟩]
  | _ => exact operate_leaves k i _ v
variable (g : Table Γ)
theorem check_frame (c) (x : Ask Γ) (z : Pools Γ) {id} (ne : id ≠ x.pool) : ∀ r ∈ (fixed g (check c x z)).support, r.2 id = z id := by
  intro r hr
  rw [fixed_check] at hr
  cases e : poolFor z x with
  | none => rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | some p => rw [e] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact update_of_ne ne ..
theorem asks_frame (bad i) {id id'} (ne : id ≠ id') (x) (z : Pools Γ) (h : AskOn id' x) : ∀ r ∈ (asks g bad i x z).support, r.2 id = z id := by
  cases x with
  | inl y => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | inr y => exact check_frame g _ y z (h ▸ ne)
/-- **One step.** -/
theorem step_frame (bad i j run) (x : In Γ) (s : State Γ) (z : Pools Γ) :
    ∀ r ∈ (lawWith (asks g bad j) ((κ.scheme Γ).step i run (.inr x) () s) z).support, r.1.2.1 = s.1 ∧
      r.1.2.2.1.approved = s.2.1.approved ∧ r.1.2.2.2.key = s.2.2.key ∧ r.1.2.2.2.pair = s.2.2.pair ∧
      ∀ id, id ≠ inPool x → r.1.2.2.1.pools id = s.2.1.pools id ∧ r.2 id = z id := by
  intro r hr
  simp only [lawWith_map, lawWith_serve', PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨id₀, h₀⟩ := exists_ne (inPool x)
  have key := lawWith_inv (h := under (asks g bad j) (κ.operate s.1 i)) (Inv := fun u => u.1.key = s.2.2.key ∧ u.1.pair = s.2.2.pair)
    (fun o u hu r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have := lawWith_leaves (dutiesOp_leaves (κ := κ) s.1 i o u.1) _ y hy
      exact ⟨this.1.trans hu.1, this.2.trans hu.2⟩) _ ⟨rfl, rfl⟩ y hy
  refine ⟨rfl, (lawWith_leaves (duties_leaves _ _ _ x _ h₀) _ y hy).1, key.1, key.2, fun id ne =>
    ⟨(lawWith_leaves (duties_leaves _ _ _ x _ ne) _ y hy).2, ?_⟩⟩
  refine inv_only (h := under (asks g bad j) (κ.operate s.1 i)) (I := fun u => u.2 id = z id) (fun o u ho hu r hr => ?_)
    (duties_only _ _ _ x _) rfl y hy
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact inv_only (I := fun z' => z' id = z id) (fun a z' ha hz r hr => (asks_frame g bad j ne a z' ha r hr).trans hz)
    (dutiesOp_only _ _ o ho _) hu y hy

end Glaze.Game.Untested.Proof.Relay
