import Nunatak.Whole.Kmac.Proof.Asks
/-! # A control for the count of the batches' reads

One ask of the dealer, on a plan with 64 old nonces, reads 65 seeds under the honest pair's key on every path. So the count of 67
seeds for an ask cannot fall below 65. -/
noncomputable section
namespace Nunatak.Whole.Kmac.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {W : World} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

/-- Each path of the program makes at least `n` marked calls. -/
def Least (o : Q → Bool) : Prog Q R α → ℕ → Prop
  | .ret _, n => n = 0
  | .draw _ k, n => ∀ b, Least o (k b) n
  | .ask x k, n => ∀ r, Least o (k r) (n - (o x).toNat)
namespace Least
variable {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ}
theorem mono (h : Least o p a) (l : b ≤ a) : Least o p b := by
  induction p generalizing a b with
  | ret x => exact Nat.le_zero.1 (l.trans (le_of_eq h))
  | draw d k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact fun r => ih r (h r) (Nat.sub_le_sub_right l _)
theorem zero (p : Prog Q R α) : Least o p 0 := by
  induction p with
  | ret x => rfl
  | draw d k ih => exact ih
  | ask x k ih => exact fun r => (ih r).mono (Nat.sub_le _ _)
theorem bind (h : Least o p a) (hf : ∀ x, Least o (f x) b) : Least o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x).mono (by rw [show a = 0 from h]; omega)
  | draw d k ih => exact fun x => ih x (h x)
  | ask x k ih => exact fun r => (ih r (h r)).mono (by omega)
theorem first (h : Least o p a) : Least o (p >>= f) a := h.bind (b := 0) fun _ => zero _
theorem later (hf : ∀ x, Least o (f x) b) : Least o (p >>= f) b := ((zero p).bind hf).mono (by omega)
theorem map (h : Least o p a) (g : α → β) : Least o (g <$> p) a := h.first (f := fun x => pure (g x))
theorem call (x : Q) : Least o (Common.call x : Prog Q R (R x)) (o x).toNat := fun _ => Nat.sub_self _
theorem serve {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Least o' (h x s) (o x).toNat)
    (hp : Least o p a) (s : σ) : Least o' (p.serve h s) a := by
  induction p generalizing a s with
  | ret x => exact hp
  | draw d k ih => exact fun x => ih x (hp x) s
  | ask x k ih => exact ((hh x s).bind fun r => ih r.1 (hp r.1) r.2).mono (by omega)
theorem aside {Z : Type} {RZ : Z → Type} (ν : (z : Z) → PMF (RZ z)) {P : Prog (Q ⊕ Z) (Two R RZ) α}
    (h : Least (Sum.elim o fun _ => false) P a) : Least o (Common.aside ν P) a :=
  (h.serve (fun x _ => by cases x; exacts [(call _).map _, zero _]) _).map _
theorem le (ne : ∀ x, Nonempty (R x)) (h : Least o p a) (h' : p.Calls o b) : a ≤ b := by
  induction p generalizing a b with
  | ret x => exact (le_of_eq h).trans (Nat.zero_le _)
  | draw d k ih => obtain ⟨x, -⟩ := d.support_nonempty; exact ih x (h x) (h' x)
  | ask x k ih =>
    obtain ⟨r⟩ := ne x
    have := ih r (h r) (h'.2 r)
    have := h'.1
    omega
end Least
theorem least_fetch {h : Hook F M W Q R σ} {p : Party} (src : ∀ rq sd s, Least o (h.src p rq sd s) 1) (rq : Request) (sd : Sid) (s : σ) :
    Least o (h.fetch p rq sd s) (1 + rq.plan.old.length) := by
  refine (src ..).bind fun x => Least.first ?_
  generalize (([], x.2) : List (Sid × Seed F M) × σ) = acc
  induction rq.plan.old generalizing acc with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldlM_cons]
    exact ((src ..).first.bind ih).mono (by rw [List.length_cons]; omega)
variable [EarlyRule] (c : Party) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (expandA : Rho → Mat)
  (C : Wire.Code F M L)
/-- One ask of the dealer in the given roles, on a plan with no fresh nonce, 64 old nonces and one attempt on each. -/
def dealOnce (roles : Roles) : Prog (Empty ⊕ BatchCall F M (.plain H expandA))
    (Two (fun _ => Unit) (BatchReply F M (.plain H expandA))) (Option ((PartOne F M × B32) × (PartTwo F M × B32))) :=
  call (R := Two (fun _ => Unit) (BatchReply F M (.plain H expandA)))
    (.inr (.inr (.pass (.deal ⟨⟨roles, 0, List.replicate 64 (0, 0), List.range 64⟩, 0, 0⟩ 0 0) rfl)))
/-- **The count of reads is nearly met.** With an honest dealer, that program makes one ask that reads seeds, and the batches read
at least 65 seeds under the honest pair's key for it. -/
theorem deal_reads (roles : Roles) (h : roles 0 ≠ c) (a s piece keys) :
    (dealOnce (F := F) (M := M) H expandA roles).Calls (Sum.elim (fun _ => false) (Wire.back FAsk.isRead)) 1 ∧
      ∀ n, (batches c Fw H expandA C a s piece keys (dealOnce H expandA roles)).Calls (· matches .inr (.inl _)) n → 65 ≤ n := by
  refine ⟨⟨le_rfl, fun _ => trivial⟩, fun n => Least.le (by rintro (e | _ | _); exacts [e.elim, inferInstance, inferInstance]) ?_⟩
  rw [batches_eq]
  refine .aside _ (.aside _ (.map ?_ _))
  unfold dealOnce
  rw [serve_call]
  simp only [bothOn, hostOn, Wire.host, engine]
  refine .map ?_ _
  rw [if_pos ⟨fun g => h (roles.symm_apply_eq.1 g.2).symm, by simp [Plan.Ok, Plan.nonces]⟩]
  refine .later fun _ => .first (.first ?_)
  obtain ⟨K, e⟩ : ∃ K : Piece, roles (lacking K) = c := ⟨(roles.symm c).rev, by simp⟩
  have one {σ : Type} {k : Hook F M (.plain H expandA) _ (Below (fun _ : Empty => Unit) F M L) σ} {o rq sd s}
      (e : rq.plan.roles (lacking K) = c) (src : ∀ rq sd s, Least o (k.src c rq sd s) 1) :
      Least o (k.seeds rq sd s) (1 + rq.plan.old.length) := by
    unfold Hook.seeds
    fin_cases K
    · exact .first (least_fetch (e ▸ src) ..)
    · exact .later fun _ => .first (least_fetch (e ▸ src) ..)
    · exact .later fun _ => .later fun _ => .first (least_fetch (e ▸ src) ..)
  refine one e fun rq sd s => ?_
  simp only [Wire.hook]
  rw [if_pos (show hiddenKey (corrupt c) c from fun _ => rfl)]
  exact .map (.call _) _
end Nunatak.Whole.Kmac.Witness
