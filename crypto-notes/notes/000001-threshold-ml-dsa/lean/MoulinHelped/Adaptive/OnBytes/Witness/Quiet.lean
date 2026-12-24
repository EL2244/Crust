import MoulinHelped.Adaptive.OnBytes.Witness.Owned
import MoulinHelped.Adaptive.OnBytes.Witness.Premises
import Common.Hops.Proof.LawComp
import Common.Hops.Proof.LawPlay
/-! # Falls alone give the solvers against ML-KEM nothing -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup} {I I' Q Q' Z σ α α' β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {T : Q → Prop} {T' : Q' → Prop}

/-- Each call of the program meets T. -/
def Only (T : Q → Prop) : Prog Q R β → Prop | .ret _ => True | .draw _ k => ∀ b, Only T (k b) | .ask x k => T x ∧ ∀ r, Only T (k r)
theorem Only.bind {f : α → Prog Q R β} (h : ∀ a, Only T (f a)) : ∀ {p : Prog Q R α}, Only T p → Only T (p >>= f)
  | .ret a, _ => h a
  | .draw .., u => fun b => Only.bind h (u b)
  | .ask .., u => ⟨u.1, fun r => Only.bind h (u.2 r)⟩
theorem Only.map (f : α → β) {p : Prog Q R α} (u : Only T p) : Only T (f <$> p) := Only.bind (f := fun a => pure (f a)) (fun _ => trivial) u
theorem Only.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : ∀ x s, T x → Only T' (h x s)) : ∀ {p : Prog Q R β} (s), Only T p → Only T' (p.serve h s)
  | .ret _, _, _ => trivial
  | .draw .., s, u => fun b => Only.serve H s (u b)
  | .ask x k, s, u => Only.bind (f := fun r : R x × σ => (k r.1).serve h r.2) (fun r => Only.serve H r.2 (u.2 r.1)) (H x s u.1)
theorem Only.via {h : (x : Q) → Prog Q' R' (R x)} (H : ∀ x, T x → Only T' (h x)) : ∀ {p : Prog Q R β}, Only T p → Only T' (p.via h)
  | .ret _, _ => trivial
  | .draw .., u => fun b => Only.via H (u b)
  | .ask x _, u => (H x u.1).bind fun r => Only.via H (u.2 r)
theorem Only.any : ∀ p : Prog Q R β, Only (fun _ => True) p
  | .ret _ => trivial
  | .draw _ k => fun b => Only.any (k b)
  | .ask _ k => ⟨trivial, fun r => Only.any (k r)⟩
theorem Only.run (L : Layer I R α I' R' α') {A : I → Prog Q R α} (hA : ∀ i, Only T (A i)) (f : ∀ i, Only (Sum.elim T' fun _ => True) (L.first i))
    (h : ∀ x s, T x → Only (Sum.elim T' fun _ => True) (L.host x s)) (l : ∀ a s, Only (Sum.elim T' fun _ => True) (L.last a s)) (i) : Only T' (L.run A i) := by
  refine Only.map _ (Only.serve (T := Sum.elim T' fun _ => True) ?_ _ ((f i).bind fun y => (Only.serve h _ (hA _)).bind fun r => l _ _))
  rintro (x | x) s u
  · exact ⟨u, fun _ => trivial⟩
  · unfold keeps; dsimp only; split
    · trivial
    · exact fun _ => trivial
theorem Only.leaves {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {B : σ → Prop} (H : ∀ x s, T x → B s → Leaves (fun r => B r.2) (h x s)) :
    ∀ {p : Prog Q R β} (s), Only T p → B s → Leaves (fun r => B r.2) (p.serve h s)
  | .ret _, _, _, b => b
  | .draw .., s, u, b => fun c => Only.leaves H s (u c) b
  | .ask x _, s, u, b => Leaves.bind (H x s u.1 b) fun r c => Only.leaves H r.2 (u.2 r.1) c
theorem lazy_false {ν : (z : Z) → PMF (V z)} : ∀ (p : Prog Z V Bool) (t), Leaves (· = false) p → lazy ν p t true = 0
  | .ret a, t, u => by cases u; simp [lazy_ret, PMF.pure_apply]
  | .draw q k, t, u => by rw [lazy_draw, PMF.bind_apply]; exact ENNReal.tsum_eq_zero.2 fun b => by rw [lazy_false (k b) t (u b), mul_zero]
  | .ask z k, t, u => by
    cases e : t z with
    | some v => rw [lazy_ask_some k e]; exact lazy_false _ _ (u v)
    | none => rw [lazy_ask_none k e, PMF.bind_apply]; exact ENNReal.tsum_eq_zero.2 fun v => by rw [lazy_false (k v) _ (u v), mul_zero]
theorem cca_zero (K : Kem) (r : ℕ) {D} (u : ∀ y, Leaves (· = false) (D y)) : ManyKeys.cca K Unit r D = 0 := by
  have z (b) : (ManyKeys.game K Unit r b).chance D = 0 := by
    rw [chance_eq, lazy_false, ENNReal.toReal_zero]
    unfold Game.play play
    exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => Leaves.bind (leaves_fst _ _ (u y.1)) fun _ e => e
  rw [ManyKeys.cca, z, z, sub_zero, abs_zero]
theorem only_mapM {δ : Type} {f : δ → Prog Q R β} (h : ∀ a, Only T (f a)) : ∀ l : List δ, Only T (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (only_mapM h l).bind fun _ => by exact trivial
theorem only_foldlM {δ : Type} {f : β → δ → Prog Q R β} (h : ∀ b a, Only T (f b a)) : ∀ (l : List δ) b, Only T (l.foldlM f b)
  | [], _ => trivial
  | a :: l, b => by rw [List.foldlM_cons]; exact (h b a).bind (only_foldlM h l)
theorem only_one {x : Q} (u : T x) : Only T (.ask x .ret : Prog Q R _) := ⟨u, fun _ => trivial⟩
theorem only_inl {p : Prog Q R β} (u : Only T p) : Only (Sum.elim T fun _ => True) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) _)) :=
  Only.via (fun x u => only_one (x := Sum.inl x) u) u
theorem only_inr (p : Prog Z V β) : Only (Sum.elim T fun _ => True) (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) _)) :=
  Only.via (fun _ _ => only_one trivial) (Only.any p)
def FallV : Vault G → Prop | .fall .. => True | _ => False
def FallS : SecretCall G → Prop | .fall .. => True | _ => False
def FallR : RingCall G → Prop | .fall .. => True | _ => False
variable (k : Kit G)
theorem only_wire (x : ByteMove G) (s : Wires G) (u : ∃ h, x = .fall h) : Only (Sum.elim FallV fun _ => True) ((wire k α).host x s) := by
  obtain ⟨h, rfl⟩ := u
  refine only_inl (p := fallHost k h s) ?_
  by_cases c : k.host h = h ∧ h ∉ s.fallen ∧ G.Bears (s.fallen ∪ k.places h)
  · rw [fall_yes k s h c]; exact ⟨trivial, fun _ => trivial⟩
  · rw [fall_no k s h c]; trivial
theorem only_vault (x : Vault G) (u : FallV x) : Only (Sum.elim (fun _ => True) FallS) (x.answer false) := by
  cases x with
  | fall h P F links =>
    exact Only.bind (fun _ => Only.map _ (only_one (by exact trivial))) (only_mapM (fun _ => Only.map _ (only_one (by exact trivial))) P)
  | _ => cases u
theorem only_safe (x : SecretCall G) (s : Safe G) (u : FallS x) : Only (Sum.elim FallR fun _ => True) (s.answer k false x) := by
  cases x with
  | fall h set pads =>
    refine Only.bind (fun r => Only.bind (fun _ => by exact trivial) (only_foldlM (fun b a => ?_) _ _)) (only_one (by exact trivial))
    unfold Safe.reveal
    cases (b.sources[a]?.filter _)
    exacts [trivial, fun _ => trivial]
  | _ => cases u
theorem kem_empty (p) (x : RingCall G) (s : (toKem k p).σ) (u : FallR x) (b : s.1.made = []) : Leaves (fun r => r.2.1.made = []) ((toKem k p).host x s) := by
  cases x with
  | fall h =>
    obtain ⟨s, y, l, stop⟩ := s
    show Leaves _ (if _ then _ else _)
    by_cases c : stop = true ∨ RingCall.fall h = .fall p.1 ∨ RingCall.fall h = .fall p.2
    · erw [if_pos c]; exact b
    · erw [if_neg c]; exact b
  | _ => cases u
theorem kem_false (p) {B : (Party G → Bytes) → Prog (RingCall G) RingCall.Reply Bool} (u : ∀ i, Only FallR (B i)) (y) : Leaves (· = false) ((toKem k p).run B y) := by
  refine Leaves.map _ (leaves_fst (P := (· = false)) _ _ (Leaves.bind (P := fun r : _ × (toKem k p).σ => r.2.1.made = []) (fun _ => by exact rfl) fun r m =>
    Leaves.bind (Only.leaves (B := fun s => s.1.made = []) (kem_empty k p) _ (u r.1) m) fun s m => ?_))
  exact decide_eq_false fun ⟨_, n, ⟨c, hc, _⟩, _⟩ => by rw [m] at hc; cases hc
theorem only_core (last : α → Stand G → Box.X Bool) (x : StepCall G ⊕ SecretCall G) (s : Stand G) (u : Sum.elim (fun _ => True) FallS x) :
    Only (Sum.elim FallS fun _ => True) ((core last).host x s) := by
  cases x with
  | inl x => exact only_inr _
  | inr x => exact ⟨u, fun _ => trivial⟩
theorem only_above (last : α → Stand G → Box.X Bool) {A : ByteAdversary G α} (a0 : ∀ i, Only (fun x => ∃ h, x = .fall h) (A i)) (i) :
    Only FallS ((above k last).run A i) := by
  have a1 := Only.run (T' := FallV) (wire k α) a0 (fun _ => trivial) (only_wire k) fun _ _ => trivial
  have a2 := Only.run (T' := Sum.elim (fun _ => True) FallS) (vault false (Party G → Bytes) α) a1 (fun _ => trivial)
    (fun x _ u => Only.map _ (only_inl (only_vault x u))) fun _ _ => trivial
  have a3 := Only.run (T' := FallS) (core last) a2 (fun _ => trivial) (only_core last) (fun _ _ => only_inr _) i
  unfold above
  rwa [Hop.run_comp, Hop.run_comp]
theorem only_falls (l : List (Party G)) : Only (fun x => ∃ h, x = .fall h) (fallAll l) := only_mapM (fun h => .map _ (only_one (x := ByteMove.fall h) ⟨h, rfl⟩)) l
theorem only_ring {C : (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool} (u : ∀ i, Only FallS (C i)) (i) : Only FallR ((safe k false).run C i) :=
  Only.run (T' := FallR) (safe k false) u (fun _ => trivial) (fun x s => only_safe k x s) (fun _ _ => trivial) i
theorem quiet_zero (last : α → Stand G → Box.X Bool) (A : ByteAdversary G α) (a : ∀ i, Only (fun x => ∃ h, x = .fall h) (A i)) (p) : advantageAt k last A p = 0 := by
  have u := kem_false k p (only_ring k (only_above k last a))
  unfold advantageAt
  generalize (toKem k p).run _ = D at u ⊢
  exact cca_zero _ _ u
theorem fallsAlone : FallsAloneCostNothing := fun _ k _ last l _ p => quiet_zero k last _ (fun _ => (only_falls l).map _) p
end MoulinHelped.Adaptive.OnBytes.Witness
