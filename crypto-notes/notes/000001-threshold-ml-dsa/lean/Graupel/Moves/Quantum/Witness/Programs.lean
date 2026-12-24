import Common.Hops.Proof.LawPlay
import Graupel.Adaptive.Quantum.Witness.Programs
import Graupel.Moves.Quantum.Witness.Size
import Graupel.Moves.Quantum.Witness.Spec
import Graupel.Moves.Witness.Limit
import Graupel.Witness.IdealKeygen.Blind
/-! # The two quantum forms of a classical adversary: their counts and their chances -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Reshare.Moves.Control.Paths (Only only_each only_call)
open Graupel.Control (Sure sure_all sure_bind)
open Graupel.Adaptive.After.Control (passes)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Opened)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source}

/-! ## Counts -/
section
variable {Q α ι : Type} {R : Q → Type}
theorem calls_sum [Fintype ι] {o : Q → Bool} {c : ι → Q → Bool} (le : ∀ x, o x → ∃ r, c r x) {p : Prog Q R α} {n : ι → ℕ}
    (h : ∀ r, Law.Calls (c r) p (n r)) : Law.Calls o p (∑ r, n r) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b fun r => h r b m
  | ask x k ih =>
    have a : (o x).toNat ≤ ∑ r, (c r x).toNat := by
      cases e : o x
      · exact Nat.zero_le _
      · obtain ⟨r, e⟩ := le x e
        exact le_trans (by simp [e]) (single_le_sum (f := fun r => (c r x).toNat) (fun _ _ => Nat.zero_le _) (mem_univ r))
    have b : ∑ r, (n r - (c r x).toNat) + ∑ r, (c r x).toNat = ∑ r, n r := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => Nat.sub_add_cancel (h r).1
    exact ⟨by omega, fun v => Law.calls_mono (ih v fun r => (h r).2 v) (by omega)⟩
end
theorem asked {A : Adversary F S} {qH M n u} (b : Bounded F A qH M n) (a : Asked F A M n u) (x i) : Law.Calls (isAsked F i) (A x) u := by
  rcases a with a | a | a
  · refine Law.calls_mono (calls_sum (ι := Unit) (n := fun _ => M) ?_ fun _ => (b x).2.1) (by simpa using a)
    rintro ((⟨_ | _ | _ | _⟩ | _) | _) e <;> first | exact ⟨(), rfl⟩ | cases e
  · refine Law.calls_mono (calls_sum ?_ (b x).2.2) a
    rintro ((⟨_ | ⟨_, _, ⟨_ | _ | _ | _⟩ | _⟩ | _ | _⟩ | _) | _) e <;> first | cases e | exact ⟨_, decide_eq_true (mem_insert_self ..)⟩
  · exact a x i
theorem covers : Covers := fun E L kem F S A => by
  have skel (y) : ((classical F A).tree y).skel = A y := (Quantum.skel_after ..).trans (bind_pure (A y))
  refine ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), fun qH M n u b a => ⟨⟨?_, fun y => ?_⟩, fun y => ?_⟩⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y).1 le_rfl fun _ _ _ => trivial)
  · rw [skel]; exact ⟨(b y).2.1, (b y).2.2, asked b a y⟩
theorem spy_fst {α : Type} (j) (p : Prog (Call F S) (Replies F S) α) (k) : (spy F j p k).bind (fun r => .ret r.1) = p := by
  induction p generalizing k with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b k)
  | ask x f ih => exact congrArg (Prog.ask x) (funext fun r => ih r _)
set_option exponentiation.threshold 600 in
theorem probing_mass (j) (A : Adversary F S) : Quantum.mass (probing F j A).start = 1 := by
  show ∑ z : (Fin 1 → Digest) × (Fin 1 → Key) × Unit, ‖(if z.2.1 = 0 then 1 / 2 ^ 256 else 0 : ℂ)‖ ^ 2 = 1
  have e (z : (Fin 1 → Key)) : ‖(if z = 0 then 1 / 2 ^ 256 else 0 : ℂ)‖ ^ 2 = if z = 0 then 1 / 2 ^ 512 else 0 := by
    split_ifs <;> norm_num
  simp only [Fintype.sum_prod_type, e, Fintype.sum_unique, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
theorem probing_capped {j} {A : Adversary F S} {qH M n u} (b : Bounded F A qH M n) (a : Asked F A M n u) : Capped F (probing F j A) 1 1 qH M n u := by
  have skel (y) : ((probing F j A).tree y).skel = A y := (Quantum.skel_after ..).trans (spy_fst ..)
  refine ⟨⟨probing_mass j A, fun y => Quantum.caps_after.2 ?_⟩, fun y => ?_⟩
  · refine (Law.calls_bind.1 ((spy_fst j (A y) (0, 0)).symm ▸ (b y).1)).imp fun _ _ _ => ?_
    exact ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩
  · rw [skel]; exact ⟨(b y).2.1, (b y).2.2, asked b a y⟩
theorem spends_false {Q α : Type} {R : Q → Type} [∀ x, Nonempty (R x)] {o : Q → Bool} {p : Prog Q R α} {n} (h : Law.Spends o p n fun _ _ => False) : False := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact let ⟨b, m⟩ := q.support_nonempty; ih b (h b m)
  | ask x k ih => exact ih _ (h.2 (Classical.arbitrary _))
theorem probing_slot {j} {A : Adversary F S} (d h M n u) : ¬ Capped F (probing F j A) 0 d h M n u := fun c => by
  have (x : Call F S) : Nonempty (Replies F S x) := by
    rcases x with ((z | _ | _ | _) | _) | _
    exacts [⟨(Query.law z).support_nonempty.some⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩, ⟨()⟩, ⟨none⟩]
  exact spends_false ((Quantum.caps_after.1 (c.1.2 (.above (Classical.arbitrary _), fun _ => kem.keygen.support_nonempty.some.1))).imp
    fun _ _ u => absurd u.2.1 (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide))

/-! ## Chances -/
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem congr_leaves {P : α → Prop} {t : Prog Z V α} (h : Leaves P t) {f g : α → Prog Z V β} (e : ∀ b, P b → f b = g b) : t >>= f = t >>= g := by
  induction t with
  | ret a => exact e a h
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
/-- Calls whose answers are not read leave the law. -/
theorem lazy_skip (q : Prog Z V α) (w : Prog Z V β) (T) : lazy ν (q >>= fun _ => w) T = lazy ν w T := by
  induction q generalizing T with
  | ret a => rfl
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b T)).trans (PMF.bind_const ..)
  | ask x k ih =>
    cases e : T x with
    | some v => exact (lazy_ask_some _ e).trans (ih v T)
    | none => exact (lazy_ask_none _ e).trans ((congrArg _ (funext fun v => ih v _)).trans (Common.fill w e))
end
/-- The call of the PRF. -/
def Looks (x : Call F S) : Prop := ∃ z, x = .inl (.inl (.oracle (.inr z)))
theorem only_every {Q : Type} {R : Q → Type} {c : Q → Prop} {T : Quantum.Regs} {f : T.X → Prog Q R T.V} (h : ∀ x, Only c (f x)) : Only c (Quantum.every f) :=
  Only.map (only_each fun _ => h _)
attribute [local irreducible] Quantum.every in
theorem probing_shadow (j) (A : Adversary F S) (y) : (probing F j A).shadow y = (spy F j (A y) (0, 0)).bind fun r =>
    (Quantum.every (S := (probing F j A).S) (gate F j r.2)).bind fun _ => .ret r.1 := Quantum.shadow_after ..
attribute [local irreducible] Quantum.every in
/-- Under a host whose answers to calls of the PRF keep what the rest w of the game reads, the second form has the law of A. -/
theorem probing_law {Q Z σ β : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Z V (R x))
    (h : (x : Call F S) → σ → Prog Q R (Replies F S x × σ)) (w : (Bytes × Sig) × σ → Prog Q R β)
    (keep : ∀ x s a, Looks x → Leaves (fun r => w (a, r.2) = w (a, s)) (h x s)) (j) (A : Adversary F S) (y s T) :
    lazy ν ((((probing F j A).shadow y).serve h s >>= w).via g) T = lazy ν (((A y).serve h s >>= w).via g) T := by
  have cong {γ : Type} (q : Prog Q R γ) {f f' : γ → Prog Q R β} (e : ∀ a T, lazy ν ((f a).via g) T = lazy ν ((f' a).via g) T) (T) :
      lazy ν ((q >>= f).via g) T = lazy ν ((q >>= f').via g) T := by simp only [via_bind, lazy_bind, e]
  have look {γ : Type} (e : Prog (Call F S) (Replies F S) γ) (o : Only Looks e) (a s) : Leaves (fun r => w (a, r.2) = w (a, s)) (e.serve h s) := by
    induction e generalizing s with
    | ret => exact rfl
    | draw d k ih => exact fun b => ih b (o b) s
    | ask x k ih => exact (keep x s a o.1).bind fun r u => u ▸ ih _ (o.2 _ () trivial) r.2
  have all {γ : Type} (t : Party × Key → Prog (Call F S) (Replies F S) γ) (o : ∀ k, Only Looks (t k)) (p : Prog (Call F S) (Replies F S) (Bytes × Sig)) (k s T) :
      lazy ν ((((spy F j p k).bind fun r => (t r.2).bind fun _ => .ret r.1).serve h s >>= w).via g) T = lazy ν ((p.serve h s >>= w).via g) T := by
    induction p generalizing k s T with
    | ret a =>
      have e : ((t k).bind fun _ => .ret a).serve h s >>= w = (t k).serve h s >>= fun _ => w (a, s) :=
        ((congrArg (· >>= w) (serve_seq ..)).trans (LawfulMonad.bind_assoc ..)).trans (congr_leaves (look _ (o k) a s) fun _ u => u)
      exact (congrArg (fun p => lazy ν (Prog.via g p) T) e).trans ((congrArg (lazy ν · T) (via_bind ..)).trans (lazy_skip ..))
    | draw d f ih => exact cong (sample d) (fun b => ih b k s) T
    | ask x f ih =>
      exact (congrArg (fun p => lazy ν (Prog.via g p) T) (LawfulMonad.bind_assoc ..)).trans ((cong (h x s) (fun r => ih _ _ _) T).trans
        (congrArg (fun p => lazy ν (Prog.via g p) T) (LawfulMonad.bind_assoc ..).symm))
  rw [probing_shadow]
  exact all _ (fun _ => only_every fun _ => only_call ⟨_, rfl⟩) ..
theorem leaves_right {G Z Z₀ β : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {P : β → Prop} {p : Prog (G ⊕ Z) (Two RG V) β} (h : Leaves P p) :
    Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact fun r => ih r (h r)
theorem via_self {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
attribute [local irreducible] Quantum.Attacker.shadow probing in
theorem game_probing (test j) (A : Adversary F S) (win : PK → Bytes × Sig → Play F → Prog (Query kem.CT) Query.Ans Prop) :
    (Env.random Query.law).Pr (game F S test (probing F j A).shadow win) = (Env.random Query.law).Pr (game F S test A win) := by
  have one (x y s pk T) := probing_law Query.law call (answer F S test x) (fun r => win pk r.1 r.2) (by
    rintro _ ⟨a, b, κ, h, g, l, f⟩ _ ⟨z, rfl⟩
    cases b <;> exact fun _ => rfl) j A y s T
  simp only [via_self] at one
  unfold Env.Pr game
  simp only [Graupel.Out.law_random]
  rw [lazy_bind (closed _), lazy_bind (closed _)]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun k => ?_))
  rw [lazy_bind (Prog.via _ _), lazy_bind (Prog.via _ _)]
  exact congrArg _ (funext fun d => one ..)
attribute [local irreducible] Quantum.Attacker.shadow probing in
theorem collision_probing (j) (A : Adversary F S) : advCollision F (probing F j A).shadow = advCollision F A := by
  obtain ⟨g, e⟩ : ∃ g, ∀ p : Prog (Empty ⊕ (toCollision F S).Z) (Two Nothing (toCollision F S).V) (Option (Hashed E L × Hashed E L)),
    Hop.raise p = p.via g := ⟨_, fun _ => rfl⟩
  have one (y s T) := probing_law (toCollision F S).ν g (toCollision F S).host
    (fun r => (toCollision F S).last r.1 r.2) (by
      rintro _ ⟨s, v⟩ a ⟨z, rfl⟩
      have one (o : Option (Hashed E L × Hashed E L) → _ → Option (Hashed E L × Hashed E L)) {V₀ : Oracles → Type} : Leaves (·.2 = v.note (.asked z.1 z.2))
          ((real (Q := Empty) (R := Nothing) F o).inner V₀ (.inl (.ask z.1 z.2)) v) :=
        leaves_right (Leaves.map _ (.of_forall (fun _ => rfl) _))
      rcases s with ⟨b, g⟩ | ⟨_ | _, g⟩ <;> exact Leaves.map _ ((one _).bind fun ⟨_, _⟩ e => by cases e; exact rfl)) j A y s T
  simp only [← e] at one
  unfold advCollision collision odds Layer.run
  simp only [Hop.fixed_map, Hop.fixed_aside, Hop.raise_bind (Layer.first ..), lazy_bind (Hop.raise _)]
  exact congrArg (fun p => (PMF.map _ (PMF.bind _ p) true).toReal) (funext fun y => one ..)
section
attribute [local irreducible] Quantum.Attacker.shadow probing rings Tamper.Short
theorem chance_probing (test new j) (A : Adversary F S) : chance F S test new (probing F j A).shadow = chance F S test new A :=
  game_probing test j A fun pk a s => (fun valid => s.changed ∧ Short s.κ ∧ (∀ h ∈ s.handle, h ∉ s.formed) ∧ Fit s.g.log ∧ valid ∧
    new s.record s.g.log a.1) <$> (scheme F).verify s.g.log.pub pk a.1 a.2
theorem played_probing (test j) (A : Adversary F S) (f) : (Env.random Query.law).Pr (played F S test (probing F j A).shadow >>= f) =
    (Env.random Query.law).Pr (played F S test A >>= f) := by
  rw [played_game, played_game, game_probing]
end
attribute [local irreducible] Quantum.Attacker.shadow probing played chance advCollision Capped Bounded in
theorem probes : Probes := fun _ _ _ _ _ j A => ⟨fun _ _ => chance_probing .., fun _ _ => played_probing .., fun _ => played_probing ..,
  collision_probing j A, fun _ _ _ _ => probing_capped, probing_slot⟩

/-! ## The thief -/
attribute [local irreducible] Quantum.Attacker.shadow probing chance varied raider in
theorem raids : Raids := fun E L kem F S C c d b l sized opened aligned path len few none' miss P msg j many inside =>
  have r := Paths.raids E L kem F S C c d b l sized opened aligned path len few none' miss P msg many inside
  ⟨((probes ..).2.1 ..).trans r.1, fun moment => by have := r.2.1 moment; cases moment <;> exact (chance_probing ..).trans this, fun test => (chance_probing ..).trans (r.2.2 test)⟩
theorem plays_copy {g y} {p : Player F (Bytes × Sig)} {w : Conf F} {P : Conf F → Prop} (h : Plays g p w fun u => P u.2) :
    Plays g (wary F y p) w fun u => P u.2 := by
  have copy (p : Player F (Bytes × Sig)) (w : Conf F) (l) (h : Plays g p w fun u => P u.2) :
      Plays g (p.serve (fun x w => (fun r => (r, noted w x r)) <$> call x) l) w fun u => P u.2 := by
    induction p generalizing w l with
    | ret a => exact h
    | draw q k ih => exact fun b m => ih b w l (h b m)
    | ask x k ih => exact sure_bind.2 ((sure_bind.1 h).mono fun r u => ih r.1 r.2 _ u)
  exact Plays.map (copy p w _ h)
attribute [local irreducible] rings Tamper.Short ends passes wary in
theorem raider_moves {c} {d : Change} {b P₀ r P msg} (sized : Sized L) (opened : Opened kem) (aligned : d.shares = offsets L b) (path : Path ∅ 0 (calm P₀ r)) :
    passes S c d = ends F S (raider F S c d (calm P₀ r) P msg) fun _ s => Covered s.g.log r ∧
      (∀ i, s.g.log.Corrupt i ↔ i.1 = r ∧ i.2 ∈ P) ∧ ∀ i : Party, i.val < L.n r → Holds s.g.log (r, i) := by
  have none' : fallen ∅ (calm P₀ r) = ∅ := by ext; simp [fallen]
  refine ends_sure ∅ c d _ (fun _ => Reshare.Control.sure_rings opened) _ fun g k κ a w m _ short at' => Sure.mono (plays_copy (P := fun w => Covered w.log r ∧
    (∀ i, w.log.Corrupt i ↔ i.1 = r ∧ i.2 ∈ P) ∧ ∀ i : Party, i.val < L.n r → Holds w.log (r, i)) ?_) fun _ u _ _ => u
  rw [LawfulMonad.bind_assoc]
  refine (plays_toured at' sized m aligned short path (by simp) fun r _ => by simpa [none'] using (sized r).1).bind fun x ⟨_, u⟩ =>
    (plays_takes _ u.stand).bind fun z ⟨st, _, grow⟩ => Plays.map (Sure.mono (plays_asks (P := fun _ => True) (sure_all _ fun _ => trivial)) ?_)
  rintro ⟨_, _⟩ ⟨-, rfl⟩
  refine ⟨covered_mono (st.pub.trans u.stand.pub.symm) grow.1 (u.covered _ (visits_stop _)), fun i => (st.corrupt i).trans ?_,
    fun i v => holds_mono grow.1 (u.holds i v (none' ▸ notMem_empty _))⟩
  obtain ⟨_, _⟩ := i
  simp [none', stop, and_comm, eq_comm]
theorem twice_sum (r : L.Place) : ∑ c, Moves.Control.twice r c ≤ 512 := by
  refine (sum_le_sum (g := fun c => (if c = 0 then 256 else 0) + if c = r then 256 else 0) fun c _ => ?_).trans (by simp [sum_add_distrib])
  unfold Moves.Control.twice; split_ifs <;> simp_all
attribute [local irreducible] Quantum.Attacker.shadow probing raider ends passes Capped in
theorem met : Met := by
  let L : Line := ⟨1, fun r => if r = 1 then 3 else 2, fun r => if r = 1 then 5 else 3⟩
  let kem : Kem := ⟨Bool, Unit, Key, unif _, fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  have sized : Sized L := fun r => by dsimp only [L]; split_ifs <;> omega
  have path : Path (L := L) ∅ 0 (calm {0, 1} 1) := ⟨⟨by decide, by decide, by decide⟩, by decide, fun _ _ => notMem_empty _, fun _ => notMem_empty _, trivial⟩
  obtain ⟨E, all, -, right⟩ := IdealKeygen.Control.everyBlind
  refine ⟨L, kem, { Sd := Bool × Unit, gen := id, law := (PMF.map_id _).symm }, {0, 1}, 1, sized, rfl, fun _ _ _ => rfl, ?_, fun _ _ c => ?_,
    ⟨(true, ()), PMF.mem_support_uniformOfFintype _, (false, ()), PMF.mem_support_uniformOfFintype _, nofun⟩, path,
    ⟨E, all, IdealKeygen.Control.wider _ _ right, right⟩, Sizes.room _ _ _ _ (by norm_num) (by norm_num) ((twice_sum _).trans (by norm_num)),
    fun E F S c d b P msg j aligned => ⟨probing_capped (Paths.counted ..).2 (.inr (.inl (twice_sum _))),
      (raider_moves sized (fun _ _ _ => rfl) aligned path).trans ((probes ..).2.2.1 _).symm⟩⟩
  · refine (congrArg ENNReal.toReal (Adaptive.Control.fixed_false _ ?_)).le
    exact fun _ _ => decide_eq_false (· rfl)
  · refine (@Paths.odds_sample _ (unif Key) (· = c) fun _ => Classical.propDecidable _).trans_le ?_
    rw [mean_ind_eq, Paths.unif_key]; simp
end Graupel.Reshare.Moves.Steady.Control
