import Graupel.Keygen.Joins.Proof.Moving.Plan
import Graupel.Keygen.Joins.Proof.Sides.Top
/-! # Resharing under one ML-KEM key: the two reductions, their counts and the bounds -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Common (Layer Game)
open Links.Joins.OneKey (Sender)
open Strong
open Strong.Control.Generated (same_real)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {C : Finset (Seat L)} {R : ℕ}
  {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)}
  {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key} {F : Prims E L kem.CT} {c : Count}
  {win : Win E L (shown C J party G) α} {out : α → α} (B : Ideal.Adversary (held C J party G F c win out))
abbrev Asks (F : Prims E L kem.CT) := Prog (AfterKeygen.Call (rehashed (kem := shown C J party G) F) ⊕ Sides.Side L kem (Fin σ.U × Sender J (capsule kem)))
  (Two (AfterKeygen.Reply (rehashed (kem := shown C J party G) F)) fun _ => Key)
def told (x : AfterKeygen.Call (rehashed (kem := shown C J party G) F)) :
    Asks (C := C) (J := J) (party := party) (G := G) F (AfterKeygen.Reply (rehashed (kem := shown C J party G) F) x) := call (Sum.inl x)
variable (y : Given (rehashed (kem := shown C J party G) F)) (ct : Fin σ.n → kem.CT) in
/-- The answers in asking. -/
def asks : (x : Ideal.Call (held C J party G F c win out)) → (Turns.Keys.Stage × Finset Party) × Table' J kem σ →
    Asks (C := C) (J := J) (party := party) (G := G) F (x.Ans × (Turns.Keys.Stage × Finset Party) × Table' J kem σ)
  | .oracle z, v => (·, v) <$> (turn (spread y.1.1.ρ y.1.1.seed) y.1.1.seed z).via fun z => told (.inl (.inl (.oracle (.inl z))))
  | .later (.inl (.inl (m, r, x))), v => (·, v) <$> if Runs v.1.2 m then told (.inl (.inl (.step m r x))) else pure none
  | .later (.inl (.inr (.inl z))), v => (·, v) <$> told (.inl (.inl (.oracle (.inr z))))
  | .later (.inl (.inr (.inr _))), v => pure ((fun m => (y.1.2 m).1, fun m => (y.2 m).map fun z => bare z.2.1), v)
  | .later (.inr .keys), v => pure (fun u => (y.1.2 (seat party u)).1, v)
  | .later (.inr (.send a)), v => pure (ct a, v)
  | .later (.inr (.half j x z)), v => (slotOf (κ := capsule kem) ct j x none).elim ((·, v) <$> call (Sum.inr (seat party j, x, j, z)))
      fun a => (fun r => (r.1, v.1, r.2)) <$> Suite.lookup (Y := Key) v.2 (a, z, j, x)
  | .choose h, v => (fun r => (r, if r.isSome then ((.changing, v.1.2), v.2) else v)) <$> told (.inr h)
  | .name d, ((.changing, l), w) =>
      (fun _ => ((), (.signing, l), w)) <$> told (.inl (.inr { d.change with handle := J.late.digest d.origin }))
  | .store i, ((.signing, l), w) => pure ((), (.signing, if i ∈ Whole.honest (L.n 0) (bad C 0) then insert i l else l), w)
  | .name _, v | .store _, v => pure ((), v)
theorem asking_eq (y) : asking B y = sample (each σ.n fun a => (capsule kem).encaps (y.1.2 (seat party (σ.host a))).1) >>= fun cap =>
    (fun r => out r.1) <$> (B (IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1)).serve (asks y fun a => (cap a).1) ((.choosing, ∅), fun _ => none) := by
  refine bind_congr fun cap => congrArg (fun h => (fun r => out r.1) <$> Prog.serve h (B _) ((Turns.Keys.Stage.choosing, ∅), fun _ => none)) ?_
  funext x ⟨⟨k, l⟩, t⟩
  rcases x with (((_ | _ | _) | _ | _ | _) | _ | _ | _ | _) <;> first | rfl | (cases k <;> rfl)
variable (y : Given (rehashed (kem := shown C J party G) F)) in
def tables : (x : AfterKeygen.Call (rehashed (kem := shown C J party G) F) ⊕ Sides.Side L kem (Fin σ.U × Sender J (capsule kem))) →
    Moves (kem := shown C J party G) F (Two (AfterKeygen.Reply (rehashed (kem := shown C J party G) F)) (fun _ => Key) x)
  | .inl x => call x | .inr (s, c, z) => pure ((y.1.2 s).2 c z)
variable (y : Given (rehashed (kem := shown C J party G) F)) in
def unseen : Given (rehashed (kem := shown C J party G) F) :=
  ((y.1.1, Sides.bare y.1.2), fun s => (y.2 s).map fun u => (u.1, u.2.1, Sides.bare u.2.2))
theorem answered_eq (y) : Sides.answered (asking B) y = sample (each σ.n fun a => (capsule kem).encaps (y.1.2 (seat party (σ.host a))).1) >>= fun cap =>
    (fun r => out r.1) <$> (B (IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1)).serve
      (fun x v => (asks (unseen y) (fun a => (cap a).1) x v).via (tables y)) ((.choosing, ∅), fun _ => none) := by
  have : Sides.answered (asking B) y = (asking B (unseen y)).via (tables y) :=
    congrArg (Prog.via · _) (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [this, asking_eq, via_bind, via_sample]
  exact bind_congr fun cap => (via_map ..).trans (congrArg _ (via_serve ..))
theorem one_program : staged (second B) = Sides.answered (asking B) := by
  funext y
  rw [answered_eq]
  refine congrArg (Prog.draw _) (funext fun cap => ?_)
  let k : Issued L (shown C J party G) := (y.1.2, fun m => (y.2 m).map fun z => bare z.2.1)
  show (fun r => out r.1) <$> (Prod.fst <$> (B _).serve (inner k fun a => (cap a).1) fun _ => none).serve
    (relay (kem := shown C J party G) F C J.late c win out (spread y.1.1.ρ y.1.1.seed) y.1.1.seed k) (.choosing, ∅) =
      (fun r => out r.1) <$> (B _).serve _ _
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine Eq.trans (Functor.map_map (fun r : α × Table' J kem σ × Turns.Keys.Stage × Finset Party => (r.1, r.2.swap))
    (fun r => out r.1) _).symm (congrArg _ (serve_abs Prod.swap ?_ (B _) (fun _ => none, Turns.Keys.Stage.choosing, ∅)))
  rintro (((⟨m, r, x⟩ | z | _) | _ | a | ⟨j, x, z⟩) | z | h | d | i) ⟨t, k, l⟩
  · show _ <$> _ <$> ((_ <$> if Runs l m then tell (kem := shown C J party G) F (.inl (.inl (.step m r x))) else pure none) >>= _) =
      Prog.via _ (_ <$> if Runs l m then told (.inl (.inl (.step m r x))) else pure none)
    split_ifs <;> rfl
  · rfl
  · refine congrArg (fun v => (pure ((fun m => (y.1.2 m).1, v), (k, l), t) : Prog _ _ _)) (funext fun m => ?_)
    show Option.map _ (y.2 m) = Option.map _ (Option.map _ (y.2 m))
    cases y.2 m <;> rfl
  · rfl
  · rfl
  · dsimp only [inner, asks]
    cases slotOf (κ := capsule kem) (fun a => (cap a).1) j x none with
    | none => rfl
    | some a =>
      dsimp only [Option.elim, Prod.swap]
      unfold Suite.lookup
      cases t (a, z, j, x) <;> rfl
  · cases z <;> rfl
  · refine congrArg (Prog.ask _) (funext fun r => ?_)
    cases r <;> rfl
  · cases k <;> rfl
  · cases k <;> rfl
theorem counts {qH M} (b : Ideal.Counted B qH M) (y) : Law.Calls (AfterKeygen.isOracle _) (Sides.answered (asking B) y) qH ∧
    Law.Calls (!AfterKeygen.isOracle _ ·) (Sides.answered (asking B) y) M ∧ Law.Calls Sum.isRight (asking B y) M := by
  rw [answered_eq, asking_eq]
  refine ⟨fun cap _ => Law.calls_map.2 (one_mul qH ▸ OnRequest.calls_serve (k := 1) ?_ (b _).1 _),
    fun cap _ => Law.calls_map.2 (one_mul M ▸ OnRequest.calls_serve (k := 1) ?_ (b _).2 _),
    fun cap _ => Law.calls_map.2 (one_mul M ▸ OnRequest.calls_serve (k := 1) ?_ (b _).2 _)⟩
  all_goals
    rintro (((⟨m, r, x⟩ | z | _) | _ | a | ⟨j, x, z⟩) | z | h | d | i) ⟨⟨k, l⟩, t⟩
    · dsimp only [asks]
      by_cases go : Runs l m
      · erw [if_pos go]; exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩
      · erw [if_neg go]; trivial
    · exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩
    · trivial
    · trivial
    · trivial
    · dsimp only [asks]
      cases slotOf (κ := capsule kem) (fun a => (cap a).1) j x none with
      | none => first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
      | some a =>
        dsimp only [Option.elim]
        unfold Suite.lookup
        cases t (a, z, j, x); exacts [fun _ _ => trivial, trivial]
    · cases z <;> exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩
    · exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩
    · cases k <;> first | trivial | exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩
    · cases k <;> trivial
theorem joined : Joined := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B => ⟨one_program B, fun _ _ => counts B⟩

/-! ## The bounds -/
section
variable {Z : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT)
theorem sides_rehashed (k B) : Sides.sides (rehashed F) C k B = Sides.sides F C k B := rfl
end
attribute [local irreducible] collision Layer.run advantage Game.chance rungs prfs Sides.sides in
theorem unforgeable_of (s : Staged) (h : Links.Joins.OneKey.Carries) : Unforgeable :=
  fun c E L kem C R J σ _ party G F blind fit inj hosts x hx y hy k hk ε loads pos correct fits => by
  have step := s c E L kem C R J σ party G F blind fit inj hosts fits
  obtain ⟨same, one, many⟩ := hashes E L (shown C J party G) F C
  have top (M) := Sides.unforgeable E L kem _ (table C J party G) (rehashed (kem := shown C J party G) F) C x hx y hy M (k M) (hk M) ε
  have outer {p} (kept : collision (rehashed (kem := shown C J party G) F) p ≤ collision (kem := shown C J party G) F (Option.map (Prod.map respread respread) <$> p)) (M B q) :
      Sides.outer (γ := table C J party G) (rehashed (kem := shown C J party G) F) (Sides.sides (rehashed (kem := shown C J party G) F) C (k M) B) p q ≤
        Sides.outer (γ := table C J party G) F (Sides.sides F C (k M) B) (Option.map (Prod.map respread respread) <$> p) q := by
    rw [Sides.outer, Sides.outer, sides_rehashed, same]; linarith
  refine ⟨h _ _ _ R J loads _ _ _ _ σ _ party G _ _ fun B qH M w => ?_, fun n => h _ _ _ R J loads _ _ _ _ σ _ party G _ _ fun B qH M w => ?_⟩
  · have v := (step.1 B).2 qH M w
    refine (step.1 B).1.trans (add_le_add_right ?_ _)
    refine (same_real _ _).le.trans (le_trans ?_ (((top M qH M fits pos correct).1 _ (fun i => (v i).2.2) fun i => ⟨(v i).1, (v i).2.1⟩).trans
      (bound_outer (outer (one _) ..))))
    cases c
    exacts [answered_after_ideal_keygen .., le_rfl]
  · have v := ((step.2 n) B).2 qH M w
    refine ((step.2 n) B).1.trans (add_le_add_right ?_ _)
    refine le_trans ?_ (((top M qH M fits pos correct).2 n _ (fun i => (v i).2.2) fun i => ⟨(v i).1, (v i).2.1, ?_⟩).trans
      (add_le_add_right (bound_outer (outer (many ..) ..)) _))
    · cases c
      exacts [by_points_readings_after_ideal_keygen.2 .., le_rfl]
    · rw [answered_eq]
      intro _
      exact then_map (P := fun _ => True) (Links.Trim.leaves_all _) fun _ _ => List.length_take_le ..
end Graupel.Reshare.Joins.Moving
