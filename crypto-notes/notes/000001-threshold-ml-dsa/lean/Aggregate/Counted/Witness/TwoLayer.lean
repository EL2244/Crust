import Aggregate.Counted.Proof.Planted.TwoLayer
import Aggregate.Counted.Witness.Flat
import Aggregate.Circuit.Statement.Fidelity.Instance
/-! # Witnesses for the counted bounds on two layers and on the tree -/
noncomputable section
set_option maxRecDepth 8000
namespace Aggregate.Planted.Layers.Witness
open Classical Common Cost Form Forgers
open Cost.Data (code)

/-! ## Claims -/
/-- A player that asks for one signature, registers a list, reads one stream, calls the hash once and outputs `y`. -/
def four (X : Setting) (l : X.F.List') (β : X.Place) (c : X.F.proof.In) (y : X.Y) : Planted.Player X 2 := fun _ =>
  .ask (.inl (.inl (.inl (0, [7])))) fun _ => .ask (.inl (.inl (.inr (.inr l)))) fun _ => .ask (.inl (.inr β)) fun _ =>
    .ask (.inr c) fun _ => .ret y
/-- It meets some caps with one request in all and under each key, one read, one call and one registration, and fails all caps with
one of these counts lowered. -/
def Met (X : Setting) : Prop := ∀ l β c y, (∃ t o m, Capped (four X l β c y) ⟨1, 1, 1, 1, t, o, 1, m⟩) ∧
  ∀ t o m, ¬ Capped (four X l β c y) ⟨1, 1, 0, 1, t, o, 1, m⟩ ∧ ¬ Capped (four X l β c y) ⟨1, 1, 1, 0, t, o, 1, m⟩ ∧
    ¬ Capped (four X l β c y) ⟨0, 1, 1, 1, t, o, 1, m⟩ ∧ ¬ Capped (four X l β c y) ⟨1, 0, 1, 1, t, o, 1, m⟩ ∧
    ¬ Capped (four X l β c y) ⟨1, 1, 1, 1, t, o, 0, m⟩
/-- Both forms have such players. -/
def CapsMet : Prop := (∀ i, Met (twoLayer i) ∧ Nonempty (twoLayer i).F.List') ∧ ∀ i, Met (treeSetting i) ∧ Nonempty (treeSetting i).F.List'
/-- At the stated prices no lent routine makes more calls than its fee. -/
def PricesFair : Prop := ∀ ζ, (∀ i (ρ : Role (twoLayer i)), (library ρ (layerPrices ζ)).Fair) ∧
  ∀ i (ρ : Role (treeSetting i)), (library ρ (layerPrices ζ)).Fair
/-- The adversary `A` of the model is the reader of some player, which makes no more calls of the hash and no more reads. -/
def Played {X : Setting} {U : ℕ} (A : Lazy.Reader X.F U) : Prop := ∃ B : Planted.Player X U, reader B = A ∧
  (∀ n, (∀ pk s, (A pk s).Calls (·.isRight) n) → ∀ i, (B i).Calls (·.isRight) n) ∧
  ∀ r, (∀ pk s, (A pk s).Calls (· matches .inl (.inr _)) r) → ∀ i, (B i).Calls (· matches .inl (.inr _)) r
/-- Players lose nothing against adversaries whose lists pass the tests on sizes and on ExpandA. -/
def Players : Prop :=
  (∀ i U (A : Lazy.Reader (twoLayer i).F U), (∀ pk s, Leaves (fun o => Expands i.v 16128 (Built.Sub.list o.1)) (A pk s)) → Played A) ∧
  ∀ i U (A : Lazy.Reader (treeSetting i).F U), (∀ pk s, Leaves (fun o => Expands i.v 16384 (Tree.Sub.list o.1)) (A pk s)) → Played A
/-- The test on lists refuses no key that honest key generation gives within 1,024 draws for each entry of the matrix, with a weight of 64 bits. -/
def HonestExpands : Prop := ∀ b ξ k w n, b.ntt ≤ 1024 → Fips204.keyGenInternal Fips204.ml65 Fips204.real b ξ = some k → w < 2 ^ 64 → 1 ≤ n →
  Expands 1024 n [(k.1, w)]
/-- The built fields of two layers are members of the family, with the model's extractor and the bounds of the priced claim. -/
def Members : Prop := ∀ F₀ file P, ∃ i : Layered, i.fixed = Iop.Mod.Fidelity.End.fixed F₀ file P Outer.koetter ∧ i.Good ∧
  i.b = priced ∧ i.v = 1024 ∧ i.form = Built.form i.fixed i.b Built.onRequest

/-! ## Proofs -/
theorem honestExpands : HonestExpands := fun b ξ k w n hb hk hw hn => by
  have h := Forgers.Witness.honestListed b ξ k hb hk
  refine ⟨hn, fun e he => ?_, fun e he => ?_⟩ <;> obtain rfl := List.mem_singleton.1 he
  exacts [⟨h.2.1 _ List.mem_cons_self, hw⟩, h.2.2 _ List.mem_cons_self]
theorem members : Members := fun _ _ _ =>
  ⟨⟨_, _, priced, 1024⟩, rfl, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => layer_ends _ R D x⟩, rfl, rfl, rfl⟩
theorem met (X : Setting) : Met X := fun l β c y => by
  obtain ⟨pk⟩ := X.somePk; obtain ⟨s⟩ := X.F.inhabited; obtain ⟨e⟩ := X.D.inhabited
  refine ⟨⟨(code (.inl (.inl (.inl (0, [7]))) : Planted.Move X 2)).size + (code (.inl (.inl (.inr (.inr l))) : Planted.Move X 2)).size +
      (code (.inl (.inr β) : Planted.Move X 2)).size + (code (.inr c : Planted.Move X 2)).size, (code y).size,
      (code (.inl (.inl (.inl (0, [7]))) : Planted.Move X 2)).size, fun _ =>
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
     ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
     ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
     ⟨by simp only [Bool.toNat_true, Nat.one_mul]; omega, fun _ => ⟨by simp only [Bool.toNat_true, Nat.one_mul]; omega, fun _ => ⟨by simp only [Bool.toNat_true, Nat.one_mul]; omega, fun _ => ⟨by simp only [Bool.toNat_true, Nat.one_mul]; omega,
       fun _ => trivial⟩⟩⟩⟩, fun _ _ _ _ => le_rfl, fun u => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _,
       fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
     ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
     ⟨(Nat.one_mul _).le, fun _ => ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ => ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _),
       fun _ => ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ => trivial⟩⟩⟩⟩⟩⟩,
    fun t o m => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · exact Nat.not_succ_le_zero 0 (((h (fun _ => pk, s)).2.1.2 none).2 s).1
  · exact Nat.not_succ_le_zero 0 ((((h (fun _ => pk, s)).2.2.1.2 none).2 s).2 e).1
  · exact Nat.not_succ_le_zero 0 (h (fun _ => pk, s)).1.1
  · exact Nat.not_succ_le_zero 0 ((h (fun _ => pk, s)).2.2.2.2.2.1 0).1
  · exact Nat.not_succ_le_zero 0 ((h (fun _ => pk, s)).2.2.2.2.2.2.1.2 none).1
theorem capsMet : CapsMet := ⟨fun _ => ⟨met _, ⟨.inl []⟩⟩, fun _ => ⟨met _, ⟨.inl []⟩⟩⟩

theorem calls_up {Q α : Type} {R : Q → Type} {o : Q → Bool} : ∀ {p : Prog Q R α} {m n}, p.Calls o m → m ≤ n → p.Calls o n
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, e => fun x => calls_up (h x) e
  | .ask _ _, _, _, h, e => ⟨h.1.trans e, fun r => calls_up (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem coded_calls {Q β : Type} {R : Q → Type} [Data β] [Data Q] [∀ x, Data (R x)] : ∀ {p : Prog Q R β} {n},
    p.Calls (fun _ => true) n → (coded p).Calls (fun _ => true) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => coded_calls (h x)
  | .ask _ _, _, h => ⟨h.1, fun w => by dsimp only; split_ifs; exacts [coded_calls (h.2 _), trivial]⟩
theorem boxed_calls {Q α β : Type} {R : Q → Type} [Data α] [Data β] [Data Q] [∀ x, Data (R x)] {f : α → Prog Q R β} {n}
    (h : ∀ a, (f a).Calls (fun _ => true) n) (v) : (boxed f v).Calls (fun _ => true) n := by
  unfold boxed; split_ifs; exacts [coded_calls (h _), trivial]
theorem closed_calls {α : Type} {n} : ∀ p : Closed α, p.Calls (fun _ => true) n
  | .ret _ => trivial | .draw _ k => fun x => closed_calls (k x) | .ask x _ => x.elim
theorem fair {X : Setting} {κ c s n : ℕ} (h : X.Fits κ c s n) (ρ : Role X) (p : Planted.Prices) (hc : c ≤ p.check) :
    (library ρ p).Fair := fun j v => by
  have one {α β : Type} [Data α] [Data β] (f : α → β) (w n) : (plain f w).Calls (fun _ => true) n :=
    boxed_calls (f := fun a => (pure (f a) : Closed β)) (fun _ => trivial) w
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · trivial
  · exact boxed_calls (f := fun _ : Unit => X.Γ.keygen) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun x : X.Γ.SK × Bytes => X.Γ.sign x.1 x.2) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun z : _ × _ => check z.1 (tableOf X v.fst.snd) z.2)
      (fun _ => calls_up (h.calls _ _ _) (hc.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) _
  · exact one (fun y => X.F.asserts (X.said y).1) _ _
  · exact one (fun z => ρ.finish z (tableOf X v.fst.snd) (Planted.logOf X v.snd)) _ _
  · trivial
  · trivial
  · trivial
  · exact one ρ.make _ _
  · exact one (fun y => X.names (X.said y).1) _ _
  · exact one X.addr _ _
  · exact one X.F.hashed _ _
  · trivial
theorem pricesFair : PricesFair := fun _ => ⟨fun i ρ => fair (layer_fits i) ρ _ (show 1692 ≤ 2 ^ 74 by decide),
  fun i ρ => fair (tree_fits i) ρ _ (show 1703 ≤ 2 ^ 74 by decide)⟩

theorem leaves_of {Q α : Type} {R : Q → Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' p
  | .ret a, u => h a u | .draw _ _, u => fun b => leaves_of h (u b) | .ask _ _, u => fun r => leaves_of h (u r)
section
variable {X : Setting} {U : ℕ}
/-- The move for a call of the game. -/
def moved : (c : (X.F.Call U ⊕ X.Place) ⊕ X.F.proof.In) → Prog (Planted.Move X U) (Planted.Reply X U)
    (Two (Two Call.Answer fun _ => X.D.Entry) (fun _ => X.F.proof.Out) c)
  | .inl (.inl (.sign u m)) => call (R := Planted.Reply X U) (.inl (.inl (.inl (u, m))))
  | .inl (.inl (.corrupt u)) => call (R := Planted.Reply X U) (.inl (.inl (.inr (.inl u))))
  | .inl (.inl (.register l)) => call (R := Planted.Reply X U) (.inl (.inl (.inr (.inr l))))
  | .inl (.inr β) => call (R := Planted.Reply X U) (.inl (.inr β)) | .inr c => call (R := Planted.Reply X U) (.inr c)
theorem played (wire : X.F.Sub × X.F.proof.Pf → X.Y) (A : Lazy.Reader X.F U)
    (h : ∀ pk s, Leaves (fun o => X.said (wire o) = o) (A pk s)) : Played A := by
  refine ⟨fun i => wire <$> (A i.1 i.2).via moved, funext fun pk => funext fun s => ?_, fun n hn i => calls_map _ ?_,
    fun n hn i => calls_map _ ?_⟩
  · have := h pk s
    clear h
    change X.said <$> Prog.via _ (wire <$> (A pk s).via moved) = A pk s
    generalize A pk s = p at this
    induction p with
    | ret _ => exact congrArg Prog.ret this
    | draw _ _ ih => exact congrArg _ (funext fun x => ih x (this x))
    | ask x _ ih => rcases x with ((_ | _ | _) | _) | _ <;> exact congrArg _ (funext fun r => ih r (this r))
  all_goals
    have := hn i.1 i.2
    clear hn h
    generalize A i.1 i.2 = p at this
    induction p generalizing n with
    | ret _ => trivial
    | draw _ _ ih => exact fun x => ih x _ (this x)
    | ask x _ ih => rcases x with ((_ | _ | _) | _) | _ <;> exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
end
theorem players : Players := by
  refine ⟨fun i U A h => played (X := twoLayer i) (fun o : Built.Sub × Unit => (o.1.list, o.1.salt, o.1.shown,
      (match o.1.call with | .each l => .inl l | .one m => .inr m), o.1.bytes)) A fun pk s => leaves_of (fun o e => ?_) (h pk s),
    fun i U A h => played (X := treeSetting i) (fun o : Tree.Sub × Unit => (o.1.list, o.1.salt, o.1.shown, o.1.msg, o.1.bytes)) A
      fun pk s => leaves_of (fun o e => ?_) (h pk s)⟩
  · obtain ⟨⟨l, σ, sh, cl, by'⟩, _⟩ := o
    cases cl <;> exact Prod.ext (by dsimp only [twoLayer]; rw [if_pos e, if_pos e]; rfl) rfl
  · obtain ⟨⟨l, σ, sh, m, by'⟩, _⟩ := o
    exact Prod.ext (by dsimp only [treeSetting]; rw [if_pos e, if_pos e]) rfl
end Aggregate.Planted.Layers.Witness
