import Block.Joined.Proof.Toss.LowerStep
import Block.Joined.Proof.Toss.Told
/-! # The game after the final check, with a trusted coin and without -/
noncomputable section
namespace Block.Joined.Toss
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical
open Block.Joined.Layout (signsOf coinOf)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps}

section
variable {X α β γ δ : Type} {RX : X → Type}
theorem bind_of {a : α → β} {f : γ → δ} {u : Prog X RX α} {u' k k'} (hu : a <$> u = u') (h : ∀ r, f <$> k r = k' (a r)) :
    f <$> (u >>= k) = u' >>= k' := by
  rw [← hu, _root_.map_bind, bind_map_left]; exact bind_congr h
theorem map_of {a : α → β} {f : γ → δ} {u : Prog X RX α} {u'} {g : α → γ} {g' : β → δ} (hu : a <$> u = u')
    (h : ∀ r, f (g r) = g' (a r)) : f <$> (g <$> u) = g' <$> u' := bind_of hu fun r => congrArg Prog.ret (h r)
theorem ite_of {f : γ → δ} {P P' : Prop} {i : Decidable P} {i' : Decidable P'} {u v : Prog X RX γ} {u' v'} (e : P' ↔ P)
    (h1 : P → f <$> u = u') (h0 : f <$> v = v') : f <$> @ite _ P i u v = @ite _ P' i' u' v' := by
  by_cases h : P
  · rw [if_pos h, if_pos (e.2 h)]; exact h1 h
  · rw [if_neg h, if_neg (h ∘ e.1)]; exact h0
theorem leaves_ite {L : α → Prop} {P : Prop} {i : Decidable P} {u v : Prog X RX α} (h1 : P → Leaves L u) (h0 : Leaves L v) :
    Leaves L (@ite _ P i u v) := by
  split_ifs with h
  exacts [h1 h, h0]
end
def plain (g : Config (scheme Q)) : Config (scheme Q) := { g with shared := bare g.shared }
def Unasked : Move (scheme Q) → Prop
  | .ideal _ y => Blind y
  | _ => True
variable {x : Move (scheme Q)}
theorem model_bare (hx : Unasked x) (g : Config (scheme Q)) :
    (fun r => (r.1, plain r.2)) <$> (model Q).answer x g = (model Q).answer x (plain g) := by
  cases x with
  | oracle z => rfl
  | corrupt i =>
    have e (g : Config (scheme Q)) : (model Q).answer (.corrupt i) g = pure (none, g) :=
      congrArg Prog.ret (if_neg fun h => h.1)
    rw [e, e]; rfl
  | step i n y =>
    exact ite_of .rfl (fun _ => bind_of (id_map _) fun u => bind_of (step_bare _ i n y u _ _) fun _ => rfl) rfl
  | ideal c y => exact ite_of .rfl (fun _ => map_of (ideal_bare _ c hx _) fun _ => rfl) rfl
theorem model_grows (hx : Unasked x) (g : Config (scheme Q)) :
    Leaves (fun r => Grows g.shared r.2.shared) ((model Q).answer x g) := by
  cases x with
  | oracle z => exact fun _ => .refl _
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact .refl _
  | step i n y =>
    exact leaves_ite (fun _ => leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun u _ =>
      leaves_bind (step_grows _ i n y u _ _) fun _ h => h) (.refl _)
  | ideal c y => exact leaves_ite (fun _ => leaves_map (ideal_grows _ _ hx _)) (.refl _)
def Coinless : Move (scheme Q) → Prop
  | .ideal _ (.inl (.coin _)) => False
  | _ => True
theorem unasked {live : Lives} {c y} (hx : Coinless (.ideal (S := scheme Q) c y)) (ho : Open Q live (.ideal c y)) :
    Unasked (.ideal (S := scheme Q) c y) := by
  rcases y with (_ | _ | _ | _) | _ <;> first | exact hx | exact ho
theorem gate_bare (live : Lives) (hx : Coinless x) (g : Config (scheme Q)) :
    (fun r => (r.1, plain r.2)) <$> gate Q live (model Q).answer x g = gate Q live (model Q).answer x (plain g) := by
  cases x with
  | oracle z => exact model_bare (x := .oracle z) trivial g
  | corrupt i => exact model_bare (x := .corrupt i) trivial g
  | step i n y => simp only [gate]; split_ifs; exacts [model_bare (x := .step i n y) trivial g, rfl]
  | ideal c y => simp only [gate]; split_ifs with ho; exacts [model_bare (unasked hx ho) g, rfl]
theorem gate_grows (live : Lives) (hx : Coinless x) (g : Config (scheme Q)) :
    Leaves (fun r => Grows g.shared r.2.shared) (gate Q live (model Q).answer x g) := by
  cases x with
  | oracle z => exact model_grows (x := .oracle z) trivial g
  | corrupt i => exact model_grows (x := .corrupt i) trivial g
  | step i n y => simp only [gate]; split_ifs; exacts [model_grows (x := .step i n y) trivial g, .refl _]
  | ideal c y => simp only [gate]; split_ifs with ho; exacts [model_grows (unasked hx ho) g, .refl _]
theorem coinless {L} (hx : Calm (Q := Q) (Z := Z) (C := C) (R := R) L (.inl x)) : Coinless x := by
  rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact hx | trivial

theorem enrol_bare {b : Prep} {sid : ℕ} {t : Task} (h : b.Tossed sid t) :
    enrol Q false C { b with coins := [] } sid t = { enrol Q true C b sid t with coins := [] } := by
  cases t <;> simp only [Prep.Tossed] at h <;>
    simp only [enrol, Prep.name, Prep.Tossed, if_true, Bool.false_eq_true, if_false, List.lookup_cons_self, h, and_true] <;>
    split_ifs <;> rfl
theorem enrol_joined (b : Prep) (sid : ℕ) (t : Task) : (enrol Q true C b sid t).joined = b.joined := by
  simp only [enrol, Prep.name]
  split_ifs <;> rfl
variable {w : St Q Z C R} {y : (face Q Z C R).Q}
theorem tossed {v : Entry} {a u out} (hx : Calm (Q := Q) (prep w).coins (.inr (some v, .final a u out)))
    (h : MoulinBlock.Engine.Consistent layout w.2 a u out) : (prep w).Tossed v.sid (taskOf v.key (coinOf out.told) a.t) := by
  rw [coin_of_consistent h]
  unfold Calm at hx
  unfold taskOf
  split
  · trivial
  · next e => exact hx (by rw [e])
  · trivial
theorem answer_forget (hx : Calm (prep w).coins y) :
    (fun r => (r.1, forget r.2)) <$> (drawn Q true Z C R).answer y w = (drawn Q false Z C R).answer y (forget w) := by
  rcases y with x | ⟨_ | v, ⟨ρ, P⟩ | ⟨a, u, out⟩⟩
  · exact map_of (a := fun r => (r.1, plain r.2.1, r.2.2)) (map_of (gate_bare _ (coinless hx) _) fun _ => rfl) fun _ => rfl
  · exact ite_of .rfl (fun _ => rfl) rfl
  · rfl
  · rfl
  · refine ite_of .rfl (fun h => map_of (a := fun r => (r.1, plain r.2.1, r.2.2)) ?_ fun _ => rfl) rfl
    have e := enrol_bare (Q := Q) (C := C) (tossed hx h.2)
    have k := congrArg (fun b : Prep => (b.named v.sid).isSome = true) e
    refine ite_of (and_congr Iff.rfl (iff_of_eq k))
      (fun _ => map_of (id_map _) fun f => ?_) rfl
    exact congrArg (fun b : Prep => ((), ({ w.1.1 with
      shared := (({ b with drawn := Function.update (prep w).drawn v.sid f }, 0), w.1.1.shared.2) } : Config (scheme Q)), _)) e.symm
theorem answer_keeps (hx : Calm (prep w).coins y) : Leaves (fun r => (prep r.2).coins = (prep w).coins ∧
    (prep w).joined ⊆ (prep r.2).joined) ((drawn Q true Z C R).answer y w) := by
  rcases y with x | ⟨_ | v, ⟨ρ, P⟩ | ⟨a, u, out⟩⟩
  · exact leaves_map (leaves_map (gate_grows w.1.2 (coinless hx) w.1.1))
  · exact leaves_ite (fun _ _ => ⟨rfl, subset_rfl⟩) ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
  · exact leaves_ite (fun _ => leaves_map (leaves_ite (fun _ _ => ⟨rfl, (enrol_joined _ _ _).ge⟩) ⟨rfl, subset_rfl⟩))
      ⟨rfl, subset_rfl⟩
theorem step_join {bad : ℕ → Prop} {i : ℕ} (h : ¬ bad i) (n c old : ℕ) (u) (m : Machine) (z : Held Q) :
    Leaves (fun r => .token () ∈ r.1.1.2 → c ∈ r.2.1.1.joined)
      (((scheme Q).step i n (.inl (.other (.coin c old))) u m).serve ((scheme Q).link bad i) z) := by
  show Leaves _ (Prog.serve _ (Prog.via (protocol Q).route (m.start i n (.other (.coin c old)))) _)
  simp only [Block.Machine.start]
  split_ifs
  · have e : ∃ j ∈ some i, ¬ bad j := ⟨i, rfl, h⟩
    exact fun _ => (congrArg (fun b : Prep => c ∈ b.joined) (if_pos e)).mpr (Set.mem_insert _ _)
  · exact fun h => nomatch h
theorem answer_join {i c old : ℕ} : Leaves (fun r => (∃ y ∈ r.1, .token () ∈ y.2) → c ∈ (prep r.2).joined)
    ((drawn Q true Z C R).answer (.inl (.step i c (.inl (.other (.coin c old))))) w) := by
  refine leaves_map (leaves_map (leaves_ite (fun _ => leaves_ite (fun h => ?_) ?_) ?_))
  · exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun u _ =>
      leaves_bind (step_join h.1 c c old u _ _) fun r hr ⟨_, e, ht⟩ => hr (by cases e; exact ht)
  · rintro ⟨_, ⟨⟩, -⟩
  · rintro ⟨_, ⟨⟩, -⟩
theorem answer_coin {c : ℕ} (h : (prep w).Tosses Q c) :
    (drawn Q true Z C R).answer (.inl (.ideal none (.inl (.coin c)))) w =
      (fun k => (some (some k), setCoins ((prep w).coins ++ [(c, k)]) w)) <$> sample (unif kit.Pub) := by
  have e1 : gate Q w.1.2 (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 =
      (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 := if_pos trivial
  have e2 : (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 = (fun r => (some r.1, { w.1.1 with shared := r.2 })) <$>
      (scheme Q).ideal w.1.1.log.Corrupt none (.inl (.coin c)) w.1.1.shared := by
    rw [Model.answer]; exact if_pos (by simp)
  have e3 : (protocol Q).ideal w.1.1.log.Corrupt none (.coin c) w.1.1.shared.1 =
      (fun k => (some k, (prep w).toss c k, w.1.1.shared.1.2)) <$> sample (unif kit.Pub) := if_pos h
  exact (congrArg (fun u => _ <$> (_ <$> u)) (e1.trans (e2.trans (congrArg (fun u => _ <$> (_ <$> u)) e3)))).trans rfl
theorem last_forget {f} : (drawn Q true Z C R).last f w = (drawn Q false Z C R).last f (forget w) := rfl
end Block.Joined.Toss
