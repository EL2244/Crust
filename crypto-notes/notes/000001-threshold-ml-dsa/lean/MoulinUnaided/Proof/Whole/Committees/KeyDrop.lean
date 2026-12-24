import MoulinUnaided.Proof.Whole.Channels.KeyDrop
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Guess
open Classical Finset
open MoulinUnaided.Whole.Pairwise.Guess (Spend Calm spend_allM)
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} {α β γ σ Q Q' : Type} {R : Q → Type}

variable {mark : (x : Q) → R x → Prop}
def failed : (y : Svc N T) → y.Reply → Prop | .test .., r => r = false | _, _ => False
def failedLow : (y : Low B N) → y.Reply → Prop | .svc y, r => failed y r | _, _ => False
def failedUp : (x : With (Svc N T)) → With.Reply (Svc.Reply (N := N) (T := T)) x → Prop | .ora y, r => failed y r | _, _ => False
theorem fails_of_spend {p : Over (Svc.Reply (N := N) (T := T)) β} {n : ℕ} (h : Spend failedUp p n fun _ _ => True) : Fails p n := by
  induction p generalizing n with
  | ret a => trivial
  | coin c k ih => exact fun i => ih i (h i)
  | ask x k ih =>
    rcases x with a | y
    · exact fun r => ih r ((h r).2 id)
    cases y
    case test => exact ⟨ih _ ((h true).2 Bool.noConfusion), ((h false).1 rfl).1, ih _ ((h false).1 rfl).2⟩
    all_goals exact fun r => ih r ((h r).2 id)
theorem calm_up (p : M β) : Calm (failedUp (N := N) (T := T)) (fun _ => True) (up p) := by
  induction p with
  | ret a => trivial
  | coin c k ih => exact ih
  | ask a k ih => exact ⟨fun _ => id, ih⟩
theorem calm_pairs {P : Finset (Party G)} {d : β} {p : Party G → Party G → Lay B N β}
    (hp : ∀ a b, Calm failedLow (fun _ => True) (p a b)) : Calm failedLow (fun _ => True) (pairs P d p) :=
  Calm.family fun a => Calm.family fun b => by split_ifs; exacts [hp a b, trivial]
theorem calm_svc {y : Svc N T} (hy : ∀ r, ¬ failed y r) : Calm failedLow (fun _ => True) (svc y : Lay B N _) := Calm.call hy
variable {K : Kem} {nb : ℕ} {text : Bool} {pk : Host N → Bytes} {tab : Slot N → Bytes}
theorem calm_adds (x : B.Q) (a e) (u : Notes N T) (r done) :
    Calm failedLow (fun y => u.out ⊆ y.2.out) (adds K text tab x a e u r done) := by
  unfold adds
  repeat' first
    | with_reducible first
      | apply Calm.call | apply calm_svc | exact Calm.unif | apply Calm.family | apply calm_pairs | apply Calm.pure
      | apply Calm.map | apply Calm.bind | intro _
    | exact trivial | exact List.Subset.refl _ | exact List.subset_cons_self _ _ | exact id
    | exact calm_svc fun _ => nofun | exact Calm.call fun _ => nofun | split | dsimp only
theorem calm_adds' {K : Kem} {text : Bool} {tab : Slot N → Bytes} {u u' : Notes N T} (h : u'.out = u.out) (x : B.Q) (a e) (r done) :
    Calm failedLow (fun y => u.out ⊆ y.2.out) (adds K text tab x a e u' r done) := h ▸ calm_adds x a e u' r done
def spent (nb : ℕ) (u : Notes N T) : ℕ := #{c ∈ range nb | c ∈ u.out}
theorem spent_mono {u u' : Notes N T} (h : u.out ⊆ u'.out) : spent nb u ≤ spent nb u' :=
  card_le_card (monotone_filter_right _ fun _ _ e => h e)
theorem spent_lt {u u' : Notes N T} {c} (h : u'.out = c :: u.out) (ha : c < nb) (hn : c ∉ u.out) :
    spent nb u < spent nb u' ∧ spent nb u' ≤ nb := by
  refine ⟨card_lt_card ⟨monotone_filter_right _ fun _ _ e => h ▸ List.mem_cons_of_mem _ e, fun o => hn ?_⟩,
    (card_filter_le _ _).trans_eq (card_range nb)⟩
  exact (mem_filter.1 (o (mem_filter.2 ⟨mem_range.2 ha, h ▸ List.mem_cons_self⟩))).2
theorem spend_calm {p : Lay B N (β × Notes N T)} {u : Notes N T} {n : ℕ} (hp : Calm failedLow (fun y => u.out ⊆ y.2.out) p)
    (hn : nb ≤ n + spent nb u) : Spend failedLow p n fun y m => nb ≤ m + spent nb y.2 :=
  (hp.spend n).mono fun _ _ h => h.1 ▸ hn.trans (Nat.add_le_add_left (spent_mono h.2) n)
theorem spend_moves (x : B.Q) {a : Aim G T} (e) {u : Notes N T} {n : ℕ} (ha : a.run < nb) (ho : a.run ∉ u.out)
    (hn : nb ≤ n + spent nb u) :
    Spend failedLow (moves K text pk tab x a e u) n fun y m => nb ≤ m + spent nb y.2 := by
  have lt := spent_lt (u' := { u with out := a.run :: u.out }) rfl ha ho
  unfold moves
  dsimp only
  split
  case h_3 n' d y rid _ _ =>
    refine (spend_allM (mark := failedLow) _ (b := n) (fun i => ?_) _).bind fun ok m hm => ?_
    · rintro (_ | _)
      · exact ⟨fun _ => ⟨by omega, rfl⟩, fun o => absurd rfl o⟩
      · exact ⟨fun o => Bool.noConfusion o, fun _ => rfl⟩
    by_cases hall : ok = true
    · rw [if_neg (not_not.2 hall)]
      obtain rfl : m = n := hm.trans (if_pos hall)
      refine spend_calm ?_ hn
      repeat' first
        | with_reducible first
          | apply Calm.call | apply calm_svc | exact Calm.unif | apply Calm.family | apply calm_pairs | apply Calm.pure
          | apply Calm.map | apply Calm.bind | intro _
        | exact trivial | exact List.Subset.refl _ | exact List.subset_cons_self _ _ | exact id
        | exact calm_svc fun _ => nofun | exact Calm.call fun _ => nofun | split | dsimp only
        | exact calm_adds ..
    · rw [if_pos hall]
      show nb ≤ m + spent nb { u with out := a.run :: u.out }
      rw [if_neg hall] at hm
      omega
  all_goals
    refine spend_calm ?_ hn
    repeat' first
      | with_reducible first
        | apply Calm.call | apply calm_svc | exact Calm.unif | apply Calm.family | apply calm_pairs | apply Calm.pure
        | apply Calm.map | apply Calm.bind | intro _
      | exact trivial | exact List.Subset.refl _ | exact List.subset_cons_self _ _ | exact id
      | exact calm_svc fun _ => nofun | exact Calm.call fun _ => nofun | split | dsimp only
      | exact calm_adds .. | (refine calm_adds' ?_ _ _ _ _ _; rfl)
theorem spend_layer (x : Up B N) (u : Notes N T) (n : ℕ) (hn : nb ≤ n + spent nb u) :
    Spend failedLow (layer K nb text pk tab x u) n fun y m => nb ≤ m + spent nb y.2 := by
  cases x with
  | go x e =>
    unfold layer
    refine ((Calm.call (mark := failedLow) fun _ => id).spend n).bind fun a m hm => ?_
    obtain ⟨rfl, -⟩ := hm
    split
    · split_ifs with h
      · exact hn
      · exact spend_moves x e (not_le.1 fun o => h (.inl o)) (fun o => h (.inr (.inl o))) hn
    · refine spend_calm ?_ hn
      repeat' first
        | with_reducible first
          | apply Calm.call | apply calm_svc | exact Calm.unif | apply Calm.family | apply calm_pairs | apply Calm.pure
          | apply Calm.map | apply Calm.bind | intro _
        | exact trivial | exact List.Subset.refl _ | exact List.subset_cons_self _ _ | exact id
        | exact calm_svc fun _ => nofun | exact Calm.call fun _ => nofun | split
  | _ =>
    refine spend_calm ?_ hn
    unfold layer
    repeat' first
      | with_reducible first
        | apply Calm.call | apply calm_svc | exact Calm.unif | apply Calm.family | apply calm_pairs | apply Calm.pure
        | apply Calm.map | apply Calm.bind | intro _
      | exact trivial | exact List.Subset.refl _ | exact List.subset_cons_self _ _ | exact id
      | exact calm_svc fun _ => nofun | exact Calm.call fun _ => nofun | split | dsimp only
end MoulinUnaided.Whole.Pairwise.OnHosts.Guess
