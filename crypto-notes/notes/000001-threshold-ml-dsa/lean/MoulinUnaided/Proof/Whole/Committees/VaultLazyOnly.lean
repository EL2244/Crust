import MoulinUnaided.Proof.Whole.Channels.VaultLazyOnly
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open Common Shared.Circuit
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
variable {G : Moulin.Engine.Setup} {T : Kinds} {N : Hosts G} {β γ : Type}

def Unnamed : With (Ora N T) → Prop | .ora (.named ..) => False | _ => True
def Unnamed' : Ora N T → Prop | .named .. => False | _ => True
def Vault.Plain (v : Vault N T) : Prop := ∀ h, ∃ k, v.key h = .inl k
theorem only_asked {p : Asking N T β} (hp : Only Unnamed' p) : Only Unnamed (asked p) := by
  refine Only.map _ ?_
  induction p with
  | ret b => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask y k ih => exact ⟨by cases y <;> first | trivial | exact hp.1, fun r => ih r (hp.2 r)⟩
theorem leaf_asked {p : Asking N T β} {b : β} (h : Leaf (asked p) b) : Leaf p b := by
  obtain ⟨r, hr, rfl⟩ := leaf_map.1 h
  clear h
  induction p with
  | ret b => obtain rfl := leaf_pure.1 hr; exact .ret b
  | coin n k ih => obtain ⟨i, hi⟩ := Base.leaf_coin.1 hr; exact .coin i (ih i hi)
  | ask y k ih => obtain ⟨i, hi⟩ := Base.leaf_ask.1 hr; exact .ask i (ih i hi)
theorem Vault.Plain.add {v : Vault N T} (hv : v.Plain) (shared : Bool) (k : Block) : (v.add shared (.inl k)).2.Plain := by
  intro h
  obtain ⟨k', hk'⟩ := hv h
  simp only [Vault.key, Vault.add, List.getD_eq_getElem?_getD] at hk' ⊢
  by_cases e : h < v.keys.length
  · exact ⟨k', by rwa [List.getElem?_append_left e]⟩
  · rw [List.getElem?_append_right (not_lt.1 e)]
    cases h - v.keys.length with
    | zero => exact ⟨k, rfl⟩
    | succ n => exact ⟨0, rfl⟩
variable (f : Prf G T) (tab : Slot N → Bytes)
theorem only_opened (level : ℕ) (a : Host N) (c : Bytes) (x : Input G T) : Only Unnamed' (opened f level tab a c x) := by
  unfold opened
  split_ifs
  · exact ⟨trivial, fun _ => trivial⟩
  · exact Only.map _ ⟨trivial, fun _ => trivial⟩
theorem value_plain {v : Vault N T} (hv : v.Plain) (h : ℕ) (x : Input G T) : ∃ y, v.value f h x = pure y := by
  obtain ⟨k, hk⟩ := hv h
  exact ⟨f k x, by rw [Vault.value, hk]; rfl⟩
attribute [local irreducible] opened in
theorem vault_plain (y : Svc N T) {v : Vault N T} (hv : v.Plain) :
    Only Unnamed' (vault f 1 tab y v) ∧ ∀ r, Leaf (vault f 1 tab y v) r → r.2.Plain := by
  cases y with
  | pair s label ct =>
    have zero : Only Unnamed' (pure (v.add true (.inl 0)) : Asking N T _) ∧
        ∀ r, Leaf (pure (v.add true (.inl 0)) : Asking N T _) r → r.2.Plain :=
      ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv.add _ _⟩
    rw [vault]
    split
    · split_ifs with h1 h2
      · exact zero
      · omega
      refine ⟨⟨trivial, fun _ => (only_opened f tab 1 _ _ _).bind fun _ _ => trivial⟩, fun r hr => ?_⟩
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      obtain rfl := leaf_pure.1 hr
      exact hv.add _ _
    · exact zero
  | pairC j i own label ct =>
    rw [vault]
    split
    · refine ⟨(only_opened f tab 1 _ _ _).bind fun _ _ => trivial, fun r hr => ?_⟩
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      obtain rfl := leaf_pure.1 hr
      exact hv.add _ _
    · exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv.add _ _⟩
  | bind h => rw [vault]; exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv⟩
  | outside a ct y =>
    rw [vault]
    refine ⟨(only_opened f tab 1 _ _ _).map _, fun r hr => ?_⟩
    obtain ⟨_, -, rfl⟩ := leaf_map.1 hr
    exact hv
  | eval h x =>
    obtain ⟨y, hy⟩ := value_plain f hv h x
    rw [vault, hy]
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := leaf_pure.1 hr
    dsimp only
    split <;> exact hv
  | test h e t =>
    obtain ⟨y, hy⟩ := value_plain f hv h (.echo e)
    rw [vault, if_neg (by rintro ⟨h3, -⟩; omega), hy]
    exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv⟩
  | agree h h' => rw [vault]; exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv⟩
  | lose => rw [vault]; exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv⟩
  | read h => rw [vault]; exact ⟨trivial, fun r hr => by obtain rfl := leaf_pure.1 hr; exact hv⟩
theorem only_onStore (p : Over (Svc.Reply (N := N) (T := T)) Bool) : Only Unnamed (onStore f 1 tab p) := by
  refine Only.bind (only_serve Unnamed Vault.Plain _ (fun y v hv => ?_) p _ fun h => ⟨0, rfl⟩) fun _ _ => trivial
  cases y with
  | base a => exact ⟨Only.map _ ⟨trivial, fun _ => trivial⟩, fun r hr => by obtain ⟨_, -, rfl⟩ := leaf_map.1 hr; exact hv⟩
  | ora y => exact ⟨only_asked (vault_plain f tab y hv).1, fun r hr => (vault_plain f tab y hv).2 r (leaf_asked hr)⟩
end MoulinUnaided.Whole.Pairwise.OnHosts
