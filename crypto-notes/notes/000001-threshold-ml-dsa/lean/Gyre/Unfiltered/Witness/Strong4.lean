import Gyre.Unfiltered.Witness.Strong1
open Gyre.Unfiltered.Witness Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

variable {α : Type} {n m : ℕ} {h : Bytes → Out} {A : Mat} {t : Vec 6 Fq} {tr : Bytes}

def All : ℕ → Attempt → (Attempt → Prop) → Prop
  | 0, c, G => G c
  | n + 1, c, G => ∀ v c', Leaf (next Coin.call c) (v, c') → All n c' G

section
variable {G : Attempt → Prop} {f : (Fin n → Fq) → Attempt}
theorem All.void (g : G (.ret none)) : ∀ n, All n (.ret none) G
  | 0 => g
  | n + 1 => fun _ _ l => (Prod.mk.inj (leaf_pure.1 l)).2 ▸ All.void g n
theorem All.fresh (H : ∀ v, All (m + 1) (f v) G) : All (m + 1) (Unfiltered.fresh n >>= f) G := fun v c' l =>
  let ⟨w, _, l⟩ := leaf_bind.1 (show Leaf (Coin.unif _ >>= fun w => next Coin.call (f w)) _ from l)
  H w v c' l
theorem All.multiply {x y l : Fin n → Fq} (H : ∀ g, All m (f g) G) : All (m + 1) (Unfiltered.multiply x y l >>= f) G :=
  fun _ _ l => (Prod.mk.inj (leaf_pure.1 l)).2 ▸ H _
theorem All.product {x y : Fin n → Fq} (H : ∀ g, All m (f g) G) : All (m + 1) (Unfiltered.product x y >>= f) G := by
  unfold Unfiltered.product
  simp only [bind_assoc, pure_bind]
  exact .fresh fun _ => .multiply fun _ => H _
theorem All.differ {x y : Vec 6 Fq} {f : Vec 6 Fq → Attempt} (H : ∀ g, All m (f g) G) :
    All (m + 1) (Unfiltered.differ x y >>= f) G := by
  unfold Unfiltered.differ
  rw [bind_assoc]
  exact .product fun _ => H _
theorem All.borrow {p u b l : Vec 6 Fq} {f : Vec 6 Fq → Attempt} (H : ∀ g, All m (f g) G) :
    All (m + 1) (Unfiltered.borrow p u b l >>= f) G := by
  unfold Unfiltered.borrow
  rw [bind_assoc]
  exact .product fun _ => H _
end

def ReadyWith (v : List Fq) (c : Attempt) : Prop := c = .ret none ∨ ∃ r, c = .ret (some r) ∧ v = List.ofFn r.d
def ShowsD (c : Attempt) : Prop := ∀ v c', Leaf (next Coin.call c) (v, c') → All 6 c' (ReadyWith v)

theorem shows_reveal {v : Fin n → Fq} {f : (Fin n → Fq) → Attempt} (H : All 6 (f v) (ReadyWith (List.ofFn v))) :
    All 0 (reveal v >>= f) ShowsD := fun _ _ l => by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (leaf_pure.1 l)
  rw [e1, e2]; exact H

theorem prepare_shows (A : Mat) : All 9 (prepare A) ShowsD := by
  have void : ShowsD (.ret none) := fun _ _ l => (Prod.mk.inj (leaf_pure.1 l)).2 ▸ All.void (.inl rfl) 6
  unfold prepare
  refine .fresh fun a => .multiply fun square => ?_
  split
  · refine .fresh fun _ => .product fun f => .multiply fun test => ?_
    split
    · refine .differ fun _ => .differ fun _ => .differ fun _ => .differ fun _ => .product fun _ => .product fun _ => ?_
      refine shows_reveal (.product fun _ => .product fun _ => ?_)
      exact .borrow fun _ => .borrow fun _ => .borrow fun _ => .borrow fun _ => .inr ⟨_, rfl, rfl⟩
    · exact .void void _
  · exact .void void _

def moved (s : St) (c : Attempt) : St := { s with attempts := Function.update s.attempts 0 c }
theorem moved_tries (s : St) (c : Attempt) : (moved s c).attempts 0 = c := by simp only [moved, Function.update_self]

variable {fin : Finisher} {s : St} {made : List Forgery} {b : α × St × List Forgery}

theorem serve_step (hs : s.set = fun _ => none) (k : List Fq → Coin.Prog Call Call.Reply α) :
    (Coin.call (Call.step 0) >>= k).serve (respondListing A t tr fin) (s, made) =
      next Coin.call (s.attempts 0) >>= fun w => (k w.1).serve (respondListing A t tr fin) (moved s w.2, made) := by
  rw [call_bind, serve_ask, ← Unfiltered.Witness.hash_eq hs]
  show (_ <$> _ <$> next s.hash (s.attempts 0)) >>= _ = _
  rw [bind_map_left, bind_map_left]
  rfl

theorem serve_hash (hs : s.set = fun _ => none) (x : Bytes) (k : Out → Coin.Prog Call Call.Reply α) :
    (Coin.call (Call.hash x) >>= k).serve (respondListing A t tr fin) (s, made) =
      Coin.call x >>= fun o => (k o).serve (respondListing A t tr fin) (s, made) := by
  rw [call_bind, serve_ask, ← Unfiltered.Witness.hash_eq hs]
  show (_ <$> _ <$> s.hash x) >>= _ = _
  rw [bind_map_left, bind_map_left]

theorem steps_all {G : Attempt → Prop} {k : Unit → Coin.Prog Call Call.Reply α} : ∀ (n : ℕ) {s : St}, s.set = (fun _ => none) →
    All n (s.attempts 0) G → Under h ((steps n >>= k).serve (respondListing A t tr fin) (s, made)) b →
    ∃ s' : St, G (s'.attempts 0) ∧ s'.set = (fun _ => none) ∧
      Under h ((k ()).serve (respondListing A t tr fin) (s', made)) b
  | 0, s, hs, g, u => ⟨s, g, hs, u⟩
  | n + 1, s, hs, g, u => by
    rw [steps, bind_assoc, serve_step hs] at u
    obtain ⟨⟨v, c⟩, u₁, u⟩ := under_bind u
    exact steps_all n (s := moved s c) hs (by rw [moved_tries]; exact g v c u₁.leaf) u

theorem steps_path {G : Attempt → Prop} {c : Attempt} {j : ℕ} : ∀ (n : ℕ) {s : St}, s.set = (fun _ => none) →
    All n (s.attempts 0) G → Reach h (s.attempts 0) (j + n) c →
    ∃ s' : St, G (s'.attempts 0) ∧ s'.set = (fun _ => none) ∧ Reach h (s'.attempts 0) j c ∧
      ∀ (k : Unit → Coin.Prog Call Call.Reply α) b, Under h ((k ()).serve (respondListing A t tr fin) (s', made)) b →
        Under h ((steps n >>= k).serve (respondListing A t tr fin) (s, made)) b
  | 0, s, hs, g, r => ⟨s, g, hs, r, fun _ _ u => u⟩
  | n + 1, s, hs, g, r => by
    obtain ⟨v, c₁, u, r⟩ := Reach.next (m := j + n) r
    obtain ⟨s', e1, e2, e3, u'⟩ := steps_path n (s := moved s c₁) hs (by rw [moved_tries]; exact g v c₁ u.leaf)
      (by rw [moved_tries]; exact r)
    refine ⟨s', e1, e2, e3, fun k b w => ?_⟩
    rw [steps, bind_assoc, serve_step hs]
    exact u.bind (u' k b w)

def watch (k : List Fq → Coin.Prog Call Call.Reply α) : Coin.Prog Call Call.Reply α :=
  steps 9 >>= fun _ => Coin.call (Call.step 0) >>= fun d => steps 6 >>= fun _ => k d

theorem init_tries (A : Mat) : (St.init A).attempts 0 = prepare A := by rw [St.init]

theorem watch_all {k : List Fq → Coin.Prog Call Call.Reply α}
    (u : Under h ((watch k).serve (respondListing A t tr fin) (St.init A, made)) b) :
    ∃ (s : St) (d : List Fq), ReadyWith d (s.attempts 0) ∧ s.set = (fun _ => none) ∧
      Under h ((k d).serve (respondListing A t tr fin) (s, made)) b := by
  obtain ⟨s₁, g, hs, u⟩ := steps_all 9 rfl (by rw [init_tries]; exact prepare_shows A) u
  rw [serve_step hs] at u
  obtain ⟨⟨d, c⟩, u₁, u⟩ := under_bind u
  obtain ⟨s₂, g, hs, u⟩ := steps_all 6 (s := moved s₁ c) hs (by rw [moved_tries]; exact g d c u₁.leaf) u
  exact ⟨s₂, d, g, hs, u⟩

theorem watch_path : ∃ (s : St) (r : Ready Fq), s.attempts 0 = .ret (some r) ∧ accepts r.d r.xi r.x ∧
    s.set = (fun _ => none) ∧ ∀ (k : List Fq → Coin.Prog Call Call.Reply α) b,
      Under h ((k (List.ofFn r.d)).serve (respondListing A t tr fin) (s, made)) b →
      Under h ((watch k).serve (respondListing A t tr fin) (St.init 0, made)) b := by
  obtain ⟨r, ok, o⟩ := prepare_ok (h := h)
  obtain ⟨s₁, g, hs, o, u₁⟩ := steps_path (α := α) (A := A) (t := t) (tr := tr) (fin := fin) (made := made) (j := 7) 9
    (s := St.init 0) rfl (by rw [init_tries]; exact prepare_shows 0) (by rw [init_tries]; exact o)
  obtain ⟨d, c, u₂, o⟩ := o.next
  obtain ⟨s₂, g, hs₂, o, u₃⟩ := steps_path (α := α) (A := A) (t := t) (tr := tr) (fin := fin) (made := made) (j := 0) 6
    (s := moved s₁ c) hs (by rw [moved_tries]; exact g d c u₂.leaf) (by rw [moved_tries]; exact o)
  have e := o.zero
  refine ⟨s₂, r, e, ok, hs₂, fun k b u => u₁ _ _ ?_⟩
  rw [e] at g
  obtain g | ⟨r', g, ed⟩ := g
  · cases g
  obtain rfl : r = r' := by injection g with g; injection g
  rw [← ed] at u
  rw [serve_step hs]
  exact u₂.bind (u₃ _ _ u)

end Gyre.Unfiltered.StrongWitness
