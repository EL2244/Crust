import Refine.FrazilRobust.Statement.Ahead
import Refine.FrazilRobust.Proof.Calls
/-! Rules for running steps. Those for scripts are in Calls. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std
open seed_engine (Abort)
variable {α β σ : Type}

theorem thenMap_ok {x : Result α} {f : α → β} {y} (h : thenMap x f = .ok y) : ∃ a, x = .ok a ∧ y = f a := map_ok h
theorem inside_run (x : Calling α) (s : σ) : (inside x : Acts σ α).run s = thenMap x.run (·, s) := rfl
@[simp] theorem becomes_run (s t : σ) : (becomes s).run t = .ok (.ok (), s) := rfl

/-! ## Steps on a state -/
section
open Aeneas.Std.WP Refine.SeedEngine
variable {γ δ τ : Type}
theorem acts_bind (x : Acts σ α) (f : α → Acts σ β) (s : σ) :
    (x >>= f).run s = x.run s >>= fun y => match y.1 with | .ok a => (f a).run y.2 | .error e => .ok (.error e, y.2) := by
  show x.run s >>= _ = _
  congr 1; funext y; rcases y with ⟨e | a, t⟩ <;> rfl
theorem acts_catch (x : Acts σ α) (f : Abort → Acts σ α) (s : σ) :
    (tryCatch x f).run s = x.run s >>= fun y => match y.1 with | .ok a => .ok (.ok a, y.2) | .error e => (f e).run y.2 := by
  show x.run s >>= _ = _
  congr 1; funext y; rcases y with ⟨e | a, t⟩ <;> rfl
@[simp] theorem acts_pure (a : α) (s : σ) : (pure a : Acts σ α).run s = .ok (.ok a, s) := rfl
@[simp] theorem acts_throw (e : Abort) (s : σ) : (throw e : Acts σ α).run s = .ok (.error e, s) := rfl
@[simp] theorem acts_get (s : σ) : (get : Acts σ σ).run s = .ok (.ok s, s) := bind_tc_ok ..
@[simp] theorem acts_modify (g : σ → σ) (s : σ) : (modify g : Acts σ PUnit).run s = .ok (.ok (), g s) := bind_tc_ok ..
theorem acts_map (g : α → β) (x : Acts σ α) : g <$> x = x >>= fun a => pure (g a) := by
  funext s
  show x s >>= _ = x s >>= _
  congr 1
/-- Steps that return have run their first part. -/
theorem acts_ok {x : Acts σ α} {f : α → Acts σ β} {s y} (h : (x >>= f).run s = .ok y) :
    (∃ e t, x.run s = .ok (.error e, t) ∧ y = (.error e, t)) ∨ ∃ a t, x.run s = .ok (.ok a, t) ∧ (f a).run t = .ok y := by
  obtain ⟨⟨e | a, t⟩, ha, h⟩ := ok_of_bind (acts_bind x f s ▸ h)
  · exact .inl ⟨e, t, ha, by simpa using h.symm⟩
  · exact .inr ⟨a, t, ha, h⟩
theorem inside_ok {x : Calling α} {s : σ} {y} (h : (inside x : Acts σ α).run s = .ok y) : ∃ r, x.run = .ok r ∧ y = (r, s) := thenMap_ok h

/-- The same for steps on a state. Does is the case of Matches and a relation of states. -/
def Follows (code : Result γ) (Q : γ → Except Abort β × σ → Prop) (x : Acts σ β) (s : σ) : Prop := ∀ r, x.run s = .ok r → code ⦃ y => Q y r ⦄
theorem does_iff {rel : α → β → Prop} {same : τ → σ → Prop} {code x s} :
    Does rel same code x s ↔ Follows code (fun y r => Matches rel y.1 r.1 ∧ same y.2 r.2) x s := Iff.rfl

namespace Follows
variable {code : Result γ} {Q : γ → Except Abort β × σ → Prop} {s : σ}
theorem pure {b} (h : code ⦃ y => Q y (.ok b, s) ⦄) : Follows code Q (pure b) s := fun _ u => by cases ok_inj u; exact h
theorem throw {e} (h : code ⦃ y => Q y (.error e, s) ⦄) : Follows code Q (throw e) s := fun _ u => by cases ok_inj u; exact h
/-- The first part of the steps, in any form. -/
theorem bind {x : Acts σ α} {f : α → Acts σ β} (ho : ∀ a t, x.run s = .ok (.ok a, t) → Follows code Q (f a) t)
    (he : ∀ e t, x.run s = .ok (.error e, t) → code ⦃ y => Q y (.error e, t) ⦄) : Follows code Q (x >>= f) s := fun _ h => by
  obtain ⟨e, t, u, rfl⟩ | ⟨a, t, u, v⟩ := acts_ok h
  exacts [he e t u, ho a t u _ v]
theorem get {f : σ → Acts σ β} (h : Follows code Q (f s) s) : Follows code Q (get >>= f) s :=
  bind (fun _ _ e => by cases ok_inj (acts_get s ▸ e); exact h) fun _ _ e => by cases ok_inj (acts_get s ▸ e)
theorem becomes {t} {f : Unit → Acts σ β} (h : Follows code Q (f ()) t) : Follows code Q (becomes t >>= f) s :=
  bind (fun _ _ e => by cases ok_inj e; exact h) fun _ _ e => by cases ok_inj e
theorem modify {g} {f : Unit → Acts σ β} (h : Follows code Q (f ()) (g s)) : Follows code Q (modify g >>= f) s :=
  bind (fun _ _ e => by cases ok_inj (acts_modify g s ▸ e); exact h) fun _ _ e => by cases ok_inj (acts_modify g s ▸ e)
theorem value {a : α} {f : α → Acts σ β} (h : Follows code Q (f a) s) : Follows code Q (Pure.pure a >>= f) s :=
  bind (fun _ _ e => by cases ok_inj e; exact h) fun _ _ e => by cases ok_inj e
/-- A script in any form. -/
theorem inside {x : Calling α} {f : α → Acts σ β} (ho : ∀ a, x.run = .ok (.ok a) → Follows code Q (f a) s)
    (he : ∀ e, x.run = .ok (.error e) → code ⦃ y => Q y (.error e, s) ⦄) : Follows code Q (inside x >>= f) s :=
  bind (fun a _ e => by obtain ⟨_, u, ⟨⟩⟩ := inside_ok e; exact ho a u) fun a _ e => by obtain ⟨_, u, ⟨⟩⟩ := inside_ok e; exact he a u
theorem ask {x : Result α} {f : α → Acts σ β} (h : ∀ a, x = .ok a → Follows code Q (f a) s) :
    Follows code Q (FrazilRobust.inside (ask x) >>= f) s :=
  inside (fun a e => by obtain ⟨_, e, ⟨⟩⟩ := ask_ok e; exact h a e) fun _ e => by obtain ⟨_, _, ⟨⟩⟩ := ask_ok e
theorem call {x : Result (Res α)} {f : α → Acts σ β} (ho : ∀ a, x = .ok (.Ok a) → Follows code Q (f a) s)
    (he : ∀ e, x = .ok (.Err e) → code ⦃ y => Q y (.error e, s) ⦄) : Follows code Q (FrazilRobust.inside (call x) >>= f) s :=
  inside (fun a e => by obtain ⟨_ | _, e, ⟨⟩⟩ := call_ok e; exact ho a e) fun a e => by obtain ⟨_ | _, e, ⟨⟩⟩ := call_ok e; exact he a e
theorem test {c : Prop} {e} {f : Unit → Acts σ β} (ho : c → Follows code Q (f ()) s) (he : ¬ c → code ⦃ y => Q y (.error e, s) ⦄) :
    Follows code Q (FrazilRobust.inside (test c e) >>= f) s :=
  inside (fun a h => by obtain ⟨hc, -⟩ | ⟨-, ⟨⟩⟩ := test_ok h; exact ho hc) fun a h => by obtain ⟨-, ⟨⟩⟩ | ⟨hc, ⟨⟩⟩ := test_ok h; exact he hc
theorem clear {x : Except Abort α} {f : α → Acts σ β} (ho : ∀ a, x = .ok a → Follows code Q (f a) s)
    (he : ∀ e, x = .error e → code ⦃ y => Q y (.error e, s) ⦄) : Follows code Q (FrazilRobust.inside (plainly x) >>= f) s :=
  inside (fun a e => ho a (by simpa using e)) fun a e => he a (by simpa using e)
theorem rich {x : Option α} {f : α → Acts σ β} (h : ∀ a, x = some a → Follows code Q (f a) s) :
    Follows code Q (FrazilRobust.inside (rich x) >>= f) s :=
  inside (fun a e => by obtain ⟨_, e, ⟨⟩⟩ := rich_ok e; exact h a e) fun _ e => by obtain ⟨_, _, ⟨⟩⟩ := rich_ok e
theorem demand {c : Prop} {f : Unit → Acts σ β} (h : c → Follows code Q (f ()) s) :
    Follows code Q (FrazilRobust.inside (demand c) >>= f) s :=
  inside (fun _ e => h (demand_ok e).1) fun _ e => by obtain ⟨_, ⟨⟩⟩ := demand_ok e
/-- A script at the end of the steps. -/
theorem ends {x : Calling β} (h : Tracks code (fun y r => Q y (r, s)) x) : Follows code Q (FrazilRobust.inside x) s :=
  fun _ e => by obtain ⟨r, u, rfl⟩ := inside_ok e; exact h r u
/-- A step of the code alone. -/
theorem step {c : Result δ} {k : δ → Result γ} {P : δ → Prop} {x} (hc : c ⦃ P ⦄) (h : ∀ a, P a → Follows (k a) Q x s) :
    Follows (c >>= k) Q x s := fun r e => spec_bind hc fun a ha => h a ha r e
/-- A part of the code against a part of the steps. -/
theorem both {c : Result δ} {k : δ → Result γ} {P : δ → Except Abort α × σ → Prop} {x : Acts σ α} {f : α → Acts σ β} (hc : Follows c P x s)
    (ho : ∀ y a t, P y (.ok a, t) → Follows (k y) Q (f a) t) (he : ∀ y e t, P y (.error e, t) → k y ⦃ z => Q z (.error e, t) ⦄) :
    Follows (c >>= k) Q (x >>= f) s :=
  bind (fun a t e => step (hc _ e) fun y hy => ho y a t hy) fun a t e => spec_bind (hc _ e) fun y hy => he y a t hy
/-- The last part of the steps against a part of the code. -/
theorem last {c : Result δ} {k : δ → Result γ} {P : δ → Except Abort β × σ → Prop} {x : Acts σ β} (hc : Follows c P x s)
    (h : ∀ y r, P y r → k y ⦃ z => Q z r ⦄) : Follows (c >>= k) Q x s := fun r e => spec_bind (hc r e) fun y hy => h y r hy
theorem mono {P : γ → Except Abort β × σ → Prop} {x} (h : Follows code P x s) (hQ : ∀ y r, P y r → Q y r) : Follows code Q x s :=
  fun r e => spec_mono (h r e) fun y hy => hQ y r hy
theorem assoc {x : Acts σ α} {f : α → Acts σ δ} {g : δ → Acts σ β} (h : Follows code Q (x >>= fun a => f a >>= g) s) :
    Follows code Q ((x >>= f) >>= g) s := by rwa [bind_assoc]
theorem map {x : Acts σ α} {g : α → β} (h : Follows code Q (x >>= fun a => Pure.pure (g a)) s) : Follows code Q (g <$> x) s := by
  rwa [acts_map]
theorem catch' {x : Acts σ β} {f : Abort → Acts σ β} (ho : ∀ a t, x.run s = .ok (.ok a, t) → code ⦃ y => Q y (.ok a, t) ⦄)
    (he : ∀ e t, x.run s = .ok (.error e, t) → Follows code Q (f e) t) : Follows code Q (tryCatch x f) s := fun _ h => by
  obtain ⟨⟨e | a, t⟩, ha, h⟩ := ok_of_bind (acts_catch x f s ▸ h)
  · exact he e t ha _ h
  · cases ok_inj h; exact ho a t ha
/-- Steps that end with a call take the rules above in this form. -/
theorem tail {x : Acts σ β} (h : Follows code Q (x >>= Pure.pure) s) : Follows code Q x s := by rwa [bind_pure] at h
/-- A loop on 0..n against a fold, as in Tracks.fold. -/
theorem fold {ι : Type} (body : Rust.Span × τ → Result (ControlFlow (Rust.Span × τ) γ)) (l : List ι) (g : β → ι → Acts σ β)
    (I : ℕ → τ → Except Abort β × σ → Prop) (n : Usize) (c : τ) (b : β) (hn : n.val = l.length) (h0 : I 0 c (.ok b, s))
    (hs : ∀ (i : Usize) it it' c b t (hi : i.val < l.length), Rust.nextOf it = .ok (some i, it') → I i.val c (.ok b, t) →
      Follows (body (it, c)) (fun y r => ∃ c', y = .cont (it', c') ∧ I (i.val + 1) c' r) (g b l[i.val]) t)
    (he : ∀ (i : Usize) it it' c e t, i.val < l.length → Rust.nextOf it = .ok (some i, it') → I i.val c (.error e, t) →
      body (it, c) ⦃ y => ∃ c', y = .cont (it', c') ∧ I (i.val + 1) c' (.error e, t) ⦄)
    (hd : ∀ it it' c r, Rust.nextOf it = .ok (none, it') → I l.length c r → body (it, c) ⦃ y => ∃ z, y = .done z ∧ Q z r ⦄) :
    Follows (loop body (⟨0#usize, n⟩, c)) Q (l.foldlM g b) s := fun r e => by
  refine Rust.index_loop body (fun k c => ∃ x, I k c x ∧ match x.1 with | .ok b => ((l.drop k).foldlM g b).run x.2 = .ok r | .error _ => x = r)
    _ _ n c (by simp) ⟨_, h0, e⟩ ?_ ?_
  · rintro i it it' c hi en ⟨⟨e | b, t⟩, u, v⟩
    · exact spec_mono (he i it it' c e t (hn ▸ hi) en u) fun _ ⟨s', w, z⟩ => ⟨s', w, _, z, v⟩
    · dsimp only at v
      rw [List.drop_eq_getElem_cons (hn ▸ hi), List.foldlM_cons, acts_bind] at v
      obtain ⟨⟨e | a, t'⟩, ex, v⟩ := ok_of_bind v
      · exact spec_mono (hs i it it' c b t (hn ▸ hi) en u _ ex) fun _ ⟨s', w, z⟩ => ⟨s', w, _, z, ok_inj v⟩
      · exact spec_mono (hs i it it' c b t (hn ▸ hi) en u _ ex) fun _ ⟨s', w, z⟩ => ⟨s', w, _, z, v⟩
  · rintro it it' c en ⟨x, u, v⟩
    rw [hn, List.drop_length] at v
    obtain rfl : x = r := by rcases x with ⟨e | b, t⟩; exacts [v, ok_inj v]
    exact hd it it' c x en (hn ▸ u)
end Follows
end

end Refine.FrazilRobust.Proof
