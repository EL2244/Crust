import Graupel.Proof.Resharing.BookEff
/-! # Graupel across resharing: what the routines of a step change -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {F : Prims E L kem.CT} {C : Finset (Seat L)} {s : Seat L}
  {a : Now E L kem.CT} {r : ℕ} {o : Role L}

theorem put_same {γ : Type} (f : ℕ → Number → γ) (r k x) : put f r k x r k = x := by simp [put]
theorem put_run {γ : Type} (f : ℕ → Number → γ) {r r'} (k x) (h : r' ≠ r) : put f r k x r' = f r' := update_of_ne h ..
theorem put_ne {γ : Type} (f : ℕ → Number → γ) (r) {k k'} (x) (h : k' ≠ k) : put f r k x r k' = f r k' := by
  simp [put, update_of_ne h]
theorem paths_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Steps E L kem.CT α} (I : ℕ → Now E L kem.CT → Prop)
    (R : Fin n → α → Prop) (h : ∀ (k : Fin n) a, p k → I k a → Paths F C s (f k) a fun y b => I (k + 1) b ∧ R k y)
    (h' : ∀ (k : Fin n) a, ¬ p k → I k a → I (k + 1) a) (start : I 0 a) :
    Paths F C s (whenever p f) a fun y b => I n b ∧ ∀ k, (p k → ∃ x ∈ y k, R k x) ∧ (¬ p k → y k = none) :=
  paths_each I (fun k y => (p k → ∃ x ∈ y, R k x) ∧ (¬ p k → y = none)) (fun k a i => by
    split_ifs with u
    · exact (h k a u i).map fun y b e => ⟨e.1, fun _ => ⟨y, rfl, e.2⟩, fun n => (n u).elim⟩
    · exact ⟨h' k a u i, fun m => (u m).elim, fun _ => rfl⟩) start
/-- Nothing changes, and the new values that were read meet G. -/
def Still (a b : Now E L kem.CT) (G : Read L kem.CT → Prop) : Prop :=
  b.trace = a.trace ∧ b.vault = a.vault ∧ ∀ e ∈ b.reads, e ∈ a.reads ∨ G e
theorem Still.refl (a : Now E L kem.CT) (G) : Still a a G := ⟨rfl, rfl, fun _ => .inl⟩
theorem Still.trans {b c : Now E L kem.CT} {G} (x : Still a b G) (y : Still b c G) : Still a c G :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, fun e m => (y.2.2 e m).elim (x.2.2 e) .inr⟩
theorem Still.mono {b : Now E L kem.CT} {G G'} (x : Still a b G) (h : ∀ e, G e → G' e) : Still a b G' :=
  ⟨x.1, x.2.1, fun e m => (x.2.2 e m).imp id (h e)⟩
theorem paths_draw {me fresh d view} (h : d ≠ .nonce) (G) :
    Paths F C s (keys (.draw me fresh d view)) a fun _ b => Still a b G := fun _ _ e =>
  ⟨e.1.trans (by cases d <;> first | rfl | exact (h rfl).elim), e.2.1, fun x m => (e.2.2 x m).imp id False.elim⟩
theorem paths_points {p : Party → Prop} {f : Party → Number} {g : Party → Bool} {me rid} :
    Paths F C s (whenever p fun i => keys (.point r me (f i) rid (g i))) a fun _ b => Still a b fun e =>
      ∃ i, p i ∧ Reading s (a.vault.ring s) (.point r me (f i) rid (g i)) e :=
  (paths_whenever (fun _ b => Still a b _) (fun _ _ => True) (fun k _ u i _ _ e =>
    ⟨i.trans ⟨e.1, e.2.1, fun x m => (e.2.2 x m).imp id fun z => ⟨k, u, i.2.1 ▸ z⟩⟩, trivial⟩) (fun _ _ _ i => i)
    (.refl ..)).mono fun _ _ e => e.1
theorem paths_heard {Q : Number → Prop} {rid name view t} (G) :
    Paths F C s (o.heard r Q rid name view t) a fun y b => Still a b G ∧ (y → ∀ k, Q k → k ≠ o.me → ∀ n,
      (a.vault.ring s).key (o.ref r k) = .inr n → (n, o.tagIn rid name view k k) ∈ a.vault.sent) :=
  Paths.map (p := whenever _ fun k => keys (.test (o.ref r k) (o.tagIn rid name view k k) ((t k).getD 0)))
   (paths_whenever (fun _ b => Still a b G) (fun k y => y = true → ∀ n, (a.vault.ring s).key (o.ref r k) = .inr n →
      (n, o.tagIn rid name view k k) ∈ a.vault.sent) (fun k _ u i _ _ e =>
    ⟨i.trans ⟨e.1, e.2.1.1, fun x m => (e.2.2 x m).imp id False.elim⟩, i.2.1 ▸ e.2.1.2⟩) (fun _ _ _ i => i) (.refl ..))
    fun y b e => ⟨e.1, fun ok k q ne => by
      obtain ⟨x, hx, z⟩ := (e.2 k).1 ⟨q, ne⟩
      refine z ?_
      have := ok.2 k
      rw [hx] at this
      simpa using this⟩
/-- Tags were sent, and nothing else changed. -/
def Tagged (a b : Now E L kem.CT) (G : Name L kem.CT × TagIn → Prop) : Prop := b.trace = a.trace ∧
  b.vault.ring = a.vault.ring ∧ b.reads ⊆ a.reads ∧ ∀ e ∈ b.vault.sent, e ∈ a.vault.sent ∨ G e
theorem paths_tags {Q : Number → Prop} {rid name view} :
    Paths F C s (o.tags r Q rid name view) a fun _ b => Tagged a b fun e =>
      ∃ k, Q k ∧ k ≠ o.me ∧ (a.vault.ring s).key (o.ref r k) = .inr e.1 ∧ e.2 = o.tagIn rid name view k o.me :=
  (paths_whenever (fun _ b => Tagged a b _) (fun _ _ => True) (fun k _ u i _ _ e =>
    ⟨⟨e.1.trans i.1, e.2.1.1.trans i.2.1, fun x m => i.2.2.1 ((e.2.2 x m).resolve_right id), fun x m =>
      (e.2.1.2.2 x m).elim (i.2.2.2 x) fun z => .inr ⟨k, u.1, u.2, i.2.1 ▸ z.1, z.2⟩⟩, trivial⟩) (fun _ _ _ i => i)
    ⟨rfl, rfl, List.Subset.refl _, fun _ => .inl⟩).mono fun _ _ e => e.1
/-- The stores change only in the run r of the machine s. -/
structure Within (s : Seat L) (r : ℕ) (v v' : Vault L kem.CT) : Prop where
  ring : ∀ s' ≠ s, v'.ring s' = v.ring s'
  mine : ∀ r' ≠ r, (v'.ring s).sent r' = (v.ring s).sent r' ∧ (v'.ring s).made r' = (v.ring s).made r'
  hk : (v'.ring s).hk = (v.ring s).hk
theorem Within.same {v v' : Vault L kem.CT} (h : v'.ring = v.ring) : Within s r v v' := by
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, ?_⟩ <;> simp [h]
theorem Within.trans {v v' v'' : Vault L kem.CT} (x : Within s r v v') (y : Within s r v' v'') : Within s r v v'' :=
  ⟨fun s' n => (y.ring s' n).trans (x.ring s' n), fun r' n =>
    ⟨(y.mine r' n).1.trans (x.mine r' n).1, (y.mine r' n).2.trans (x.mine r' n).2⟩, y.hk.trans x.hk⟩
/-- Capsules were sent or keys were made in the run r. -/
structure Keyed (s : Seat L) (r : ℕ) (a b : Now E L kem.CT) : Prop where
  (trace : b.trace = a.trace) (reads : b.reads ⊆ a.reads) (sent : b.vault.sent = a.vault.sent) (within : Within s r a.vault b.vault)
  (held : (b.vault.ring s).held = (a.vault.ring s).held) (rid : (b.vault.ring s).rid = (a.vault.ring s).rid)
theorem Keyed.refl : Keyed s r a a := ⟨rfl, List.Subset.refl _, rfl, .same rfl, rfl, rfl⟩
theorem Keyed.step {b c : Now E L kem.CT} (x : Keyed s r a b) (t : c.trace = b.trace) (rd : c.reads ⊆ b.reads)
    (st : c.vault.sent = b.vault.sent) {g : Named L kem.CT} (e : c.vault.ring = update b.vault.ring s g)
    (m : ∀ r' ≠ r, g.sent r' = (b.vault.ring s).sent r' ∧ g.made r' = (b.vault.ring s).made r')
    (u : g.hk = (b.vault.ring s).hk ∧ g.held = (b.vault.ring s).held ∧ g.rid = (b.vault.ring s).rid) : Keyed s r a c := by
  have z : c.vault.ring s = g := by rw [e, update_self]
  exact ⟨t.trans x.trace, List.Subset.trans rd x.reads, st.trans x.sent, x.within.trans ⟨fun _ n => by rw [e, update_of_ne n], z ▸ m, z ▸ u.1⟩,
    (z ▸ u.2.1).trans x.held, (z ▸ u.2.2).trans x.rid⟩
theorem paths_sends {q : Request L} {me fresh tid} :
    Paths F C s (whenever (q.Keyed me) fun k => keys (.send r me fresh k tid (q.seat k))) a fun _ b => Keyed s r a b ∧
      (b.vault.ring s).made r = (a.vault.ring s).made r ∧
      ∀ k, q.Keyed me k → ∃ y ∈ (b.vault.ring s).sent r k, (y.2.1.isRight ↔ q.seat k ∉ C) :=
  (paths_whenever (fun n b => Keyed s r a b ∧ (b.vault.ring s).made r = (a.vault.ring s).made r ∧ ∀ k : Number, k.val < n →
      q.Keyed me k → ∃ y ∈ (b.vault.ring s).sent r k, (y.2.1.isRight ↔ q.seat k ∉ C)) (fun _ _ => True) (fun k b u i y c e => by
    obtain ⟨t, ⟨st, key, hid, ring⟩, rd⟩ := e
    refine ⟨⟨i.1.step t (fun x m => (rd x m).resolve_right id) st ring (fun r' n => ⟨put_run _ _ _ n, rfl⟩) ⟨rfl, rfl, rfl⟩,
      by rw [ring, update_self]; exact i.2.1, fun j lt kj => ?_⟩, trivial⟩
    rw [ring, update_self]
    by_cases e : j = k
    · subst e; exact ⟨_, put_same .., hid⟩
    · dsimp only; rw [put_ne _ _ _ e]; exact i.2.2 j (by have := Fin.val_ne_of_ne e; omega) kj)
    (fun k b u i => ⟨i.1, i.2.1, fun j lt kj => i.2.2 j (by
      have : j ≠ k := fun e => u (e ▸ kj)
      have := Fin.val_ne_of_ne this; omega) kj⟩) ⟨.refl, rfl, nofun⟩).mono fun _ _ e => ⟨e.1.1, e.1.2.1, fun k => e.1.2.2 k k.2⟩
theorem paths_links {q : Request L} {me tid} {caps : Number → Option kem.CT} (full : On (q.Keyed me) caps)
    (h : ∀ k, q.Keyed me k → ∃ y ∈ (a.vault.ring s).sent r k, (y.2.1.isRight ↔ q.seat k ∉ C)) :
    Paths F C s (each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r me k tid got)) a fun _ b => Keyed s r a b ∧
      ∀ k, (q.Keyed me k → (((b.vault.ring s).made r k).isRight ↔ q.seat k ∉ C)) ∧
        (¬ q.Keyed me k → (b.vault.ring s).made r k = (a.vault.ring s).made r k) :=
  (paths_each (fun n b => Keyed s r a b ∧ ∀ k : Number, (n ≤ k.val → (b.vault.ring s).sent r k = (a.vault.ring s).sent r k) ∧
      (k.val < n → q.Keyed me k → (((b.vault.ring s).made r k).isRight ↔ q.seat k ∉ C)) ∧
      (¬ q.Keyed me k → (b.vault.ring s).made r k = (a.vault.ring s).made r k)) (fun _ _ => True) (fun k b i => by
    cases c : caps k with
    | none =>
      have no : ¬ q.Keyed me k := fun m => by simpa [c] using (full k).2 m
      exact ⟨⟨i.1, fun j => ⟨fun le => (i.2 j).1 (by omega), fun lt kj => (i.2 j).2.1 (by
        have : j ≠ k := fun e => no (e ▸ kj)
        have := Fin.val_ne_of_ne this; omega) kj, (i.2 j).2.2⟩⟩, trivial⟩
    | some got =>
      have ok : q.Keyed me k := (full k).1 (by simp [c])
      obtain ⟨z, hz, hid⟩ := h k ok
      rw [← (i.2 k).1 le_rfl] at hz
      rintro y c ⟨t, ⟨st, ⟨e, -⟩ | ⟨z', hz', key, same, ring⟩⟩, rd⟩
      · exact absurd (e.symm.trans hz) nofun
      obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
      refine ⟨⟨i.1.step t (fun x m => (rd x m).resolve_right id) st ring
        (fun r' n => ⟨put_run _ _ _ n, put_run _ _ _ n⟩) ⟨rfl, rfl, rfl⟩, fun j => ?_⟩, trivial⟩
      rw [ring, update_self]
      dsimp only
      by_cases e : j = k
      · subst e
        exact ⟨fun le => by omega, fun _ _ => by rw [put_same, same ok.1.symm, hid], fun n => (n ok).elim⟩
      · rw [put_ne _ _ _ e, put_ne _ _ _ e]
        have := Fin.val_ne_of_ne e
        exact ⟨fun le => (i.2 j).1 (by omega), fun lt => (i.2 j).2.1 (by omega), (i.2 j).2.2⟩)
    ⟨.refl, fun _ => ⟨fun _ => rfl, nofun, fun _ => rfl⟩⟩).mono fun _ _ e =>
      ⟨e.1.1, fun k => ⟨(e.1.2 k).2.1 k.2, (e.1.2 k).2.2⟩⟩
end Graupel.Reshare.Runs
