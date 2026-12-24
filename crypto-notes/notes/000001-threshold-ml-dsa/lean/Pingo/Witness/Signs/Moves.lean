import Pingo.Witness.Signs.Coordinator
import Pingo.Game.Honest.World

/-! # Pingo: moves of the two games at a fixed table -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Game.Engine

section General
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
/-- How the host `h` answers at the table `g`. -/
def hosted (g : (x : Q') → R' x) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : Honest.Rel Q R σ := fun x s r t => Can (fix g) (h x s) () (r, t) ()
theorem can_hosted {g : (x : Q') → R' x} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s t a} :
    Can (fix g) (p.serve h s) () (a, t) () ↔ Can (hosted g h) p s a t := by
  refine can_serve.trans ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨_, d, rfl⟩ := c.follow (H' := hosted g h) (S := fun y z => z = y.1) (u := s) (fun _ _ _ t _ e k => ⟨t.1, e ▸ k, rfl⟩) rfl
    exact d
  · obtain ⟨_, d, rfl⟩ := c.follow (H' := fun x (y : σ × Unit) r z => Can (fix g) (h x y.1) y.2 (r, z.1) z.2) (S := fun y z => z = (y, ()))
      (u := (s, ())) (fun _ _ _ t _ e k => ⟨(t, ()), e ▸ k, rfl⟩) rfl
    exact d
variable {H : Honest.Rel Q R σ} {H' : Honest.Rel Q' R' τ} {S : σ → τ → Prop}
/-- A program whose calls meet `P` is followed through `k`. -/
theorem follow_via {P : Q → Prop} {k : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x s r t u, P x → S s u → H x s r t → ∃ v, Can H' (k x) u r v ∧ S t v) {p : Prog Q R α} (o : Only P p) {s t a u}
    (c : Can H p s a t) (e : S s u) : ∃ v, Can H' (p.via k) u a v ∧ S t v := by
  induction p generalizing s u with
  | ret b => obtain ⟨rfl, rfl⟩ := can_pure.1 c; exact ⟨u, can_pure.2 ⟨rfl, rfl⟩, e⟩
  | draw μ f ih =>
    obtain ⟨b, hb, c⟩ := can_draw.1 c; obtain ⟨v, c, e⟩ := ih b (o b) c e; exact ⟨v, can_draw.2 ⟨b, hb, c⟩, e⟩
  | ask x f ih =>
    obtain ⟨r, w, c₁, c₂⟩ := (can_bind (p := call x) (f := f)).1 c
    obtain ⟨v, c₁, e⟩ := h _ _ _ _ _ o.1 e (can_call.1 c₁)
    obtain ⟨v', c₂, e⟩ := ih r (o.2 r) c₂ e
    exact ⟨v', can_bind.2 ⟨r, v, c₁, c₂⟩, e⟩
/-- A row of actions is followed by another row, one action at a time. -/
theorem follow_each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' β} {Pre : Fin n → σ → τ → Prop}
    {Post : Fin n → α → β → σ → τ → Prop} (h : ∀ i s u a t, S s u → Pre i s u → Can H (f i) s a t → ∃ b v, Can H' (f' i) u b v ∧ S t v ∧
      Post i a b t v ∧ ∀ j, j ≠ i → (Pre j s u → Pre j t v) ∧ ∀ a b, Post j a b s u → Post j a b t v)
    {s t a u} (c : Can H (each n f) s a t) (e : S s u) (pre : ∀ i, Pre i s u) :
    ∃ b v, Can H' (each n f') u b v ∧ S t v ∧ ∀ i, Post i (a i) (b i) t v := by
  induction n generalizing S s u with
  | zero => obtain ⟨-, rfl⟩ := can_pure.1 c; exact ⟨_, u, can_pure.2 ⟨rfl, rfl⟩, e, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a₀, s₁, c₀, c⟩ := can_bind.1 c
    obtain ⟨a', _, c, d⟩ := can_bind.1 c
    obtain ⟨rfl, rfl⟩ := can_pure.1 d
    obtain ⟨b₀, u₁, d₀, e₀, p₀, o⟩ := h 0 _ _ _ _ e (pre 0) c₀
    obtain ⟨b, v, d, e, p⟩ := ih (S := fun s u => S s u ∧ Post 0 a₀ b₀ s u) (Pre := fun i => Pre i.succ) (Post := fun i => Post i.succ)
      (fun i s u a t e p c => let ⟨b, v, x, y, z, w⟩ := h _ s u a t e.1 p c
        ⟨b, v, x, ⟨y, (w 0 (Fin.succ_ne_zero i).symm).2 _ _ e.2⟩, z, fun j q => w _ fun q' => q (Fin.succ_injective _ q')⟩)
      c ⟨e₀, p₀⟩ fun i => (o _ (Fin.succ_ne_zero i)).1 (pre _)
    exact ⟨_, v, can_bind.2 ⟨b₀, u₁, d₀, can_bind.2 ⟨b, v, d, can_pure.2 ⟨rfl, rfl⟩⟩⟩, e.1, fun i => Fin.cases e.2 p i⟩
theorem follow_every [Fintype ι] {f : ι → Prog Q R α} {f' : ι → Prog Q' R' β} {Pre : ι → σ → τ → Prop}
    {Post : ι → α → β → σ → τ → Prop} (h : ∀ i s u a t, S s u → Pre i s u → Can H (f i) s a t → ∃ b v, Can H' (f' i) u b v ∧ S t v ∧
      Post i a b t v ∧ ∀ j, j ≠ i → (Pre j s u → Pre j t v) ∧ ∀ a b, Post j a b s u → Post j a b t v)
    {s t a u} (c : Can H (every f) s a t) (e : S s u) (pre : ∀ i, Pre i s u) :
    ∃ b v, Can H' (every f') u b v ∧ S t v ∧ ∀ i, Post i (a i) (b i) t v := by
  obtain ⟨w, d, rfl⟩ := can_map.1 c
  obtain ⟨b, v, c, e, p⟩ := follow_each (f' := fun n => f' ((Fintype.equivFin ι).symm n)) (Pre := fun n => Pre ((Fintype.equivFin ι).symm n))
    (Post := fun n => Post ((Fintype.equivFin ι).symm n)) (fun i s u a t e p c => let ⟨b, v, x, y, z, w⟩ := h _ s u a t e p c
      ⟨b, v, x, y, z, fun j q => w _ fun q' => q ((Fintype.equivFin ι).symm.injective q')⟩) d e fun _ => pre _
  exact ⟨_, v, can_map.2 ⟨b, c, rfl⟩, e, fun i => by simpa using p (Fintype.equivFin ι i)⟩
end General

variable {Γ : Family} {κ : Arith Γ} {α : Type}
/-- How the game answers a move at the table `g`. -/
abbrev game {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (g : (z : O) → RO z) := hosted g (model S).answer
/-- The game lets a step run. -/
def Lets {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (c : Config S) (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ S.In) : Prop :=
  ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
theorem game_oracle {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {g c z r c'} : game S g (.oracle z) c r c' ↔ r = g z ∧ c' = c :=
  can_map.trans ⟨fun ⟨_, m, e⟩ => ⟨(Prod.mk.inj e).1.trans (can_call.1 m), (Prod.mk.inj e).2⟩, fun ⟨a, b⟩ => ⟨_, can_call.2 a, b ▸ rfl⟩⟩
theorem game_stop {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {g c i n x r c'} (h : ¬ Lets c i n x) :
    game S g (.step i n x) c r c' ↔ r = none ∧ c' = c := by
  rw [game, hosted, answer_step_stop _ _ _ _ _ fun k => h ⟨k.1, k.2.2⟩]
  exact can_pure.trans (by simp)
/-- A step with ideal coins. -/
theorem ideal_step {g c i n x r c'} (h : Lets c i n x) (k : game (scheme Γ) g (.step i n x) c r c') :
    ∃ o q z, Can (codeRel g c.log.Corrupt i) ((c.state i).step i n x) c.shared (o, q) z ∧ r = some (o, []) ∧ c' = c.next i n x (o, []) q z := by
  rw [game, hosted, answer_step_ok _ _ _ _ _ ⟨h.1, trivial, h.2⟩] at k
  obtain ⟨⟨⟨o, q⟩, z⟩, _, m, e⟩ := can_bind.1 k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 e).1
  obtain ⟨_, -, m⟩ := can_draw.1 m
  obtain ⟨⟨o, q⟩, m', e⟩ := can_map.1 (can_link m)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨o, _, z, m', rfl, rfl⟩
/-- The code of party `i` can return `a` at the table `g`, on the tapes and pages `z`. -/
def Returns (g : (z : κ.Ora) → κ.Ans z) (i : Party Γ) (z : Tapes Γ × κ.Pages) (p : κ.Code α) (a : α) : Prop :=
  (a, ()) ∈ (lawWith (at' g i z) p ()).support
theorem can_table {g : (z : κ.Ora) → κ.Ans z} {p : Prog κ.Ora κ.Ans α} {a} : Can (fix g) p () a () ↔ (a, ()) ∈ (lawWith (table g) p ()).support :=
  Iff.trans ⟨.mono fun _ _ _ _ e => by cases e; simp [table], .mono fun _ _ _ _ e => by simpa [table, fix] using e⟩ mem_lawWith.symm
/-- A step with the engine. -/
theorem whole_step {g c i n x r c'} (h : Lets c i n x) : game (whole κ) g (.step i n x) c r c' ↔
    ∃ o q, Returns g i c.shared ((c.state i).step i n x) (o, q) ∧ r = some (o, []) ∧ c' = c.next i n x (o, []) q c.shared := by
  rw [game, hosted, answer_step_ok _ _ _ _ _ ⟨h.1, trivial, h.2⟩]
  have k {a z} : Can (fix g) (runM (whole κ) c.log.Corrupt i n x (c.state i) c.shared) () (a, z) () ↔
      ∃ o q, Returns g i c.shared ((c.state i).step i n x) (o, q) ∧ a = ((o, []), q) ∧ z = c.shared := by
    refine (can_draw.trans ⟨fun ⟨_, _, k⟩ => k, fun k => ⟨(), (PMF.mem_support_pure_iff ..).2 rfl, k⟩⟩).trans ?_
    rw [can_table, at_link, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨fun ⟨⟨⟨o, q⟩, _⟩, m, e⟩ => by cases e; exact ⟨o, q, m, rfl, rfl⟩, fun ⟨o, q, m, a, b⟩ => ⟨_, m, by rw [a, b]; rfl⟩⟩
  refine can_bind.trans ⟨fun ⟨⟨a, z⟩, _, m, e⟩ => ?_, fun ⟨o, q, m, a, b⟩ => ⟨_, (), k.2 ⟨o, q, m, rfl, rfl⟩, can_pure.2 ⟨by rw [a, b], rfl⟩⟩⟩
  obtain ⟨o, q, m', rfl, rfl⟩ := k.1 m
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 e).1
  exact ⟨o, q, m', rfl, rfl⟩
end Pingo.Witness.Signs
