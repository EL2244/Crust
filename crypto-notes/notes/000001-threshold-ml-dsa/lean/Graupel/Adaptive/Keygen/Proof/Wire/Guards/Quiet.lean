import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Turn
/-! # From the game over three parts to the game over the tables: pads, tags and views under both stores -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message prim among)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {C B : Finset Party} {S : Secret Λ → Prop} {V : Vault Λ} {x : Lower Λ} {y : Tables Λ} {α : Type}

/-- The results are equal, the stores stay, and the tables gain equal values at cells of S. -/
def Still (S : Secret Λ → Prop) (V : Vault Λ) (x : Lower Λ) (y : Tables Λ) (r : α × Store Λ × Lower Λ) (r' : α × Vault Λ × Tables Λ) : Prop :=
  r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧ Quiet S x r.2.2 y r'.2.2
theorem call_on {z} {w} {Rel : Asked Λ z × Store Λ × Lower Λ → Asked Λ z × Vault Λ × Tables Λ → Prop} {ε}
    (c : Coupled (fun r r' => Rel (r.1.1, r.1.2, r.2) (r'.1.1, r'.1.2, r'.2)) 1 ε (lawWith (pieces T N h e P a b) (laying N h C B z w) x)
      (lawWith tables (guarded N h call C e P z V) y)) :
    Coupled Rel 1 ε (lawWith (storeL T N h e P a b C B) (call z) (w, x)) (lawWith (storeR N h e P C) (call z) (V, y)) := by
  rw [lawWith_call, lawWith_call]; exact c.map
/-- A call that both stores pass to the real store, and that keeps the keys. -/
theorem plain_on {z : Keygen.Links.Prim Λ} (l : laying N h C B (.inr z) V.store = running N plain C (call (R := Asked Λ) (.inr z)) V.store)
    (r : guarded N h call C e P (.inr z) V = V.real N (call (R := Ask.Ans)) C (.inr z))
    (i : Inside (V.store.2 (caller z)) S (Ring.answer N ∅ z V.store.1)) (keep : Leaves (·.2 = V.store.1) (Ring.answer N ∅ z V.store.1))
    (out : outs C V.store.2 z = V.store.2) (o : y.1 = x.1) (s : ∀ z, S z → x.2.2.1 z = y.2 (.inr z)) :
    Exact (Still S V x y) (lawWith (storeL T N h e P a b C B) (prim z) (V.store, x)) (lawWith (storeR N h e P C) (prim z) (V, y)) := by
  refine call_on (z := .inr z) ?_
  rw [l, r]
  refine (real_same i o s).imp fun r _ r' _ ⟨c, c', q, p⟩ => ?_
  have w : r.1.2 = V.store := Prod.ext (p _ keep).1 ((p _ keep).2.trans out)
  exact ⟨c, w, by rw [c', w], q⟩
/-- A loop over the parties. -/
theorem among_on {β : Type} [Zero β] {p : Party → Prop} {f : Party → Steps Λ β} (o : y.1 = x.1) (s : ∀ z, S z → x.2.2.1 z = y.2 (.inr z))
    (step : ∀ j x y, p j → y.1 = x.1 → (∀ z, S z → x.2.2.1 z = y.2 (.inr z)) → Exact (Still S V x y)
      (lawWith (storeL T N h e P a b C B) (f j) (V.store, x)) (lawWith (storeR N h e P C) (f j) (V, y))) :
    Exact (Still S V x y) (lawWith (storeL T N h e P a b C B) (among p f) (V.store, x)) (lawWith (storeR N h e P C) (among p f) (V, y)) := by
  have := each_on (H := storeL T N h e P a b C B) (H' := storeR N h e P C) (ε := 0) (f := fun j => if p j then f j else pure 0)
    (f' := fun j => if p j then f j else pure 0) (Post := fun _ _ _ => True)
    (Le := fun u v => u = v ∨ v.1.1 = u.1.1 ∧ v.2.1 = u.2.1 ∧ Quiet S u.1.2 v.1.2 u.2.2 v.2.2)
    (Pre := fun _ u => u.1.1 = V.store ∧ u.2.1 = V ∧ u.2.2.1 = u.1.2.1 ∧ ∀ z, S z → u.1.2.2.2.1 z = u.2.2.2 (.inr z))
    (fun _ => .inl rfl) ?_ (fun _ _ _ _ _ _ => trivial) ?_ (s := ((V.store, x), V, y)) fun _ => ⟨rfl, rfl, o, s⟩
  · rw [mul_zero] at this
    refine this.mono (fun r r' ⟨c, l, _⟩ => ?_) le_rfl le_rfl
    rcases l with l | ⟨l₁, l₂, q⟩
    · obtain ⟨l₁, l₂⟩ := Prod.ext_iff.1 l
      dsimp only at l₁ l₂
      exact ⟨c, by rw [← l₁], by rw [← l₂], by rw [← l₁, ← l₂]; exact .refl o⟩
    · exact ⟨c, l₁, l₂, q⟩
  · rintro u v w (rfl | ⟨a₁, a₂, q⟩) (rfl | ⟨b₁, b₂, q'⟩)
    exacts [.inl rfl, .inr ⟨b₁, b₂, q'⟩, .inr ⟨a₁, a₂, q⟩, .inr ⟨b₁.trans a₁, b₂.trans a₂, q.trans q'⟩]
  · rintro j ⟨⟨w, x⟩, V', y⟩ ⟨l₁, l₂, o, s⟩
    dsimp only at l₁ l₂ o s
    subst l₁ l₂
    split_ifs with m
    · exact (step j x y m o s).imp fun r _ r' _ ⟨c, l₁, l₂, q⟩ => ⟨c, .inr ⟨l₁, l₂, q⟩, trivial, fun _ _ _ =>
        ⟨l₁, l₂, q.gains.answers.1, fun z m => q.gains.same (s z m)⟩⟩
    · exact Coupled.pure ⟨rfl, .inl rfl, trivial, fun _ _ => id⟩
/-- The cells of pads. -/
def Padding : Secret Λ → Prop | .inl (_, _, _, .pad ..) => True | _ => False
/-- The cells of the tags that party i makes on the value z and the history d. -/
def Tagging (V : Vault Λ) (i : Party) (z : Echoed) (d : Λ.Hist) (c : Secret Λ) : Prop :=
  ∃ j, j ≠ i ∧ c = .inl (turned (V.store.2 i) ((V.store.1.names i j, min i j, max i j), i, j, .tag z d))
theorem leaves_keep {β : Type} {p : Keygen.Links.Base Λ β} {f : β → α} (w : Ring Λ) : Leaves (·.2 = w) ((fun u => (f u, w)) <$> p) :=
  Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ => rfl
theorem pad_on (keep : P.keep) (i ι d u) (o : y.1 = x.1) (s : ∀ z, Padding z → x.2.2.1 z = y.2 (.inr z)) :
    Exact (Still Padding V x y) (lawWith (storeL T N h e P a b C B) (prim (.pad i ι d u)) (V.store, x))
      (lawWith (storeR N h e P C) (prim (.pad i ι d u)) (V, y)) :=
  plain_on rfl (by rw [guarded, if_neg fun c => c.2 keep]) (.map (inside_share _ _ _ _ fun _ _ _ => trivial)) (leaves_keep _) rfl o s
theorem tags_on (s : Seat Λ) (z) (o : y.1 = x.1) (q : ∀ c, Tagging V s.me z s.hist c → x.2.2.1 c = y.2 (.inr c)) :
    Exact (Still (Tagging V s.me z s.hist) V x y) (lawWith (storeL T N h e P a b C B) (s.tagsTo N z) (V.store, x))
      (lawWith (storeR N h e P C) (s.tagsTo N z) (V, y)) :=
  among_on o q fun j _ _ m o q => plain_on (z := .tag s.me j z s.hist) rfl rfl (.map (inside_stream _ _ _ _ ⟨j, m.2, rfl⟩)) (leaves_keep _) rfl o q
/-- Code on views reads the same oracles in both games. -/
theorem take_on {p : Keygen.Whole.Code α} (plain : Keygen.Whole.Order.Plain p) (o : y.1 = x.1) :
    Exact (fun r r' => Still S V x y r r' ∧ Keygen.Whole.Reads (part r.2.2.1) p r.1)
      (lawWith (storeL T N h e P a b C B) (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) (V.store, x))
      (lawWith (storeR N h e P C) (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) (V, y)) := by
  induction p generalizing x y with
  | ret u => exact .pure ⟨⟨rfl, rfl, rfl, .refl o⟩, rfl⟩
  | draw l k ih => exact plain.elim
  | ask z k ih =>
    have one : Exact (fun r r' => Still S V x y r r' ∧ part r.2.2.1 z = some r.1) (storeL T N h e P a b C B (.inl z) (V.store, x))
        (storeR N h e P C (.inl z) (V, y)) := by
      have go (z' : Ask) (f : z'.Ans → Asked Λ (.inl z)) (l : laying N h C B (.inl z) V.store = (fun u => (f u, V.store)) <$> call (Sum.inl z'))
          (r : guarded N h call C e P (.inl z) V = (fun u => (f u, V)) <$> call (R := Two Ask.Ans (Note.Ans Λ)) (Sum.inl z'))
          (m : ∀ (t : Answers) u, t z' = some u → part t z = some (f u)) :
          Exact (fun r r' => Still S V x y r r' ∧ part r.2.2.1 z = some r.1) (storeL T N h e P a b C B (.inl z) (V.store, x))
            (storeR N h e P C (.inl z) (V, y)) := by
        refine Coupled.map ?_
        rw [l, r]
        refine map_on ?_
        rw [lawWith_call, lawWith_call]
        exact (ask_same z' o).imp fun _ _ _ _ u => ⟨⟨congrArg f u.1, rfl, rfl, u.2.1⟩, m _ _ u.2.2⟩
      rcases z with z | z
      exacts [go (.inl (.inl z)) id rfl rfl fun _ _ => id, go (.inr z) id rfl rfl fun _ _ => id]
    refine one.bind fun r _ r' _ ⟨⟨c, l₁, l₂, q⟩, m⟩ => ?_
    obtain ⟨u, w, x'⟩ := r; obtain ⟨u', V', y'⟩ := r'
    dsimp only at c l₁ l₂ q m ⊢
    subst c l₁ l₂
    exact (ih u (plain u) q.gains.answers.1).imp fun r _ r' _ ⟨⟨c, l₁, l₂, q'⟩, m'⟩ =>
      ⟨⟨c, l₁, l₂, q.trans q'⟩, u, One.Grows.part q'.gains.answers.2 _ _ m, m'⟩

/-! ## These cells are not apart -/
variable {k : Desk Λ} {B' : Option (Finset Party)}
theorem turned_snd (O : Finset Party) (z : Λ.Paired Λ.Name Λ.Hist) : (turned O z).2 = z.2 := by unfold turned; split_ifs <;> rfl
theorem keyed_use {z} (m : Keyed N k B' z) : ∃ s, z.2.2.2 = .stored s := by
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m
  exact ⟨_, by rw [Vault.cell, turned_snd]⟩
theorem padding_free {z : Secret Λ} (m : Padding z) : ¬ Apart N h k B' z := by
  rcases z with ⟨n, i, j, _ | _ | _ | _ | _⟩ | z <;> try exact m.elim
  rintro (⟨_, -, c⟩ | c | c)
  exacts [c, c, by obtain ⟨_, c⟩ := keyed_use c; cases c]
theorem tag_free {n i j z d} : ¬ Apart N h k B' (.inl (n, i, j, .tag z d)) := by
  rintro (⟨_, -, c⟩ | c | c)
  exacts [c, c, by obtain ⟨_, c⟩ := keyed_use c; cases c]
theorem tagging_free {i z d c} (m : Tagging V i z d c) : ¬ Apart N h k B' c := by
  obtain ⟨j, -, rfl⟩ := m
  unfold turned; split_ifs <;> exact tag_free
/-- A new tag between two parties, at the cell with the lesser party first, is under the name that its sender holds. -/
theorem Tagging.name {i z d n j j' z' d'} (m : Tagging V i z d (.inl ((n, min j j', max j j'), j', j, .tag z' d'))) :
    j' = i ∧ n = V.store.1.names j' j ∧ z' = z ∧ d' = d := by
  obtain ⟨u, -, c⟩ := m
  unfold turned at c
  split_ifs at c <;> simp only [Sum.inl.injEq, Prod.mk.injEq, Keygen.Links.Use.tag.injEq] at c <;>
    obtain ⟨⟨a₁, -⟩, rfl, rfl, a₂⟩ := c <;> exact ⟨rfl, a₁, a₂⟩

/-! ## The guard -/
/-- Before round 31, passed tests give the guard. -/
theorem Heard.sound {i p sealed tags s G V'} (m : Heard N k i (Part.cut N p) V G) (w : V'.store.1.names = k.vault.store.1.names)
    (last : (k.seats i).round = 31 → (∀ d ∈ k.handle, s.group = d) ∧ ∀ j, Peer N h j →
      (partialInv MoulinUnaided.shareBits (((k.seats i).vows j).2 - (V'.opened j).2)).getD 0 = k.commits j) :
    k.Sound N h i (.reply p sealed tags) s V' := by
  refine ⟨fun r j hj n => ?_, last⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := m.echo r j hj n
  refine ⟨a₁, by rw [w]; exact a₂, ?_⟩
  have lt := (mem_honest.1 hj).1
  cases p <;> try trivial
  exacts [(if_pos lt).symm.trans (a₃ _ rfl), (if_pos lt).symm.trans (a₄ _ rfl)]
end Graupel.Adaptive.Keygen.Wire.Guard
