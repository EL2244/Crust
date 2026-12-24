import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Quiet
import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # From the game over three parts to the game over the tables: the points that are dealt and gathered -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard.Deal
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message among prim less)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {i j : Party} {C B' : Finset Party}

/-! ## Loops and single calls -/
section
variable {Q α β σ τ : Type} {R : Q → Type} {H : Hosting R σ} {H' : Hosting R τ}
theorem seq_exact {Rel : α × σ → α × τ → Prop} {S : β × σ → β × τ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {s t}
    (c : Exact Rel (lawWith H p s) (lawWith H' p t))
    (k : ∀ x y, Rel x y → Exact S (lawWith H (f x.1) x.2) (lawWith H' (f y.1) y.2)) :
    Exact S (lawWith H (p >>= f) s) (lawWith H' (p >>= f) t) := by simpa only [add_zero] using seq_on c k
/-- A loop over the parties, with an invariant that counts the passes. -/
theorem each_count {n : ℕ} {f : Fin n → Prog Q R α} {Inv : ℕ → σ → τ → Prop}
    (step : ∀ (j : Fin n) s t, Inv j s t → Exact (fun r r' => r.1 = r'.1 ∧ Inv (j + 1) r.2 r'.2) (lawWith H (f j) s) (lawWith H' (f j) t))
    {s t} (first : Inv 0 s t) : Exact (fun r r' => r.1 = r'.1 ∧ Inv n r.2 r'.2) (lawWith H (each n f) s) (lawWith H' (each n f) t) := by
  induction n generalizing s t Inv with
  | zero => exact .pure ⟨rfl, first⟩
  | succ n ih =>
    rw [each_succ]
    refine seq_exact (step 0 s t first) fun x y ⟨c, m⟩ => ?_
    rw [← c]
    exact seq_exact (ih (f := fun j => f j.succ) (Inv := fun m => Inv (m + 1)) (fun j => step j.succ) m) fun u v ⟨c', m'⟩ =>
      .pure ⟨by rw [c'], m'⟩
theorem among_count [Zero α] {p : Party → Prop} {f : Party → Prog Q R α} {Inv : ℕ → σ → τ → Prop}
    (skip : ∀ (j : Party) s t, ¬ p j → Inv j s t → Inv (j + 1) s t)
    (step : ∀ (j : Party) s t, p j → Inv j s t → Exact (fun r r' => r.1 = r'.1 ∧ Inv (j + 1) r.2 r'.2) (lawWith H (f j) s) (lawWith H' (f j) t))
    {s t} (first : Inv 0 s t) : Exact (fun r r' => r.1 = r'.1 ∧ Inv 128 r.2 r'.2) (lawWith H (among p f) s) (lawWith H' (among p f) t) :=
  each_count (fun j s t m => by
    split_ifs with c
    exacts [step j s t c m, .pure ⟨rfl, skip j s t c m⟩]) first
end
/-- A cell on which the tables agree and that holds no tag. -/
def Free (N : ℕ) (h : Party) (k : Desk Λ) (B : Option (Finset Party)) (z : Secret Λ) : Prop :=
  ¬ Apart N h k B z ∧ ∀ n i j x d, z ≠ .inl (n, j, i, .tag x d)
theorem turned_off {O : Finset Party} {n : Λ.KeyName} {x} (l : i ∉ O) (l' : j ∉ O) :
    turned O ((n, min i j, max i j), x) = ((n, min i j, max i j), x) :=
  if_neg fun c => ((Plays.pair_mem i j).1 c).elim l l'
/-- The cell of a point from i to j is free, unless h deals it to a party that has not fallen. -/
theorem free_flow (O n) {u} (c : (∃ s d, u = .point s d) ∨ ∃ s d, u = .encrypt s d) (l : i ≠ h ∨ j ∈ k.fallen) :
    Free N h k B (.inl (turned O (n, i, j, u))) := by
  have inp := turned_snd O (n, i, j, u)
  generalize turned O (n, i, j, u) = z at inp
  obtain ⟨n', z⟩ := z
  obtain rfl : z = _ := inp
  refine ⟨?_, ?_⟩
  · rintro (⟨j', m, d⟩ | d | d)
    · rcases c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact l.elim (· d.1) fun l => m (d.2.1 ▸ l)
    · rcases c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact d
    · obtain ⟨_, d⟩ := keyed_use d
      rcases c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases d
  · rintro _ _ _ _ _ ⟨⟩; rcases c with ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
/-- A call that both stores pass to the real store, where the store of the layer notes the point f for party j. -/
theorem noted_on {z : Keygen.Links.Prim Λ} {V : Vault Λ} {x y} {S : Secret Λ → Prop} {f : z.Ans → Point}
    (l : laying N h C B' (.inr z) V.store = running N plain C (call (R := Asked Λ) (.inr z)) V.store)
    (r : guarded N h call C e P (.inr z) V = (fun r => (r.1, { r.2 with given := update V.given j (f r.1) })) <$>
      V.real N (call (R := Ask.Ans)) C (.inr z))
    (ins : Inside (V.store.2 (caller z)) S (Ring.answer N ∅ z V.store.1)) (keep : Leaves (·.2 = V.store.1) (Ring.answer N ∅ z V.store.1))
    (out : outs C V.store.2 z = V.store.2) (o : y.1 = x.1) (s : ∀ z, S z → x.2.2.1 z = y.2 (.inr z)) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ (∃ u, r'.2.1 = { V with given := update V.given j u }) ∧ Quiet S x r.2.2 y r'.2.2)
      (lawWith (storeL T N h e P a b C B') (prim z) (V.store, x)) (lawWith (storeR N h e P C) (prim z) (V, y)) := by
  refine call_on (z := .inr z) ?_
  rw [l, r, lawWith_map, ← PMF.map_id (lawWith _ (running ..) x)]
  refine Coupled.map ((real_same ins o s).imp fun u _ u' _ ⟨m₁, m₂, m₃, m₄⟩ => ?_)
  have st : u.1.2 = V.store := Prod.ext (m₄ _ keep).1 ((m₄ _ keep).2.trans out)
  exact ⟨m₁, st, ⟨f u'.1.1, by rw [m₂, st]⟩, m₃⟩
theorem midway_free {X n x x' y y' V} (c : Midway T N h F e P a b k B g i X n x V y) (q : Quiet (Free N h k B) x x' y y') :
    Midway T N h F e P a b k B g i X n x' V y' := c.quiet q (fun _ m => m.1) fun _ _ _ _ _ m => (m.2 _ _ _ _ _ rfl).elim
theorem peer_of_follows (m : j ∈ follows T N i) : Peer N i j := let c := (mem_filter.1 m).2; ⟨c.1, c.2.1⟩

/-! ## The sum of the points -/
theorem said_back {o} (w : Orderly N h k B o) {ι : ℕ} (l : 24 ≤ ι) (c : (k.said j ι).isSome) : (k.said j 24).isSome := by
  induction ι, l using Nat.le_induction with
  | base => exact c
  | succ ι l ih =>
    obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 c
    exact ih ((w.sent j _ y.1 y.2 c).back (by omega))
/-- A read of a cell that is set leaves the tables alone. -/
theorem read_set {x : Lower Λ} {z : Secret Λ} {u} (c : x.2.2.1 z = some u) (o) :
    pieces T N h e P a b (.inr (.inr ⟨z, o⟩)) x = .pure (u, x) := by
  rw [pieces_read]
  unfold Keygen.Links.Plant.planted
  simp only [c, PMF.pure_map]
/-- A real call that reads one cell that is set. -/
theorem real_set {z : Keygen.Links.Prim Λ} {w : Store Λ} {x : Lower Λ} {u inp} {f : Lines → z.Ans}
    (c : Ring.answer N ∅ z w.1 = (fun u => (f u, w.1)) <$> w.1.stream ∅ i j inp) (who : caller z = i) (out : outs C w.2 z = w.2)
    (set : x.2.2.1 (.inl (turned (w.2 i) ((w.1.names i j, min i j, max i j), inp))) = some u) :
    lawWith (pieces T N h e P a b) (running N plain C (call (R := Asked Λ) (.inr z)) w) x = .pure ((f u, w), x) := by
  rw [running_prim, c, who, out, Ring.stream, if_neg (notMem_empty _)]
  exact (congrArg (PMF.bind · _) (read_set set none)).trans (PMF.pure_bind ..)
theorem gathers : Gathers := by
  intro Λ T N h loads E F e P a b fit keep point k i B g n x V y p c heard r
  have me := c.order.me i
  have hi := mem_honest.1 c.mem
  let Inv (_ : ℕ) (s : Store Λ × Lower Λ) (t : Vault Λ × Tables Λ) : Prop := s.1 = k.vault.store ∧ t.1 = V ∧
    Midway T N h F e P a b k B g i (Tested k i) n s.2 V t.2 ∧ s.2.2.1.1 = x.2.1.1
  refine map_on ((among_count (Inv := Inv) (fun _ _ _ _ => id) ?_ ⟨rfl, rfl, c, rfl⟩).imp fun _ _ _ _ m => ⟨by rw [m.1], m.2⟩)
  rintro j ⟨w, x'⟩ ⟨V', y'⟩ ⟨lt, ne⟩ ⟨l₁, l₂, c', G⟩
  dsimp only at l₁ l₂ c' G
  subst w V'
  rw [me] at ne ⊢
  by_cases q : j = h
  · subst q
    have echo := heard.echo (.inl r) j (Plays.lead_honest fit c.order.safe) ne
    have now := c.order.now i (by omega)
    rw [r] at echo now
    have dealt : (k.seats i).dealt = (k.seats j).dealt :=
      ((c.order.sent _ _ _ _ now).dealt (by omega)).trans ((c.order.sent _ _ _ _ echo.1).dealt (by omega)).symm
    have did : k.dealt := c.order.dealt.2 (said_back c.order (ι := 28) (by omega) (by rw [echo.1]; rfl))
    have cell : x'.2.2.1 (.inl (dealCell T N j k i)) = some (dealValue T N j e k i) := by
      refine ((c'.cells.deals i hi.2).2 _ ?_).trans (if_pos ⟨did, ⟨hi.1, ne.symm⟩, rfl⟩)
      unfold dealCell; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    have off {u} : turned (k.vault.store.2 i) ((k.vault.store.1.names i j, min i j, max i j), u) =
        ((names k j i, min j i, max j i), u) := by
      rw [turned_off (fun m => hi.2 (c.order.out i m)) fun m => c.order.safe (c.order.out i m), echo.2.1, min_comm, max_comm]; rfl
    have given : V.given = k.vault.given := by rw [c.vault]
    rw [dealCell, ← dealt, dealValue] at cell
    by_cases m : i ∈ follows T N j
    · rw [if_pos m, if_pos m, ← off] at cell
      rw [if_pos m]
      refine call_on (z := .inr (.point i j false _)) ?_
      rw [show laying N j k.fallen _ (.inr (.point i j false _)) _ = running N plain _ (call _) _ from if_neg (by simp),
        real_set (f := (·.2.1)) rfl rfl rfl cell, guarded, if_pos ⟨rfl, by simp⟩]
      exact Coupled.pure ⟨by rw [point, given]; rfl, rfl, rfl, c', G⟩
    · rw [if_neg m, if_neg m, ← off] at cell
      rw [if_neg m]
      refine call_on (z := .inr (.decrypt i j _ _)) ?_
      rw [show laying N j k.fallen _ (.inr (.decrypt i j _ _)) _ = running N plain _ (call _) _ from rfl,
        real_set (f := (_ - ·.2.1)) rfl rfl rfl cell, guarded, if_pos rfl]
      exact Coupled.pure ⟨by rw [point, given]; dsimp only [Option.getD]; abel, rfl, rfl, c', G⟩
  rw [← c'.store]
  have fin {α : Type} {r : α × _} {r'} (m : Still (Free N h k B) V x' y' r r') : r.1 = r'.1 ∧ Inv (j + 1) r.2 r'.2 :=
    ⟨m.1, m.2.1.trans c'.store, m.2.2.1, midway_free c' m.2.2.2, m.2.2.2.left.trans G⟩
  split_ifs
  · refine (plain_on (z := .point i j false _) (if_neg (by simp)) ?_ (Inside.map (inside_stream _ _ _ _
      (free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inl q)))) (leaves_keep _) rfl c'.answers fun z m => c'.cells.same z m.1).imp fun _ _ _ _ => fin
    rw [guarded, if_neg fun m => q m.1, if_neg (by simp)]
    exact (congrArg (· <$> _) (funext fun _ => by rw [if_neg (by simp)]; rfl)).trans (id_map _)
  · exact (plain_on (z := .decrypt i j _ _) rfl (if_neg q) (Inside.map (inside_stream _ _ _ _
      (free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inl q)))) (leaves_keep _) rfl c'.answers fun z m => c'.cells.same z m.1).imp fun _ _ _ _ => fin
end Graupel.Adaptive.Keygen.Wire.Guard.Deal
