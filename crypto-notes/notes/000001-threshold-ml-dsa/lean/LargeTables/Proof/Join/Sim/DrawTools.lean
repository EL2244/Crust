import LargeTables.Proof.Wire.Fixed
import LargeTables.Proof.Join.Sim.Defs

/-! # Draws taken one at a time, and single turns of the game on messages -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Named Stock)
open MoulinTables (Name Item Shares Row)

/-! ## Mixing two draws -/
section Mix
variable {α β : Type}
/-- The value f of two independent draws has the law of one. -/
def Mixes (μ : PMF α) (f : α → α → α) : Prop := ∀ φ : α → ENNReal, mean μ (fun a => mean μ fun b => φ (f a b)) = mean μ φ
def both (μ : PMF α) (μ' : PMF β) : PMF (α × β) := μ.bind fun a => μ'.map (a, ·)
theorem mean_both (μ : PMF α) (μ' : PMF β) (φ : α × β → ENNReal) : mean (both μ μ') φ = mean μ fun a => mean μ' fun b => φ (a, b) := by
  simp only [both, mean_bind, mean_map]
theorem Mixes.left (μ : PMF α) : Mixes μ fun a _ => a := fun φ => by simp only [mean_const]
theorem Mixes.right (μ : PMF α) : Mixes μ fun _ b => b := fun φ => mean_const _ _
theorem Mixes.both {μ : PMF α} {μ' : PMF β} {f g} (h : Mixes μ f) (h' : Mixes μ' g) : Mixes (both μ μ') fun x y => (f x.1 y.1, g x.2 y.2) := fun φ => by
  simp only [mean_both]
  rw [← h fun a => mean μ' fun b => φ (a, b)]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun a' => h' fun b => φ (f a a', b))
theorem Mixes.each {n : ℕ} {μ : PMF α} {f} (h : Mixes μ f) (i : Fin n) : Mixes (each n fun _ => μ) fun x y => update y i (f (x i) (y i)) := fun φ => by
  have one (ψ : α → ENNReal) : mean (Common.each n fun _ => μ) (fun x => ψ (x i)) = mean μ ψ := by
    rw [mean_each_update _ i]; simp only [update_self, mean_const]
  rw [one fun a => mean (Common.each n fun _ => μ) fun y => φ (update y i (f a (y i))), mean_each_update _ i φ, ← h fun a => mean _ fun v => φ (update v i a)]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_each_update _ i]; simp only [update_self, update_idem]
theorem Mixes.law {μ : PMF α} {f} (h : Mixes μ f) : μ.bind (fun a => μ.map (f a)) = μ := ext_mean fun φ => by simp only [mean_bind, mean_map]; exact h φ
end Mix

/-- Steps that each read a part of their own of one draw. -/
theorem steps {Q D W T : Type} {R : Q → Type} (μ : PMF D) (run : T → W → Prog Q R W) (all : List T → W → Prog Q R W) (nil : ∀ w, all [] w = pure w)
    (cons : ∀ t l w, all (t :: l) w = run t w >>= all l) (eff : T → D → W → W) (mix : T → D → D → D) (Pre : List T → W → Prop)
    (one : ∀ t l w, Pre (t :: l) w → Paired (fun d w' => w' = eff t d w) (fun _ => False) (sample μ) (run t w) ∧ ∀ d, Pre l (eff t d w)) (L : List T)
    (own : ∀ t ∈ L, Mixes μ (mix t) ∧ ∀ d d', eff t (mix t d d') = eff t d) (apart : L.Pairwise fun t t' => ∀ d d', eff t' (mix t d d') = eff t' d') :
    ∀ w, Pre L w → Paired (fun d w' => w' = L.foldl (fun w t => eff t d w) w) (fun _ => False) (sample μ) (all L w) := by
  induction L with
  | nil =>
    intro w _
    rw [nil]
    refine Paired.same (y := sample (.pure w)) (Paired.sample (Coupled.of_forall μ fun b hb _ => by simpa using hb)) (.refl _) fun σ g s => ?_
    simp [lawWith_sample, PMF.pure_map]
  | cons t l ih =>
    intro w hw
    obtain ⟨ap, rest⟩ := List.pairwise_cons.1 apart
    have ot := own t List.mem_cons_self
    have e : (sample μ : Prog Q R D).Same (sample μ >>= fun d => mix t d <$> sample μ) := by
      conv => enter [1]; rw [← ot.1.law, ← bind_pure (sample _)]
      exact (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun d => (Prog.Same.sample_map _ _ _).trans (.of_eq (map_eq_pure_bind ..).symm))
    rw [cons]
    refine Paired.same ?_ e (.refl _)
    refine (one t l w hw).1.bind' fun d w' h => ?_
    subst h
    have := ih (fun t' h => own t' (List.mem_cons_of_mem _ h)) rest _ ((one t l w hw).2 d)
    rw [← id_map (all l _)]
    refine Paired.map (this.mono (fun d' w' h => .inl ?_) fun _ h => h)
    rw [id, h, List.foldl_cons, ot.2]
    generalize eff t d w = u
    clear this h ih rest apart own hw e
    induction l generalizing u with
    | nil => rfl
    | cons s l ih => rw [List.foldl_cons, List.foldl_cons, ap s List.mem_cons_self, ih fun a h => ap a (List.mem_cons_of_mem _ h)]

variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {j : p.Party} {w : Stock F.rings}
/-- The vault after the draw of an item. -/
def vaultLaw (V : Vault p) : Item → PMF (Vault p)
  | .attempt a => (both Row.three.table (unif (Vec 5 Fq))).map fun y => { V with nonces := update V.nonces a y.1, masks := update V.masks a y.2 }
  | .kit κ => Kit.law.map fun y => { V with kits := update V.kits κ y }
  | .coin n => (unif p.Toss).map fun y => { V with coins := update V.coins n y }
def afterMake (w : Stock F.rings) (z : Item) (V : Vault p) : Stock F.rings :=
  { w with desk := { w.desk with book := { w.desk.book with made := insert z w.desk.book.made } }, vault := V }
def afterHold (w : Stock F.rings) (j : p.Party) (z : Item) (u : p.Party → Mine F.rings → Mine F.rings) : Stock F.rings :=
  { w with
    wires := update w.wires z (some u)
    desk := { w.desk with
      book := w.desk.book.setMarks j (update (w.desk.book.mark j) z (some (fresh z))), mine := update w.desk.mine j (u j (w.desk.mine j)) } }
/-- One turn, for the stock alone. -/
def wiredOne (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (key : KeyOnly.Key) (x : Wire.Turn F.rings) (w : Stock F.rings) : O F (Stock F.rings) :=
  (·.2) <$> wiredO C C' N ν key x w
theorem wiredAll_cons (x l) : wiredAll C C' N ν key (x :: l) w = wiredOne C C' N ν key x w >>= wiredAll C C' N ν key l := by
  simp only [wiredAll, wiredOne, bind_map_left]
theorem make_old (hk : w.desk.book.key ≠ none) {z : Item} (h : z ∈ w.desk.book.made) : wiredOne C C' N ν key (.make z) w = pure w := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  cases z <;> simp [wiredOne, wiredO, Wire.turn, Stock.asks, Book.step, e, Wire.making, Book.act, h]
theorem make_new (hk : w.desk.book.key ≠ none) {z : Item} (h : z ∉ w.desk.book.made) :
    (wiredOne C C' N ν key (.make z) w).Same (afterMake w z <$> sample (vaultLaw w.vault z)) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  cases z <;> simp only [wiredOne, wiredO, Wire.turn, Stock.asks, Book.step, e, Wire.making, Book.act, h, if_false, serve_map, vault, serve_call, via_map,
    via_sample, Functor.map_map, vaultLaw] <;> intro σ g s <;> simp only [lawWith_map, lawWith_sample, PMF.map_comp] <;> refine ext_mean fun φ => ?_ <;>
    simp [Vault.answer, mean_map, mean_bind', mean_both, afterMake, e]
theorem hold_eq (hk : w.desk.book.key ≠ none) {y : Named F.rings} (h : Wire.Tested C w.desk.book w.shared (w.wires y.item = none) j y) :
    wiredOne C C' N ν key (.hold j y) w =
      (fun e => afterHold w j y.item ((w.wires y.item).getD (y.learn C' key.2 w.vault e))) <$> sample (unif (Named.Drawn F.rings)) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  have b : Wire.still C N w.desk.book (.hold j y.item) = w.desk.book.setMarks j (update (w.desk.book.mark j) y.item (some (fresh y.item))) := by
    have c : j ∉ C ∧ y.item ∈ w.desk.book.made ∧ w.desk.book.mark j y.item = none := ⟨h.1, h.2.2.1, h.2.2.2.1⟩
    simp only [Wire.still, Book.step, e, Book.act, if_pos c]
    cases y.item <;> rfl
  have ps : Wire.Passing C w.desk.book w.shared j y.fixed := ⟨h.1, h.2.1, y.fixed_item ▸ h.2.2.1, y.fixed_item ▸ h.2.2.2.1⟩
  have fx (e) : (w.wires y.item).getD (y.fixed.learn C' key.2 w.vault e) = (w.wires y.item).getD (y.learn C' key.2 w.vault e) := by
    cases z : w.wires y.item
    · rw [Named.fixed_same (h.2.2.2.2 z)]
    · rfl
  simp only [wiredOne, wiredO, Wire.turn, if_pos ps, Named.fixed_item, fx, b, via_bind, via_sample, via_pure, map_bind, map_pure, afterHold, map_eq_pure_bind, bind_assoc, pure_bind]

end LargeTables.Run.Sim
