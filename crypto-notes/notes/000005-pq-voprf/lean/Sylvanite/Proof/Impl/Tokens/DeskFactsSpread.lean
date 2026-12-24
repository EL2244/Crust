import Sylvanite.Proof.Impl.Tokens.DeskWf
/-!
The number of classes of client memories (`nows`, `rests`), and that the game `spread` always answers false when `P`
is at least 86400 (`spread_false`).
-/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind}

/-- Functions on the cells with values in `T`, and `z` from `n` on. -/
noncomputable def cellwise {α} [DecidableEq α] (n : ℕ) (T : Finset α) (z : α) : Finset (Fin 16 → α) :=
  Fintype.piFinset fun i => if i.val < n then T else {z}

theorem card_cellwise {α} [DecidableEq α] {n K : ℕ} {T : Finset α} (z : α) (a : T.card ≤ K) (b : 1 ≤ K) : (cellwise n T z).card ≤ K ^ n := by
  rw [cellwise, Fintype.card_piFinset]
  calc _ ≤ ∏ i : Fin 16, if i.val < n then K else 1 := Finset.prod_le_prod' fun i _ => by split <;> simp [a]
    _ = K ^ (Finset.univ.filter fun i : Fin 16 => i.val < n).card := by rw [Finset.prod_ite]; simp
    _ ≤ K ^ n := Nat.pow_le_pow_right b <| (Finset.card_le_card_of_injOn (t := Finset.range n) Fin.val
        (fun i m => by simpa using m) fun _ _ _ _ => Fin.ext).trans_eq (Finset.card_range n)

theorem mem_cellwise {α} [DecidableEq α] {n : ℕ} {T : Finset α} {z : α} {f} (a : ∀ i : Fin 16, i.val < n → f i ∈ T)
    (b : ∀ i : Fin 16, ¬ i.val < n → f i = z) : f ∈ cellwise n T z :=
  Fintype.mem_piFinset.2 fun i => by split; exacts [a i ‹_›, Finset.mem_singleton.2 (b i ‹_›)]

variable {n b t : ℕ} {m : Mem}

theorem Shape.zero (y : Shape D P n b t m) (β) {i : Fin 16} (e : ¬ i.val < n) : m.purse β i = 0 := by_contra fun q => e (y.cell β i q)
theorem Shape.untried (y : Shape D P n b t m) {i : Fin 16} (e : ¬ i.val < n) : m.tried i = false :=
  Bool.eq_false_iff.2 fun q => e (y.tried i q)

open _root_.Classical in
noncomputable def nows (n b q : ℕ) : Finset (Fin 16 → ℕ∞) := cellwise n ((Finset.range (min b q + 1)).image (↑)) 0

theorem card_nows (q : ℕ) : (nows n b q).card ≤ (min b q + 1) ^ n :=
  card_cellwise _ (Finset.card_image_le.trans_eq (Finset.card_range _)) (by omega)

theorem Shape.now (y : Shape D P n b t m) (q : ℕ) : m.now q ∈ nows n b q := by
  refine mem_cellwise (fun i _ => Finset.mem_image.2 ⟨min (m.purse false i).val q, ?_, ?_⟩) fun i e => by simp [Mem.now, y.zero _ e]
  · have := y.most false i; simp only [Finset.mem_range]; omega
  · simp only [Mem.now]; exact (Nat.mono_cast (α := ℕ∞)).map_min

/-- Not tried, tried in vain, filled. -/
def three (b : ℕ) : Finset (Bool × Fin 32) := {(false, 0), (true, 0), (true, .ofNat _ b)}

theorem calm (hP : 86400 ≤ P) (h : ¬ Turn D P t) : t + min D 3000 + 300 < (era P t + 1) * P := by
  simp only [Turn, not_or, not_lt, not_le] at h
  have q := Nat.div_add_mod t P
  rw [mul_comm] at q
  rw [wf_era_eq (e := t / P) (by omega) (by rw [add_mul]; omega), add_mul]; omega

theorem Shape.three (y : Shape D P n b t m) (w : t + min D 3000 + 300 < (era P t + 1) * P) :
    (fun i => (m.tried i, m.purse true i)) ∈ cellwise n (three b) (false, 0) := by
  refine mem_cellwise (fun i _ => ?_) fun i e => by rw [y.zero _ e, y.untried e]
  have := y.asked i
  rcases y.whole w i with e | e <;> cases r : m.tried i <;> simp_all [Desk.three]

noncomputable def rests (n b : ℕ) : Finset ((Fin 16 → Bool) × Bool × Fin 4202 × (Fin 16 → Fin 32)) :=
  (Finset.univ ×ˢ cellwise n (three b) (false, 0)).image fun x : Bool × _ => (fun i => (x.2 i).1, x.1, 0, fun i => (x.2 i).2)

theorem card_rests : (rests n b).card ≤ 2 * 3 ^ n := Finset.card_image_le.trans <| by
  rw [Finset.card_product]
  exact Nat.mul_le_mul (by simp) (card_cellwise _ Finset.card_le_three (by omega))

theorem Shape.rest (y : Shape D P n b t m) (w : t + min D 3000 + 300 < (era P t + 1) * P) (e : m.lease = 0) : m.rest ∈ rests n b :=
  Finset.mem_image.2 ⟨(m.kept, _), Finset.mem_product.2 ⟨Finset.mem_univ _, y.three w⟩, by simp [Mem.rest, e]⟩

variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} (Y : Simulation M G RG)

theorem wf_looks (ns : List ℕ) (s) : wrap (ideal F l D P k Y)
    (ns.mapM fun n => (call (RG := Query.Ans) (.look n) : Game M Λ (Option (accept.Config × Mem)))) s = pure (ns.map s.1.clients, s) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.mapM_cons, wrap_bind, wrap_call, ideal, pure_bind, ih]; rfl

theorem wrap_wf (hP : 86400 ≤ P) {α} (A : Game M Λ α) {s} (y : Wf D P k s.1) :
    Bis (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2 ∧ Wf D P k o.2.1) (wrap (ideal F l D P k Y) A s) (wrap (ideal F l D P k Y) A s) := by
  refine Bis.wrap (fun (s t : Ideal Λ × Y.σ) => s = t ∧ Wf D P k s.1) ?_ A ⟨rfl, y⟩
  rintro q ⟨s, σ⟩ _ ⟨rfl, y⟩
  simpa using (step_bis (F := F) (l := l) (D := D) (P := P) (k := k) (Y := Y) q s σ).bind (f := .pure) (g := .pure)
    (Ψ := fun o o' => o.1 = o'.1 ∧ o.2 = o'.2 ∧ Wf D P k o.2.1) fun _ _ e => .pure ⟨e.1 ▸ rfl, e.1 ▸ rfl, y.step hP e.2⟩

theorem spread_false (hP : 86400 ≤ P) (A : Game M Λ (List ℕ × ℕ)) :
    Y.play F l D P k (spread D P k A) = (fun _ => false) <$> Y.play F l D P k (spread D P k A) := by
  simp only [Simulation.play, spread, wrap_bind, map_bind]
  refine ((wrap_wf Y hP A (s := (_, Y.init)) .init).bind ?_).eq
  rintro ⟨⟨ns, q⟩, s, σ⟩ ⟨_, _⟩ ⟨rfl, rfl, y⟩
  have y := y.step hP (.ask (F := F) (.inl 0))
  simp only [wrap_call, ideal, pure_bind, wf_looks]
  refine .pure (@decide_eq_false _ (_) ?_)
  rintro ⟨c, ms, e, z⟩
  have sh : ∀ m ∈ ms, Shape D P c.cells.length (batch k c) (F.pass (.inl 0) s.now).1 m := fun m a => by
    obtain ⟨n, -, r⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := fun m => some (c, m)) a)
    exact y.shape n _ r
  rcases z with z | ⟨a, b, z⟩
  · refine z.not_ge ((Finset.card_le_card fun f r => ?_).trans (card_nows q))
    obtain ⟨m, r', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 r); exact (sh m r').now q
  · refine z.not_ge ((Finset.card_le_card fun f r => ?_).trans (card_rests (b := batch k c)))
    obtain ⟨m, r', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 r); exact (sh m r').rest (calm hP a) (b m r')

end Sylvanite.Tok.Desk
