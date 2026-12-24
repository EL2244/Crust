import RangeKeys.Witness.Fixed
import ShortLived.Proof.Ledger
/-! # The steps under fixed functions, and runs of one request over many parties -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function
variable {G : Setting} {Z α β ι : Type} {V : Z → Type}

theorem fixed_each {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind, h, PMF.pure_bind, fixed_bind, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_then {g : (z : Z) → V z} {p : Prog Z V α} {x : α} (h : fixed g p = .pure x) (f : α → Prog Z V β) :
    fixed g (p >>= f) = fixed g (f x) := by rw [fixed_bind, h, PMF.pure_bind]
variable (g : Oracles G) (A : Mat)
def coinsAt (e : Label G) : Coins G := g (.coins e)
def commitAt (e : Label G) (op : Op) : Dig × Cover G := g (.g e op)
def shareAt (κ : Fin G.U) (l : Party G) (π : Plan G) (w : Option ℕ) (i : Fin G.D) : Dealt :=
  if (π.place w i).1 ∈ G.C then 0 else (coinsAt g (κ, π.place w i)).share l
def sealedAt (e : Label G) : Dig × Cover G :=
  ((commitAt g e (coinsAt g e).op).1, content A e.2.2 (coinsAt g e).x + (commitAt g e (coinsAt g e).op).2)
/-- The answers to the needs of the steps. -/
def ans : (x : Need G) → x.Ans
  | .hash x => g (.h x) | .commit e op => commitAt g e op | .test e op => some (commitAt g e op)
  | .sealed e => sealedAt g A e | .points e => (coinsAt g e).share | .spare e l => ((coinsAt g e).share l, (coinsAt g e).x, (coinsAt g e).op)
  | .openings κ π w l => fun i => (shareAt g κ l π (w.map (·.1)) i).1
  | .response κ π v l c => ∑ i, (shareAt g κ l π (some v) i).2 + scale c (∑ i, (shareAt g κ l π none i).2)
theorem fixed_shares (κ l π w) : fixed g (shares κ l π w) = .pure (shareAt g κ l π w) :=
  fixed_each fun i => by unfold shareAt; split <;> rfl
theorem fixed_real (x : Need G) : fixed g (real A x) = .pure (ans g A x) := by
  cases x with
  | openings κ π w l => exact fixed_then (fixed_shares ..) _
  | response κ π v l c => exact (fixed_then (fixed_shares ..) _).trans (fixed_then (fixed_shares ..) _)
  | _ => rfl
variable {g} {a : Rho × Mat} {κ : Fin G.U}
/-- One turn passes. -/
def One (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (t : Turn G) (s s' : State G) : Prop :=
  t.1 ∉ G.C ∧ fixed (ans g a.2) (act s κ t.1 a t.2.1) = .pure (some t.2.2, s')
theorem Runs.append {x y s s' s''} (h : Runs g a κ x s s') (h' : Runs g a κ y s' s'') : Runs g a κ (x ++ y) s s'' := by
  induction h with
  | nil s => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')
theorem phase (f : ι → Turn G) (I : (ι → Prop) → State G → Prop) (ls : List ι) (nd : ls.Nodup)
    (step : ∀ done i s, i ∈ ls → ¬ done i → I done s → ∃ s', One g a κ (f i) s s' ∧ I (fun j => j = i ∨ done j) s')
    (done : ι → Prop) (hd : ∀ i ∈ ls, ¬ done i) (s : State G) (hs : I done s) :
    ∃ s', Runs g a κ (ls.map f) s s' ∧ I (fun j => j ∈ ls ∨ done j) s' := by
  induction ls generalizing done s with
  | nil => exact ⟨s, .nil s, by simpa using hs⟩
  | cons i ls ih =>
    obtain ⟨s₁, o, h1⟩ := step done i s List.mem_cons_self (hd i List.mem_cons_self) hs
    obtain ⟨hi, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨s₂, r, h2⟩ := ih nd' (fun d j s hj => step d j s (List.mem_cons_of_mem _ hj)) _
      (fun j hj => not_or.2 ⟨fun e : j = i => hi (e ▸ hj), hd j (List.mem_cons_of_mem _ hj)⟩) s₁ h1
    refine ⟨s₂, .cons o.1 ((fixed_via g (fixed_real g a.2) _).trans o.2) r, ?_⟩
    convert h2 using 2
    simp only [List.mem_cons]; tauto
/-- All honest parties have dealt and stand at `p`, and if `W` holds they have vouched for `m`. -/
structure Like (κ : Fin G.U) (m : Bytes) (p : Process G) (W : Prop) (s : State G) : Prop where
  proc : ∀ l ∉ G.C, s.proc κ l = p
  dealt : ∀ l ∉ G.C, s.dealt κ l
  vouched : W → ∀ l ∉ G.C, (l, m) ∈ s.vouched
theorem put_self {s : State G} {l p} (h : s.proc κ l = p) : s.proc = (s.put κ l p).proc := by
  subst h; simp [State.put]
theorem mem_hs {l : Party G} : l ∈ G.Cᶜ.toList ↔ l ∉ G.C := by rw [mem_toList, mem_compl]
/-- Each honest party in turn passes from `p` to `p'`. -/
theorem sweep {m : Bytes} {p p' : Process G} {W W' : Prop} (x : Party G → (x : Ask G) × x.Value)
    (step : ∀ l s, l ∉ G.C → s.proc κ l = p → (∀ j ∉ G.C, s.proc κ j = p ∨ s.proc κ j = p') → ∃ s',
      fixed (ans g a.2) (act s κ l a (x l).1) = .pure (some (x l).2, s') ∧ s'.proc = (s.put κ l p').proc ∧
      s'.dealt = s.dealt ∧ (∀ y ∈ s.vouched, y ∈ s'.vouched) ∧ (W' → W ∨ (l, m) ∈ s'.vouched))
    {s : State G} (hs : Like κ m p W s) :
    ∃ s', Runs g a κ (G.Cᶜ.toList.map fun l => ⟨l, x l⟩) s s' ∧ Like κ m p' W' s' := by
  obtain ⟨s', r, h1, h2, h3⟩ := phase (g := g) (a := a) (κ := κ) (fun l => ⟨l, x l⟩)
    (fun done s => (∀ l ∉ G.C, s.proc κ l = if done l then p' else p) ∧ (∀ l ∉ G.C, s.dealt κ l) ∧
      ∀ l ∉ G.C, W ∨ (W' ∧ done l) → (l, m) ∈ s.vouched) G.Cᶜ.toList (nodup_toList _)
    (fun done l s hl hd ⟨h1, h2, h3⟩ => by
      have hl := mem_hs.1 hl
      obtain ⟨s', e1, e2, e3, e4, e5⟩ := step l s hl (by rw [h1 l hl, if_neg hd]) fun j hj => by
        rw [h1 j hj]; split <;> simp
      refine ⟨s', ⟨hl, e1⟩, fun j hj => ?_, fun j hj => e3 ▸ h2 j hj, fun j hj hw => ?_⟩
      · rw [e2, put_proc, h1 j hj]; by_cases e : j = l <;> simp [e]
      · rcases hw with hw | ⟨hw, rfl | hw'⟩
        · exact e4 _ (h3 j hj (.inl hw))
        · exact (e5 hw).elim (fun h => e4 _ (h3 j hj (.inl h))) id
        · exact e4 _ (h3 j hj (.inr ⟨hw, hw'⟩)))
    (fun _ => False) (fun _ _ => id) s
    ⟨fun l hl => by simpa using hs.proc l hl, hs.dealt, fun l hl h => hs.vouched (by simpa using h) l hl⟩
  exact ⟨s', r, fun l hl => by rw [h1 l hl, if_pos (.inl (mem_hs.2 hl))], h2,
    fun hw l hl => h3 l hl (.inr ⟨hw, .inl (mem_hs.2 hl)⟩)⟩
theorem quorum_all {p : Party G → Prop} (h : ∀ j ∉ G.C, p j) : Quorum p := by
  have : G.Cᶜ ⊆ ({j | j ∉ G.C ∧ p j} : Finset (Party G)) := fun j hj => by
    simpa using ⟨mem_compl.1 hj, h j (mem_compl.1 hj)⟩
  have h1 := card_le_card this
  have h2 := card_le_univ G.C
  rw [card_compl, Fintype.card_fin] at h1
  rw [Fintype.card_fin] at h2
  unfold Quorum
  refine le_trans (b := G.N - #G.C + #G.C) (by omega) (Nat.add_le_add_right ?_ _)
  convert h1
/-- The true openings of honest lots pass, and give the sum of their pads. -/
theorem fixed_pads (π : Plan G) (w : Option ℕ)
    (h : ∀ i, π.deal.cm (π.place w i).1 (π.place w i).2 = (sealedAt g a.2 (κ, π.place w i)).1) :
    fixed (ans g a.2) (pads κ π w fun i => (coinsAt g (κ, π.place w i)).op) =
      .pure (some (∑ i, (commitAt g (κ, π.place w i) (coinsAt g (κ, π.place w i)).op).2)) := by
  refine (fixed_then (fixed_each (v := fun i => some (commitAt g (κ, π.place w i) (coinsAt g (κ, π.place w i)).op))
    fun _ => rfl) _).trans ?_
  rw [if_pos fun i => by rw [h i]; rfl]; rfl
/-- With one charged index `v`, the load is at most `v + 1` worst cases. -/
theorem load_le {p : Process G} {v u : ℕ} {o : Out} (hp : p.known = update (fun _ => none) v (some (sampleInBall o)))
    (hu : u ≤ v) (j : Fin 128) : p.load u j ≤ (v + 1) * worst := by
  have : p.load u j ≤ ∑ n ∈ range G.L, if n < v + 1 then worst else 0 := by
    refine sum_le_sum fun n _ => ?_
    rw [hp]
    by_cases e : n = v
    · subst e; simpa using (chargeBounds o j).2
    · rw [update_of_ne e]; show (if n < u then worst else 0) ≤ _; split_ifs <;> omega
  refine this.trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_card fun n hn => mem_range.2 (mem_filter.1 hn).2).trans_eq (card_range _))
end RangeKeys.Witness
