import MoulinTables.Proof.Engine.Relation
import MoulinTables.Proof.Wire.Ends.Keeps
import MoulinTables.Proof.Wire.Locks.Views
import MoulinTables.Proof.Wire.Sums

/-! # A message on own points is the message on named points and values -/
noncomputable section
namespace MoulinTables.Run.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores (Chal)

section Laws
variable {Q σ β : Type} {Y : Q → Type}
theorem law_each {H : (x : Q) → σ → PMF (Y x × σ)} {n : ℕ} {f : Fin n → Prog Q Y β} {v : Fin n → β} {s : σ}
    (h : ∀ i, lawWith H (f i) s = .pure (v i, s)) : lawWith H (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)
theorem fixed_each {G : (x : Q) → Y x} {n : ℕ} {f : Fin n → Prog Q Y β} {v : Fin n → β} (h : ∀ i, fixed G (f i) = .pure (v i)) :
    fixed G (each n f) = .pure v := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, fixed_bind, h, PMF.pure_bind, fixed_bind, ih fun i => h i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_serve {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (Y x × σ)) (p : Prog Q Y β) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => rw [Prog.serve, ← bind_eq, fixed_bind, lawWith]; simp only [ih]
end Laws

variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (T : (z : Table R) → z.Val)
/-- The hidden keys that a label reads. -/
def secrets : Label p → Wire.Secrets R
  | .step v => (T (.coinKeys v.list.coin), fun i => T (.kitKeys (position v i).kit))
  | _ => 0
/-- The locked points and the streams, from the points of responses, the accept seeds and the chains. -/
def coversOf (j : p.Party) (z : View p → Fin 16 → Vec 5 Fq) (k : View p → Fin 16 → R.K) (c : View p → Fin 16 → Chain R) :
    (l : Label p) → l.Msg R × (Fin 16 → Vec 5 Fq)
  | .step v => let b (i : Fin 16) : (p.Party → R.K) × Vec 5 Fq := if Released v i then T (.hash (.body v i j (c v i))) else 0
    (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (b i).1),
      (fun i : Fin 16 => if Released v i then z v i + T (.hash (.lock v i j (k v i))) else 0) + fun i => (b i).2)
  | _ => 0
def padded (j : p.Party) (l : Label p) (t : Finset p.Party → l.Msg R) : l.Msg R :=
  l.gather j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i (T (.pads l) s(j, i))

theorem law_send {Q σ : Type} {Y : Q → Type} {H : (x : Q ⊕ Table R) → σ → PMF (Two Y Table.Val x × σ)}
    (hH : ∀ z s, H (.inr z) s = .pure (T z, s)) (m : Mine R) (j chals A y l) (s : σ) :
    lawWith H (m.send C j chals A y l) s = .pure ((padded C T j l (m.term j chals A y l), 0) +
      coversOf T j (fun v i => m.response j chals v i) (fun v i => m.accept (position v i).kit) (fun v i => m.chain j v i) l, s) := by
  have lk (z : Table R) (s : σ) : lawWith H (look z) s = .pure (T z, s) := by rw [Wire.look, lawWith_call, hH]
  rw [Mine.send, lawWith_seq, lk, PMF.pure_bind, lawWith_seq]
  have c : lawWith H (m.covers j chals l) s = .pure (coversOf T j (fun v i => m.response j chals v i)
      (fun v i => m.accept (position v i).kit) (fun v i => m.chain j v i) l, s) := by
    cases l with
    | step v =>
      rw [Mine.covers, lawWith_seq, law_each (v := fun i : Fin 16 => if Released v i then
        m.response j chals v i + T (.hash (.lock v i j (m.accept (position v i).kit))) else 0) fun i => ?_, PMF.pure_bind, lawWith_seq,
        law_each (v := fun i : Fin 16 => if Released v i then T (.hash (.body v i j (m.chain j v i))) else 0) fun i => ?_, PMF.pure_bind]
      · rfl
      · split_ifs; exacts [lk _ _, rfl]
      · split_ifs
        · rw [lawWith_map, lk, PMF.pure_map]
        · rfl
    | _ => rfl
  rw [c, PMF.pure_bind]; rfl

theorem fixed_send {G : (x : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val x} (hG : ∀ z, G (.inr z) = T z) (σ : Setting R) (o y j l) :
    fixed G (Wire.send C C' σ o y j l) = .pure ((padded C T j l (term C' σ o y (secrets T l) j l), 0) +
      coversOf T j (fun v i => σ.response C' v o i j) (fun v i => (σ.kit v i).accept C' ((secrets T l).2 i) j)
        (fun v i => σ.chain C' v (secrets T l) i j) l) := by
  have lk (z : Table R) : fixed G (look z) = .pure (T z) := by rw [Wire.look, fixed_call, hG]
  have s : fixed G (secretsOf l) = .pure (secrets T l) := by
    cases l with
    | step v => rw [secretsOf, fixed_bind, lk, PMF.pure_bind, fixed_bind, fixed_each (v := fun i : Fin 16 => (T (.kitKeys (position v i).kit) : KitKeys R)) fun i => lk _, PMF.pure_bind]; rfl
    | _ => rfl
  rw [Wire.send, fixed_bind, s, PMF.pure_bind, fixed_bind, lk, PMF.pure_bind]
  cases l with
  | step v =>
    rw [fixed_bind, locked, fixed_each (v := fun i : Fin 16 => if Released v i then σ.response C' v o i j +
        T (.hash (.lock v i j ((σ.kit v i).accept C' ((secrets T (.step v)).2 i) j))) else 0) fun i => ?_, PMF.pure_bind, fixed_bind, streams,
      fixed_map, fixed_each (v := fun i : Fin 16 => if Released v i then T (.hash (.body v i j (σ.chain C' v (secrets T (.step v)) i j))) else 0)
        fun i => ?_, PMF.pure_map, PMF.pure_bind, fixed_pure]
    · refine congrArg PMF.pure (Prod.ext rfl ?_)
      simp only [coversOf, Prod.snd_add, zero_add]
    · split_ifs; exacts [lk _, rfl]
    · split_ifs
      · rw [fixed_map, lk, PMF.pure_map]
      · rfl
  | _ => simp only [locked, streams, fixed_bind, fixed_pure, PMF.pure_bind]; rfl

theorem starts_lt (s : ℕ) (l : List ℕ) : ∀ n ∈ starts s l, n < s + l.sum := by
  induction l generalizing s with
  | nil => simp [starts]
  | cons a l ih =>
    intro n h
    rw [starts, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h | h
    · split_ifs at h with e
      · simp at h
      · rw [List.mem_singleton.1 h]; omega
    · have := ih _ n h; omega

section Match
variable {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (g : (z : Z F C C') → ZV F C C' z)
/-- The tables among the fixed oracles. -/
abbrev tab (z : Table F.R) : z.Val := g (.inr z)
variable (key : Key) (V : Vault p) (m : Mine F.R) (j : p.Party) (σ : Setting F.R)
/-- The party holds the points of the key. -/
def Keyed : Prop := (∀ t l, m.s₁ t l = F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) (σ.key.s₁ t · l) j) ∧
  ∀ i, m.gram i = F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) (σ.key.gram i) j
/-- The party holds the items that the label reads. -/
def Reads : Label p → Prop
  | .commit a => Matches g m j (σ.named (.attempt a)) V (.attempt a)
  | .list l => Matches g m j (σ.named (.coin l.coin)) V (.coin l.coin)
  | .step v => Matches g m j (σ.coin v) V (.coin v.list.coin) ∧ (v.steps.map (·.2)).sum ≤ 16 ∧ ∀ i < (v.steps.map (·.2)).sum,
      Matches g m j (σ.attempt v i) V (.attempt (position v i).attempt) ∧ Matches g m j (σ.kit v i) V (.kit (position v i).kit)
variable {g key V m j σ}
theorem masked_eq (k : Keyed (C' := C') key m j σ) {v : View p} {i} (a : Matches g m j (σ.attempt v i) V (.attempt (position v i).attempt))
    (b : Matches g m j (σ.kit v i) V (.kit (position v i).kit)) : m.masked σ.chals v i = σ.masked C'.1 v (values key V) i j := by
  simp only [Mine.masked, Setting.masked, Wire.masked, values, k.2, a.2.2.2.2.2.1, b.2.1]
theorem response_eq (k : Keyed (C' := C') key m j σ) {v : View p} {i} (a : Matches g m j (σ.attempt v i) V (.attempt (position v i).attempt)) :
    m.response j σ.chals v i = σ.response C'.1 v (values key V) i j := by
  funext t
  simp only [Mine.response, Setting.response, Wire.response, values]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l h => ?_)
  rw [a.2.2.2.2.1 l s (mem_filter.1 h).2.2, show m.s₁ s = _ from funext (k.1 s)]; rfl
theorem value_eq (k : Keyed (C' := C') key m j σ) (y : Pair) (l : Label p) (r : Reads g V m j σ l) :
    (padded C (tab g) j l (m.term j σ.chals σ.A y l), 0) +
      coversOf (tab g) j (fun v i => m.response j σ.chals v i) (fun v i => m.accept (position v i).kit) (fun v i => m.chain j v i) l =
    (padded C (tab g) j l (term C'.1 σ (values key V) y (secrets (tab g) l) j l), 0) +
      coversOf (tab g) j (fun v i => σ.response C'.1 v (values key V) i j) (fun v i => (σ.kit v i).accept C'.1 ((secrets (tab g) l).2 i) j)
        (fun v i => σ.chain C'.1 v (secrets (tab g) l) i j) l := by
  cases l with
  | commit a => simp only [padded, Mine.term, term, values, r.2.2.2.1]; rfl
  | list l => simp only [padded, Mine.term, term, values, r.1]; rfl
  | step v =>
    obtain ⟨c, n, h⟩ := r
    have d : done v ≤ (v.steps.map (·.2)).sum := Sums.done_le v
    have sd : sent v ≤ done v := Locks.sent_le_done v
    have ix (i : ℕ) (e : i < done v) : ((Fin.ofNat 16 i : Fin 16) : ℕ) = i := Nat.mod_eq_of_lt (by omega)
    have kx (x : ℕ) (e : x < done v) : (secrets (tab g) (.step v)).2 (Fin.ofNat 16 x) = (g (.inr (.kitKeys (position v x).kit)) : KitKeys F.R) :=
      congrArg (fun n => (tab g (.kitKeys (position v n).kit) : KitKeys F.R)) (ix x e)
    have ch (i : Fin 16) (e : Released v i) : m.chain j v i = σ.chain C'.1 v (secrets (tab g) (.step v)) i j := by
      have lt := e.2
      refine Prod.ext c.2.2 (Prod.ext ?_ ?_)
      · simp only [Mine.chain, Setting.chain]
        split_ifs
        · refine List.map_congr_left fun x hx => ?_
          have := starts_lt _ _ x hx
          have lx : x < done v := by simpa [done] using this
          rw [(h x (by omega)).2.2.2.2.2.2.2, kx x lx]
        · rfl
      · simp only [Mine.chain, Setting.chain]
        refine List.map_congr_left fun x hx => ?_
        have lx : x < done v := (List.mem_range.1 hx).trans lt
        rw [(h x (by omega)).2.2.2.2.2.2.1, kx x lx]
    refine congrArg₂ (· + ·) (congrArg (·, 0) ?_) ?_
    · skip
      simp only [padded, Label.gather]
      refine Prod.ext (funext fun o => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl) (Prod.ext (funext fun i => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl)
        (Prod.ext (funext fun o => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl) (funext fun i => funext fun o => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl)))
      · simp only [Prod.fst_add, Pi.add_apply, Mine.term, term, values, c.1, c.2.1, secrets]
      · have a := h i e.2
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Mine.term, term, masked_eq k a.1 a.2]
      · have a := h (sent v) (by omega)
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Mine.term, term, a.2.2.2.2.2.1, kx _ e.1]
        congr 3
        refine sum_congr rfl fun i hi => ?_
        have b := h i ((mem_filter.1 hi).2.2.trans_le d)
        rw [masked_eq k b.1 b.2, b.2.2.2.2.2.1]; rfl
      · have a := h i (e.1.2.trans_le d)
        simp only [Prod.snd_add, Pi.add_apply, Mine.term, term, values, a.2.1, a.2.2.2.1, a.2.2.2.2.1, secrets]
    · simp only [coversOf]
      have e₁ (i : Fin 16) : (if Released v i then tab g (.hash (.body v i j (m.chain j v i))) else (0 : (p.Party → F.R.K) × Vec 5 Fq)) =
          if Released v i then tab g (.hash (.body v i j (σ.chain C'.1 v (secrets (tab g) (.step v)) i j))) else 0 := by
        split_ifs with e; exacts [by rw [ch i e], rfl]
      simp only [e₁]
      refine congrArg (_, ·) (congrArg (· + _) (funext fun i => ?_))
      split_ifs with e
      · have a := h i (e.2.trans_le d)
        rw [response_eq k a.1, Mine.accept, a.2.2.2.2.2.2.1]; rfl
      · rfl
theorem noise_eq {a : Name} {n : Named F.R} (h : Matches g m j n V (.attempt a)) : m.noise j a = n.noise C'.1 a (V.nonces a).x j := by
  obtain ⟨s, a₁, a₂, -, -, -, m₁, m₂⟩ := h
  simp only [Mine.noise, Named.noise, Named.share₁, Named.share₂, s, a₁, a₂, m₁, m₂, Pi.zero_apply, add_zero]
end Match

theorem weights_one {H A B : Type} [DecidableEq H] [CommRing A] [CommRing B] (π : Points H A) {a : A} (h : π.Slot a) (pr : A →+ B) (one : pr 1 = 1)
    {O C C' : Finset H} (hC : C ⊆ C') (n : #C' < #O) : ∑ j ∈ O \ C, pr (π.weight a O j * π.phi a C' (π.x j)) = 1 := by
  have e := (Points.Shares.of_poly π a Set.univ (SeedEngine.Interp.natDegree_zeros π.x a C')).interpolate (P := O) (Set.subset_univ _) n
  rw [← Points.phi_eq_eval, Points.phi_slot h] at e
  rw [← one, ← e, map_sum]
  refine sum_subset_zero_on_sdiff sdiff_subset (fun j hj => ?_) fun j _ => by rw [Points.phi_eq_eval]
  have : j ∈ C := by simp only [mem_sdiff] at hj; tauto
  rw [← Points.phi_eq_eval, Points.phi_mem π a (hC this), mul_zero, map_zero]
theorem split_sums {ε} (hp : p.Ok) (hR : R.Ok ε) {C C' : Finset p.Party} (hC : C ⊆ C') (hf : #C' = p.f) (n : Named R) (a : Name) :
    (n.split C' a).Sums C a := by
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  exact ⟨fun i => weights_one _ (hR.slots _).2.1 _ hR.linear.2.1 hC (by rw [(hp.panels a).1]; omega),
    fun i => weights_one _ (hR.slots _).2.2 _ hR.linear.2.2.2 hC (by rw [(hp.panels a).2]; omega)⟩

end MoulinTables.Run.Late
