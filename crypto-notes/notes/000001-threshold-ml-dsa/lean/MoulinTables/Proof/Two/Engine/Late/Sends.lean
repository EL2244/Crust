import MoulinTables.Proof.Two.Engine.Relation
import MoulinTables.Proof.Two.Wire.Ends.Keeps
import MoulinTables.Proof.Two.Wire.Locks.Views
import MoulinTables.Proof.Two.Wire.Sums

/-! # A message on own points is the message on named points and values -/
noncomputable section
namespace MoulinTables.Two.Run.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over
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
theorem fixed_serve {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (Y x × σ)) (p : Prog Q Y β) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => rw [Prog.serve, ← bind_eq, fixed_bind, lawWith]; simp only [ih]
theorem fixed_law (G : (x : Q) → Y x) (p : Prog Q Y β) : fixed G p = (lawWith (fun x (s : Unit) => .pure (G x, s)) p ()).map Prod.fst := by
  induction p with
  | ret a => rw [fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [fixed, lawWith, ih, PMF.map_bind]
  | ask x k ih => simp only [fixed, lawWith, ih, PMF.pure_bind]
end Laws

variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (T : (z : Table R) → z.Val)
/-- The hidden values of an attempt. -/
def hid (a : Name) : Hidden R := (T (.keys a), T (.deltas (R.batch a)))
/-- The hidden keys that a label reads. -/
def secrets : Label p → Wire.Secrets R
  | .commit a => (0, fun _ => hid T a)
  | .list _ => 0
  | .step v => (T (.coinKeys v.list.coin), fun i => hid T (attemptAt v i))
/-- The tables and bundles, from the labels, the draws, the values `ρ` and the seeds. -/
def garbled (a : Name) (j : p.Party) (k : Labels R × Labels R) (o : Own R) (ρ : Bool → Bunch R) (s : Bool → R.K) : Garbled R :=
  (fun i x => o.step i x + T (.hash (.first a j i x fun e => k.1 i e + x * k.2 i e)), fun d => o.2.2 (cellAt R d) + T (.hash (.last a j d (o.exit d))),
    fun b => ρ b + T (.hash (.bundle a j b (s b))))
/-- The parts with no pad. -/
def bareOf (j : p.Party) (G : Name → Garbled R) (z : View p → Fin 16 → Vec 5 Fq) (k : View p → Fin 16 → Bunch R) : Label p → Bare R
  | .commit a => if j ∈ R.garblers a then (0, G a) else 0
  | .list _ => 0
  | .step v => (fun i => if Released v i then z v i + T (.hash (.lock v i j (k v i))) else 0, 0)
/-- The streams. -/
def streamsOf (j : p.Party) (o : Cell p → R.K) (c : View p → Fin 16 → Chain R) : (l : Label p) → l.Msg R × Bare R
  | .commit a => if j ∈ R.garblers a then (Label.gather j (.commit a) fun _ => (0, 0, fun t g => T (.hash (.row a j t g (o t)))), 0) else 0
  | .list _ => 0
  | .step v => let b (i : Fin 16) : Body R × Vec 5 Fq := if Released v i then T (.hash (.body v i j (c v i))) else 0
    (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)
def padded (j : p.Party) (l : Label p) (t : Finset p.Party → l.Msg R) : l.Msg R :=
  l.gather j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i (T (.pads l) s(j, i))

section Still
variable {T} {Q σ : Type} {Y : Q → Type} {H : (x : Q ⊕ Table R) → σ → PMF (Two Y Table.Val x × σ)} (hH : ∀ z s, H (.inr z) s = .pure (T z, s)) (s : σ)
include hH
theorem law_look (z : Table R) : lawWith H (look z) s = .pure (T z, s) := by rw [Wire.look, lawWith_call, hH]
omit hH in
theorem law_all {ι β : Type} [Fintype ι] {f : ι → With R Q Y β} {v : ι → β} (h : ∀ i, lawWith H (f i) s = .pure (v i, s)) :
    lawWith H (all f) s = .pure (v, s) := by
  rw [all, lawWith_map, law_each (v := fun n => v ((Fintype.equivFin ι).symm n)) fun n => h _, PMF.pure_map]
  simp only [Equiv.symm_apply_apply]
theorem law_garble (a j) (k : Labels R × Labels R) (o : Own R) (ρ : Bool → Bunch R) (sd : Bool → R.K) : lawWith H (do
    let first ← all fun y : (i : Fin 5) × Res p i => (o.step y.1 y.2 + ·) <$> look (.hash (.first a j y.1 y.2 fun e => k.1 y.1 e + y.2 * k.2 y.1 e))
    let last ← all fun d => (o.2.2 (cellAt R d) + ·) <$> look (.hash (.last a j d (o.exit d)))
    let bundles ← all fun b => (ρ b + ·) <$> look (.hash (.bundle a j b (sd b)))
    pure ((fun i x => first ⟨i, x⟩, last, bundles) : Garbled R) : With R Q Y _) s = .pure (garbled T a j k o ρ sd, s) := by
  rw [lawWith_seq, law_all s (v := fun y : (i : Fin 5) × Res p i => (garbled T a j k o ρ sd).1 y.1 y.2) fun y => by
      rw [lawWith_map, law_look hH, PMF.pure_map]; rfl, PMF.pure_bind, lawWith_seq,
    law_all s (v := (garbled T a j k o ρ sd).2.1) fun y => by rw [lawWith_map, law_look hH, PMF.pure_map]; rfl, PMF.pure_bind, lawWith_seq,
    law_all s (v := (garbled T a j k o ρ sd).2.2) fun y => by rw [lawWith_map, law_look hH, PMF.pure_map]; rfl, PMF.pure_bind]
  rfl
theorem law_locks (j) (v : View p) (z : Fin 16 → Vec 5 Fq) (k : Fin 16 → Bunch R) : lawWith H ((·, (0 : Garbled R)) <$> each 16 fun i =>
    if Released v i then (z i + ·) <$> look (.hash (.lock v i j (k i))) else pure 0 : With R Q Y (Bare R)) s =
      .pure (bareOf T j 0 (fun _ => z) (fun _ => k) (.step v), s) := by
  rw [lawWith_map, law_each (v := fun i : Fin 16 => if Released v i then z i + T (.hash (.lock v i j (k i))) else 0) fun i => ?_, PMF.pure_map]
  · rfl
  · split_ifs
    · rw [lawWith_map, law_look hH, PMF.pure_map]
    · rfl
theorem law_rows (a j) (o : Cell p → R.K) : lawWith H (if j ∈ R.garblers a then
    (fun h => (Label.gather j (.commit a) fun _ => (0, 0, fun t g => h (t, g)), 0)) <$>
      all fun y : Cell p × p.Party => look (.hash (.row a j y.1 y.2 (o y.1))) else pure 0 : With R Q Y ((Label.commit a).Msg R × Bare R)) s =
      .pure (streamsOf T j o (fun _ _ => (0, [])) (.commit a), s) := by
  rw [streamsOf]
  split_ifs
  · rw [lawWith_map, law_all s (v := fun y : Cell p × p.Party => (T (.hash (.row a j y.1 y.2 (o y.1))) : R.K)) fun y => law_look hH s _, PMF.pure_map]
  · rfl
theorem law_bodies (j) (v : View p) (c : Fin 16 → Chain R) : lawWith H
    ((fun b => (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)) <$>
      each 16 fun i => if Released v i then look (.hash (.body v i j (c i))) else pure 0 : With R Q Y ((Label.step v).Msg R × Bare R)) s =
      .pure (streamsOf T j 0 (fun _ => c) (.step v), s) := by
  rw [lawWith_map, law_each (v := fun i : Fin 16 => if Released v i then (T (.hash (.body v i j (c i))) : Body R × Vec 5 Fq) else 0) fun i => ?_,
    PMF.pure_map]
  · rfl
  · split_ifs; exacts [law_look hH s _, rfl]

theorem law_send (m : Mine R) (j chals t A y l) :
    lawWith H (m.send C j chals t A y l) s = .pure ((padded C T j l (m.term j chals A y l),
      bareOf T j (fun a => garbled T a j (m.ownLabel a) (t j).2 (fun b l => m.rho C t a j l b) (m.seedAt a)) (fun v i => m.response j chals v i)
        (fun v i => m.keys (attemptAt v i) true) l) + streamsOf T j (t j).2.2.2 (fun v i => m.chain v i) l, s) := by
  have b : lawWith H (m.bare C j chals t l) s = .pure (bareOf T j (fun a => garbled T a j (m.ownLabel a) (t j).2 (fun b l => m.rho C t a j l b) (m.seedAt a))
      (fun v i => m.response j chals v i) (fun v i => m.keys (attemptAt v i) true) l, s) := by
    cases l with
    | commit a =>
      rw [Mine.bare, bareOf]
      split_ifs
      · rw [lawWith_map]; exact (congrArg _ (law_garble hH s ..)).trans (PMF.pure_map ..)
      · rfl
    | list l => rfl
    | step v => exact law_locks hH s ..
  have c : lawWith H (m.streams j t l) s = .pure (streamsOf T j (t j).2.2.2 (fun v i => m.chain v i) l, s) := by
    cases l with
    | commit a => exact law_rows hH s ..
    | list l => rfl
    | step v => exact law_bodies hH s ..
  rw [Mine.send, lawWith_seq, law_look hH, PMF.pure_bind, lawWith_seq, b, PMF.pure_bind, lawWith_seq, c, PMF.pure_bind]; rfl
theorem law_hidden (a : Name) : lawWith H (hidden a) s = .pure (hid T a, s) := by
  rw [Wire.hidden, lawWith_seq, law_look hH, PMF.pure_bind, lawWith_seq, law_look hH, PMF.pure_bind]; rfl
end Still

theorem fixed_send {G : (x : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val x} (hG : ∀ z, G (.inr z) = T z) (σ : Setting R) (o y j l) :
    fixed G (Wire.send C C' σ o y j l) = .pure (let s := secrets T l; (padded C T j l (term C' σ o y s j l),
      bareOf T j (fun a => let m := σ.named (.attempt a)
          garbled T a j (m.labels C' (s.2 0) j) ((s.2 0).1 j).2.2.2 (fun b l => m.rho C C' (s.2 0) j l b) (m.seedAt C' (s.2 0) j))
        (fun v i => σ.response C' v o i j) (fun v i => σ.bunch C C' v s i j true) l) +
      streamsOf T j ((s.2 0).1 j).2.2.2.2.2 (fun v i => σ.chain C C' v s i j) l) := by
  let H (x : Bytes ⊕ Table R) (s : Unit) : PMF (Two (fun _ => Out) Table.Val x × Unit) := .pure (G x, s)
  have hH (z s) : H (.inr z) s = .pure (T z, s) := congrArg (fun y => PMF.pure (y, s)) (hG z)
  have e : lawWith H (secretsOf l) () = .pure (secrets T l, ()) := by
    cases l with
    | commit a => rw [secretsOf, lawWith_map, law_hidden hH, PMF.pure_map]; rfl
    | list l => rfl
    | step v =>
      rw [secretsOf, lawWith_seq, law_look hH, PMF.pure_bind, lawWith_seq, law_each (v := fun i : Fin 16 => hid T (attemptAt v i)) fun i => law_hidden hH _ _,
        PMF.pure_bind]; rfl
  generalize secrets T l = s at e
  have b : lawWith H (Wire.bare C C' σ o s j l) () = .pure (bareOf T j (fun a => let m := σ.named (.attempt a)
        garbled T a j (m.labels C' (s.2 0) j) ((s.2 0).1 j).2.2.2 (fun b l => m.rho C C' (s.2 0) j l b) (m.seedAt C' (s.2 0) j))
      (fun v i => σ.response C' v o i j) (fun v i => σ.bunch C C' v s i j true) l, ()) := by
    cases l with
    | commit a =>
      rw [Wire.bare, bareOf]
      split_ifs
      · rw [lawWith_map]; exact (congrArg _ (law_garble hH () ..)).trans (PMF.pure_map ..)
      · rfl
    | list l => rfl
    | step v => exact law_locks hH () ..
  have c : lawWith H (Wire.streams C C' σ s j l) () = .pure (streamsOf T j ((s.2 0).1 j).2.2.2.2.2 (fun v i => σ.chain C C' v s i j) l, ()) := by
    cases l with
    | commit a => exact law_rows hH () ..
    | list l => rfl
    | step v => exact law_bodies hH () ..
  rw [fixed_law, Wire.send, lawWith_seq, e, PMF.pure_bind, lawWith_seq, law_look hH, PMF.pure_bind, lawWith_seq, b, PMF.pure_bind, lawWith_seq, c,
    PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rfl

section Match
variable {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (g : (z : Z F C C') → ZV F C C' z)
/-- The tables among the fixed oracles. -/
abbrev tab (z : Table F.R) : z.Val := g (.inr z)
/-- The values of an attempt that no batch makes. -/
def asideAt (a : Name) : Aside F.R := fun l => (tab g (.keys a) l).2.2
variable (key : Key) (V : Vault p) (m : Mine F.R) (j : p.Party) (σ : Setting F.R)
/-- The party holds the points of the key. -/
def Keyed : Prop := ∀ t l, m.s₁ t l = F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) (σ.key.s₁ t · l) j
/-- The party holds the items and keys that the label reads. -/
def Reads (t : Aside F.R) : Label p → Prop
  | .commit a => Matches g m j (σ.named (.attempt a)) V (.attempt a) ∧ t = asideAt g a
  | .list l => Matches g m j (σ.named (.coin l.coin)) V (.coin l.coin)
  | .step v => Matches g m j (σ.coin v) V (.coin v.list.coin) ∧ v.steps.sum ≤ 16 ∧ ∀ i < v.steps.sum,
      Matches g m j (σ.attempt v i) V (.attempt (attemptAt v i)) ∧
        ∀ b, m.keys (attemptAt v i) b = (σ.attempt v i).bunch C C'.1 (hiddenAt g (attemptAt v i)) (attemptAt v i) j b
variable {g key V m j σ}
section One
variable {a : Name} {n : Named F.R} (h : Matches g m j n V (.attempt a))
include h
theorem seedAt_eq : m.seedAt a = n.seedAt C'.1 (hiddenAt g a) j := funext fun b => by simp only [Mine.seedAt, Named.seedAt, h.2.2.2.2.1]
theorem rho_eq {k l : p.Party} (e : k = j ∨ l = j) (b) : m.rho C (asideAt g a) a k l b = n.rho C C'.1 (hiddenAt g a) k l b := by
  simp only [Mine.rho, Named.rho, seedAt_eq h, h.2.2.2.2.2.2]
  split_ifs with c
  · rw [show k = j from e.elim id c.trans]
  · rfl
  · rfl
theorem bunch_eq (b) : m.bunch C j (asideAt g a) a b = n.bunch C C'.1 (hiddenAt g a) a j b :=
  funext fun k => by simp only [Mine.bunch, Named.bunch, rho_eq h (.inr rfl)]
theorem masked_eq (c) : m.masked a c = n.masked C'.1 ((values (R := F.R) key V).second a) ((values (R := F.R) key V).gram a) ((values (R := F.R) key V).mask a) c j := by
  funext i
  simp only [Mine.masked, Named.masked, h.2.1.1, h.2.1.2.1, h.2.1.2.2.1]
  rfl
end One
theorem response_eq (k : Keyed (C' := C') key m j σ) {v : View p} {i} (a : Matches g m j (σ.attempt v i) V (.attempt (attemptAt v i))) :
    m.response j σ.chals v i = σ.response C'.1 v (values key V) i j := by
  funext t
  simp only [Mine.response, Setting.response, Wire.response, values]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l h => ?_)
  rw [a.1.2.2.2.2.1 l s (mem_filter.1 h).2.2, show m.s₁ s = _ from funext (k s)]; rfl
theorem value_eq (k : Keyed (C' := C') key m j σ) (y : Pair) (t) (l : Label p) (r : Reads g V m j σ t l) :
    (padded C (tab g) j l (m.term j σ.chals σ.A y l),
      bareOf (tab g) j (fun a => garbled (tab g) a j (m.ownLabel a) (t j).2 (fun b l => m.rho C t a j l b) (m.seedAt a))
        (fun v i => m.response j σ.chals v i) (fun v i => m.keys (attemptAt v i) true) l) + streamsOf (tab g) j (t j).2.2.2 (fun v i => m.chain v i) l =
    let s := secrets (tab g) l; (padded C (tab g) j l (term C'.1 σ (values key V) y s j l),
      bareOf (tab g) j (fun a => let n := σ.named (.attempt a)
          garbled (tab g) a j (n.labels C'.1 (s.2 0) j) ((s.2 0).1 j).2.2.2 (fun b l => n.rho C C'.1 (s.2 0) j l b) (n.seedAt C'.1 (s.2 0) j))
        (fun v i => σ.response C'.1 v (values key V) i j) (fun v i => σ.bunch C C'.1 v s i j true) l) +
      streamsOf (tab g) j ((s.2 0).1 j).2.2.2.2.2 (fun v i => σ.chain C C'.1 v s i j) l := by
  cases l with
  | commit a =>
    obtain ⟨h, rfl⟩ := r
    refine congrArg₂ (· + ·) (Prod.ext ?_ ?_) rfl
    · simp only [padded, Mine.term, term, values, h.1.1, h.1.2.2.2.1, h.2.1.2.2.2, h.2.2.1]; rfl
    · simp only [bareOf, rho_eq h (.inl rfl), seedAt_eq h, h.2.2.2.2.2.1]; rfl
  | list l => simp only [padded, Mine.term, term, values, r.1]; rfl
  | step v =>
    obtain ⟨c, n, h⟩ := r
    have bk (x : ℕ) (e : x < v.steps.sum) (b) : m.keys (attemptAt v x) b = σ.bunch C C'.1 v (secrets (tab g) (.step v)) x j b := by
      rw [(h x e).2, Setting.bunch]
      exact congrArg (fun n => (σ.attempt v x).bunch C C'.1 (hid (tab g) (attemptAt v n)) (attemptAt v x) j b)
        (Nat.mod_eq_of_lt (show x < 16 by omega)).symm
    refine congrArg₂ (· + ·) (Prod.ext ?_ ?_) ?_
    · simp only [padded, Label.gather]
      refine Prod.ext (funext fun o => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl) (funext fun i => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl)
      · simp only [Prod.fst_add, Pi.add_apply, Mine.term, term, values, c.1, c.2.1, secrets]
      · have a := (h i e.2).1
        refine Prod.ext ?_ (funext fun o => if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl)
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Mine.term, term, masked_eq (key := key) a]
        · simp only [Prod.snd_add, Pi.add_apply, Mine.term, term, masked_eq (key := key) a, (a.2.2.2.1 o _ _).1, (a.2.2.2.1 o _ _).2]; rfl
    · refine Prod.ext (funext fun i => ?_) rfl
      simp only [bareOf]
      split_ifs with e
      · rw [response_eq k (h i e.2).1, bk i e.2]
      · rfl
    · have ch (i : Fin 16) (e : Released v i) : m.chain v i = σ.chain C C'.1 v (secrets (tab g) (.step v)) i j :=
        Prod.ext c.2.2 (List.map_congr_left fun x hx => bk x ((List.mem_range.1 hx).trans e.2) false)
      have e₁ (i : Fin 16) : (if Released v i then tab g (.hash (.body v i j (m.chain v i))) else (0 : Body F.R × Vec 5 Fq)) =
          if Released v i then tab g (.hash (.body v i j (σ.chain C C'.1 v (secrets (tab g) (.step v)) i j))) else 0 := by
        split_ifs with e; exacts [by rw [ch i e], rfl]
      simp only [streamsOf, e₁]
end Match

theorem split_sums {ε} (hp : p.Ok) (hR : R.Ok ε) {C C' : Finset p.Party} (hC : C ⊆ C') (hf : #C' = p.f) (m : Named R) (a : Name) :
    (m.split C' a).Sums C a := by
  have one {A V : Type} [CommRing A] [AddCommGroup V] (π : Points p.Party A) {s : A} (hs : π.Slot s) (pr : A →+ V) {S : Finset p.Party} (hS : #C' < #S) :
      ∑ j ∈ S \ C, pr (π.weight s S j * π.phi s C' (π.x j)) = pr 1 := by
    rw [← Points.phi_slot hs C', ← (Points.Shares.phi π s s S C').interpolate subset_rfl hS, map_sum]
    exact sum_subset sdiff_subset fun j hj n => by rw [π.phi_mem s (hC (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩))), mul_zero, map_zero]
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  exact ⟨fun i => (one _ (hR.slots _).2.1 R.pr₁ (by rw [(hp.panels a).1]; omega)).trans hR.linear.2.1,
    fun i => (one _ (hR.slots _).2.2 R.pr₂ (by rw [(hp.panels a).2]; omega)).trans hR.linear.2.2.2⟩

end MoulinTables.Two.Run.Late
