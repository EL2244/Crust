import Graupel.Flat.Proof.Seals.Follow
import Graupel.Flat.Proof.Seals.Via
import Graupel.Proof.UpWaitBase
import Graupel.Proof.Top.MirCells
/-! # Flat Graupel: pads between honest signers, read from the game on pads -/
noncomputable section
namespace Graupel.Flat
open Classical Function Common Common.Hop
open Finset hiding val
open Graupel.Proof Graupel.Proof.Up
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Up.Wait (Reads fixed_each padAt fixed_among)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {Q σ : Type} {R : Q → Type}
namespace Wait

/-! ## The acts at fixed tables -/
abbrev Input := (Masked × Context) × Finset Party
/-- Under the host h the oracles, the noise and the pads have fixed values, and a pad moves the state by next. -/
structure Serves (h : (x : Q) → σ → PMF (R x × σ)) (up : (z : Top) → Prog Q R z.Ans) (draw : (c : PrfCall) → Prog Q R c.Ans)
    (pad : (m : Masked) → Context → Finset Party → Party → Prog Q R m.Pad) (next : Input → σ → σ) (o : (z : Top) → z.Ans)
    (d : (c : PrfCall) → c.Ans) (p : (m : Masked) → Context → Finset Party → Party → m.Pad) : Prop where
  up : Reads h up o
  draw : ∀ j s m c φ t, val h φ (draw (noiseCell j s m c)) t = φ (d (noiseCell j s m c)) t
  pad : ∀ m c S j φ t, val h φ (pad m c S j) t = φ (p m c S j) (next ((m, c), S) t)
section
variable {h : (x : Q) → σ → PMF (R x × σ)} {up draw pad next o d p} (u : Serves h up draw pad next o d p)
include u
theorem Serves.noised (k j) (x : Place E) (m c v φ s) :
    val h φ (noised C k draw j x m c v) s =
      φ (noisy E (k.origin C x.block x.k x.signers j) m (v (k.share C j)) (d (noiseCell j x.string m c))) s :=
  (val_map ..).trans (u.draw ..)
theorem Serves.dithered (k j) (x : Place E) (φ s) : val h φ (dithered C k draw j x) s = φ (halved (noisy E
    (k.origin C x.block x.k x.signers j) .w (nonceValues E k.table x.block x.k x.signers j (k.share C j))
      (d (noiseCell j x.string .w x.first)))) s :=
  (val_map ..).trans (u.noised C k j x .w ..)
theorem Serves.matrices (τ id c r v φ s) : val h φ (matrices (fun z => up (.inner z)) τ id c r v) s =
    φ (fun j => o (.inner (.inr ⟨(τ, c), lockTag j.castSucc v⟩)), o (.inner (.inl (.last id τ.2.position r)))) s := by
  rw [show Flat.matrices (fun z => up (.inner z)) τ id c r v = (Flat.matrices (fun z => call (Top.inner z)) τ id c r v).via up by
    simp only [via_matrices, via_call], u.up.via, Flat.matrices, Hop.fixed_bind, fixed_each fun _ => rfl, PMF.pure_bind]
  exact avg_pure ..
end
variable (o : (z : Top) → z.Ans) (d : (c : PrfCall) → c.Ans) (p : (m : Masked) → Context → Finset Party → Party → m.Pad)
  (k : Dealt) (j : Party) (x : Place E)
/-- The routine f gives one value under each host that serves these tables, and it moves the state by its pads. -/
def Gives {α : Type} (l : List Input) (f : ∀ {Q : Type} {R : Q → Type}, ((z : Top) → Prog Q R z.Ans) →
    ((c : PrfCall) → Prog Q R c.Ans) → ((m : Masked) → Context → Finset Party → Party → Prog Q R m.Pad) → Prog Q R α) : Prop :=
  ∃ v, ∀ (Q σ : Type) (R : Q → Type) (h : (x : Q) → σ → PMF (R x × σ)) up draw pad next, Serves h up draw pad next o d p →
    ∀ φ s, val h φ (f up draw pad) s = φ v (l.foldr next s)
theorem gives_w : Gives o d p [((.w, x.first), x.signers)] fun _ draw pad => sendW C k draw pad j x :=
  ⟨_, fun _ _ _ _ _ _ _ _ u _ _ => ((val_bind ..).trans (u.dithered ..)).trans ((val_map ..).trans (u.pad .w ..))⟩
theorem gives_key (c) : Gives o d p [((.key, c), x.signers)] fun _ draw pad => sendKey C k draw pad j x c :=
  ⟨_, fun _ _ _ _ _ _ _ _ u _ _ => ((val_bind ..).trans (u.noised ..)).trans ((val_map ..).trans (u.pad ..))⟩
theorem gives_value (c y) : Gives o d p [((.value, c), x.signers)] fun _ draw pad => sendValue C k draw pad j x c y :=
  ⟨_, fun _ _ _ _ _ _ _ _ u _ _ => ((val_bind ..).trans (u.noised ..)).trans ((val_map ..).trans (u.pad .value ..))⟩
theorem gives_last (m : Mark) : Gives o d p [((.response, m.response), x.signers), ((.lock, m.lock), x.signers)]
    fun up draw pad => sendLast C k up draw pad j x m :=
  ⟨_, fun _ _ _ _ _ _ _ _ u _ _ => by
    simp only [sendLast, val_bind, val_pure, u.matrices, u.noised, u.dithered, u.pad]; rfl⟩

/-! ## One family of cells for both games -/
abbrev Joint := Cells ⊕ (Party × Party) × (Masked × Context) × Party × Party
abbrev Joint.Ans : Joint → Type := Two Cells.Ans fun _ => Pads
def Joint.dist : (z : Joint) → PMF z.Ans :=
  laws (laws (fun c => c.2.dist) (laws Top.dist (Commit.Own.dist seals))) fun _ => unif Pads
theorem top_countable : ∀ z : Top, Countable z.Ans := by
  rintro ((((_ | _) | _) | _ | _ | _) | _ | _ | _ | _ | _) <;> infer_instance
theorem prf_countable : ∀ c : PrfCall, Countable c.Ans := by
  rintro ⟨_, ⟨_, _, m, _⟩ | ⟨_, _, m | _, _⟩⟩ <;> infer_instance
theorem joint_countable : ∀ z : Joint, Countable z.Ans := by
  rintro ((c | z | _ | _) | _)
  exacts [prf_countable c, top_countable z, inferInstance, inferInstance, inferInstance]
theorem read_law (m : Masked) : (unif Pads).map m.read = unif m.Pad := by
  cases m
  · exact unif_fst'
  · show (unif Pads).map (Prod.fst ∘ Prod.snd) = unif KeyShare
    rw [← PMF.map_comp, unif_snd', unif_fst']
  · show (unif Pads).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) = unif ValueShare
    rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_fst']
  · show (unif Pads).map (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) = unif LockShare
    rw [← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_snd', unif_fst']
  · show (unif Pads).map (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) = unif ResponseShare
    rw [← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_snd', unif_snd']
def left : Part ((shares F T C).comp (Commit.last seals)) Joint.dist where
  e := fun
    | .inl (a, .pad i j m x) => .inr (a, (m, x), i, j)
    | .inl (a, .coins i s u x) => .inl (.inl (a, .coins i s u x))
    | .inr z => .inl (.inr z)
  m := fun | .inl (_, .pad _ _ m _), v => m.read v | .inl (_, .coins ..), v => v | .inr _, v => v
  inj := by rintro (⟨_, _ | _⟩ | _) (⟨_, _ | _⟩ | _) e <;> cases e <;> rfl
  law := by
    rintro (⟨_, ⟨_, _, m, _⟩ | _⟩ | _)
    exacts [read_law m, PMF.map_id _, PMF.map_id _]
def right : Part ((middle F T C).comp (Pad.real (pads C))) Joint.dist where
  e := fun | .inl z => .inl z | .inr c => .inr (c.2, c)
  m := fun | .inl _, v => v | .inr _, v => v
  inj := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) e <;> cases e <;> rfl
  law := by rintro (_ | _) <;> exact PMF.map_id _

variable (g : (z : Joint) → z.Ans)
def low (z : Top ⊕ Commit.Own seals) : Commit.Low seals z := g (.inl (.inr z))
def top (z : Top) : z.Ans := g (.inl (.inr (.inl z)))
def cells (z : Cells) : z.Ans := g (.inl z)
def draws (c : PrfCall) : c.Ans := g (.inl (.inl c))
def spots (c : (Masked × Context) × Party × Party) : Pads := g (.inr (c.2, c))
def prfs : (c : PrfCall) → c.Ans
  | (a, .pad i j m x) => m.read (g (.inr (a, (m, x), i, j)))
  | (a, .coins i s u x) => g (.inl (.inl (a, .coins i s u x)))
def padding (m : Masked) (c : Context) (S : Finset Party) (j : Party) : m.Pad := m.read (padAt (m, c) (S \ C) j (spots g))
def early := Up.beside (prfs g) fun x s => fixed (low g) (Commit.lastHost seals x s)
def late := Up.beside (R' := fun _ : Input × Party => Pads) (cells g) fun c (l : List Input) =>
  fixed (V := fun _ => Pads) (spots g) ((·, c.1 :: l) <$> among call c.1.1 (c.1.2 \ C) c.2)
/-- A field of the pads, as an additive map. -/
def field (m : Masked) : Pads →+ m.Pad := ⟨⟨m.read, by cases m <;> rfl⟩, by cases m <;> exact fun _ _ => rfl⟩
/-- One call on commitments. -/
abbrev sealing (x : Commit.Call seals) : Prog (_ ⊕ PrfCall) (Two (Commit.Call.Reply seals) PrfCall.Ans) x.Reply := call (Sum.inl x)
theorem serves_early : Serves (early g) (fun z => sealing (.ora (.inl z))) (fun c => call (Sum.inr c))
    (fun m c S j => (fun v => ∑ k, signed j k (v k)) <$> each 128 fun k =>
      if j ∈ S \ C ∧ k ∈ (S \ C).erase j then call (Sum.inr ((min j k, max j k), PrfInput.pad (min j k) (max j k) m c)) else pure 0)
    (fun _ s => s) (top g) (draws g) (padding C g) := by
  refine ⟨fun _ _ _ => (val_call ..).trans (avg_pure ..), fun _ _ _ _ _ _ => (val_call ..).trans (avg_pure ..),
    fun m c S j φ s => ?_⟩
  have u : Reads (V := fun _ : (Masked × Context) × Party × Party => m.Pad) (early g)
      (fun y => call (Sum.inr (y.2, PrfInput.pad y.2.1 y.2.2 m c))) fun y => field m (spots g ((m, c), y.2)) :=
    fun _ _ _ => (val_call ..).trans (avg_pure ..)
  refine (congrArg (val _ φ · s) (Wait.among_via (m, c) (S \ C) j _)).symm.trans ((u.via ..).trans ?_)
  rw [fixed_among, avg_pure]
  refine congrArg (φ · s) (Eq.trans ?_ (map_sum (field m) ..).symm)
  refine sum_congr rfl fun k _ => ?_
  unfold signed
  split_ifs <;> simp only [map_neg, map_zero]
theorem serves_late : Serves (late C g) (fun z => call (Sum.inr (Sum.inr (Sum.inl z)))) (fun c => call (Sum.inr (Sum.inl c)))
    (fun m c S j => m.read <$> call (Sum.inl (((m, c), S), j))) (· :: ·) (top g) (draws g) (padding C g) := by
  refine ⟨fun _ _ _ => (val_call ..).trans (avg_pure ..), fun _ _ _ _ _ _ => (val_call ..).trans (avg_pure ..),
    fun m c S j φ s => (val_map ..).trans ((val_call (late C g) (Sum.inl (((m, c), S), j)) ..).trans ?_)⟩
  simp only [late, Up.beside, fixed_map, fixed_among, PMF.pure_map, avg_pure]; rfl
theorem reads_low : Reads (late C g) (fun z => call (Sum.inr (Sum.inr z))) (low g) :=
  fun _ _ _ => (val_call ..).trans (avg_pure ..)

/-! ## One request -/
variable (table : Table)
/-- The notes list the record's inputs, and each pad so far belongs to a place with its signers. -/
structure Tied (w : Record E) (l : Notes E) (m : List Input) : Prop where
  listed : l.listed = w.listed
  named : ∀ e ∈ m, ∃ j x, w.Placed F T N C (top g) table j x ∧ w.Pinned F (top g) table e.1.1 e.1.2 x ∧ e.2 = x.signers
variable {F T N C g table}
theorem Tied.grow {w w' : Record E} {l l' m} (t : Tied F T N C g table w l m) (u : w.Grows w') (e : l'.listed = w'.listed) :
    Tied F T N C g table w' l' m :=
  ⟨e, fun y i => let ⟨j, x, a, b, c⟩ := t.named y i; ⟨j, x, a.mono u, b.mono u, c⟩⟩
theorem Tied.add {w : Record E} {l m j x n c} (t : Tied F T N C g table w l m) (a : w.Placed F T N C (top g) table j x)
    (b : w.Pinned F (top g) table n c x) : Tied F T N C g table w l (((n, c), x.signers) :: m) :=
  ⟨t.listed, List.forall_mem_cons.2 ⟨⟨j, x, a, b, rfl⟩, t.named⟩⟩
theorem Tied.clear {w : Record E} {l m} (t : Tied F T N C g table w l m) (a : Apart F l.listed) : Pad.Clear (pads C) m := by
  rintro ⟨n, S⟩ i ⟨n', S'⟩ i' ⟨rfl, e⟩
  obtain ⟨j, x, a1, a2, rfl⟩ := t.named _ i; obtain ⟨j', x', b1, b2, rfl⟩ := t.named _ i'
  rw [t.listed] at a
  exact e (congrArg _ (a1.signers a b1 (congrArg Prod.fst (a2.same a b2))))
theorem step (y : Op E) {w : Record E} {l s m} (sound : w.Sound F T N C (top g) table) (a : w.Allows F T N C (top g) table y)
    (t : Tied F T N C g table w l m) (φ φ') (le : ∀ r l' s' m', Exact F (top g) y r →
      Tied F T N C g table (w.note (top g) table y r) l' m' → φ (r, k, l', ()) s' ≤ φ' (r, k, l', s') m') :
    val (early g) φ ((shares F T C).host y (k, l, ())) s ≤ val (late C g) φ' ((middle F T C).host y (k, l, s)) m := by
  have e := serves_early C g; have f := serves_late C g
  have u := Record.grows_note a
  have lot (x : Commit.Call seals) (ψ ψ') (le : ∀ r ∈ (fixed (low g) (Commit.lastHost seals x s)).support, ψ (r.1, ()) r.2 ≤ ψ' r m) :
      val (early g) ψ ((·, ()) <$> sealing x) s ≤
      val (late C g) ψ' ((Commit.lastHost seals x s).via fun z => call (Sum.inr (Sum.inr z))) m := by
    refine ((val_map ..).trans (val_call ..)).trans_le (le_trans ?_ ((reads_low C g).via ..).ge)
    exact avg_le_avg le
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  rcases y with z | x | ⟨n, j, U, tid⟩ | ⟨n, j, U, tid, L⟩ | ⟨tid, j, c, n⟩ | ⟨n, j, U, L, x⟩ | ⟨j, x, c, msg, W⟩ |
    ⟨j, x, c, r, o⟩ | ⟨j, x, n⟩ <;> simp only [sending]
  · refine (val_map ..).trans_le (le_trans (lot _ _ _ fun r i => le _ _ _ _ ?_ t) (Eq.ge (val_map ..)))
    rcases z with z | z
    · cases (PMF.mem_support_pure_iff ..).1 i; rfl
    · trivial
  · exact (val_pure ..).trans_le ((le _ _ _ _ rfl (t.grow (u _) (congrArg _ t.listed))).trans (Eq.ge (val_pure ..)))
  · cases handle n
    · exact (val_pure ..).trans_le ((le _ _ _ _ trivial (t.grow (u _) t.listed)).trans (Eq.ge (val_pure ..)))
    · exact (val_map ..).trans_le (le_trans (lot _ _ _ fun r _ => le _ _ _ _ trivial (t.grow (u _) t.listed)) (Eq.ge (val_map ..)))
  · cases handle n
    · exact (val_pure ..).trans_le ((le _ _ _ _ trivial (t.grow (u _) t.listed)).trans (Eq.ge (val_pure ..)))
    · exact (val_map ..).trans_le (le_trans (lot _ _ _ fun r _ => le _ _ _ _ trivial (t.grow (u _) t.listed)) (Eq.ge (val_map ..)))
  · exact (val_map ..).trans_le (le_trans (lot _ _ _ fun r _ => le _ _ _ _ trivial (t.grow (u _) t.listed)) (Eq.ge (val_map ..)))
  · obtain ⟨v, h⟩ := gives_w C (top g) (draws g) (padding C g) k j x
    rw [val_map, val_map, h _ _ _ _ _ _ _ _ e, h _ _ _ _ _ _ _ _ f]
    exact le _ _ _ _ trivial ((t.add ⟨_, _, sound.born a⟩ Record.pinned_fix).grow (u _) t.listed)
  · obtain ⟨v, h⟩ := gives_key C (top g) (draws g) (padding C g) k j x c
    rw [val_map, val_map, h _ _ _ _ _ _ _ _ e, h _ _ _ _ _ _ _ _ f]
    exact le _ _ _ _ trivial ((t.add (sound.opens a).1 (sound.pinned_opens a)).grow (u _) t.listed)
  · obtain ⟨v, h⟩ := gives_value C (top g) (draws g) (padding C g) k j x c o
    rw [val_map, val_map, h _ _ _ _ _ _ _ _ e, h _ _ _ _ _ _ _ _ f]
    refine le _ _ _ _ trivial ((t.add (sound.tell a).1 (sound.pinned_tell a)).grow (u _) (t.listed.trans ?_))
    simp only [Record.note]; split <;> rfl
  · obtain ⟨v, h⟩ := gives_last C (top g) (draws g) (padding C g) k j x n
    rw [val_map, val_map, h _ _ _ _ _ _ _ _ e, h _ _ _ _ _ _ _ _ f]
    exact le _ _ _ _ trivial (((t.add (sound.close a).1 (sound.pinned_close a).1).add (sound.close a).1
      (sound.pinned_close a).2).grow (u _) t.listed)

/-! ## The whole run -/
variable (F T N C g)
def earlyBox : Up.Fix Unit (Commit.Call.Reply seals) Bool :=
  .on (low g) (pure ((), .start _, fun _ => none)) (Commit.lastHost _) fun b s => pure (b && !s.1.clash)
def lateBox : Up.Fix Unit (fun _ : Input × Party => Pads) Bool :=
  .on (V := fun _ => Pads) (spots g) (pure ((), ([] : List Input)))
    (fun c m => (·, c.1 :: m) <$> among call c.1.1 (c.1.2 \ C) c.2) fun b m => pure (b && decide (Pad.Clear (pads C) m))
theorem worth_le (B : Caller E) (h : Obeys F T N C B) : ((earlyBox g).under (shares F T C) (prfs g)).worth B ≤
    ((lateBox C g).under (middle F T C) (cells g)).worth B := by
  have a := serves_early C g; have b := serves_late C g
  refine (first_under ..).trans_le (le_trans ?_ (first_under ..).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  have deal {Q : Type} {R : Q → Type} (up : (z : Top) → Prog Q R z.Ans) : dealing F T up = (dealing F T call).via up := by
    simp only [via_dealing, via_call]
  refine ((congrArg (val _ _ · _) (deal _)).trans (a.up.via ..)).trans_le
    (le_trans (avg_le_avg fun k _ => ?_) ((congrArg (val _ _ · _) (deal _)).trans (b.up.via ..)).ge)
  refine follows_le (g := top g) (table := k.table)
    (fun w s t => s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.2 = t.1.2.2 ∧ Tied F T N C g k.table w s.1.2.1 t.2) ?_ ?_ _ _ _ _
    .start (h _ (k.table, k.z)) ⟨rfl, rfl, rfl, rfl, nofun⟩
  · rintro y w ⟨⟨k', l, _⟩, s⟩ ⟨⟨_, _, _⟩, m⟩ φ φ' sound allows ⟨rfl, rfl, rfl, t⟩ le
    refine (avg_under ..).trans_le (le_trans ?_ (avg_under ..).ge)
    exact step k' y sound allows t _ _ fun r l' s' m' e t' => le r ((k', l', ()), s') ((k', l', s'), m') e ⟨rfl, rfl, rfl, t'⟩
  · rintro o w ⟨⟨k', l, _⟩, s⟩ ⟨⟨_, _, _⟩, m⟩ - ⟨rfl, rfl, rfl, t⟩
    have fin {Q : Type} {R : Q → Type} (up : (z : Top) → Prog Q R z.Ans) : ending F C k' up o l = (· && decide (Apart F l.listed)) <$>
        (Signer.forges k'.table.pk (fun y => call (Top.inner (.inl (.H y)))) (l.freed C k'.κ) o).via up := by
      simp only [ending, via_forges, via_call]
    refine ((congrArg (val _ _ · _) (fin _)).trans ((val_map ..).trans (a.up.via ..))).trans_le (le_trans (avg_le_avg fun r _ => ?_)
      ((val_map ..).trans ((congrArg (val _ _ · _) (fin _)).trans ((val_map ..).trans (b.up.via ..)))).ge)
    have key (r : Bool) : PMF.pure (r && decide (Apart F l.listed) && !s.1.clash) true ≤
        PMF.pure (r && decide (Apart F l.listed) && !s.1.clash && decide (Pad.Clear (pads C) m)) true := by
      by_cases c : Apart F l.listed
      · simp [t.clear c]
      · simp [c]
    exact key _
end Wait
open Wait in
theorem waits : Waits := fun E F T N C B h => by
  have := joint_countable
  rw [← chance_comp, ← chance_comp]
  refine compare' (left F T C) (right F T C) B B fun g => ?_
  have e : (fun z => (left F T C).pull g (.inl z)) = prfs g := funext (by rintro ⟨_, _ | _⟩ <;> rfl)
  have l := (fix_comp (shares F T C) (Commit.last seals) ((left F T C).pull g)).trans
    (congrArg₂ (Up.Fix.under · _ ·) (show (Commit.last seals).fix _ = earlyBox g from fix_on ..) e)
  have r := (fix_comp (middle F T C) (Pad.real (pads C)) ((right F T C).pull g)).trans
    (congrArg (Up.Fix.under · _ _) (show (Pad.real (pads C)).fix _ = lateBox C g from fix_on ..))
  exact (congrArg (Up.Fix.worth · B) l).trans_le ((worth_le F T N C g B h).trans (congrArg (Up.Fix.worth · B) r).ge)
end Graupel.Flat
