import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenMath
open Common MoulinMajority MoulinMajority.Check
open MoulinMajority moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
open Moulin.Engine (nth)
variable [X : Rust.Ext] {F Self S : Type} {m : ℕ} [Fact m.Prime] {G : Setup}

structure Half (m : ℕ) [Fact m.Prime] where
  (get : Twin → ZMod m)
  (zero : get 0 = 0)
  (big : 128 < m)
  (cnt : ℕ × ℕ → ℕ)
  (cut_get : ∀ n v k, get (cut n v k) = if k < cnt n then get (v k) else 0)
  (other : Twin → Prop)
  (fits : ∀ {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) (l : ι → Vals), (∀ j n, other (l j n)) →
    ((fit x s f l).isSome ↔ ∀ n, ∃ c : ℕ → ZMod m, ∀ j ∈ s, get (l j n) = ∑ k ∈ range (f + 1), ((x j : ℕ) : ZMod m) ^ k * c k))
  (coef : ∀ {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) (l : ι → Vals) (c : ℕ → Vals), Set.InjOn x s → (∀ a ∈ s, x a ≤ 128) →
    f + 1 ≤ #s → fit x s f l = some c → ∀ n (c' : ℕ → ZMod m), (∀ j ∈ s, get (l j n) = ∑ k ∈ range (f + 1), ((x j : ℕ) : ZMod m) ^ k * c' k) →
      ∀ k ≤ f, get (c k n) = c' k)

omit X in
theorem coef_unique {K ι : Type} [_root_.Field K] (v : ι → K) (s : Finset ι) (f : ℕ) (hv : Set.InjOn v s) (hf : f + 1 ≤ s.card)
    (c c' : ℕ → K) (h : ∀ j ∈ s, ∑ k ∈ range (f + 1), v j ^ k * c k = ∑ k ∈ range (f + 1), v j ^ k * c' k) :
    ∀ k ≤ f, c k = c' k := by
  have hP : curveP c (f + 1) - curveP c' (f + 1) = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (s.image v) ?_ ?_
    · rw [Finset.card_image_of_injOn hv]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_) <;>
        exact lt_of_lt_of_le (curveP_degree _ _) (by exact_mod_cast hf)
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      rw [Polynomial.eval_sub, curveP_eval, curveP_eval, h j hj, sub_self]
  intro k hk
  have := congrArg (fun P => Polynomial.coeff P k) hP
  simp only [Polynomial.coeff_sub, curveP_coeff, if_pos (show k < f + 1 by omega), Polynomial.coeff_zero] at this
  exact sub_eq_zero.1 this

def halfP : Half Moulin.P where
  get := fun z => z.1
  zero := rfl
  big := by norm_num [Moulin.P]
  cnt := fun n => n.1
  cut_get := by intro n v k; simp [cut]
  other := fun z => z.2 = 0
  fits := by
    intro ι x s f l h0
    rw [fit_isSome_halves]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun n => ⟨0, fun j _ => by simp [h0 j n]⟩⟩
  coef := by
    intro ι x s f l c hx h128 hf hc n c' hc' k hk
    have hs := fit_spec hc
    refine coef_unique (fun j => ((x j : ℕ) : Moulin.Fp)) s f (injOn_P hx h128) hf (fun k => (c k n).1) c' (fun j hj => ?_) k hk
    rw [← hc' j hj, hs j hj, curve_apply]
    simp [Prod.fst_sum]

def halfQ : Half q where
  get := fun z => z.2
  zero := rfl
  big := by norm_num [q]
  cnt := fun n => n.2
  cut_get := by intro n v k; simp [cut]
  other := fun z => z.1 = 0
  fits := by
    intro ι x s f l h0
    rw [fit_isSome_halves]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun n => ⟨0, fun j _ => by simp [h0 j n]⟩, h⟩
  coef := by
    intro ι x s f l c hx h128 hf hc n c' hc' k hk
    have hs := fit_spec hc
    refine coef_unique (fun j => ((x j : ℕ) : Fq)) s f (injOn_q hx h128) hf (fun k => (c k n).2) c' (fun j hj => ?_) k hk
    rw [← hc' j hj, hs j hj, curve_apply]
    simp [Prod.snd_sum]

def halfRow (h : Half m) (v : Vals) (count : ℕ) : List (ZMod m) := (List.range count).map fun n => h.get (v n)

def rowAt (h : Half m) (t : _root_.MoulinMajority.Task G) (y : Landing G) (k count : ℕ) : List (ZMod m) :=
  match t.partyList[k]? with | some j => halfRow h (y.lst j) count | none => []

def spreadBody (t : _root_.MoulinMajority.Task G) (n : ℕ × ℕ) (xv : OutputShares → Vals) (o : OutputShares) : Message G :=
  { toCoordinator := cut n (xv o), entry := fun j => if j ∈ t.parties then codeword t.f (cut n (xv o)) (G.point j) else 0 }

def Formed (OpI : open.Opens F) (route : wire.Route) (count : Usize) (points : secret.Secret (alloc.vec.Vec F))
    (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  ∃ v f e, wire.Vector.of OpI.fieldScalarInst count = ok v ∧ wire.Field.of route (alloc.vec.Vec.from [v] (by scalar_tac)) = ok f ∧
    wire.write_values OpI.fieldScalarInst (alloc.vec.Vec.deref points) = ok e ∧ fs.val = [f] ∧ dt.val = [e]

def FormedAfter (OpI : open.Opens F) (nm : wire.Name) (more : alloc.vec.Vec U8) (count : Usize)
    (points : secret.Secret (alloc.vec.Vec F)) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  ∃ v f e, wire.Vector.of OpI.fieldScalarInst count = ok v ∧ wire.Field.of (.Echo nm) (alloc.vec.Vec.from [v] (by scalar_tac)) = ok f ∧
    wire.write_values OpI.fieldScalarInst (alloc.vec.Vec.deref points) = ok e ∧ fs.val = [{ f with named := more }] ∧ dt.val = [e]

variable (OpI : open.Opens F) (I : open.Opener Self) (line : Self → Line)
  (p : Role G S) (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → _root_.MoulinMajority.Task G) (member : Bool)
  (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool → Step → Prop)
  (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop)

def spreadHead (t : _root_.MoulinMajority.Task G) (n : ℕ × ℕ) (xv : OutputShares → Vals) (step : Step) : PostCommit G (ℕ → Vals) := do
  let (_, l) ← exchange { echo := t.parties, lists := true, spread := true, step := step, body := spreadBody t n xv }
  fitted t.parties t.f l

def FormedSymbols (OpI : open.Opens F) (nm : wire.Name) (cr : quorum.Quorum) (count : Usize) (sy : open.Symbols F)
    (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  ∃ v f e, open.symbol_form OpI.fieldScalarInst cr count = ok v ∧
    wire.Field.of (.Echo nm) (alloc.vec.Vec.from [v] (by scalar_tac)) = ok f ∧ open.Symbols.entry OpI sy = ok e ∧
    fs.val = [f] ∧ dt.val = [e]

def symbolsBody (t : _root_.MoulinMajority.Task G) (i : Party G) (n : ℕ × ℕ) (own : ℕ → Vals) : Message G :=
  { entry := fun _ => if i ∈ t.parties then cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (own 0) 0 else 0 }

omit [Rust.Ext] in
theorem pts_carry_send_core {G : Setup} {Self S : Type} {X : Tables} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
    {Rel : Self → S → Prop} {ridOf : S → Bytes} {taskOf : S → _root_.MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8) → S → Message G →
      Finset (Party G) → Bool → Bool → Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop}
    (hI : RunningCore X I line p Rel ridOf taskOf member Flight Out) {x : Self} {s : S}
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8)} {b : Message G}
    {e : Finset (Party G)} {li sp : Bool} {st : Step} (hR : Rel x s) (hF : Flight fs dt s b e li sp st)
    (hq : ∀ l' s' y, exec X ((p.head b e li sp st).run s).run (line x) = (.ok (.ok (.done y, s')), l') → p.Quiet Rel y s') :
    Meets X line endKind (I.carry x fs dt) ((p.oneRound b e li sp st).run s) (line x)
      (fun t x' v => Rel x' v.2 ∧ ∃ ld y s', t = .Ok ld ∧ v.1 = .done (y.r, y.lst) ∧ Out fs ld s' y) := by
  have hh := hI.carry x s fs dt b e li sp st hR hF
  unfold Meets at hh ⊢
  intro hg
  rw [send_prog] at hg ⊢
  rw [pointsAsked_bind] at hg
  have hh := hh fun z hz => hg z (List.mem_append_left _ hz)
  rw [exec_bind]
  rcases he : exec X ((p.head b e li sp st).run s).run (line x) with ⟨(h | ⟨v, s1⟩) | _ | _, l1⟩ <;> rw [he] at hh
  · exact hh
  · obtain ⟨t, x', hc, hl, hR', ld, y, rfl, rfl, hO⟩ := hh
    obtain ⟨s2, hs2, hkeep⟩ := hq l1 s1 y he
    simp only [hs2, map_pure]
    refine ⟨_, x', hc, hl, hkeep x' hR', ld, y, s1, rfl, rfl, hO⟩
  · exact hh
  · trivial

end Refine.MoulinMajorityFull
