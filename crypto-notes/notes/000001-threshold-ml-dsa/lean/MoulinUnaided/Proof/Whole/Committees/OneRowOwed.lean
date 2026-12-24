import Moulin.Proof.Chain.Unroll
import MoulinUnaided.Proof.Whole.Committees.KemRowsTop
import MoulinUnaided.Proof.Whole.Committees.OneRowUpon
open Common Common.Hop Moulin.Proof Moulin.Proof.Unroll
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
open Classical Finset Function
open Common (Layer onBelow)
open Common.Hop (lower)
open Shared.Gauss.Top (Owed Credit calls_mark)
open Common.Hop (spends_mono)
open Common.Hop (calls_add calls_via)
open Common.Hop.Made (spends_up)
open Moulin.Proof.Unroll (Small kept_of)
open MoulinUnaided.Whole.Pairwise.KemCode (full spends_lower calls_code calls_dec)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Rows (opens calls_made calls_met)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β ι κ D U I Q₀ Q' : Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {N : Hosts G} {B : Net G T I R₀}
  {Λ : Layer I R₀ α (Public N) Ans Bool} {K : Kem} {nb : ℕ} {f : Public N → Prf G T} {S : Sight B Λ.σ} {level c a m : ℕ}
  {start : ι → Cells Λ T R' (Drawn N)} {ora : Drawn N → (y : Ora N T) → Cells Λ T R' y.Reply} {o' : Q' → Bool}

theorem quiet_code {p : Code β} {n} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow o') (run (cell Λ) p : Cells Λ T R' β) 0 :=
  Nat.zero_mul n ▸ calls_code (calls_cell (k := 0) fun _ => le_rfl) h
variable (hc : K.Costs c)
include hc
theorem upon_below (hs : ∀ i, Law.Calls (onBelow fun _ => true) (start i) 0)
    (ho : ∀ k y, Law.Calls (onBelow fun _ => true) (ora k y) 1) :
    (upon K Λ nb f S level start ora).Steps (marks Up.isOra) (onBelow fun _ => true) (fun _ => True) (most true) := by
  have b (K' : Pairwise.Kem) := atop_below (K := K') (nb := nb) (f := f) (Λ := closed Λ) (S := S) (level := level) hs ho
  refine ⟨(b K.checks).first, fun x t hx _ => ?_, (b K.checks).last⟩
  rcases x with x | z
  · by_cases fit : Fits x
    · refine (congrArg (Law.Spends _ · _ _) (if_pos fit)).mpr ?_
      exact Law.spends_bind.2 (Law.spends_of_calls (quiet_code (calls_met hc x fit)) (Nat.zero_le _) fun K' j l =>
        spends_mono ((b K').host x t hx trivial) l)
    · exact (congrArg (Law.Spends _ · _ _) (if_neg fit)).mpr trivial
  · exact absurd rfl hx
theorem quiet_hosts : Law.Calls (onBelow o') (hosts (N := N) K (read (cell Λ)) : Cells Λ T R' _) 0 :=
  fun _ _ => quiet_code (calls_made hc ..)
theorem below_three (s : Slot N) :
    (toKem K Λ nb f S s).Steps (marks Up.isOra) (onBelow (!Sum.isRight ·)) (fun _ => True) (most true) ∧
    (toTable K Λ nb f S).Steps (marks Up.isOra) (onBelow fun _ => true) (fun _ => True) (most true) ∧
    (toPair K Λ nb f S).Steps (marks Up.isOra) (onBelow fun _ => true) (fun _ => True) (most true) := by
  have dec {R' : Bytes ⊕ Hash → Type} (y z) : Law.Calls (onBelow fun _ => true) (run (cell Λ) (K.dec y z) : Cells Λ T R' _) 1 :=
    Law.calls_mono (quiet_code (hc.2.2 ..)) zero_le_one
  have out {γ : Type} {p : Cells Λ T Asked γ} {n} (h : Law.Calls (onBelow fun _ => true) p n) :
      Law.Calls (onBelow (!Sum.isRight ·)) (forward Λ p) n := Law.calls_iff.2 (spends_forward (fun _ => rfl)
        (Law.calls_iff.1 (calls_mark (fun | .inl _, _ => rfl | .inr _, e => e) h)))
  refine ⟨?_, upon_below hc (fun _ => quiet_hosts hc) fun _ y => ?_, upon_below hc (fun _ => quiet_hosts hc) fun _ y => ?_⟩
  · refine (fun h : Layer.Steps (upon K Λ nb f S 1 _ _) (marks Up.isOra) (onBelow fun _ => true) (fun _ => True) (most true) =>
      ⟨fun i => Law.calls_iff.1 (out (Law.calls_iff.2 (h.first i))), fun x t hx _ =>
        Law.calls_iff.1 (out (Law.calls_iff.2 (h.host x t hx trivial))), fun y t _ => out (h.last y t trivial)⟩)
      (upon_below hc (fun _ => ?_) fun _ y => ?_)
    · exact fun w _ => calls_add (p := run (cell Λ) (made K _ w.1 w.2.1)) (n := 0) (m := 0) (quiet_code (calls_made hc ..))
        fun _ => trivial
    · cases y <;> first | trivial | (dsimp only; split_ifs; exacts [calls_one _, dec ..])
  all_goals cases y <;> first | trivial | exact calls_one _ | exact Law.calls_mono (quiet_code (hc.2.2 ..)) zero_le_one

omit hc in
theorem same (z : Hash ⊕ Λ.Z) : Sum.elim o' (fun _ => true) (.inr (.inl z) : Q' ⊕ (Hash ⊕ Λ.Z) ⊕ Ora N T) =
    Sum.elim (fun _ : Empty => false) (Sum.elim (fun _ => true) fun _ => true) (.inr z) := by cases z <;> rfl
variable {data : Λ.σ → D} {fits : D → Prop} {ans v Inv φ w e} (r : Λ.Reads B.free (fun _ => true) data ans v)
  (u : Credit Λ B.free (Sum.elim (fun _ => true) fun _ => true) Inv φ w e) (fit : ∀ z, Inv z → fits (data z))
  (hr : ∀ x t j π r z, Inv z → Inv (S.refit x t j π (r, z)).2 ∧ φ (S.refit x t j π (r, z)).2 ≤ φ z) (h : B.Costs a m)
include r u hr h
theorem started_credit {W : ℕ} (ho : ∀ k y, Law.Calls (Sum.elim o' fun _ => true) (ora k y) (1 + c * opens y))
    (first : κ → Cells Λ T R' ((I × Public N) × Drawn N × Notes N T × B.μ × Λ.σ × Vault N T))
    (hf : ∀ i, Law.Spends (Sum.elim o' fun _ => true) (first i) W fun y _ => Inv y.2.2.2.2.1 ∧ φ y.2.2.2.2.1 ≤ e)
    (hW : 2 * (a * v 1 + m * w) + most true + 510 * c ≤ W) (hw : w ≤ W) :
    Credit (I := I × Public N) (I' := κ) { upon K Λ nb f S level start ora with first := first } (marks Up.isOra)
      (Sum.elim o' fun _ => true) (fun t => Inv t.2.2.2.1) (fun t => φ t.2.2.2.1) W (e + 2 * (m * e)) := by
  refine ⟨fun i => (hf i).imp fun _ _ y => ⟨y.1, y.2.trans (Nat.le_add_right ..)⟩, fun x t hx ht => ?_, fun y t ht => ?_⟩
  · rcases x with x | z
    swap
    · exact absurd rfl hx
    by_cases fit : Fits x
    swap
    · exact (congrArg (Law.Spends _ · _ _) (if_neg fit)).mpr ⟨ht, Nat.le_add_right ..⟩
    refine (congrArg (Law.Spends _ · _ _) (if_pos fit)).mpr ?_
    refine Law.spends_bind.2 (Law.spends_of_calls (calls_code (calls_cell (k := 1) fun _ => le_rfl) (calls_met hc x fit))
      (by omega) fun K' j l => spends_mono ((atop_fits (K := K') (Λ := closed Λ) (start := start)
        same (w := fun x => if B.free x then v 1 else w)
        (v := fun x => if B.free x then 0 else e) (fun x z hz => spends_lower ?_) (fun x y b => ⟨wt_calls (h x y).1 (h x y).2.1,
          wt_calls ((h x y).2.2 b).1 ((h x y).2.2 b).2⟩) (fun x y b => ⟨wt_calls (h x y).1 (h x y).2.1,
          wt_calls ((h x y).2.2 b).1 ((h x y).2.2 b).2⟩) hr ho x hx fit t ht).imp fun _ _ y => ⟨y.1, by have := y.2; omega⟩) (by omega))
    by_cases hf : B.free x
    · rw [if_pos hf, if_pos hf, r.host z x hf]
      exact Law.spends_map.2 ((Law.calls_iff.1 (Pass.weigh_plain (r.weigh _ x 1 hf)).calls).imp
        fun _ _ _ => ⟨hz, le_rfl⟩)
    · rw [if_neg hf, if_neg hf]; exact u.host x z hf hz
  · exact Law.calls_iff.2 (Law.spends_map.2 (spends_inside (Λ := closed Λ) same (spends_lower (Law.calls_iff.1
      (Law.calls_mono (u.last y _ ht) (by omega))))))
def step (u c x w : ℕ) : ℕ := w + 2 * x + most true + c * (510 + u)
theorem upon_credit (hs : ∀ i, Law.Calls (Sum.elim o' fun _ => true) (start i) (c * (N.count + Fintype.card (Slot N))))
    (ho : ∀ k y, Law.Calls (Sum.elim o' fun _ => true) (ora k y) (1 + c * opens y)) :
    Credit (upon K Λ nb f S level start ora) (marks Up.isOra) (Sum.elim o' fun _ => true) (fun t => Inv t.2.2.2.1)
      (fun t => φ t.2.2.2.1) (step (N.count + Fintype.card (Slot N)) c (a * v 1 + m * w) w) (e + 2 * (m * e)) := by
  refine started_credit hc r u hr h ho _ (fun i => ?_) (by unfold step; nlinarith) (by unfold step; omega)
  refine Law.spends_bind.2 (Law.spends_of_calls (hs i) (by unfold step; nlinarith) fun k j l => ?_)
  refine Law.spends_bind.2 (spends_up (spends_inside (Λ := closed Λ) same (spends_lower (u.first k.pk))) (le_trans ?_ l)
    fun y _ hy _ => hy)
  refine Nat.le_sub_of_add_le ?_
  unfold step; nlinarith
omit r u hr h hc in
theorem own_code {p : Code β} {n} (hp : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim o' fun _ => true) (run (cell Λ) p : Cells Λ T R' β) n :=
  Nat.one_mul n ▸ calls_code (calls_cell (k := 1) fun _ => le_rfl) hp
omit r u hr h in
theorem own_dec (hB : K.Blank) (y z) :
    Law.Calls (Sum.elim o' fun _ => true) (run (cell Λ) (K.dec y z) : Cells Λ T R' _) (1 + c * full z) :=
  Law.calls_mono (own_code (calls_dec hc hB ..)) (Nat.le_add_left ..)
omit r u hr h in
theorem own_hosts : Law.Calls (Sum.elim o' fun _ => true) (hosts (N := N) K (read (cell Λ)) : Cells Λ T R' _)
    (c * (N.count + Fintype.card (Slot N))) := fun _ _ => own_code (calls_made hc ..)
omit r u hr h hc in
theorem own_call {Q : Type} {R : Q → Type} {d : Q → Bool} (x : Q) : Law.Calls d (call x : Prog Q R _) (1 + c) :=
  Law.calls_mono (calls_one x) (Nat.le_add_right ..)
variable (hB : K.Blank)
include fit hB
theorem keyed_owed : Owed (keyed K Λ nb f S) (marks Up.isOra) (fun _ => false) (fun t => data t.2.2.2.1) fits
    (fun _ => max (v 1) 1) (step (N.count + Fintype.card (Slot N)) c (a * v 1 + m * w) w) (e + 2 * (m * e)) :=
  ⟨_, _, _, upon_reads r _, upon_credit hc r u hr h (fun _ => own_hosts hc) fun _ y => by
    cases y <;> first | trivial | exact own_dec hc hB .., fun _ => fit _⟩
theorem toTable_owed (o') : Owed (toTable K Λ nb f S) (marks Up.isOra) o' (fun t => data t.2.2.2.1) fits
    (fun _ => max (v 1) 1) (step (N.count + Fintype.card (Slot N)) c (a * v 1 + m * w) w) (e + 2 * (m * e)) :=
  ⟨_, _, _, upon_reads r _, upon_credit hc r u hr h (fun _ => own_hosts hc) fun _ y => by
    cases y <;> first | trivial | exact own_call _ | exact own_dec hc hB .., fun _ => fit _⟩
theorem toPair_owed (o') : Owed (toPair K Λ nb f S) (marks Up.isOra) o' (fun t => data t.2.2.2.1) fits
    (fun _ => max (v 1) 1) (step (N.count + Fintype.card (Slot N)) c (a * v 1 + m * w) w) (e + 2 * (m * e)) :=
  ⟨_, _, _, upon_reads r _, upon_credit hc r u hr h (fun _ => own_hosts hc) fun _ y => by
    cases y <;> first | trivial | exact own_call _ | exact own_dec hc hB .., fun _ => fit _⟩
theorem toKem_owed (s : Slot N) : Owed (toKem K Λ nb f S s) (marks Up.isOra) Sum.isRight (fun t => data t.2.2.2.1) fits
    (fun j => max (v j) j) (step (N.count + Fintype.card (Slot N)) c (a * v 1 + m * w) w) (e + 2 * (m * e)) := by
  refine ⟨_, fun t => Inv t.2.2.2.1, fun t => φ t.2.2.2.1, toKem_reads r s, ?_, fun _ => fit _⟩
  refine (fun g : Credit (upon K Λ nb f S 1 _ _) (marks Up.isOra) (Sum.elim Sum.isRight fun _ => true) (fun t => Inv t.2.2.2.1)
      (fun t => φ t.2.2.2.1) _ _ => ⟨fun i => spends_forward (fun _ => rfl) (g.first i),
        fun x t hx ht => spends_forward (fun _ => rfl) (g.host x t hx ht), fun y t ht =>
        Law.calls_iff.2 (spends_forward (fun _ => rfl) (Law.calls_iff.1 (g.last y t ht)))⟩)
    (upon_credit hc r u hr h (fun _ => ?_) fun _ y => ?_)
  · exact fun y _ => calls_add (p := run (cell Λ) (made K _ y.1 y.2.1)) (m := 0) (own_code (calls_made hc ..)) fun _ => trivial
  cases y <;> first | trivial | (dsimp only; split_ifs; exacts [Law.calls_map.2 (own_call _), own_dec hc hB ..])
omit hc u hr h fit hB

variable (g : Unroll.Small Λ B.free (fun _ => true) U) (out : Out ↪ U) (stream : ExpandA.Stream ↪ U)
include g out stream
theorem small_upon (o') : Unroll.Small (upon K Λ nb f S level start ora) (marks Up.isOra) o' U := fun x t hx => by
  have fit (z : Hash) : decide (IsEmpty (Unroll.Kept (upon K Λ nb f S level start ora) (.inr (.inl (.inl z))) ↪ U)) = false :=
    decide_eq_false (not_isEmpty_iff.2 (by cases z; exacts [kept_of out, kept_of stream]))
  rw [upon_call r t x hx]
  refine Law.calls_map.2 ?_
  rcases x with (_ | _ | _ | y | _ | _) | z <;> try cases hx
  · dsimp only [answer]
    split_ifs with hf
    · refine Law.calls_map.2 (calls_via (k := 1) (Law.calls_map.1 (r.host _ y hf ▸ g y t.2.2.2.1 hf)) fun z => ?_)
      rcases z with z | z
      exacts [⟨(congrArg Bool.toNat (fit z)).le, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩]
    · trivial
  · exact calls_cell (fun z => (congrArg Bool.toNat (fit z)).le) z
theorem small_toKem (s : Slot N) : Unroll.Small (toKem K Λ nb f S s) (marks Up.isOra) Sum.isRight U := fun x t hx =>
  Law.calls_iff.2 (spends_forward (fun z => (decide_eq_false (not_isEmpty_iff.2
    (by cases z; exacts [kept_of out, kept_of stream]))).symm) (Law.calls_iff.1 (small_upon r g out stream _ x t hx)))
omit r g out stream in
theorem small_plain : Unroll.Small (plain (α := α) K nb f B) (marks Up.isOra) (marks B.free) U :=
  Unroll.small_zero (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows.plain_reads).1 rfl
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
