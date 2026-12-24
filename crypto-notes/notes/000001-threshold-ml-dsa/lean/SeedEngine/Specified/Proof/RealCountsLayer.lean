import SeedEngine.Specified.Statement.Layer
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Keyed.Proof.KeepsCount
import SeedEngine.Keyed.Proof.PartsBase
import SeedEngine.Proof.Game.MendAgreeLayer
/-! The environment behind the layer keeps to the counts. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed.Proof
set_option linter.unusedSectionVars false

section Tools
variable {Q α β γ : Type} {R : Q → Type} {f : (c : Q) → R c → Option γ} {m : ℕ}

theorem realFew_mono {p : Prog Q R α} {B B' : Finset γ} (h : Few f m p B') (e : B ⊆ B') : Few f m p B := by
  induction p generalizing B B' with
  | ret a => exact (card_le_card e).trans h
  | draw l k ih => exact fun b => ih b (h b) e
  | ask c k ih => exact fun r => ih r (h r) (union_subset_union_left e)

/-- A first part whose calls add no value. -/
theorem realFew_silent {o : Q → Bool} (ho : ∀ c, o c = false → ∀ r, f c r = none) {p : Prog Q R α} (hp : p.Calls o 0)
    {k : α → Prog Q R β} {B : Finset γ} (hk : ∀ a, Few f m (k a) B) : Few f m (p >>= k) B := by
  induction p with
  | ret a => exact hk a
  | draw l g ih => exact fun b => ih b (hp b)
  | ask c g ih =>
    intro r
    have e : o c = false := by simpa using hp.1
    refine realFew_mono (ih r ((hp.2 r).mono (Nat.sub_le ..))) ?_
    simp [ho c e r]

theorem realLe {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all

theorem realForM_zero {o : Q → Bool} {g : α → Prog Q R Unit} (h : ∀ a, (g a).Calls o 0) : ∀ l : List α, (l.forM g).Calls o 0
  | [] => trivial
  | a :: l => .bind (a := 0) (b := 0) (h a) fun _ => realForM_zero h l

theorem realEvery_calls {o : Q → Bool} : ∀ (n : ℕ) {β : Fin n → Type} {g : (i : Fin n) → Prog Q R (β i)} {a : Fin n → ℕ},
    (∀ i, (g i).Calls o (a i)) → (Keyed.every n g).Calls o (∑ i, a i)
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, _, h => by
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => .bind (b := 0) (realEvery_calls n fun i => h i.succ) fun _ => trivial
end Tools

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β : Type}

/-- Reading pages makes one call for each page. -/
theorem realPages_calls {o : Y.Raw → Bool} {a : ℕ} (h : ∀ κ p, (o (.inr (.page κ p))).toNat ≤ a) (r : Reach Y.No)
    (κ : Fin r.keys → G.Dg) : (Y.pages r κ).Calls o ((∑ k, r.count k) * a) := by
  rw [sum_mul]
  exact realEvery_calls _ fun k => .each fun p => (Prog.Calls.call _).mono (h _ _)

/-- The call is not for a page. -/
def realUnpaged : Y.Raw → Bool
  | .inr (.page ..) => false
  | _ => true

theorem realExpand_unpaged (z : G.Hash) : (Y.expand z).Calls realUnpaged 1 := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  · exact .call_one _
  · exact .map (.call_one _)
  · exact .bind (a := 1) (b := 0) (.call_one _) fun κ => .map (realPages_calls (a := 0) (fun _ _ => le_rfl) _ _)
  · exact .map (.call_one _)
  · exact .call_one _

theorem realShelve_calls (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (z : Y.Raw) (s : Shelf Y) :
    (shelve d z s).Calls (fun _ => true) (realUnpaged z).toNat := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, p⟩ | ⟨b, z⟩
  any_goals exact .map (.call_one _)
  · trivial
  · refine .map ?_
    unfold Keyed.fetch
    split
    exacts [trivial, .map (.sample _ _)]

theorem realShelve_one (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) {p : Y.Code β} (h : p.Calls realUnpaged 1) (s : Shelf Y) :
    (p.serve (shelve d) s).Calls (fun _ => true) 1 :=
  Prog.Calls.serve (k := 1) (fun z s => (realShelve_calls d z s).mono (one_mul _).ge) h s

variable {X : G.Profile} {I : Intake G} {C : Finset G.Sets} {F : S.short.Fn}

/-- The layer for strings makes private replies and one call of the class of the call that it gets. -/
theorem realIntake_calls {o : G.Call → Bool} (ha : ∀ i n p y, o (.aside i n p y) = false)
    (hr : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) (c : G.Call) (d : G.Desk) :
    (intake X I c d).Calls o (o c).toNat := by
  cases c with
  | reply i n e y =>
    refine Prog.Calls.bind_le (a := 0) (realForM_zero (fun _ => .call_zero (ha ..) _) _) (fun _ => .map (.call _)) ?_
    rw [zero_add, hr]
  | _ => exact .map (.call _)

/-- The call is the reply to a round. -/
def realReplies : G.Call → Bool
  | .reply .. => true
  | _ => false

/-- Following the runs costs one call of the hash for each reply. -/
theorem realWatch_calls {o : G.Call → Bool} {b : ℕ} (hb : ∀ z, (o (.hash z)).toNat ≤ b) (c : G.Call) (w : Watch G) :
    (watch X c w).Calls o (1 * (o c).toNat + b * (realReplies c).toNat) := by
  cases c with
  | reply i n e y =>
    refine .bind ((Prog.Calls.call _).mono (one_mul _).ge) fun a => ?_
    split
    · exact .ite (.map ((Prog.Calls.call _).mono ((hb _).trans (mul_one _).ge))) trivial
    · trivial
  | _ => exact .map ((Prog.Calls.call _).mono ((one_mul _).ge.trans (Nat.le_add_right ..)))

theorem realStep_calls {o : G.Call → Bool} {b : ℕ} (hb : ∀ z, (o (.hash z)).toNat ≤ b) (ha : ∀ i n p y, o (.aside i n p y) = false)
    (hr : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) (c : G.Call) (d : G.Desk) (w : Watch G) :
    ((intake X I c d).serve (watch X) w).Calls o ((o c).toNat + b * (realReplies c).toNat) := by
  have := Prog.Calls.serve_sum (o' := o) (univ : Finset (Fin 2)) ![o, realReplies] ![1, b] (h := watch X)
    (fun x s => by simpa only [Fin.sum_univ_two, Matrix.cons_val] using realWatch_calls hb x s) (p := intake X I c d)
    (m := ![(o c).toNat, (realReplies c).toNat])
    (fun i _ => by fin_cases i; exacts [realIntake_calls ha hr c d, realIntake_calls (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c d]) w
  simpa only [Fin.sum_univ_two, Matrix.cons_val, one_mul] using this

theorem realLayer_calls {o : G.Call → Bool} {b : ℕ} {n : S.Act → ℕ} (hb : ∀ z, (o (.hash z)).toNat ≤ b)
    (ha : ∀ i n p y, o (.aside i n p y) = false) (hr : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y))
    (hf : ∀ k, o (.fix k) = false) (hh : ∀ z, b ≤ n (.run (.hash z))) (hh' : ∀ z, b ≤ n (.hash z))
    (hc : ∀ c, (o c).toNat + b * (realReplies c).toNat ≤ n (.run c)) (hd : ∀ i z, (o (.draw i)).toNat ≤ n (.draw i z))
    (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (g : S.long.Streams) (c : S.Act) (s : Notes S) :
    (layer X I C F d g c s).Calls o (n c) := by
  have hash {β : Type} {p : Prog G.Hash (Hash.Ans G) β} (h : p.Calls (fun _ => true) 1) :
      (p.via fun z => (call (Call.hash z) : Prog G.Call (Call.Ans G) _)).Calls o b :=
    (Prog.Calls.via (k := b) (fun z => (Prog.Calls.call _).mono ((hb z).trans (mul_one _).ge)) h).mono (mul_one _).le
  cases c with
  | run c =>
    cases c with
    | fix k => trivial
    | draw i => trivial
    | hash z => exact .map ((hash (realShelve_one d (realExpand_unpaged z) _)).mono (hh z))
    | _ => exact .map ((realStep_calls hb ha hr ..).mono (hc _))
  | draw i z => exact .map ((realStep_calls hb ha hr ..).mono (hd i z))
  | fix k => exact .map (.call_zero (hf _) _)
  | read a x => trivial
  | hash z => exact .map ((hash (realShelve_one d (.call_one _) _)).mono (hh' z))
  | clock i k u => exact .map (clocked_calls trivial)

/-- A class of calls of honest parties. -/
theorem realLayer_mark {o : G.Call → Bool} (hh : ∀ z, o (.hash z) = false) (ha : ∀ i n p y, o (.aside i n p y) = false)
    (hr : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) (hf : ∀ k, o (.fix k) = false)
    (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (g : S.long.Streams) (c : S.Act) (s : Notes S) :
    (layer X I C F d g c s).Calls o (1 * (Act.mark o c).toNat) :=
  realLayer_calls (b := 0) (n := fun c => 1 * (Act.mark o c).toNat) (fun z => by rw [hh]; rfl) ha hr hf (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun c => by simp [Act.mark]) (fun i z => by simp [Act.mark]) d g c s

theorem realLayered_mark {o : G.Call → Bool} (hh : ∀ z, o (.hash z) = false) (ha : ∀ i n p y, o (.aside i n p y) = false)
    (hr : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) (hf : ∀ k, o (.fix k) = false) (ω : Lots Y) (g : S.long.Streams)
    {A : S.Holder α} {n : ℕ} (hA : A.Calls (Act.mark o) n) : (layered X I C F ω g A).Calls o n :=
  .map ((Prog.Calls.serve (realLayer_mark hh ha hr hf ω.1 g) hA _).mono (one_mul _).le)

theorem realLayered_hashes (ω : Lots Y) (g : S.long.Streams) {A : S.Holder α} {N : Counts} {p m : ℕ} (hA : Keeps A N p m) :
    (layered X I C F ω g A).Calls (fun | .hash _ => true | _ => false) (N.hashes + p + N.steps) := by
  let o : G.Call → Bool := fun | .hash _ => true | _ => false
  have := Prog.Calls.serve_sum (o' := o) (univ : Finset (Fin 3))
    ![Act.mark fun | .hash _ => true | _ => false, Act.hashes, Act.mark fun | .start .. | .join .. | .reply .. => true | _ => false]
    ![1, 1, 1] (h := layer X I C F ω.1 g) (fun c s => ?_) (p := A) (m := ![N.hashes, p, N.steps])
    (fun i _ => by fin_cases i; exacts [hA.1.1, hA.2.1, hA.1.2.1]) ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (ω.2, fun _ => none), none)
  · exact .map (by simpa only [Fin.sum_univ_three, Matrix.cons_val, one_mul] using this)
  simp only [Fin.sum_univ_three, Matrix.cons_val, one_mul]
  exact realLayer_calls (o := o) (b := 1) (n := fun c => (Act.mark (fun | .hash _ => true | _ => false) c).toNat + (Act.hashes c).toNat +
      (Act.mark (fun | .start .. | .join .. | .reply .. => true | _ => false) c).toNat) (fun _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun c => by cases c <;> simp [o, Act.mark, Act.hashes, realReplies]) (fun _ _ => by simp [o]) ω.1 g c s

theorem realLayered_few (ω : Lots Y) (g : S.long.Streams) {A : S.Holder α} {m : ℕ} (hA : Few Act.taken m A ∅) :
    Few Call.taken m (layered X I C F ω g A) ∅ := by
  refine SeedEngine.Proof.Game.Layer.few_map _ ?_
  generalize (((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (ω.2, fun _ => none), none) : Notes S) = s
  generalize (∅ : Finset G.Name) = B at hA
  induction A generalizing B s with
  | ret a => exact hA
  | draw l k ih => exact fun b => ih b s B (hA b)
  | ask c k ih =>
    show Few _ _ (layer X I C F ω.1 g c s >>= fun r => (k r.1).serve _ r.2) B
    by_cases hc : Act.mark Call.starts c = false
    · refine realFew_silent (o := Call.starts) (fun c e r => ?_) ?_
        fun r => ih r.1 r.2 B (realFew_mono (hA r.1) subset_union_left)
      · cases c <;> first | rfl | cases e
      · have := realLayer_mark (X := X) (I := I) (C := C) (F := F) (o := Call.starts) (fun _ => rfl) (fun _ _ _ _ => rfl)
          (fun _ _ _ _ _ => rfl) (fun _ => rfl) ω.1 g c s
        rwa [hc] at this
    · rcases c with c | _ | _ | _ | _ | _ <;> try exact absurd rfl hc
      cases c <;> try exact absurd rfl hc
      exact fun r => ih r _ _ (hA r)

theorem layerKeeps : LayerKeeps := fun _ _ _ _ _ _ _ _ ω g _ _ _ _ _ hA =>
  ⟨realLayered_hashes ω g hA,
    realLayered_mark (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ω g hA.1.2.1,
    realLayered_mark (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ω g hA.1.2.2.1,
    realLayered_mark (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ω g hA.1.2.2.2.1,
    realLayered_few ω g hA.1.2.2.2.2⟩

end SeedEngine.Specified.Proof
