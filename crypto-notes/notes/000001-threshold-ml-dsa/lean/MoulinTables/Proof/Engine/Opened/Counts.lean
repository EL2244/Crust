import MoulinTables.Proof.Engine.Opened.Weigh

/-! # Counts of the layer and of the program over the two hosts -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
open Streaming
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

/-! ## The binder makes no call of its own but looks -/
namespace Notes
variable {Q : Type} {R : Q → Type} {w : Q → ℕ} (n : Notes S P)
theorem cell_spent (c) : (n.cell c : Prog Q R _).Spent w 0 := Spend.map (Spend.fetch ..)
theorem leaf_spent (y) : (n.leaf y : Prog Q R _).Spent w 0 := Spend.map (Spend.fetch ..)
theorem lay_spent (c v) : (n.lay c v : Prog Q R _).Spent w 0 := by
  unfold lay; split
  exacts [Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (Spend.sample _ _) fun _ => trivial) trivial, trivial]
theorem stream_spent (c) : (n.stream c : Prog Q R _).Spent w 0 := by
  refine Spend.zero (n.cell_spent c) fun r => Spend.serve (w := fun _ => 0) ?_ (Spend.none _ (fun _ => rfl) _) _
  rintro (x | z) n
  · trivial
  · cases z <;> first | trivial | exact n.leaf_spent _
theorem gather_spent (p rid t) (l : List G.Sets) : (gather p rid t l n : Prog Q R _).Spent w 0 := by
  induction l generalizing n with
  | nil => trivial
  | cons U l ih => exact Spend.zero (n.lay_spent ..) fun m => Spend.zero (m.stream_spent _) fun r => Spend.map (ih _)
end Notes

/-- A weight on the calls of the late world, read on the calls of the clerk. -/
def fromLate (v : Late G → ℕ) : Ask S P → ℕ
  | .func c => v (.inl c) | .admit .. => v (.inr none) | .seed c => v (.inr (some c.2.2.1)) | .page _ => 0 | .values _ rid => v (.inr (some rid))
  | .keys => 0
theorem binder_spent (X : G.Profile) (v : Late G → ℕ) (a : Ask S P) (n : Notes S P) : (binder X a n).Spent v (fromLate v a) := by
  rcases a with (u | z) | _ | c | y | ⟨p, rid⟩ | _
  · cases u <;> exact Spend.map (Spend.call le_rfl)
  · cases z
    case hash z => cases z <;> exact Spend.map (Spend.call le_rfl)
    all_goals exact Spend.map (Spend.call le_rfl)
  · exact Spend.map (Spend.call le_rfl)
  · exact Spend.ite (Spend.last (Spend.call le_rfl) fun _ => Spend.zero (n.lay_spent ..) fun m => m.cell_spent _)
      (Spend.mono (n.cell_spent _) (Nat.zero_le _))
  · exact n.leaf_spent _
  · exact Spend.ite (Spend.last (Spend.call le_rfl) fun _ => n.gather_spent ..) trivial
  · trivial
/-- Bounds on the weights of a name, a look and the naming of streams. Entries and the other calls of the adversary weigh nothing. -/
structure LateLight (v : Late G → ℕ) (nm lk ad : ℕ) : Prop where
  adv : ∀ z, (∀ y, z ≠ .hash y) → (∀ k, z ≠ .fix k) → v (.inl (.inr z)) = 0
  give : ∀ i n y, v (.inl (.inl (.give i n y))) = 0
  name : ∀ x, v (.inl (.inr (.hash (.name x)))) ≤ nm
  (look : ∀ rid, v (.inr (some rid)) ≤ lk) (naming : v (.inr none) ≤ ad)
theorem LateLight.light {v : Late G → ℕ} {nm lk ad : ℕ} (h : LateLight v nm lk ad) : Light (fromLate (S := S) (P := P) v) nm 0 lk ad lk :=
  have e (r κ) : ((Y.pages r κ).via raw).Spent (onAsk (fromLate (S := S) (P := P) v)) 0 := by
    simpa using pages_spent (w := fromLate (S := S) (P := P) v) (k := 0) (fun _ => le_rfl) r κ
  ⟨h.adv, h.give, h.name, fun _ => Nat.zero_le _, fun _ => e _ _, fun _ _ => e _ _, fun _ _ => h.look _, fun _ _ => h.naming, fun _ => h.look _, rfl⟩

variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)
/-- **One step of the layer,** for each weight on the calls of the late world. -/
theorem host_spent {v : Late G → ℕ} {nm lk ad : ℕ} (h : LateLight v nm lk ad) (c : Outer S P B) (s : State S Z) :
    (host T X I M opens Z F g c s).Spent (Sum.elim v fun _ => 0) (cap (fromLate v) nm 0 lk ad lk c) := by
  refine Spend.map (Spend.serve (w := onAsk (fromLate v)) ?_ (counter_spent h.light T X I M opens Z F g c _) _)
  rintro (a | z) n
  · exact Spend.via (fun _ => Spend.call le_rfl) (binder_spent X v a n)
  · exact Spend.map (Spend.call le_rfl)
/-- The same for a mark that holds at calls of honest parties other than entries, or at looks. -/
theorem host_calls (o : Late G → Bool) (adv : ∀ z, o (.inl (.inr z)) = false) (give : ∀ i n y, o (.inl (.inl (.give i n y))) = false)
    (naming : o (.inr none) = false) {lk : ℕ} (look : ∀ rid, (o (.inr (some rid))).toNat ≤ lk) (c : Outer S P B) (s : State S Z) :
    (host T X I M opens Z F g c s).Calls (Sum.elim o fun _ => false) (cap (fromLate fun l => (o l).toNat) 0 0 lk 0 lk c) :=
  Spend.calls (Spend.of_le (by rintro (_ | _) <;> exact le_rfl) (host_spent T X I M opens Z F g (v := fun l => (o l).toNat)
    ⟨fun z _ _ => by simp [adv], fun i n y => by simp [give], fun x => by simp [adv], look, by simp [naming]⟩ c s))
/-- At most one look, and only in a start, a call for time or a call of `F`. -/
theorem host_looks (c : Outer S P B) (s : State S Z) : (host T X I M opens Z F g c s).Calls
    (fun | .inl (.inr (some _)) => true | _ => false) (match c with | .inl (.inr (.run (.start ..))) | .inl (.inr (.clock ..)) | .inr _ => 1 | _ => 0) := by
  refine (Prog.Calls.of_le ?_ (host_calls T X I M opens Z F g (fun | .inr (some _) => true | _ => false) (fun _ => rfl) (fun _ _ _ => rfl) rfl
    (lk := 1) (fun _ => le_rfl) c s)).mono ?_
  · rintro ((_ | _ | _) | _) h <;> first | rfl | cases h
  · rcases c with (_ | (c | _ | _ | _ | _ | _)) | _ <;> try exact le_rfl
    cases c <;> exact le_rfl
/-- At most one start, and only in a start. -/
theorem host_starts (c : Outer S P B) (s : State S Z) : (host T X I M opens Z F g c s).Calls
    (fun | .inl (.inl (.inl (.start ..))) => true | _ => false) (match c with | .inl (.inr (.run (.start ..))) => 1 | _ => 0) := by
  refine (Prog.Calls.of_le ?_ (host_calls T X I M opens Z F g (fun | .inl (.inl (.start ..)) => true | _ => false) (fun _ => rfl) (fun _ _ _ => rfl) rfl
    (lk := 0) (fun _ => le_rfl) c s)).mono ?_
  · rintro (((u | _) | _) | _) h <;> first | cases h | (cases u <;> first | rfl | cases h)
  · rcases c with (_ | (c | _ | _ | _ | _ | _)) | _ <;> try exact le_rfl
    cases c <;> exact le_rfl
/-- No store, salt, result or peek but in its own call. -/
theorem host_own (c : Outer S P B) (s : State S Z) : (host T X I M opens Z F g c s).Calls
    (fun | .inl (.inl (.inl (.store ..))) | .inl (.inl (.inl (.draw _))) | .inl (.inl (.inl (.result ..))) | .inl (.inl (.inl (.peek ..))) => true | _ => false)
    (match c with
      | .inl (.inr (.run (.store ..))) | .inl (.inr (.draw ..)) | .inl (.inr (.run (.result ..))) | .inl (.inr (.run (.peek ..))) => 1 | _ => 0) := by
  refine (Prog.Calls.of_le ?_ (host_calls T X I M opens Z F g
    (fun | .inl (.inl (.store ..)) | .inl (.inl (.draw _)) | .inl (.inl (.result ..)) | .inl (.inl (.peek ..)) => true | _ => false)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (lk := 0) (fun _ => le_rfl) c s)).mono ?_
  · rintro (((u | _) | _) | _) h <;> first | cases h | (cases u <;> first | rfl | cases h)
  · rcases c with (_ | (c | _ | _ | _ | _ | _)) | _ <;> try exact le_rfl
    cases c <;> exact le_rfl

theorem looks : Looks := by
  intro G _ Y S P T X I M B RB opens Z α A n h
  refine Spend.calls (Spend.zero (Spend.sample _ _) fun u => Spend.aside _ (Spend.map (Spend.serve (fun c s => ?_) (Prog.Spent.of_calls h) _)))
  refine Spend.mono (Spend.of_le ?_ (Prog.Spent.of_calls (host_looks T X I M opens Z _ _ c s))) ?_
  · rintro ((_ | _ | _) | _) <;> exact le_rfl
  · rcases c with (_ | (c | _ | _ | _ | _ | _)) | _ <;> try exact le_rfl
    cases c <;> exact le_rfl

/-! ## The functionality -/
/-- A weight on the calls to the hosts, read on the calls of the clerk. -/
def fromCore (v : Core S P → ℕ) : Ask S P → ℕ
  | .func (.inl (.draw i)) => v (.salt i) | .func (.inl (.start _ x _)) => v (.hash (.name x)) | .func (.inr (.hash z)) => v (.hash z)
  | .func _ => 0 | .admit x κ => v (.admit x κ) | .seed c => v (.seed c) | .page y => v (.page y) | .values p rid => v (.values p rid)
  | .keys => v .keys
theorem office_spent (v : Core S P → ℕ) (a : Ask S P) (f : G.Func) : (office X M a f).Spent v (fromCore v a) := by
  have via {β : Type} {p : Prog G.Hash (Hash.Ans G) β} {k} (e : p.Spent (fun z => v (.hash z)) k) :
      (p.via fun z => core (S := S) (P := P) (.hash z)).Spent v k := Spend.via (fun _ => Spend.call le_rfl) e
  rcases a with (u | z) | _ | _ | _ | _ | _
  · cases u
    case draw => exact Spend.ite (Spend.map (Spend.call le_rfl)) trivial
    case start =>
      refine via ?_
      simp only [user]; split
      exacts [trivial, Spend.ite (Spend.last (Spend.call le_rfl) fun _ => trivial) trivial]
    all_goals trivial
  · cases z
    case hash => exact via (Spend.map (Spend.call le_rfl))
    case enter =>
      refine via ?_
      simp only [adversary]
      repeat' first | trivial | exact Spend.map (Spend.sample _ _) | split
    all_goals trivial
  all_goals exact Spend.map (Spend.call le_rfl)
theorem whole_spent {v : Core S P → ℕ} {nm pg vl ad sd m : ℕ} (h : Light (fromCore v) nm pg vl ad sd) {A : Caller S P B RB α}
    (hA : A.Spent (cap (fromCore v) nm pg vl ad sd) m) : (whole X M T I opens Z A).Spent v m := by
  refine Spend.zero (Spend.sample _ _) fun u => Spend.zero (Spend.sample _ _) fun t => Spend.aside _ (Spend.map (Spend.serve (fun c s => ?_) hA _))
  refine Spend.map (Spend.serve (w := onAsk (fromCore v)) ?_ (counter_spent h T X I M opens Z _ _ c _) _)
  rintro (a | z) f
  · exact Spend.via (fun _ => Spend.call le_rfl) (office_spent X M v a f)
  · exact Spend.map (Spend.call le_rfl)

theorem inCounts : InCounts := by
  intro G _ Y S P T X M I B RB opens Z α A most b N p m n pages ⟨⟨hashes, steps, salts, _⟩, raw, reads⟩ fn l
  have adv {v : Core S P → ℕ} (z : G.Adv) (a : ∀ y, z ≠ .hash y) (_ : ∀ k, z ≠ .fix k) : fromCore v (.func (.inr z)) = 0 := by
    cases z <;> first | rfl | exact absurd rfl (a _)
  constructor
  · have e (r : Reach Y.No) (κ) (hr : ∑ k, r.count k ≤ b) : ((Y.pages r κ).via Opened.raw).Spent (onAsk (fromCore (S := S) (P := P) (Core.weight most b))) b :=
      Spend.mono (pages_spent (k := 1) (fun _ => le_rfl) r κ) (by omega)
    refine whole_spent T X I M opens Z (nm := 1) (pg := b) (vl := (most + b) * Fintype.card G.Sets) (ad := 0) (sd := 1 + (most + b))
      ⟨adv, fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => e _ _ pages.1, fun _ _ => e _ _ (pages.2 _), fun _ _ => le_rfl,
        fun _ _ => le_rfl, fun _ => le_rfl, rfl⟩ ?_
    refine Spend.mono (Spend.of_le ?_ (Spend.add (Spend.add (Spend.add (Spend.times (1 + b) hashes) (Spend.times (1 + b) raw))
      (Spend.add (Spend.times (2 * (1 + b) + (most + b) * Fintype.card G.Sets) steps) (Spend.times (1 + b + (most + b)) reads)))
      (Spend.add (Spend.times 1 salts) (Spend.times (1 + (most + b)) fn)))) (le_of_eq (by simp only [l]; ring))
    rintro ((_ | (c | _ | _ | _ | _ | _)) | _)
    rotate_left
    · cases c <;> simp [cap, capRun, capCall, fromCore, Core.weight, Top.mark, Act.mark, Act.hashes, Act.reads, Call.reads] <;> omega
    all_goals simp [cap, fromCore, Core.weight, Top.mark, Act.mark, Act.hashes, Act.reads] <;> omega
  · have e (r : Reach Y.No) (κ) : ((Y.pages r κ).via Opened.raw).Spent (onAsk (fromCore (S := S) (P := P) Core.lays)) 0 := by
      simpa using pages_spent (w := fromCore (S := S) (P := P) Core.lays) (k := 0) (fun _ => le_rfl) r κ
    refine whole_spent T X I M opens Z (nm := 0) (pg := 0) (vl := Fintype.card G.Sets) (ad := 0) (sd := 1)
      ⟨adv, fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => e _ _, fun _ _ => e _ _, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, rfl⟩ ?_
    refine Spend.mono (Spend.of_le ?_ (Spend.add (Spend.add (Spend.times 1 fn) (Spend.times 1 reads)) (Spend.times (Fintype.card G.Sets) steps))) (le_of_eq (by simp only [l]; ring))
    rintro ((_ | (c | _ | _ | _ | _ | _)) | _)
    rotate_left
    · cases c <;> simp [cap, capRun, capCall, fromCore, Core.lays, Top.mark, Act.mark]
    all_goals simp [cap, fromCore, Core.lays, Top.mark, Act.mark, Act.reads]

end MoulinTables.Opened
