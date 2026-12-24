import OutsideTables.Proof.Wire.Gates.Tools
import OutsideTables.Proof.Wire.Plan

/-! # The last boards: which cells a post calls, and what a message changes -/
noncomputable section
namespace OutsideTables.Wire.Gates
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs)
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (leaves_bind leaves_all)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}

/-! ## Counted cells -/
/-- The calls of `G` on commitments. -/
def mark : Cell R → Bool | .inr (.oracle (.commit ..)) | .inr (.oracle (.show ..)) => true | _ => false
abbrev weight : Cell R → ℕ := fun c => (mark c).toNat
def price : Post R → ℕ | .oracle _ => 1 | .seeds .. | .show .. => p.h + 1 | _ => 0
theorem costs_each {Q β : Type} {A : Q → Type} {c : Q → ℕ} {n k : ℕ} {f : Fin n → Prog Q A β} (h : ∀ i, Costs c (f i) k) :
    Costs c (each n f) (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind (fun _ => (ih fun i => h i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
section Free
variable {Q α β ι : Type} {A : Q → Type} {c : Q → ℕ}
theorem free_bind {q : Prog Q A α} {f : α → Prog Q A β} (h : Costs c q 0) (h' : ∀ x, Costs c (f x) 0) : Costs c (q >>= f) 0 := h.bind h' le_rfl
theorem free_each {n : ℕ} {f : Fin n → Prog Q A β} (h : ∀ i, Costs c (f i) 0) : Costs c (each n f) 0 := (costs_each h).le (by simp)
theorem free_pure (a : α) : Costs c (pure a : Prog Q A α) 0 := trivial
theorem free_mapM {f : ι → Prog Q A β} (h : ∀ i, Costs c (f i) 0) (l : List ι) : Costs c (l.mapM f) 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact free_bind (h a) fun _ => free_bind ih fun _ => free_pure _
end Free
theorem costs_mine {z : Own R} (h : mark (.inr z) = false) : Costs weight (mine z : Work R _) 0 := Costs.call (by simp [h])
theorem costs_read (M : Notes R) (z : Oracle R) : Costs weight (M.read z : Work R _) (weight (.inr (.oracle z))) := by
  unfold Notes.read; cases M.set z
  exacts [Costs.call le_rfl, trivial]
theorem costs_rows (z : Home p) (a) : Costs weight (rowsOf z a : Work R _) 0 := (costs_mine rfl).map
theorem costs_rest (W : Desk R) (l : Label R) : Costs weight (rest C W l : Work R _) 0 :=
  free_bind (free_each fun _ => costs_mine rfl) fun _ => free_pure _
theorem costs_handing (W : Desk R) (M : Notes R) (a b x) : Costs weight (handing C Cs W M a b x : Work R _) 0 := by
  refine free_bind (free_each fun i => Costs.ite (free_bind (costs_rows ..) fun _ => free_bind (costs_mine rfl) fun _ =>
    free_bind (Costs.sample _ 0) fun _ => free_pure _) (free_pure _)) fun _ => ?_
  refine free_bind (free_each fun i => Costs.ite (costs_rows ..) (free_pure _)) fun _ => ?_
  refine free_bind (free_each fun i => Costs.ite (costs_mine rfl).map (free_pure _)) fun _ => ?_
  exact free_bind (free_each fun i => Costs.ite (costs_mine rfl) (free_pure _)) fun _ => free_pure _
theorem costs_closing {σ : Type} (W : Desk R) (M : Notes R) (l i c v v' e u) (f : σ → Option (Vec 5 Fq) × σ) (s : σ) :
    Costs weight (closing C Cs W M l i c v v' e u (fun s => pure (f s)) s : Work R _) 0 := by
  refine free_bind (costs_rest ..) fun _ => free_bind (costs_rest ..) fun _ => Costs.ite (free_pure _) (Costs.ite (free_pure _) ?_)
  refine free_bind (free_pure _) fun _ => free_bind (costs_mine rfl) fun _ =>
    free_bind (free_each fun _ => Costs.ite (costs_read ..) (free_pure _)) fun _ => ?_
  dsimp only
  split
  · exact free_bind (free_mapM (fun _ => costs_read ..) _) fun _ => free_bind (costs_rest ..) fun _ => free_bind (costs_mine rfl) fun _ => free_pure _
  · exact free_pure _
theorem costs_fake {σ : Type} (W : Desk R) (M : Notes R) (j l e v) (f : σ → Option (Vec 5 Fq) × σ) (s : σ) :
    Costs weight (fake C Cs W M j l e v (fun s => pure (f s)) s : Work R _) 0 := by
  refine Costs.ite (free_pure _) (free_bind (Costs.sample _ 0) fun u => ?_)
  dsimp only
  split_ifs
  · refine free_bind (Costs.map ?_) fun _ => free_pure _
    cases l
    exacts [free_bind (costs_mine rfl) fun _ => free_pure _, (costs_rest ..).map, free_pure _, costs_closing .., (costs_mine rfl).map]
  · exact free_bind (free_pure _) fun _ => free_pure _
theorem costs_send (g : Prop) (j l) (B : Board R) : Costs weight ((lockForm C Cs g).send j l B) 0 := by
  refine free_bind (Costs.sample _ 0) fun _ => ?_
  cases l <;> exact free_bind (costs_fake (f := fun s => (_, _)) ..) fun _ => free_pure _
theorem costs_board (g : Prop) (x : Post R) (B : Board R) : Costs weight (board C Cs cap (lockForm C Cs g) x B) (price x) := by
  have one (z : Oracle R) : Costs weight (B.read z : Work R _) 1 := (costs_read _ z).le (Bool.toNat_le _)
  have all {β : Type} {f : p.Place → Work R β} (h : ∀ t, Costs weight (f t) 1) : Costs weight (each (p.h + 1) f) (p.h + 1) := (costs_each h).le (by simp)
  unfold board
  refine Costs.ite ?_ trivial
  cases x with
  | oracle z => exact (one z).map
  | mac => exact (costs_mine rfl).map
  | key => trivial
  | enrol => exact (costs_rows ..).map
  | hand => exact (costs_handing ..).map.map
  | send j l => exact costs_send g j l B
  | seeds j l e => exact (all fun t => one (.commit l.coin (p.keeper (.coin l.coin) t) (e t))).map.map
  | «show» j l i b κ c => exact (all fun t => one (.show (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t) b (κ t))).map

/-! ## What a message changes -/
/-- The notes keep who has sent, the calls and the commitments, and each new value over `G` meets `New`. -/
structure Kept (M M' : Notes R) (New : Oracle R → Prop) : Prop where
  (who : M'.who = M.who) (log : M'.log = M.log) (given : M'.given = M.given) (set : ∀ z, M'.set z ≠ none → M.set z ≠ none ∨ New z)
theorem Kept.refl (M : Notes R) (New) : Kept M M New := ⟨rfl, rfl, rfl, fun _ => .inl⟩
theorem Kept.put {M M' : Notes R} {New} (k : Kept M M' New) {z : Oracle R} (h : New z) (v) : Kept M (M'.put z v) New :=
  ⟨k.who, k.log, k.given, fun y hy => by
    by_cases e : y = z
    exacts [.inr (e ▸ h), k.set y (by simpa [Notes.put, update_of_ne e] using hy)]⟩
theorem Kept.fold {ι : Type} {M M' : Notes R} {New} (k : Kept M M' New) {z : ι → Oracle R} (v : (t : ι) → (z t).Val) {L : List ι}
    (h : ∀ t ∈ L, New (z t)) : Kept M (L.foldl (fun M t => M.put (z t) (v t)) M') New := by
  induction L generalizing M' with
  | nil => exact k
  | cons a L ih => exact ih (k.put (h a (by simp)) _) fun t ht => h t (by simp [ht])
theorem leaves_ite {Q α : Type} {A : Q → Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {q q' : Prog Q A α} (h : Leaves P q) (h' : Leaves P q') :
    Leaves P (if c then q else q') := by split <;> assumption
theorem leaves_map {Q α β : Type} {A : Q → Type} {P : β → Prop} {q : Prog Q A α} {f : α → β} (h : Leaves (fun a => P (f a)) q) : Leaves P (f <$> q) :=
  leaves_bind h fun _ k => k
abbrev Released (p : Profile) := Set (Listing p × ℕ × Bool)
/-- What an Answer may set. -/
def Shows (l : Listing p) (i : ℕ) (s : Released p) : Oracle R → Prop
  | .commit .. => False | .show n _ b _ => n = (l.at i).attempt ∧ (l, i, b) ∈ s | _ => True
theorem closing_kept (W : Desk R) (M : Notes R) (l i c v v' e u z) (s : Released p) :
    Leaves (fun r => s ⊆ r.2.2 ∧ Kept M r.2.1 (Shows l i r.2.2))
      (closing C Cs W M l i c v v' e u (fun s => pure (z, insert (l, i, z.isSome) s)) s : Work R _) := by
  refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
  refine leaves_ite ⟨subset_rfl, .refl ..⟩ (leaves_ite ⟨subset_rfl, .refl ..⟩ ?_)
  rw [pure_bind]
  refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
  dsimp only
  split
  · refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
    exact ⟨Set.subset_insert _ _, ((Kept.refl ..).fold _ fun t _ => ⟨rfl, Set.mem_insert _ _⟩).put trivial _⟩
  · exact ⟨Set.subset_insert _ _, (Kept.refl ..).fold _ fun t _ => ⟨rfl, Set.mem_insert _ _⟩⟩
/-- What the last message under a label may set. -/
def New (C : Finset p.Helper) (e : Seeds p) (s : Released p) : Label R → Oracle R → Prop
  | .list l, .commit n a x => n = l.coin ∧ a ∉ C ∧ ∃ t, p.keeper (.coin n) t = a ∧ x = e t
  | .answer l i .., z => Shows l i s z
  | _, .commit .. | _, .show .. => False
  | _, _ => True
/-- The index that a release under the label names. -/
def index : Label R → ℕ | .mask _ i _ | .answer _ i .. => i | _ => 0
theorem fake_kept (W : Desk R) (M : Notes R) (j) (l : Label R) (e v z) (s : Released p) :
    Leaves (fun r => s ⊆ r.2.2 ∧ r.2.1.who = update M.who l (insert j (M.who l)) ∧
        Kept M { r.2.1 with who := M.who } fun y => (l.listing.signers \ Cs).erase j ⊆ M.who l ∧ New C e r.2.2 l y)
      (fake C Cs W M j l e v (fun s => pure (z, insert (l.listing, index l, z.isSome) s)) s : Work R _) := by
  unfold fake
  split_ifs with h
  · exact ⟨subset_rfl, by rw [insert_eq_of_mem h, update_eq_self], .refl ..⟩
  refine leaves_bind (leaves_all _) fun u _ => ?_
  dsimp only
  split_ifs with last
  swap
  · exact ⟨subset_rfl, rfl, rfl, rfl, rfl, fun _ => .inl⟩
  refine leaves_bind (P := fun r => s ⊆ r.2.2 ∧ Kept M r.2.1 (New C e r.2.2 l)) ?_ fun r k =>
    ⟨k.1, by rw [k.2.who], rfl, k.2.log, k.2.given, fun y hy => (k.2.set y hy).imp_right fun n => ⟨last, n⟩⟩
  refine leaves_map ?_
  cases l with
  | list l => exact leaves_bind (leaves_all _) fun _ _ => ⟨subset_rfl, (Kept.refl ..).fold _ fun t ht => ⟨rfl, by simpa using ht, t, rfl, rfl⟩⟩
  | mask => exact leaves_bind (leaves_all _) fun _ _ => ⟨subset_rfl, .refl ..⟩
  | «open» => exact ⟨subset_rfl, .refl ..⟩
  | answer l i c v' y => exact closing_kept W M l i c v v' y u z s
  | respond => exact leaves_bind (leaves_all _) fun _ _ => ⟨subset_rfl, .refl ..⟩
/-- The board after a message. -/
structure Sent (C : Finset p.Helper) (Cs : Finset p.Holder) (B B' : Board R) (j : p.Holder) (l : Label R) (e : Seeds p) : Prop where
  (who : B'.who = update B.who l (insert j (B.who l))) (log : B'.log = B.log) (given : B'.given = B.given)
  (jobs : B'.jobs = B.jobs) (handed : B'.handed = B.handed) (released : B.released ⊆ B'.released)
  set : ∀ z, B'.set z ≠ none → B.set z ≠ none ∨ (l.listing.signers \ Cs).erase j ⊆ B.who l ∧ New C e B'.released l z
  mix : ∃ u, e = l.listing.mix C (B.found C l.listing) u
  settled : B'.settled = if l = .list l.listing ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l ∧ (B.found C l.listing).isSome then
    update B.settled l.listing (some e) else B.settled
theorem send_sent (g : Prop) (j l) (B : Board R) : Leaves (fun r => ∃ e, Sent C Cs B r.2 j l e) ((lockForm C Cs g).send j l B) := by
  refine leaves_bind (leaves_all _) fun u _ => ?_
  cases l <;> exact leaves_bind (fake_kept ..) fun r k => ⟨_, k.2.1, k.2.2.log, k.2.2.given, rfl, rfl, k.1, k.2.2.set, ⟨u, rfl⟩, rfl⟩

end OutsideTables.Wire.Gates
