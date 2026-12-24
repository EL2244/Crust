import RobustTables.Proof.Batches.Over.Basic
import RobustTables.Proof.After.Eval
import MoulinTables.Proof.Engine.Late.Book

/-! # After the message: own points give the values that named points, values and tables give -/
noncomputable section
namespace RobustTables.Batch.Over.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (Chal coupled_maps coupled_binds)
open RobustTables.After (Wires Lates secs secsOf padded lockOf bodyOf streamOf tagsOf)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {ε : ℝ}

/-- The tables of the code on messages, and those after the message. -/
def wires (g : Ora Y) : Wires Y.firm := fun z => g (.inl (.inl (.inr z)))
def lates (g : Ora Y) : Lates Y.firm := fun z => g (.inl (.inr z))
variable (g : Ora Y) (key : Key) (V : Vault p) (j : p.Party) (σ σ' : Setting F.R)
variable (C') in
/-- The party holds the attempt and the kit at a position. -/
def HoldsAt (v : View p) (i : ℕ) : Prop := Matches C' g V j (σ.attempt v i) (σ'.attempt v i) (.attempt (position v i).attempt) ∧
  Second C' V j (σ.attempt v i) (σ'.attempt v i) (position v i).attempt ∧ Matches C' g V j (σ.kit v i) (σ'.kit v i) (.kit (position v i).kit)
variable (C') in
/-- The party holds the key, the coin of a list and the items at its first n positions. -/
structure Reads (v : View p) (n : ℕ) : Prop where
  key : KeyMatches C' j σ.key σ'.key key
  chals : σ.chals = σ'.chals
  coin : Matches C' g V j (σ.coin v) (σ'.coin v) (.coin v.list.coin)
  short : n ≤ 16
  items : ∀ i < n, HoldsAt C' g V j σ σ' v i
variable {g key V j σ σ'} {v : View p} {n : ℕ}
theorem Reads.list (r : Reads C' g key V j σ σ' v n) {u : View p} (e : u.list = v.list) : Reads C' g key V j σ σ' u n := by
  obtain ⟨l, _, _⟩ := u; obtain ⟨l', _, _⟩ := v
  obtain rfl : l = l' := e
  exact ⟨r.key, r.chals, r.coin, r.short, r.items⟩
theorem fill_own {R : Type} [CommRing R] {π : Points p.Party R} {a : R} (h : π.Slot a) (x : R) (y : p.Party → R) : π.fill a {j} x y j = y j :=
  Points.fill_mem h _ _ (mem_singleton_self j)

variable (hR : F.R.Ok ε) (r : Reads C' g key V j σ σ' v n) (o : Values F.R)
section
include r
theorem seeds_eq {i} (hi : i < n) (s) : (σ.kit v i).seeds {j} s j = (σ'.kit v i).seeds C'.1 (g.kitKeys (position v i).kit) j :=
  (if_pos (mem_singleton_self j)).trans (r.items i hi).2.2.2.2.2.2.2.1
theorem accept_eq {i} (hi : i < n) (s) : (σ.kit v i).accept {j} s j = (σ'.kit v i).accept C'.1 (g.kitKeys (position v i).kit) j := by
  simp only [Named.accept, seeds_eq r hi]
theorem secs_at {i} (hi : i < n) : (secs (wires g) v).2 (.ofNat 16 i) = g.kitKeys (position v i).kit :=
  congrArg (fun n => g.kitKeys (position v n).kit) (Nat.mod_eq_of_lt (hi.trans_le r.short))
theorem chain_eq (s) (hd : done v ≤ n) {i : Fin 16} (hi : i.val ≤ n) : σ.chain {j} v s i j = σ'.chain C'.1 v (secs (wires g) v) i j := by
  refine Prod.ext ((if_pos (mem_singleton_self j)).trans r.coin.2.2) (Prod.ext ?_ ?_)
  · simp only [Setting.chain]
    split_ifs
    · refine List.map_congr_left fun x hx => ?_
      have := Run.Late.starts_lt _ _ x hx
      have lx : x < n := lt_of_lt_of_le (by simpa [done] using this) hd
      rw [secs_at r lx]
      exact (if_pos (mem_singleton_self j)).trans (r.items x lx).2.2.2.2.2.2.2.2
    · rfl
  · simp only [Setting.chain]
    refine List.map_congr_left fun x hx => ?_
    have lx : x < n := (List.mem_range.1 hx).trans_le hi
    rw [secs_at r lx, seeds_eq r lx]
include hR
theorem masked_eq {i} (hi : i < n) : σ.masked {j} v o i j = σ'.masked C'.1 v (values key V) i j := by
  obtain ⟨-, b, c⟩ := r.items i hi
  simp only [Setting.masked, Wire.masked, fill_own hR.zero.2.1, values, r.key.2, b _, c.2.1, r.chals]
theorem lane_eq {i} (hi : i < n) (s₁ μ : Vec 5 Fq) (c : Chal) (l s) (e : l.val % (p.T - p.f) = s.val) :
    F.R.ptsQ.fill (F.R.lanes.x s) {j} (μ l) ((σ.attempt v i).μ · l) j + scale c (fun l => F.R.ptsQ.fill (F.R.lanes.x s) {j} (s₁ l) (σ.key.s₁ s · l) j) l =
      F.R.ptsQ.fill (F.R.lanes.x s) C'.1 ((V.nonces (position v i).attempt).mask l) ((σ'.attempt v i).μ · l) j +
        scale c (fun l => F.R.ptsQ.fill (F.R.lanes.x s) C'.1 (modq key.2.1 l) (σ'.key.s₁ s · l) j) l := by
  simp only [fill_own (hR.lanes s), (r.items i hi).1.2.2.2.2 l s e, r.key.1]; rfl
theorem response_eq {i} (hi : i < n) : σ.response {j} v o i j = σ'.response C'.1 v (values key V) i j := by
  funext t
  simp only [Setting.response, Wire.response, r.chals]
  exact sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l h => lane_eq hR r hi _ _ _ l s (mem_filter.1 h).2.2)
theorem places_eq {i} (hi : i < n) (s₁ μ : Vec 5 Fq) (c : Chal) : places (X := Y.firm) {j} σ.key (σ.attempt v i) s₁ μ c j =
    places (X := Y.firm) C'.1 σ'.key (σ'.attempt v i) (modq key.2.1) (V.nonces (position v i).attempt).mask c j := by
  funext l
  exact sum_congr rfl fun s h => lane_eq hR r hi _ _ _ l s (mem_filter.1 h).2.symm
theorem list_eq (s s' O) : term {j} σ o 0 s j (.list v.list) O = term C'.1 σ' (values key V) 0 s' j (.list v.list) O := by
  have c := r.coin.1
  simp only [term, fill_own hR.zero.1, values]
  exact congrArg (fun z : F.R.K × F.R.K => (F.R.ptsK.weight 0 O j * z.1, F.R.ptsK.weight 0 O j * z.2)) c
theorem step_eq (ht : v.total ≤ n) (s) (P : Finset p.Party → Label.Msg F.R (.step v)) :
    (Label.gather j (.step v) fun O => term {j} σ o 0 s j (.step v) O + P O) =
      Label.gather j (.step v) fun O => term C'.1 σ' (values key V) 0 (secs (wires g) v) j (.step v) O + P O := by
  have d : done v ≤ v.total := Ends.done_le v
  have t : (v.steps.map (·.2)).sum ≤ n := ht
  have K (a) := fill_own (j := j) (hR.slots a).1
  simp only [Label.gather]
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
    dsimp only <;> split <;> try rfl
  all_goals rename_i hh; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, term]
  · simp only [fill_own hR.zero.1, r.coin.1, r.coin.2.1, values]; rfl
  · rw [masked_eq hR r o (hh.2.trans_le t)]
  · have a := (r.items (sent v) (by omega)).2.2
    simp only [fill_own hR.zero.2.1, a.2.2.2.2.1, secs_at r (show sent v < n by omega)]
    congr 3
    refine sum_congr rfl fun i hi => ?_
    have lt : i.val < n := by have := (mem_filter.1 hi).2.2; omega
    rw [masked_eq hR r o lt, (r.items i lt).2.2.2.2.2.2.1]; rfl
  · have lt : i.val < n := by have := hh.1.2; omega
    have a := (r.items i lt).2.2
    simp only [K, a.1, a.2.2.1, a.2.2.2.1, values]; rfl
end

/-! ## Whole messages -/
variable {γ : Wires Y.firm} (α : Lates Y.firm) (hγ : (∀ z, γ (.hash z) = wires g (.hash z)) ∧ ∀ l, γ (.pads l) = wires g (.pads l))
include hγ in
theorem pad_eq : After.pad C γ α = After.pad C (wires g) α := funext₂ fun l e => by simp only [After.pad, hγ.2]
include hR r
theorem gather_eq (ht : v.total ≤ n) {l} (hl : l ∈ trail v) (s : Secrets F.R) (P : Finset p.Party → l.Msg F.R) :
    (l.gather j fun O => term {j} σ o 0 s j l O + P O) = l.gather j fun O => term C'.1 σ' (values key V) 0 (secs (wires g) v) j l O + P O := by
  rcases After.mem_trail.1 hl with rfl | ⟨m, -, -, rfl⟩
  · simp only [list_eq hR r o s (secs (wires g) v)]
  · exact step_eq hR (r.list (u := upTo v m) rfl) o ((After.upTo_total v m).trans ht) s P
theorem terms_eq (ht : v.total ≤ n) (s : Secrets F.R) :
    gathered (X := Y.firm) j v (term {j} σ o 0 s j) = gathered j v (term C'.1 σ' (values key V) 0 (secs (wires g) v) j) :=
  After.gathered_congr j v fun l hl => by simpa only [add_zero] using gather_eq hR r o ht hl s fun _ => 0
include hγ
/-- The message and the tags of List or of a later request. -/
theorem sent_eq (ht : v.total ≤ n) {l} (hl : l = .list v.list ∨ l = .step v) (f) :
    ((padded C {j} γ α σ o j l, lockOf {j} γ σ o j l) + streamOf {j} γ σ j l, tagsOf (X := Y.firm) {j} σ j f (secsOf γ l) l) =
      ((padded C C'.1 (wires g) α σ' (values key V) j l, lockOf C'.1 (wires g) σ' (values key V) j l) + streamOf C'.1 (wires g) σ' j l,
        tagsOf C'.1 σ' j f (secsOf (wires g) l) l) := by
  rcases hl with rfl | rfl
  · simp only [padded, pad_eq α hγ, list_eq hR r o _ (secsOf (wires g) (.list v.list))]; rfl
  have d : done v ≤ n := (Ends.done_le v).trans ht
  have lt {i : Fin 16} (e : Released v i) : i.val < n := e.2.trans_le d
  have b : bodyOf {j} γ σ j v = bodyOf C'.1 (wires g) σ' j v := funext fun i =>
    if_ctx_congr Iff.rfl (fun e => by rw [chain_eq r _ d (lt e).le, hγ.1]) fun _ => rfl
  refine Prod.ext (congrArg₂ (· + ·) (Prod.ext ?_ (funext fun i => ?_)) (by simp only [streamOf, b])) (Prod.ext ?_ (funext fun i => ?_))
  · simp only [padded, pad_eq α hγ]; exact step_eq hR r o ht _ _
  · exact if_ctx_congr Iff.rfl (fun e => by rw [response_eq hR r o (lt e), accept_eq r (lt e), hγ.1]; rfl) fun _ => rfl
  · refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
    rw [chain_eq r _ d ((Nat.mod_le ..).trans (by omega))]; rfl
  · exact if_ctx_congr Iff.rfl (fun e => by rw [accept_eq r (lt e), seeds_eq r (lt e)]; rfl) fun _ => rfl

end RobustTables.Batch.Over.Late
