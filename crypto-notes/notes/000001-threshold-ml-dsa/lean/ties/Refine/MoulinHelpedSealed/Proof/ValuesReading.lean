import Refine.MoulinHelpedSealed.Proof.ValuesRuns
import Refine.MoulinHelpedSealed.Layer.Proof.Layer
import Refine.MoulinHelpedSealed.Layer.Proof.Model
import Refine.MoulinHelpedSealed.Layer.Statement.Starts
/-! # The reading of the claims on the layer at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
open MoulinHelped.Sessions (Mac)
open Refine.HelpedLayer (Reading closedBytes drawnBytes)
namespace Fixed
variable (F : Fixed G V)
/-- The reading with these tables, keys and numbers. -/
def reading (purpose : Bytes) (common : Broadcast G → Bytes) (own : (Bool → Party G → Vals) → (Party G → Mac) → Bytes) (listed : List (Party G)) :
    Reading G := ⟨F.X, purpose, F.N.key, G.point, common, own, listed, fun x => x.law.support_nonempty.some⟩
def oldLabel : Label → HelpedLayer.Label | .view => .view | .failed => .failed
/-- The process as the claims on the layer name it. -/
def oldProc (a : Proc G) : HelpedLayer.Proc G := ⟨a.t, a.source, a.nonce, a.rid, a.first, a.th, a.past, a.age, a.live, a.memory, a.phase⟩
theorem old_depth (a : Proc G) : (oldProc a).depth = a.depth := rfl
theorem old_others (s : Finset (Party G)) (i) : HelpedLayer.others s i = others s i := rfl
theorem old_taggers (t : MoulinHelped.Task G) (d) : HelpedLayer.taggers t d = taggers t d := rfl
theorem printed_sealed (i) (D : Form G V) (f z) : printed i D f (.sealed z) = .octets (closedBytes z) := rfl
variable {F} {purpose common own listed} {keys : Party G → Dig} {hedge : Dig} {a b : Party G} {s : Finset (Party G)}
theorem read_mark {k l v} (ha : F.In a) (hb : F.In b) :
    (F.reading purpose common own listed).point (.keyed k (.mark (oldLabel l) a b v)) = F.point (.keyed k (.mark l a b v)) := by
  rw [point_mark ha hb]; cases l <;> rfl
theorem read_markHash {v y} (ha : F.In a) (hb : F.In b) :
    (F.reading purpose common own listed).point (.markHash v a b y) = F.point (.markHash v a b y) := by rw [point_markHash ha hb]; rfl
theorem read_cover {l sum v} (ha : F.In a) :
    (F.reading purpose common own listed).point (.cover (oldLabel l) sum v a) = F.point (.cover l sum v a) := by
  rw [point_cover ha]; cases l <;> exact nth_self _
theorem mem_others {i j : Party G} : j ∈ others s i ↔ j ≠ i ∧ j ∈ s := by simp [others]
section
variable (hi : F.In F.i) (hs : ∀ j ∈ s, F.In j) (hk : ∀ j ∈ s, j ≠ F.i → keys j = F.key j)
include hi hs hk
theorem read_from (l v) : (HelpedLayer.others s F.i).map (fun j => (F.reading purpose common own listed).point (.keyed (keys j) (.mark (oldLabel l) j F.i v))) =
    (others s F.i).map (F.markFrom l v) :=
  List.map_congr_left fun j m => by rw [hk j (mem_others.1 m).2 (mem_others.1 m).1]; exact read_mark (hs j (mem_others.1 m).2) hi
theorem read_due (v) : (F.reading purpose common own listed).due F.i keys v s = total ((others s F.i).map (F.markFrom .view v)) :=
  congrArg total (read_from hi hs hk .view v)
theorem due_read (v y) : F.asks (.due v s y) = decide (y = (F.reading purpose common own listed).due F.i keys v s) := by
  rw [asks_due, read_due hi hs hk]
theorem read_close (l v last m) : (F.reading purpose common own listed).asks F.i keys hedge (.close (oldLabel l) v s last m) = F.asks (.close l v s last m) := by
  rw [HelpedLayer.asks_close, asks_close]
  dsimp only
  rw [read_from hi hs hk, read_cover hi]
  refine Prod.ext (List.map_congr_left fun j m => ?_) (Prod.ext ?_ rfl)
  · rw [hk j (mem_others.1 m).2 (mem_others.1 m).1]; exact read_mark hi (hs j (mem_others.1 m).2)
  · refine if_congr Iff.rfl (List.map_congr_left fun j m => ?_) rfl
    have := mem_others.1 m
    rw [hk j this.2 this.1, read_mark (hs j this.2) hi, read_markHash (hs j this.2) hi]; rfl
theorem read_view_close (v last m) : (F.reading purpose common own listed).asks F.i keys hedge (.close .view v s last m) = F.asks (.close .view v s last m) :=
  read_close hi hs hk .view v last m
theorem read_failed_close (v last m) : (F.reading purpose common own listed).asks F.i keys hedge (.close .failed v s last m) = F.asks (.close .failed v s last m) :=
  read_close hi hs hk .failed v last m
end
/-- Handed tags: both processes name the first party whose tag is false. -/
theorem read_handed (p : Proc G) (marks) (hi : F.In F.i) (hs : ∀ j ∈ taggers p.t p.depth, F.In j) (hk : ∀ j ∈ taggers p.t p.depth, j ≠ F.i → keys j = F.key j) :
    ∃ o : Option (Party G), (∀ j ∈ o, j ∈ taggers p.t p.depth) ∧ F.runs (p.handed F.i marks) = some (o.elim .nothing .complaint, { p with live := false }) ∧
      (F.reading purpose common own listed).runs F.i keys hedge ((oldProc p).handed F.i marks) = some (o.elim .nothing .complaint, { oldProc p with live := false }) := by
  refine ⟨_, fun j m => (mem_others.1 (List.mem_of_find?_eq_some m)).2, runs_handed F p marks, ?_⟩
  rw [HelpedLayer.runs_handed]
  congr 3
  refine List.find?_congr fun j m => ?_
  have := mem_others.1 m
  rw [hk j this.2 this.1]; exact congrArg (fun u => !decide (marks j = u)) (read_mark (l := .view) (hs j this.2) hi)
theorem read_part {h t} {sum : Option Mark} (hl : (own h t).length < 2 ^ 63) :
    (F.reading purpose common own listed).asks F.i keys hedge (.hash (.part h t sum)) = F.point (.hash (.part (own h t ++ sum.elim [] List.ofFn))) := by
  rw [point_part (by rw [List.length_append]; cases sum <;> simp only [Option.elim, List.length_ofFn, List.length_nil] <;> omega)]; rfl
theorem read_view {th r} {list : Party G → Dig} (hl : (common r).length < 2 ^ 64) (hn : listed.length < 2 ^ 32) :
    (F.reading purpose common own listed).asks F.i keys hedge (.hash (.view th r list)) = F.point (.hash (.view th (common r) (listed.map list))) := by
  rw [point_view hl (by simpa using hn), List.flatMap_map]; exact nth_self _
section
variable {p k : ℕ} {seed : Dig} (hi : F.In F.i) (hp : p < 2 ^ 64) (hk : k < 256)
include hi hp hk
omit hi in
theorem read_draw : (F.reading [.ofNat 256 k, 0] common own listed).point (.draw F.store.2.2 (p, seed)) = F.drawn (p + 2 ^ 64 * k, seed) := by
  rw [drawn, point_draw hp hk]; rfl
theorem read_nonce : (F.reading [.ofNat 256 k, 0] common own listed).asks F.i keys F.store.2.2 (.nonce (p, seed)) = F.asks (.nonce (p + 2 ^ 64 * k, seed)) := by
  rw [asks_nonce, ← read_draw hp hk (common := common) (own := own) (listed := listed), show (p + 2 ^ 64 * k, seed).1 % 2 ^ 64 = p by dsimp only; omega, point_nonce hi hp]; rfl
theorem read_secret : (F.reading [.ofNat 256 k, 0] common own listed).point
    (.secret ((F.reading [.ofNat 256 k, 0] common own listed).point (.draw F.store.2.2 (p, seed))) F.i p) = F.secret (p + 2 ^ 64 * k, seed) := by
  rw [secret, read_draw hp hk, show (p + 2 ^ 64 * k, seed).1 % 2 ^ 64 = p by dsimp only; omega, point_secret hi hp]; rfl
theorem read_drawn : drawnBytes (F.reading [.ofNat 256 k, 0] common own listed) F.i keys F.store.2.2 (p, seed) =
    List.ofFn (F.asks (.nonce (p + 2 ^ 64 * k, seed))) ++ List.ofFn (F.secret (p + 2 ^ 64 * k, seed)) := by
  rw [drawnBytes, read_nonce hi hp hk, read_secret hi hp hk]
theorem read_seeds (th) : (F.reading [.ofNat 256 k, 0] common own listed).asks F.i keys F.store.2.2 (.seeds (p, seed) th) = F.asks (.seeds (p + 2 ^ 64 * k, seed) th) := by
  rw [asks_seeds, ← read_secret hi hp hk (common := common) (own := own) (listed := listed), point_seeds hi]; rfl
end
end Fixed
end Refine.MoulinHelpedSealed
