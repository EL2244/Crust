import Shamir.EndToEnd.SetUp
import Faest.Proof.AvgReg
import Faest.Proof.Bits
/-! The laws of the strings and of the streams, as functions of the stream's name. -/
namespace Faest.Shamir.E2E.Ctr
open Rep3 (K)
open Prog hiding pure bind
variable {n : Nat} {α β ι : Type}

def ofSum : Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ BitVec n → StreamId n
  | .inl i => .own i
  | .inr (.inl p) => .share p.1 p.2
  | .inr (.inr (.inl p)) => .pad p.1 p.2
  | .inr (.inr (.inr Q)) => .group Q

instance : Enum (StreamId n) where
  elems := Enum.elems.map ofSum
  nodup := nodup_map_of_inj Enum.nodup (by
    rintro (a | ⟨a, _⟩ | ⟨a, _⟩ | a) (b | ⟨b, _⟩ | ⟨b, _⟩ | b) h <;> simp_all [ofSum])
  complete s := by
    refine List.mem_map.2 ?_
    cases s with
    | own i => exact ⟨.inl i, Enum.complete _, rfl⟩
    | share i j => exact ⟨.inr (.inl (i, j)), Enum.complete _, rfl⟩
    | pad i j => exact ⟨.inr (.inr (.inl (i, j))), Enum.complete _, rfl⟩
    | group Q => exact ⟨.inr (.inr (.inr Q)), Enum.complete _, rfl⟩

theorem mapList_law [DecidableEq ι] [Enum ι] [Enum α] [Nonempty α] {p : Prog Sig.empty β} {g : α → β}
    (hp : ∀ f, p.expect f = avg fun a => f (g a)) (z : β) {l : List ι} (nd : l.Nodup) (F : (ι → β) → Rat) :
    (mapList (fun _ => p) l).expect (fun L => F fun s => L.getD (l.idxOf s) z) =
      avg fun x : ι → α => F fun s => if s ∈ l then g (x s) else z := by
  induction l generalizing F with
  | nil => simp [mapList, expect_pure, avg_const]
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    simp only [mapList, expect_bind, expect_pure, hp]
    rw [avg_upd a, avg_comm]
    refine avg_congr fun b => ?_
    have := ih nd.2 fun φ => F fun s => if s = a then g b else φ s
    refine Eq.trans (congrArg _ (funext fun L => congrArg F (funext fun s => ?_))) (this.trans (avg_congr fun x => congrArg F (funext fun s => ?_)))
    · by_cases e : s = a
      · subst e; simp
      · simp [List.idxOf_cons, e, beq_false_of_ne (Ne.symm e)]
    · by_cases e : s = a
      · subst e; simp
      · simp [e, upd_ne _ _ e]

def mix (S : ι → Bool) (y x : ι → α) : ι → α := fun s => if S s then y s else x s

theorem avg_mix [Enum ι] [Enum α] [Nonempty α] (S : ι → Bool) (F : (ι → α) → Rat) :
    (avg fun y => avg fun x => F (mix S y x)) = avg F := by
  rw [← avg_prod (fun p : (ι → α) × (ι → α) => F (mix S p.1 p.2))]
  have := avg_inj (fun p : (ι → α) × (ι → α) => (mix S p.1 p.2, mix S p.2 p.1)) (fun p q h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
      have a := congrFun h1 s <;> have b := congrFun h2 s <;> cases e : S s <;> simp_all [mix]) fun p => F p.1
  simp only at this
  rw [this, avg_prod]; simp [avg_const]

abbrev Strings (n : Nat) := StreamId n → Seed

def clip (ids : List (StreamId n)) (a : Strings n) : Strings n := fun s => if s ∈ ids then a s else (0, 0)

theorem drawStrings_law {ids : List (StreamId n)} (nd : ids.Nodup) (F : Strings n → Rat) :
    (drawStrings (S := Sig.empty) ids).expect F = avg fun a : Strings n => F (clip ids a) := by
  simp only [drawStrings, bind_eq, pure_eq, expect_bind, expect_pure]
  refine mapList_law (g := id) (fun f => ?_) _ nd F
  simp only [expect_bind, expect_pure, expect_bits]
  rw [avg_prod]
  exact (Reg.gf_mk fun a => avg fun b : BitVec 128 => f (a, ⟨b⟩)).trans (avg_congr fun a => Reg.gf_mk fun b => f (a, b))

theorem lift_drawStrings {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (ids : List (StreamId n)) :
    (drawStrings ids).lift g = drawStrings ids := by
  simp only [drawStrings, bind_eq, pure_eq, lift_bind, lift_mapList, lift_pure, lift_bits]

/-- The first N bits of the stream of a seed. -/
def blockBits (counter : Nat → BitVec 128) (N : Nat) (x : Seed) : BitVec N :=
  bvOfFn N fun k => (aes 128 x.1.val (x.2.val ^^^ counter (k / 128))).getLsbD (k % 128)

theorem ctr_law (counter) (N : Nat) (f : BitVec N → Rat) :
    (Rep3.E2E.ctrStreams (S := Sig.empty) counter N).expect f = avg fun x : Seed => f (blockBits counter N x) := by
  rw [Rep3.E2E.ctrStreams, expect_bind, expect_bits]
  exact ((Reg.gf_mk.prod Reg.gf_mk).comp (Reg.extract2 (m := 256) 0 128 128 128 (by omega) (by omega))) fun x => f (blockBits counter N x)

theorem strings_get {ids : List (StreamId n)} {i j s} (h : s ∈ common ids i j) (g : Strings n) :
    (strings ids g i j).getD (2 * (common ids i j).idxOf s + 0) 0 = (g s).1 ∧
    (strings ids g i j).getD (2 * (common ids i j).idxOf s + 1) 0 = (g s).2 := by
  unfold strings
  generalize common ids i j = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : a = s
    · subst e; simp
    · have := ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))
      simpa [List.idxOf_cons, beq_false_of_ne e, Nat.mul_add, Nat.add_assoc] using this

end Faest.Shamir.E2E.Ctr
