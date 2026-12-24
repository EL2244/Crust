import MoulinMajority.Witness.Bytes.RunKeyLateSeat
import MoulinMajority.Witness.Bytes.RunLayer
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Sit kit keyTask dgOf lvl lvl_next Walks)
open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

def klTrace0 (h : Bytes → Dig) (pk : Sit → Bytes) (j : Sit) : Trace KG :=
  { party := j, parts := keyTask (yOf h pk), r := ⟨[], [], 0, 0, []⟩, new := yOf h pk, makes := true, joins := true }
structure KlStart (Lv : ℕ) (g : Gt kit Lv) (tab : ByteMove.Wit.Tab kit) (h : Bytes → Dig) (pk : Sit → Bytes) (S : Script)
    (Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h) (ct : Sit → Sit → Bytes) (d : Hosts KG) (w : Wires KG)
    (m : ByteMove.Run.Below) : Prop where
  table : ∀ v, (g (.inr v) : (game kit Lv).V v) = tab v
  hash : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x
  ora : ∀ q : Box.Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = S.g q
  sound : Sound tab Lo
  ok : S.Ok
  steps : Steps S Lo
  rid : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid
  nonce : ∀ i, (S.ν i).length = 64
  round : Round S ct tab Lo pk 0 ∅ w m
  traces : d.traces = List.ofFn fun j : Sit => klTrace0 h pk j
  disk : d.disk = []

def klS (i : ℕ) (hi : i < 3) : Sit := ⟨i, hi⟩
def klRound (R : ByteMove.Run.Lap) (n : ℕ) : List (ByteMove KG) := [R.move n (klS 0 (by decide)), R.move n (klS 1 (by decide)),
  R.move n (klS 2 (by decide))]
def klMoves (R : ByteMove.Run.Lap) (N : ℕ) : List (ByteMove KG) := (List.range N).flatMap (klRound R)

theorem kl_lay0 {S : Script} {h : Bytes → Dig} {pk : Sit → Bytes} {d : Hosts KG}
    (tr : d.traces = List.ofFn fun j : Sit => klTrace0 h pk j) (dk : d.disk = []) : KlLay S h pk 0 ∅ d := by
  refine ⟨fun j => ⟨klTrace0 h pk j, ?_, ?_⟩, fun e me => by simp [dk] at me, fun j e => by simp [lvl] at e⟩
  · rw [tr, List.getElem?_ofFn]; simp
  · rw [show lvl 0 ∅ j = 0 by simp [lvl]]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e => absurd e (by decide), rfl⟩
theorem kl_lay_next {S : Script} {h : Bytes → Dig} {pk : Sit → Bytes} {n : ℕ} {d : Hosts KG}
    (ly : KlLay S h pk n univ d) : KlLay S h pk (n + 1) ∅ d :=
  ⟨fun j => by rw [lvl_next]; exact ly.traces j, fun e me => by rw [lvl_next]; exact ly.disk e me,
    fun j e => ly.stored j (by rwa [← lvl_next])⟩

end MoulinMajority.OnBytes.Witness
