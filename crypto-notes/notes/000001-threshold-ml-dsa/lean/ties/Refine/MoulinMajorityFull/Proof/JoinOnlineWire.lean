import Refine.MoulinMajorityFull.Proof.JoinSettlePost
import Refine.MoulinMajorityFull.Proof.StartEval
import MoulinMajority.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem wireAt_online (c : ℕ) (data : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    wireAt k X ch (.sign c data) w b f = (let y := Msg.runW k X ch (act k (.sign c data)) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) :=
  rfl

theorem vaultAt_online (e : ℕ) (ts : List ℕ) (msg : Bytes) (b : GameState G × Safe G × KemState G) (f : Feed) :
    vaultAt k X ch (.sign e ts msg) b f =
      (let y := coreAt X ch (.move (.online (.sign e ts msg))) b.1 f; (y.1, (y.2.1, b.2), y.2.2)) := by
  simp only [vaultAt, Vault.answer, bare]; rfl

theorem online_runW_get (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (get : W G (Wires G)) w b f = ((some w, w), b, f) := rfl
theorem runW_set (w w' : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (set w' : W G PUnit) w b f = ((some ⟨⟩, w'), b, f) := rfl
theorem runW_hash (s : String) (parts : List Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (Hash s parts) w b f = ((some (List.ofFn (X.fn (.hash (encode (label s :: parts))))), w), b, f) := rfl

def onlineLink (l : Link G) (n : ℕ) (dg : Bytes) (tries : ℕ) : Link G :=
  { l with
    runBelow := .inr n
    digest := dg
    start := l.n
    attempts := tries
    live := 0
    picks := [] }

theorem runW_online (c : ℕ) (data : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Link G) (e : ℕ)
    (rid ts' msg : Bytes) (hl : w.links[c]? = some l) (hdec : decodeParts data = some [rid, ts', msg])
    (hat : l.runBelow = .inr e) (hr : rid = l.sid ∧ ts' = counted (ts'.tail.map (·.val))) (bd : Message G) (z' : GameState G)
    (hc : coreAt X ch (.move (.online (.sign e (ts'.tail.map (·.val)) msg))) b.1 f = (.sent bd, z', f)) :
    Msg.runW k X ch (act k (.sign c data)) w b f =
      Msg.runW k X ch ((onlineLink l b.1.2.runs.length (List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg])))))
          ts'.tail.length).put w.links.length (.sent bd))
        { w with links := w.links ++ [onlineLink l b.1.2.runs.length
          (List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg]))))) ts'.tail.length] } (z', b.2) f := by
  unfold act
  rw [Msg.runW_bind, online_runW_get]
  try dsimp only
  simp only [hl, hdec, hat]
  rw [Msg.runW_bind]
  simp only [need', if_pos hr, Msg.runW_pure]
  try dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  try dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_online]
  try dsimp only
  rw [hc]
  try dsimp only
  rw [Msg.runW_bind, runW_hash]
  try dsimp only
  rw [Msg.runW_bind, runW_set]
  simp only [List.length_map]
  rfl
end Refine.MoulinMajorityFull
