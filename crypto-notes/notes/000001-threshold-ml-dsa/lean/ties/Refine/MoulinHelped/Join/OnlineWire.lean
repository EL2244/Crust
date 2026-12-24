import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.StartEval
open MoulinHelped
noncomputable section
namespace Refine.Helped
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

def onlineLink (l : Link G) (n : ℕ) (dg : Bytes) (attempts : ℕ) (b : Bool) : Link G :=
  { l with
    runBelow := .inr n
    digest := dg
    start := l.n
    attempts := attempts
    live := 0
    picks := []
    fast := b }

/-- The wire opens an online phase of either kind: v is the vault's call, which gives the first message. -/
theorem runW_online (c : ℕ) (data : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Link G) (e : ℕ)
    (sid ts' msg : Bytes) (kind : Fin 256) (hl : w.links[c]? = some l) (hdec : decodeParts data = some [sid, ts', msg, [kind]])
    (hat : l.runBelow = .inr e) (hr : sid = l.sid ∧ ts' = counted (ts'.tail.map (·.val)) ∧ (kind = 1 ∨ kind = 2) ∧ l.attempts = 0 ∧ ts'.tail.length ∈ Icc 1 32)
    (l' : Link G) (e' : l' = { onlineLink l b.1.2.runs.length (List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg, [kind]])))))
      ts'.tail.length (decide (kind = 1)) with picks := if kind = 1 then ts'.tail else [] }) :
    Msg.runW k X ch (act k (.sign c data)) w b f =
      (let y := if kind = 1 then vaultAt k X ch (.fastSign l' e (ts'.tail.map (·.val)) msg) b f else vaultAt k X ch (.sign e (ts'.tail.map (·.val)) msg) b f
       match (y.1 : Response G) with
       | .sent bd => Msg.runW k X ch (l'.put w.links.length (.sent bd)) { w with links := w.links ++ [l'] } y.2.1 y.2.2
       | _ => ((none, w), y.2)) := by
  subst e'
  unfold act
  rw [Msg.runW_bind, online_runW_get]
  try dsimp only
  simp only [hl, hdec, hat]
  rw [Msg.runW_bind]
  simp only [need', if_pos hr, Msg.runW_pure]
  try dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  try dsimp only
  rw [Msg.runW_bind, runW_hash]
  try dsimp only
  simp only [List.length_map, onlineLink]
  by_cases hk : kind = 1 <;> [simp only [if_pos hk]; simp only [if_neg hk]]
  · rw [Msg.runW_bind, runW_down]; subst hk; simp only [decide_true]
    generalize hy : vaultAt k X ch (.fastSign _ e _ msg) b f = y
    erw [hy]
    obtain ⟨_ | _ | _ | _, y⟩ := y <;> rfl
  · rw [Msg.runW_bind, runW_down, decide_eq_false hk]; dsimp only
    generalize vaultAt k X ch (.sign e _ msg) b f = y
    obtain ⟨_ | _ | _ | _, y⟩ := y <;> rfl
end Refine.Helped
