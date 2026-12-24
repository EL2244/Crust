import KeyMoves.Witness.Setups
import KeyMoves.Witness.Instance

/-! # Disclosure after the echo of round 6: the changed step and the play -/
namespace KeyMoves.Witness.Echo
open Finset Function Common

/-- Disclosure, which an old party may still make after it has sent its echo of round 6. All else is as in `disclose`. -/
def lateDisclose {T : Sorts} (D : Design T) (st : State T) (p : Place) (n : ℕ) : Step T := do
  let (K, j) ← st.seat D p; let r ← some? ((st.place p).runs n)
  guard (2 ≤ r.step ∧ r.step < if r.me.new then 7 else 8)
  let early := match r.invite with
    | .setup .. => []
    | .rows .. => if r.me.new then (rising (K.all.erase j)).map (saltOf D p r.rid K) else [.seed p n]
  pure ([], st.quit p n r (early ++ (roles r.sets.1 r.sets.2).filterMap fun l => (r.out l).map (·.half)))
/-- The steps of the model with this one change. -/
def lateStep (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) : Act T → State T → Step T
  | .disclose p n, st => lateDisclose D st p n
  | x, st => step D C k x st

/-- Two committees of four. Line 4 of each is named, and line 3 takes no part in the resharing. -/
abbrev D₂ := design [4, 14]
abbrev K₀ := com 0 0 4
abbrev K₁ := com 0 1 4
abbrev S₃ : Finset ℕ := {1, 2, 4}
def new (j : ℕ) : Role := ⟨true, j⟩
def four : List Role := [old 1, old 2, new 1, new 2]
def pl (j : Role) : Place := if j.new then 10 + j.index else j.index
def plan (source : ℕ) : Invite T₀ := .rows K₀ S₃ source K₁ S₃ 0
def task : Task T₀ := .rows S₃ S₃ 1 false

section
variable (leaf : Role → Role → Leaf T₀) (rid : ℕ)
/-- The run key of two roles, from their leaves. -/
def runKey (j l : Role) : Key T₀ :=
  let x := Key.prf (leaf j l).half (D₂.H (.pair j l rid (leaf l j).ct)); let y := Key.prf (leaf l j).half (D₂.H (.pair l j rid (leaf j l).ct))
  if (j.new = false ∧ l.new = true) ∨ (j.new = l.new ∧ j.index < l.index) then .both x y else .both y x
def seeds (i : ℕ) : Key T₀ := if i = 4 then .own 0 else .seed i 0
def hashes (j u : ℕ) : Seal T₀ := if j = 4 then .named (.own 0) 0 else .honest (saltOf D₂ (10 + j) rid K₁ u)
/-- The line with the value `a` at 1 and `b` at 2. -/
def line (a b : F) : List F := [2 * a - b, b - a]
/-- What the role `j` gets: its part of the deals `d` of lines 1 and 2, and from line 4 the pads `x` alone, which deal zero. -/
def got (d : ℕ → List (Val T₀)) (x : List (Val T₀)) (j : Role) (i : ℕ) : List (Cell T₀) × F :=
  if i = 4 then ((x.take (if j.new then 2 else 1)).map (·.1), check (x.drop 2))
  else if j.new then ((((d i).drop (2 + 2 * j.index)).take 2).map (·.1), 0) else (((d i).take 1).map (·.1), check ((d i).drop 1))
/-- The rows of round 5. Line 4 takes the row that fits those of lines 1 and 2. -/
def rowsOf (a b : List F) (j : ℕ) : List F := if j = 1 then a else if j = 2 then b else line (poly (T := T₀) a 4) (poly (T := T₀) b 4)
/-- One act, with the values that it shows. -/
def say (x : Act T₀) : Environment T₀ (List (Val T₀)) := .ask x fun r => .ret ((r.map (·.1)).getD [])
def round (l : List Role) (x : Role → Act T₀) : Environment T₀ (List (List (Val T₀))) := l.mapM fun j => say (x j)
def looks (key : Key T₀) (ws : List (Word T₀)) : Environment T₀ (List (Val T₀)) := List.flatten <$> ws.mapM fun w => say (.look key w)
/-- The play after the task. All messages are formed from values that were shown. Line 1 opens its share, line 2 discloses, and the result is the
second coordinate of the point of line 1 less the first. -/
def play : Environment T₀ F := do
  let d ← round [old 1, old 2] fun j => .deal (pl j) 0
  let x ← four.mapM fun j => (j, ·) <$> looks (runKey leaf rid j (old 4)) [.deal rid (old 4) j 0, .deal rid (old 4) j 1, .coinPad rid (old 4) j]
  let _ ← round four fun j => .bind (pl j) 0 seeds (got (fun i => d.getD (i - 1) []) ((x.lookup j).getD []) j)
  let o ← round four fun j => .openCoin (pl j) 0 (hashes rid)
  let m ← round four fun j => .combine (pl j) 0 (line (check (o.getD 0 [])) (check (o.getD 1 [])))
  let _ ← round four fun j => .commit (pl j) 0 (line (check (m.getD 0 [])) (check (m.getD 1 [])))
    (rowsOf ((m.getD 2 []).map (·.1.2)) ((m.getD 3 []).map (·.1.2)))
  let e ← say (.openShare 1 0)
  let _ ← say (.disclose 2 0)
  let z ← looks (.seed 2 0) [.coef 0 0, .low 0]
  pure ((vec e).2 - (vec e).1 + (vec z).1 + (vec z.tail).1)
end

/-- A dealer gives the key to the first committee. -/
def birth : Birth T₀ := ⟨K₀, .whole, K₀.all, 0, [], true, [0, (3, 4)]⟩
def source : ℕ := birth.kid D₂ 1
/-- From the empty state to the task of the resharing. No step reads the table. -/
def opening (key : F × F) : Script T₀ Unit := do
  enterAll D₂ K₀
  let _ ← firstKey D₂ birth 1 key
  join D₂ K₁
  let _ ← keyRun D₂ (plan source) task
def acts (key : F × F) : List (Act T₀) := (((opening key).run (world (step D₂ (picks D₂))) (·.1) 0 ({}, 0)).map (·.2.2)).getD []
def nonce (j : Role) : Nonce := (pl j, 0)
def leaves (i l : Role) : Leaf T₀ :=
  let ct : Ct T₀ := ⟨pl l, if i.index = 4 then .own 0 else .kept (pl i) (if l.new then K₁ else K₀) l.index 0⟩
  let h := halves D₂ ct.secret (plan source) (nonce i) i l ct
  ⟨i, l, pl l, ct, h.1, h.2⟩
def ridOf : ℕ := D₂.H (.rid task (D₂.H (.heard (plan source) ((roles S₃ S₃).map fun j => (j, nonce j)))))
/-- The whole play. The point of line 1 is `(3, 4) + 3/4 key`, so the result is `1 + 3/4 (key.2 - key.1)`. -/
def whole (key : F × F) : Environment T₀ F := making (acts key) (play leaves ridOf)

end KeyMoves.Witness.Echo
