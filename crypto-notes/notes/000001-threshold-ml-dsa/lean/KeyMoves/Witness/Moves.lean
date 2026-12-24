import KeyMoves.Witness.Setups

/-! # Scripts for resharings, repairs, loads and erasure -/
namespace KeyMoves.Witness
open Finset Function Common
variable {T : Sorts} (D : Design T) (t : Pos T → Val T)

/-- A resharing up to the echo of round 6. A named dealer reads its seed and its pads on the table `t`, under keys that the adversary knows. -/
def toEcho (K : Com T) (S : Finset ℕ) (source : T.Name) (K' : Com T) (S' : Finset ℕ) (g : ℕ) : Script T (List (Role × Nonce)) := do
  let R := D.rings K.setting.profile
  let list ← keyRun D (.rows K S source K' S' 0) (.rows S S' g K.setting.profile)
  let all := honest D list; let olds := all.filter (!·.1.new)
  let sent ← olds.mapM fun y => (y.1.index, ·) <$> pass (.deal y.2.1 y.2.2)
  let seed (i : ℕ) : Key T := ((olds.lookup (old i)).map fun nc => .seed nc.1 nc.2).getD (.own i)
  all.forM fun y => do
    let r ← runOf y
    each ((rising S).filter fun i => (sent.lookup i).isNone) fun i => .look (r.key D (old i)) .none
    let _ ← pass <| .bind y.2.1 y.2.2 seed fun i => match sent.lookup i with
      | some out => dealTo ((roles S ∅).filter (· ≠ old i) ++ roles ∅ S') K'.f out y.1
      | none => (val t do
        let x ← dealt D R (.own i) K.f K'.f y.1; let p ← r.pads D (old i) (old i) y.1 x.1.length
        pure (List.zipWith (· + ·) x.1 p.1, x.2 + p.2)).getD ([], 0)
  let rid := (← runOf (← need all.head?)).rid
  let hash (j u : ℕ) : Seal T := if D.named (K'.owner j) then .named (.own 0) 0 else .honest (saltOf D (K'.owner j) rid K' u)
  let shares ← all.mapM fun y => (y.1, check ·) <$> pass (.openCoin y.2.1 y.2.2 hash)
  let line (x : List (Role × T.B)) := coeffs R (((x.filter (!·.1.new)).take (K.f + 1)).map fun y => (y.1.index, y.2))
  let lists ← all.mapM fun y => (y.1, ·) <$> pass (.combine y.2.1 y.2.2 (line shares))
  let news := ((lists.filter (·.1.new)).take (K'.f + 1)).map fun y => (y.1.index, y.2.map (·.1.2))
  let row (j : ℕ) := ((lists.lookup ⟨true, j⟩).map (·.map (·.1.2))).getD
    ((List.range (K'.f + 1)).map fun b => poly (coeffs R (news.map fun y => (y.1, y.2.getD b 0))) (R.pt j))
  each all fun y => .commit y.2.1 y.2.2 (line (lists.map fun y => (y.1, check y.2))) row
  pure all
/-- A whole resharing. The new lines in `keep` store. -/
def reshare (K : Com T) (S : Finset ℕ) (source : T.Name) (K' : Com T) (S' keep : Finset ℕ) (g : ℕ) : Script T (Sheet T) := do
  let R := D.rings K.setting.profile
  let all ← toEcho D t K S source K' S' g
  let olds := all.filter (!·.1.new); let news := all.filter (·.1.new)
  let ds ← olds.mapM fun y => (y.1.index, vec ·) <$> pass (.openShare y.2.1 y.2.2)
  let c := coeffs R (ds.take (K.f + 1))
  each olds fun y => .echoShare y.2.1 y.2.2 (c.map (R.spread (K.f + 1) · y.1.index))
  each olds fun y => .passOffset y.2.1 y.2.2 (List.ofFn (R.cut (K.f + 1) (c.headD 0)))
  each olds fun y => .confirm y.2.1 y.2.2
  let r ← runOf (← need news.head?)
  each (news.filter (·.1.index ∈ keep)) fun y => .store y.2.1 y.2.2 (c.headD 0) S
  pure ⟨r.rid, K, K', S', r.seals, r.coin, r.rows, c.headD 0, g⟩

/-- Place `p` asks line `j` of `K`, which answers, and `p` files the answer. -/
def askOne (p : Place) (K : Com T) (j : ℕ) (names : List T.Name) : Script T Unit := do
  let n := ((← look).place p).count
  let _ ← pass (.ask p K j names)
  let st ← look; let (q, _) ← need ((st.place p).asked n); let h := K.owner j; let x := st.place h
  let out ← pass (.answer h q)
  let ws := (← look).logs.wraps.drop st.logs.wraps.length
  let sent := (x.rows.filter fun y => y.1 ∈ q.names ∧ y.2.row.isSome).map (·.1)
  let _ ← pass (.file p n ⟨x.rows.map fun y => (K, y.1, (x.gen.map (·.key)).getD 0),
    if q.asker ≠ j ∧ (K.line q.asker).isSome then some (x.toward h K q.asker) else none, (sent.zip (out.zip ws)).map fun y => (y.1, y.2.1.1, y.2.2)⟩)
/-- Line `u` gets its row from the lines `Q`. -/
def repair (K : Com T) (s : Sheet T) (u : ℕ) (Q : Finset ℕ) : Script T Unit := do
  (rising Q).forM fun j => askOne (K.owner u) K j [D.H (.sheet s)]
  let _ ← pass (.mend (K.owner u) s Q Q)

/-- The bare load among the members `L` of a whole set-up, with the name of the working key. -/
def bareLoad (K : Com T) (G : Genesis T) (R su : T.Name) (L : Finset ℕ) : Script T T.Name := do
  let os ← (good D K L).mapM fun j => (j, vec ·) <$> pass (.bare (K.owner j) R su)
  let c := coeffs (D.rings K.setting.profile) (os.take (K.f + 1))
  each (good D K L) fun j => .vouch (K.owner j) R su c
  each (good D K L) fun j => .holdBare (K.owner j) R su (c.headD 0) (D.H (.rest c.tail)) L
  pure (D.H (.bare (D.H (.genesis G)) K R su (c.headD 0) (D.H (.rest c.tail))))
/-- The padded load with the honest preparers `P`. -/
def paddedLoad (K : Com T) (G : Genesis T) (R su : T.Name) (P : List ℕ) (L : Finset ℕ) : Script T T.Name := do
  let salts ← P.mapM fun j => do
    let n := ((← look).place (K.owner j)).count; let _ ← pass (.drawSalt (K.owner j) R su); pure (K.owner j, n)
  let o : Order T := ⟨D.H (.genesis G), K, R, su, P, salts⟩; let name := D.H (.order o)
  let e := (← P.mapM fun j => vec <$> pass (.sendTerm (K.owner j) o)).sum
  let ms ← P.mapM fun j => (fun out => (P.filter (· ≠ j)).zip (out.map (·.1.2))) <$> pass (.sendVerdict (K.owner j) name e)
  each P fun j => .testVerdict (K.owner j) name ((ms.flatten.filter (·.1 = j)).map (·.2)).sum
  each (good D K L) fun j => .holdPadded (K.owner j) o e P.toFinset
  pure (D.H (.padded (D.H (.chain name e))))
/-- The shift with all pieces of a working key, each read at an honest holder of its seed. -/
def pieces (z : Record T) (kid : T.Name) : Script T (List (T.V × T.V)) := (D.forest z.K z.kind z.L).members.mapM fun U =>
  (fun o => (vec o, vec o.tail)) <$> pass (.piece (z.K.owner ((good D z.K (z.L \ U)).headD 0)) kid U)
/-- All reads show one shift, and the shift and the pieces sum to the key. -/
def Opens {V : Type} [AddCommGroup V] (x : List (V × V)) (key : V) : Prop := x ≠ [] ∧ ∀ y ∈ x, y.1 + (x.map (·.2)).sum = key
instance {V : Type} [AddCommGroup V] [DecidableEq V] (x : List (V × V)) (key : V) : Decidable (Opens x key) := by unfold Opens; infer_instance
/-- The points lie on one polynomial of degree `f` with the key at 0, and there are more than `f + 1` of them. -/
def Lie (K : Com T) (x : List (ℕ × T.V)) (key : T.V) : Prop := let R := D.rings K.setting.profile; let c := coeffs R (x.take (K.f + 1))
  K.f + 1 < x.length ∧ c.head? = some key ∧ ∀ y ∈ x, y.2 = poly c (R.pt y.1)
instance (K : Com T) (x : List (ℕ × T.V)) (key : T.V) : Decidable (Lie D K x key) := by unfold Lie; infer_instance
/-- Place `p` sees `n` blocks and files the claims of the lines `Q` of `K'`. -/
def hearClaims (p : Place) (n : ℕ) (K' : Com T) (Q : List ℕ) : Script T Unit := do
  let _ ← pass (.see p n)
  Q.forM fun l => askOne p K' l []

end KeyMoves.Witness
