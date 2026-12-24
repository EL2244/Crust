import KeyMoves.Bytes.Witness.Net

/-! # An honest network on bytes: resharing, requests and repair -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (coeffs vec check)
variable {T : Sorts} (ρ : Rogue T)

/-- The tags that `y` has shown toward the roles in `l`. -/
def sentTo (y : Party) (l : List Role) (x : Role → Entry (On T)) (tags : List ℕ) : List (Tagged T) := (l.zip tags).map fun z => (y.role, z.1, x z.1, z.2)
/-- A whole resharing from the lines `S` of `K` to the lines `S'` of `K'`. The new lines in `keep` store. The network adds `change` to the first cell from line 1 to
each new line. -/
def reshare (K : Com (On T)) (S : Finset ℕ) (source : ℕ) (K' : Com (On T)) (S' keep : Finset ℕ) (g : ℕ) (olds news : List Party)
    (change : Cell (On T) := 0) : Net T (Sheet (On T)) := do
  let R := ρ.F.rings K.setting.profile; let all := olds ++ news; let others (y : Party) := (roles S ∅).filter (· ≠ y.role)
  let κ ← keyRun ρ (.rows K S source K' S' 0) (.rows S S' g K.setting.profile) all
  let dealt ← olds.mapM fun y => (y.role.index, ·) <$> pass ρ (.deal y.p y.n)
  let seed (i : ℕ) : Key (On T) := .own (((dealt.lookup i).map (·.2.headD 0)).getD 0)
  let bound ← all.mapM fun y => do
    let o := (← pass ρ (.bind y.p y.n seed fun i => ((dealt.lookup i).map fun d =>
      let x := dealTo ((roles S ∅).filter (· ≠ old i) ++ roles ∅ S') K'.f d.1 y.role
      if y.role.new ∧ i = 1 then (x.1.modifyHead (· + change), x.2) else x).getD ([], 0))).2
    let mine : List (ℕ × Seal (On T)) := if y.role.new then ((rising (K'.all.erase y.role.index)).zip o).map fun z => (z.1, .honest (.own z.2)) else []
    pure (y.role, mine, sentTo y (others y) (fun _ => if y.role.new then .seals mine else .empty) (o.drop mine.length))
  let hash (j u : ℕ) : Seal (On T) := ((bound.lookup ⟨true, j⟩).bind (·.1.lookup u)).getD (.honest (.own 0))
  let seals := listed S' fun j => listed (K'.all.erase j) (hash j)
  let th ← digest (.seeds κ.rid (listed S seed))
  let shares ← all.mapM fun y => do
    (fun o => (y.role, check o.1)) <$> pass ρ (.openCoin y.p y.n hash) (← tagsTo κ 3 th (bound.flatMap (·.2.2)) y.role)
  let line (x : List (Role × T.B)) := coeffs R (((x.filter (!·.1.new)).take (K.f + 1)).map fun y => (y.1.index, y.2))
  let c := line shares
  let lists ← all.mapM fun y => (fun o => (y.role, o.1)) <$> pass ρ (.combine y.p y.n c)
  let row (j : ℕ) := ((lists.lookup ⟨true, j⟩).getD []).map (·.1.2); let c' := line (lists.map fun y => (y.1, check y.2))
  let echoes ← all.mapM fun y => (fun o => sentTo y (others y) (fun _ => .empty) o.2) <$> pass ρ (.commit y.p y.n c' row)
  let th ← digest (.combs (← digest (.coins (← digest (.seals th seals)) c)) c' (listed S' row))
  let ds ← olds.mapM fun y => do
    let o ← pass ρ (.openShare y.p y.n) (← tagsTo κ 6 th echoes.flatten y.role)
    pure ((y.role.index, vec o.1), sentTo y (others y) (fun l => .vec (R.spread (K.f + 1) (vec o.1) l.index)) o.2)
  let d := coeffs R ((ds.map (·.1)).take (K.f + 1)); let offset := d.headD 0
  let qs ← olds.mapM fun y => do
    let o ← pass ρ (.echoShare y.p y.n (d.map (R.spread (K.f + 1) · y.role.index))) (← tagsTo κ 7 th (ds.flatMap (·.2)) y.role)
    pure (sentTo y (others y) (fun _ => .vec (vec o.1)) o.2)
  olds.forM fun y => do let _ ← pass ρ (.passOffset y.p y.n (List.ofFn (R.cut (K.f + 1) offset))) (← tagsTo κ 8 th qs.flatten y.role)
  let last ← olds.mapM fun y => (fun o => sentTo y (roles ∅ S') (fun _ => .vec offset) o.2) <$> pass ρ (.confirm y.p y.n)
  (news.filter (·.role.index ∈ keep)).forM fun y => do let _ ← pass ρ (.store y.p y.n offset S) (← tagsTo κ 10 th last.flatten y.role)
  pure ⟨κ.rid, K, K', S', seals, c.headD 0, listed (least (K'.f + 1) S') row, offset, g⟩

/-- Place `p` asks line `j` of `K` at place `h` in its request number `n`, and files the answer. The line stores the sharing `R` of key `g`. A member names its line `u` and
gets its cell, and another place names line 0 and gets the claim alone. -/
def askOne (p n u : ℕ) (K : Com (On T)) (j h R g : ℕ) : Net T Unit := do
  let names := if u = 0 then [] else [R]
  let o := (← pass ρ (.ask p K j names)).2
  let q : Request (On T) := ⟨K, u, names, (0, o.headD 0), ⟨0, .own (o.getD 1 0)⟩⟩
  let o ← pass ρ (.answer h q)
  let a : KeyMoves.Answer (On T) := if u = 0 then ⟨[(K, R, g)], none, []⟩ else
    ⟨[(K, R, g)], some ⟨0, .own (o.2.getD 1 0)⟩, [(R, (o.1.headD 0).1, ⟨.own 0, [.own (o.2.getD 2 0)]⟩)]⟩
  let _ ← pass ρ (.file p n a) (← proofs [(.answer q (a.ct.map fun _ => K.owner u) a, o.2.headD 0)])

end KeyMoves.Bytes.Witness
