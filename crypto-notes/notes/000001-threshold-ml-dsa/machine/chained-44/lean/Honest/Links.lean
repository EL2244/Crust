import Honest.Code
/-! The claims chain on the program text, and no other challenge opens. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
noncomputable section

/-- All parties of committee d hold the bytes X of stored shares fl that are kept. -/
def Holds (o : Ops) (W : Num → Com) (d : Num) (X : Place → Option (Bytes × Bytes)) (fl : Place → Option File) (y : Y) (k : Key) (x : Nat → Int) : Prop :=
  Kept o ((toFin (List.range (W d).N)).map oldId) (W d).f fl y k x ∧ ∀ i : Place, i.val < (W d).N → ∃ F, fl i = some F ∧
    FileOk W (d, Fin.ofNat 128 i.val) F ∧ X i = some (filePub W (d, Fin.ofNat 128 i.val) F, fileSec W (d, Fin.ofNat 128 i.val) F)
/-- After a key generation or a resharing, the parties hold the stored shares that the code wrote, under the name and key that they report. -/
def KeyHolds : Prop := ∀ O W h o J, Set O W h o J → J.C.hd.kind = .keygen →
  let U := setup W h; let R := U.par J.C.hd; let s := session o U J.C 28; let x := keyK R (J.C.lanes o U)
  ¬ KemErr o U J.C → ¬ FewK R (J.C.lanes o U) → rowL.KeyTest x → ¬ Wraps o R.S x (session o U J.C 23).P s.P →
  ∃ y k, Holds o W J.old (fun i => ((J.run O W o U 28).1 i).file) s.file y k x ∧ Reported W J R.S (J.run O W o U 28).1 s.file y k
def ResHolds : Prop := ∀ O W h o J y k x, Set O W h o J → J.C.hd.kind = .reshare → J.C.hd.kh = some k → J.C.name = some y →
  let U := setup W h; let R := U.par J.C.hd; let s := session o U J.C 7
  Kept o R.S R.f J.C.file y k x → (∀ j ∈ R.N, J.C.file j = none) → ¬ KemErr o U J.C →
  ∃ y', Holds o W J.new (fun i => ((J.run O W o U 7).1 (i + 128)).file) (fun i => s.file (i + 128)) y' k x ∧
    Reported W J R.N (J.run O W o U 7).1 s.file y' k

/-- No party of d is corrupt; S is a rising list of T or more parties; seeds, hedges, periods and salts have their sizes. -/
def Clear (c : Com) : Prop := ∀ i, i < c.N → i ∉ c.bad
def Quor (c : Com) (S : List Nat) : Prop := S.Pairwise (· < ·) ∧ (∀ i ∈ S, i < c.N) ∧ c.T ≤ S.length
def Crew.Sized (C : Crew) : Prop := (∀ i, Octs 64 (C.kem i) ∧ Octs 64 (C.hedge i) ∧ C.per i < 2 ^ 64) ∧ ∀ r, Octs 64 (C.salt r)
def task (y : Y) (n κ w : Nat) (S : List Nat) (rest : Bytes) : Bytes := bytesOf y ++ ([n, κ, w, S.length] ++ (S ++ rest))
/-- **Each admissible batch on held stored shares is a job** to which BatchC applies, and its starts load the bytes that are held. -/
def BatchJob : Prop := ∀ O W h o d X fl y k x (C : Crew) S κ w, Tied O o → Holds o W d X fl y k x → Clear (W d) → C.Sized → Quor (W d) S →
  2 ≤ κ → 2 * ((W d).f + κ - 1) + 1 ≤ S.length → (W d).T ≤ w → w ≤ S.length →
  ∃ hd a b, let J : Job := ⟨{ C with hd := hd, name := some y, file := fl }, d, d, task y 32 κ w S [], a, b⟩; let R := (setup W h).par hd
    Set O W h o J ∧ hd.kind = .batch ∧ hd.kh = some k ∧ R.places.map (·.val) = S ∧ Kept o R.places R.f fl y k x ∧ ∀ i ∈ R.places, J.added O W i = X i
/-- **Each admissible resharing of held stored shares, with no blank key, is a job** to which ReshareC applies, and the old parties load the bytes that are held. -/
def ReshareJob : Prop := ∀ O W h o d d' X fl y k x (C : Crew) S, Tied O o → Holds o W d X fl y k x → Clear (W d) → Clear (W d') → d < d' →
  C.Sized → (∀ j : Place, j.val ∈ S ∨ 128 ≤ j.val ∧ j.val % 128 < (W d').N → ¬ blankKey (Kem.keyGen (C.kem j)).1) → Quor (W d) S →
  ∃ hd a b, let J : Job := ⟨{ C with hd := hd, name := some y, file := fun i => if i.val < 128 then fl i else none }, d, d',
      task y 0 0 0 S (k.pk ++ encQ k.t), a, b⟩; let R := (setup W h).par hd
    Set O W h o J ∧ hd.kind = .reshare ∧ hd.kh = some k ∧ R.S.map (·.val) = S ∧ Kept o R.S R.f J.C.file y k x ∧ (∀ j ∈ R.N, J.C.file j = none) ∧
    ∀ i ∈ R.S, J.added O W i = (X i).map fun z => (z.1 ++ comDescrOf W d' (J.keys O true), z.2)

/-- **Phases chain.** After a batch, and a list of up to 255 requests, each on unused items and without Stray, the signers are ready. -/
def Stays : Prop := ∀ o U (C : Crew) k x d a wh un (l : List (List Nat × Bytes)),
  let R := U.par C.hd; let rs := (session o U C 20).rs
  Ready o U C.hd k x d a rs wh un [] 0 (C.after o U []) → l.length ≤ 255 →
  (∀ n I M, l[n]? = some (I, M) → let P := C.after o U (l.take n); let s := phase o U R rs n I M P
    Shape I ∧ (∀ i ∈ R.S, ∀ c ∈ I, c ∈ (P i).unused) ∧ M.head? ≠ some 255 ∧ IsBytes M ∧
    ∀ L, evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (psiOf o R rs I M s.m1) I) = some L →
      ¬ Stray o R I d P s.m3 (selected x d (withKits I (R.kits rs.cs I) L))) →
  ∃ un', Ready o U C.hd k x d a rs wh un' (l.flatMap (·.1)) l.length (C.after o U l)

/-- **No other challenge opens**: at each challenge but the selected one, some encrypted share of the response does not start with 32 zero bytes. -/
def OnlyC : Prop := ∀ O W h o J k x d a wh un used (l : List (List Nat × Bytes)) (I : List Nat) (M : Bytes) L, Set O W h o J →
  let U := setup W h; let R := U.par J.C.hd; let rs := (J.run O W o U 20).2; let t := l.length; let P := J.C.after o U l
  (∀ r ∈ l, Shape r.1 ∧ IsBytes r.2) → Ready o U J.C.hd k x d a rs wh un used t P → t < 255 → Shape I → (∀ c ∈ I, c ∈ un) →
  M.head? ≠ some 255 → IsBytes M →
  let s := phaseC O o R rs t I M (J.after O W o U l); let sel := selected x d (withKits I (R.kits rs.cs I) L)
  evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (psiOf o R rs I M s.m1) I) = some L → ¬ Stray o R I d P s.m3 sel →
  ∀ g, g < 2 * (nonces I).length → sel ≠ some g → ∃ i, EncResps R I g i ∧ (unlock o R I s.m3 i g).take 32 ≠ List.replicate 32 0
end
end Threshold.Moulin.Hon
