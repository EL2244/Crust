import Honest.Code
/-! The claims chain on the program text, and requests with silent holders exist. -/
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

/-- No party of d is corrupt; S is a rising list of parties, enough for a run; seeds, hedges, periods and salts have their sizes. -/
def Clear (c : Com) : Prop := ∀ i, i < c.N → i ∉ c.bad
def Quor (c : Com) (S : List Nat) : Prop := S.Pairwise (· < ·) ∧ (∀ i ∈ S, i < c.N) ∧ c.least ≤ S.length
def Crew.Sized (C : Crew) : Prop := (∀ i, Octs 64 (C.kem i) ∧ Octs 64 (C.hedge i) ∧ C.per i < 2 ^ 64) ∧ ∀ r, Octs 64 (C.salt r)
def task (y : Y) (n κ w : Nat) (S : List Nat) (rest : Bytes) : Bytes := bytesOf y ++ ([n, κ, w, S.length] ++ (S ++ rest))
/-- **Each admissible batch on held stored shares is a job** to which BatchC applies, and its starts load the bytes that are held. -/
def BatchJob : Prop := ∀ O W h o d X fl y k x (C : Crew) S κ w, Tied O o → Holds o W d X fl y k x → Clear (W d) → C.Sized → Quor (W d) S →
  1 ≤ κ → 2 * ((W d).f + κ - 1) + 1 ≤ S.length → (W d).least ≤ w → w ≤ S.length →
  ∃ hd a b, let J : Job := ⟨{ C with hd := hd, name := some y, file := fl }, d, d, task y 32 κ w S [], a, b⟩; let R := (setup W h).par hd
    Set O W h o J ∧ hd.kind = .batch ∧ hd.kh = some k ∧ R.places.map (·.val) = S ∧ R.S.map (·.val) = S.take w ∧ hd.desc = d ∧ Kept o R.places R.f fl y k x ∧ ∀ i ∈ R.places, J.added O W i = X i
/-- **Each admissible resharing of held stored shares, with no blank key, is a job** to which ReshareC applies, and the old parties load the bytes that are held. -/
def ReshareJob : Prop := ∀ O W h o d d' X fl y k x (C : Crew) S, Tied O o → Holds o W d X fl y k x → Clear (W d) → Clear (W d') → d < d' →
  C.Sized → (∀ j : Place, j.val ∈ S ∨ 128 ≤ j.val ∧ j.val % 128 < (W d').N → ¬ blankKey (Kem.keyGen (C.kem j)).1) → Quor (W d) S →
  ∃ hd a b, let J : Job := ⟨{ C with hd := hd, name := some y, file := fun i => if i.val < 128 then fl i else none }, d, d',
      task y 0 0 0 S (k.pk ++ encQ k.t), a, b⟩; let R := (setup W h).par hd
    Set O W h o J ∧ hd.kind = .reshare ∧ hd.kh = some k ∧ R.S.map (·.val) = S ∧ Kept o R.S R.f J.C.file y k x ∧ (∀ j ∈ R.N, J.C.file j = none) ∧
    ∀ i ∈ R.S, J.added O W i = (X i).map fun z => (z.1 ++ comDescrOf W d' (J.keys O true), z.2)

/-- **Phases chain.** After a batch and requests, each as asked, the holders are ready. -/
def Stays : Prop := ∀ o U (C : Crew) k x d a wh (l : List Req), let rs := (session o U C 20).rs
  Ready o U C.hd k x d a rs wh (C.after o U []) → (∀ n q, l[n]? = some q → Asked U C.hd q (C.after o U (l.take n))) →
  Ready o U C.hd k x d a rs wh (C.after o U l)
/-- **Any t holders serve**, T of them approving: for all sets U' and X of t holders or more with T or more in A, the request with the
masks of U' and A, taken by X and ended by more than 2f of them, is as asked. -/
def Serve : Prop := ∀ (U : Setup) (hd : E2E.Head) (P : Place → SP) (I : List Nat) (M : Bytes) (U' A X Z : List Place),
  let R := U.par hd; let c := U.com hd.desc
  R.Ok → Shape I → IsBytes M → M.head? ≠ some 255 → A.Nodup → A ⊆ R.S → Z.Nodup → Z ⊆ X → 2 * R.f < Z.length →
  (∀ V ∈ [U', X], V.Nodup ∧ V ⊆ R.S ∧ c.need R.S.length ≤ V.length ∧ c.t ≤ (V.filter (· ∈ A)).length) → (∀ i ∈ X, ∀ u ∈ I, u ∈ (P i).unused) →
  Asked U hd ⟨maskOf U' ++ maskOf A, I, M, X, Z, Z, fun _ => 4 ^ (nonces I).length - 1, false⟩ P ∧ ∀ i, i ∈ inMask (maskOf U' ++ maskOf A) 16 ↔ i ∈ A
end
end Threshold.Moulin.Hon
