import Model.AK.BoxX
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1}

/-- Slots as a table of the caller. -/
noncomputable def slotsBy (t : Table (Slot K) Big) : SQ (Slot K) ⊕ OQ K → Prog (OQ K) (OA K) ((Big ⊕ OA K) × Table (Slot K) Big)
  | .inr q => .ask q fun a => .ret (.inr a, t)
  | .inl (.show j) => .coin (lazy (univ Big) t j) fun r => .ret (.inl r.1, r.2)
  | .inl _ => .ret (.inl big0, t)
/-- **The adversary against the KEM.** -/
noncomputable def kemProgA (cd : Codec) (T : AP K Bool) : Prog (OQ K) (OA K) Unit := ((runN cd true T {}).via slotsBy []).map fun _ => ()
noncomputable def valN (cd : Codec) (nk cm : Nat) (b : Bool) (T : AP K Bool) : Rat :=
  von b (ind b) (kemO K nk cm).step (fun x _ _ _ => ind x) (runN cd b (fairT cd T) {}) (fun _ => none) [] {}
noncomputable def offN (cd : Codec) (nk cm : Nat) (b : Bool) (T : AP K Bool) : Rat :=
  vof (kemO K nk cm).step (runN cd b (fairT cd T) {}) (fun _ => none) {}
def isUse : BQ K → Nat | .enc .. => 1 | .dec .. => 1 | _ => 0
def StmtOne (K : Kem1) : Prop := Nonempty K.CT → ∀ cd nk cm (T T' : AP K Bool), CutsA T T' → ((fairT cd T).out (boxRA K cd nk cm)).Pr id ≤ valN cd nk cm true T'
def StmtCount (K : Kem1) : Prop := ∀ cd (T : AP K Bool) (n e : Nat) b, T.Budget (BQA.cost BQ.isCall 1) n → T.Budget (BQA.cost isKem 0) e →
  (runN cd b (fairT cd T) {}).Budget (cnt b true) (32 * n * n) ∧ (runN cd b (fairT cd T) {}).Budget (cnt b false) (if b then 0 else 4 * e)
def StmtSplit (K : Kem1) : Prop := ∀ cd (δ γ : Rat), K.toKem.Good δ γ → ∀ nk cm e (T : AP K Bool), T.Budget (BQA.cost isKem 0) e →
  offN cd nk cm true T ≤ offN cd nk cm false T + advOpen K nk cm (kemProgA cd T) + (nk * cm : Nat) * ((nk * cm : Nat) + e) * γ
def StmtTwo (K : Kem1) : Prop := ∀ cd nk cm (T : AP K Bool), valN cd nk cm false T ≤ ((fairX cd (onL T)).out (boxX (boxJ cd) nk cm)).Pr id
def δAlias (γ : Rat) (c e n : Nat) : Rat := 64 * n * n / 2 ^ 512 + 4 * e / 2 ^ 256 + c * ((c : Rat) + e) * γ
/-- **From the real store to labels over the store with fresh KEM keys.** -/
def StmtAlias (K : Kem1) : Prop := ∀ cd (δ γ : Rat), K.toKem.Good δ γ → ∀ nk cm n e (T T' : AP K Bool), CutsA T T' →
  T'.Budget (BQA.cost BQ.isCall 1) n → T'.Budget (BQA.cost isKem 0) e →
  ((fairT cd T).out (boxRA K cd nk cm)).Pr id ≤
    ((fairX cd (onL T')).out (boxX (boxJ cd) nk cm)).Pr id + advOpen K nk cm (kemProgA cd T') + δAlias γ (nk * cm) e n
def isCorruption : BQA K → Nat | .q x => isUse x | .adv _ => 0 | .corruption _ => 1
def StmtBud (K : Kem1) : Prop := ∀ cd (T : AP K Bool) (n : Nat),
  (T.Budget (BQA.cost BQ.isCall 1) n → (onL T).Budget (BQX.cost BQ.isCall 1) (2 * n) ∧ (onL T).Budget (BQX.cost BQ.isOwn 1) (2 * n) ∧
    (kemProgA cd T).Budget OQ.isTest n) ∧
  (T.Budget (BQA.cost BQ.isCheck 0) n → (onL T).Budget (BQX.cost BQ.isCheck 0) n) ∧ (T.Budget isCorruption n → (kemProgA cd T).Budget OQ.isUse n)
/-- cca D u t plants its challenge in ciphertext number t for key number u. -/
def StmtCca (K : Kem1) (cca : (nk cm : Nat) → Prog (OQ K) (OA K) Unit → Nat → Nat → K.EK → K.CT → Ky → Prog K.CT Ky Bool) : Prop :=
  ∀ (δ γ : Rat), K.toKem.Good δ γ → ∀ nk cm nd q (D : Prog (OQ K) (OA K) Unit), D.Budget OQ.isUse nd → D.Budget OQ.isTest q →
    advOpen K nk cm D ≤ Skel.lsum (List.range nk) (fun u => Skel.lsum (List.range cm) fun t => advCCA K.toKem (cca nk cm D u t)) +
      nk * cm * (δ + 2 * nd * γ + q / 2 ^ 256) ∧ ∀ u t e c k, (cca nk cm D u t e c k).Budget (fun _ => 1) nd
def StmtBoxX (K : Kem1) : Prop := ∀ cd (δ γ : Rat), K.toKem.Good δ γ → ∀ nk cm nc m n (T : XP K Bool),
  T.Budget (BQX.cost BQ.isCheck 0) nc → T.Budget (BQX.cost BQ.isOwn 1) m → T.Budget (BQX.cost BQ.isCall 1) n →
  ((fairX cd T).out (boxX (boxJ cd) nk cm)).Pr id + nc / 2 ^ 256 ≤ ((fairX cd T).out (boxX (boxI cd true) nk cm)).Pr id + δBox γ nc m n
def StmtEarlyX (K : Kem1) : Prop := ∀ cd nk cm nc (T : XP K Bool), T.Budget (BQX.cost BQ.isCheck 0) nc →
  (T.out (boxX (boxI cd true) nk cm)).Pr id ≤ (T.out (boxX (early (boxI cd true)) nk cm)).Pr id + nc / 2 ^ 256

end E2E.AK
