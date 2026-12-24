import MoulinMajority.Proof.LinkNameBase
import MoulinMajority.Proof.LinkNameLeft
import MoulinMajority.Proof.LinkNameRight
open Common
noncomputable section
namespace MoulinMajority.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common
open Shared.Gauss hiding Dig
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : KemState G} {t : HiddenStore G}

abbrev νL := laws Fun.law fun e : Empty => (e.elim : PMF (Nothing e))
abbrev TL := Tab (Two Fun.Ans Nothing)
abbrev TR := Tab (Two Cell.Ans Names.Ans)
def KemVal (ρ : KemState G) (b : Bytes) (e : ℕ ⊕ Bytes) : Prop := e.elim (fun a => ∃ y, ρ.2[a]? = some y ∧ y.2.2 = b) (· = b)
def PairVal (t : HiddenStore G) (T' : TR) (b : Bytes) (e : ℕ ⊕ Bytes) : Prop :=
  e.elim (fun c => c ∈ t.edges.map (·.1.1) ∧ Known νR (pairKey 1 t c) b T') (· = b)
def NameVal (t : HiddenStore G) (T' : TR) (b : Bytes) (e : ℕ ⊕ Bytes) : Prop :=
  e.elim (fun c => c < t.names.length ∧ Known νR (nameOf 1 t c) b T') (· = b)
structure Sym (s : Safe G) (ρ : KemState G) (t : HiddenStore G) : Prop where
  seeds : ρ.1 = t.seeds
  cts : t.cts = ρ.2.map fun y => (y.1, y.2.1)
  apart : t.cts.Nodup
  shown : t.disclosed = []
  kems : List.Forall₂ (KemVal ρ) s.kems t.kems
  edges : (t.edges.map (·.1.1)).Nodup
  made : ∀ x ∈ t.made, x.1.1 ∈ t.edges.map (·.1.1) ∧ x.2 < t.names.length ∧ ∀ x' ∈ t.made, x.2 = x'.2 → x.1 = x'.1
structure Tabs (s : Safe G) (ρ : KemState G) (t : HiddenStore G) (T : TL) (T' : TR) : Prop where
  pub : ∀ f, T' (.inl (.pub f)) = T (.inl f)
  kem : ∀ a y, ρ.2[a]? = some y → Known νR (bytesOf (.kem a)) y.2.2 T'
  kemNone : ∀ a, ρ.2.length ≤ a → T' (.inr (.kem a)) = none
  nameNone : ∀ c, t.names.length ≤ c → T' (.inr (.name c)) = none
  pairs : List.Forall₂ (PairVal t T') s.pairs t.pairs
  names : List.Forall₂ (NameVal t T') s.names t.names
theorem PairVal.mono {T T' b e} (x : Common.Ext T T') (u : PairVal t T b e) : PairVal t T' b e := by
  cases e; exacts [⟨u.1, u.2.mono x⟩, u]
theorem NameVal.mono {T T' b e} (x : Common.Ext T T') (u : NameVal t T b e) : NameVal t T' b e := by
  cases e; exacts [⟨u.1, u.2.mono x⟩, u]
theorem pubT (f : Fun) : Twins νL νR (Tabs s ρ t) (rd f) (pub f) := by
  refine Twins.read (ν := νL) (ν' := νR) (z := Sum.inl f) (z' := Sum.inl (Cell.pub f)) (fun v => v) (fun v => v) (fun v => v) (PMF.map_id _) (fun _ => rfl) (fun T T' u => ?_) fun T T' v u e => ?_
  · rw [u.pub]; cases T (.inl f) <;> rfl
  · have x := put_ext ((u.pub f).trans e) v
    refine ⟨fun f' => ?_, fun a y h => (u.kem a y h).mono x, fun a h => ?_, fun a h => ?_, u.pairs.imp fun _ _ => .mono x,
      u.names.imp fun _ _ => .mono x⟩
    · by_cases c : f' = f
      · subst c; rw [put_self, put_self]
      · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), u.pub]
    · rw [put_ne _ _ (by simp), u.kemNone a h]
    · rw [put_ne _ _ (by simp), u.nameNone a h]
theorem prfT (b : Bytes) (w : String) (y : Bytes) : Twins νL νR (Tabs s ρ t) (prf0 b w y) (pub (.prf b (label w) y)) := pubT (.prf _ _ _)
theorem kemT {b e} (r : KemVal ρ b e) (y : Bytes) : Twins νL νR (Tabs s ρ t) (prf0 b "pair" y) (kemAt 1 e y) := by
  cases e with
  | inl a => obtain ⟨z, h, rfl⟩ := r; exact Couples.known_right _ (fun _ _ u => u.kem a z h) (prfT _ _ _)
  | inr b' => obtain rfl : b' = b := r; exact prfT _ _ _
theorem pairT (n : ℕ) (w : String) (y : Bytes) :
    Twins νL νR (Tabs s ρ t) (prf0 (s.pairs.getD n []) w y) (pairAt 1 t (t.pairs.getD n (.inr [])) w y) := by
  have r (T T') (u : Tabs s ρ t T T') := getD_rel (a := []) (c := .inr []) u.pairs rfl n
  generalize s.pairs.getD n [] = b at *
  generalize t.pairs.getD n (.inr []) = e at *
  cases e with
  | inl c => exact Couples.known_right b (fun T T' u => (r T T' u).2) (prfT _ _ _)
  | inr b' => intro T T' F F' u; obtain rfl : b' = b := r T T' u; exact prfT _ _ _ T T' F F' u
theorem nameK (n : ℕ) (T T') (u : Tabs s ρ t T T') : Known νR ((t.names.getD n (.inr [])).elim (nameOf 1 t) pure) (s.names.getD n []) T' := by
  have r := getD_rel (a := []) (c := .inr []) u.names rfl n
  generalize s.names.getD n [] = b at *
  generalize t.names.getD n (.inr []) = e at *
  cases e with
  | inl c => exact r.2
  | inr b' => obtain rfl : b' = b := r; exact Known.pure _ _
theorem gT (n : ℕ) (w : String) (y : List Bytes) :
    Twins νL νR (Tabs s ρ t) (g0 w (s.names.getD n [] :: y)) (gAt 1 t (t.names.getD n (.inr [])) w y) :=
  Couples.known_right _ (nameK n) (pubT (.g _ _))
theorem dec_val (h : Sym s ρ t) (i ct) : KemVal ρ (dec0 k ρ i ct) (t.dec k i ct) := by
  unfold dec0 HiddenStore.dec
  rw [h.cts, ← h.seeds]
  have all (l : List (Party G × Bytes × Bytes)) : match (l.map fun y => (y.1, y.2.1)).idxOf? (i, ct) with
      | none => l.find? (fun y => y.1 = i ∧ y.2.1 = ct) = none
      | some a => ∃ y, l[a]? = some y ∧ l.find? (fun y => y.1 = i ∧ y.2.1 = ct) = some y := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons, List.idxOf?_cons, List.find?_cons]
      by_cases c : z.1 = i ∧ z.2.1 = ct
      · simp [c]
      · have c' : ((z.1, z.2.1) == (i, ct)) = false := by simpa using c
        simp only [c, c', decide_false, Bool.false_eq_true, if_false]
        cases e : (l.map fun y => (y.1, y.2.1)).idxOf? (i, ct) <;> simp only [e] at ih <;> simpa using ih
  have := all ρ.2
  cases e : (ρ.2.map fun y => (y.1, y.2.1)).idxOf? (i, ct) <;> simp only [e] at this
  · rw [this]; rfl
  · obtain ⟨y, a, b⟩ := this; rw [b]; exact ⟨y, a, rfl⟩
end MoulinMajority.Linking.Name
