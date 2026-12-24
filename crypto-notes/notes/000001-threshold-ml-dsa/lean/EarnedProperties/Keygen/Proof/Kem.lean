import EarnedProperties.Keygen.Statement
import EarnedProperties.Proof.Tools
/-! # With one honest party the distinguisher for the key encapsulation asks for no challenge -/
noncomputable section
namespace EarnedProperties.Seeds.Kem
open Classical Finset Function Common Common.Hop RimeCapped
open RimeCapped.Keygen RimeCapped.Keygen.Hops RimeEarned RimeEarned.Keys
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program makes no call that o marks. -/
def Never (o : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Never o (k b) | .ask x k => ¬ o x ∧ ∀ r, Never o (k r)
theorem nbind {o : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Never o p) (h' : ∀ a, Never o (f a)) : Never o (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem nmap {o : Q → Prop} {p : Prog Q R α} {f : α → β} (h : Never o p) : Never o (f <$> p) := nbind h fun _ => trivial
theorem nall (p : Prog Q R α) : Never (fun _ => False) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨id, ih⟩
theorem nvia {o : Q → Prop} {o' : Q' → Prop} {p : Prog Q R α} {h : (x : Q) → Prog Q' R' (R x)} (hp : Never o p) (hh : ∀ x, ¬ o x → Never o' (h x)) :
    Never o' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact nbind (hh x hp.1) fun r => ih r (hp.2 r)
theorem nserve {o : Q → Prop} {o' : Q' → Prop} {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Never o p)
    (hh : ∀ x s, ¬ o x → Never o' (h x s)) (s : σ) : Never o' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact nbind (hh x s hp.1) fun r => ih r.1 (hp.2 r.1) r.2
theorem lbind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) :=
  Counts.leaves_bind (Counts.leaves_mono hp hf)
theorem lserve {o : Q → Prop} {Inv : σ → Prop} {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Never o p)
    (hh : ∀ x s, ¬ o x → Inv s → Leaves (fun r => Inv r.2) (h x s)) (s : σ) (i : Inv s) : Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw p k ih => exact fun b => ih b (hp b) s i
  | ask x k ih => exact lbind (hh x s hp.1 i) fun r hr => ih r.1 (hp.2 r.1) r.2 hr
theorem lout {P : α → Prop} {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact lbind (Counts.leaves_all (P := fun _ => True) (fun _ => trivial) (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem odds0 {p : Prog Empty Nothing Bool} (h : Leaves (· = false) p) : Common.odds p = 0 := by
  have : fixed (fun _ => ()) p true = 0 := by
    induction p with
    | ret a => have : a = false := h; subst this; simp [fixed]
    | draw q k ih => simp only [fixed, PMF.bind_apply]; simp [fun b => ih b (h b)]
    | ask x k ih => exact x.elim
  simp [Common.odds, this]
end
def isEnc {K : Rime.Kem} {ι : Type} : Rime.Pairing K ι → Prop | .enc _ => True | _ => False
/-- A caller that never asks for a challenge gives the advantage 0. -/
theorem cca0 (K : Rime.Kem) {ι : Type} [Fintype ι] (c j : ℕ) (l : ι) (B : Unit → Prog (Rime.Pairing K ι) (Rime.Pairing.Reply K) Bool) (hB : Never isEnc (B ())) :
    Rime.cca K ((Rime.toPair K c j l).run B) = 0 := by
  have key : ∀ y, Leaves (· = false) ((Rime.toPair K c j l).run B y) := by
    intro y
    refine lbind (P := fun r : Bool × _ => r.1 = false) (lout (P := (· = false)) ?_ _) fun r hr => hr
    refine lbind (P := fun r : Unit × (Rime.toPair K c j l).σ => r.2.2.2.2.2 = false) (fun _ => rfl) fun y hy => ?_
    refine lbind (lserve (o := isEnc) (Inv := fun s : (Rime.toPair K c j l).σ => s.2.2.2.2 = false) hB ?_ _ hy) fun r hr => ?_
    · rintro (n | n | ⟨n, ct⟩) ⟨y, x, l', u, b⟩ hx hs
      · exact hs
      · exact (hx trivial).elim
      · simp only [Rime.toPair]; split_ifs
        · exact hs
        · exact fun _ => hs
        · exact hs
    · show (r.1 && r.2.2.2.2.2) = false
      simp [hr]
  unfold Rime.cca
  dsimp only
  rw [odds0, odds0]
  · simp
  · exact fun _ _ _ => leaves_via (key _)
  · exact fun _ _ _ => leaves_via (key _)

variable {G : Setting} {T : Signer G}
def isAsk : KemAsk G ⊕ Ora T ⊕ Hops.Cell G → Prop | .inl (.enc ..) => True | _ => False
theorem side {Q α : Type} {R : Q → Type} (o : Q ⊕ Ora T ⊕ Hops.Cell G → Prop) (ho : ∀ z, ¬ o (.inr z)) (p : Low T α) : Never o (kemSide (R := R) p) :=
  nvia (nall p) fun z _ => ⟨ho z, fun _ => trivial⟩
theorem act_never (one : ∀ a j : Party G, Honest a → Honest j → a = j) (C' ld) (s : Box' T) (x : Op T) : Never isAsk (kemAct C' ld s x).run := by
  cases x
  case ek m V =>
    simp only [kemAct]; split_ifs
    · exact nbind (p := call (Sum.inl (KemAsk.key m))) ⟨id, fun _ => trivial⟩ fun | some _ => trivial | none => trivial
    · trivial
  case dec m ct =>
    simp only [kemAct]; split_ifs
    · exact nbind (p := call (Sum.inl (KemAsk.dec m ct))) ⟨id, fun _ => trivial⟩ fun | some _ => trivial | none => trivial
    · trivial
  case send a j V rest =>
    simp only [kemAct]; split
    · rename_i m n ha hj
      have h1 : Honest a := by by_contra h; simp [starAt, h] at ha
      have h2 : Honest j := by by_contra h; simp [starAt, h] at hj
      rw [if_neg (fun h => absurd (one a j h1 h2 ▸ h.2.1) (lt_irrefl _))]; trivial
    · trivial
  case take j i V ct =>
    simp only [kemAct]; split
    · split_ifs
      · refine nbind ?_ fun | some _ => trivial | none => trivial
        split
        · exact side _ (fun _ => id) _
        · rename_i n _ _ _ _
          exact nbind (p := call (Sum.inl (KemAsk.dec n ct))) ⟨id, fun _ => trivial⟩ fun
            | some _ => nbind (side _ (fun _ => id) _) fun _ => trivial | none => trivial
      · trivial
    · trivial
  all_goals exact side _ (fun _ => id) _
theorem answer_never (one : ∀ a j : Party G, Honest a → Honest j → a = j) (C' ld) (x : Op T) (s : Box' T) : Never isAsk (kemAnswer C' ld x s) := by
  have r : ∀ x, Never isAsk (kemRefuse C' ld s x) := fun x => by
    unfold kemRefuse; split_ifs
    · trivial
    · exact nmap (act_never one C' ld s x)
  cases x <;> first | exact r _ | exact side _ (fun _ => id) _
def encL : Rime.Pairing G.W.kem (Fin G.W.qRun) ⊕ Ora T ⊕ Hops.Cell G → Prop | .inl x => isEnc x | _ => False
theorem kem_never (one : ∀ a j : Party G, Honest a → Honest j → a = j) (c C' ld) (B) : Never isEnc ((toKem T c C' ld).run B ()) := by
  refine nmap (nserve (o := encL) ?_ ?_ _)
  · refine nbind (side _ (fun _ => id) _) fun y => nbind (nserve (nall _) (fun x s _ => ?_) _) fun r => side _ (fun _ => id) _
    refine nvia (answer_never one C' ld x s) ?_
    rintro ((m | ⟨m, ct⟩ | ⟨m, a, j⟩) | z) h
    · simp only [toPairing]; split_ifs
      · exact nmap ⟨id, fun _ => trivial⟩
      · exact nmap (side _ (fun _ => id) _)
    · simp only [toPairing]; split_ifs
      · exact ⟨id, fun _ => trivial⟩
      · exact nmap (side _ (fun _ => id) _)
    · exact (h trivial).elim
    · exact ⟨id, fun _ => trivial⟩
  · rintro (x | z) s h
    · exact nmap ⟨h, fun _ => trivial⟩
    · simp only [keeps]; split
      · trivial
      · exact nmap fun _ => trivial
theorem noKem : NoKem := fun ρ pr S W D R₀ cp w i r A => by
  refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => cca0 _ _ _ _ _ (kem_never (G := At S W (alone W R₀ i)) (T := Form pr S W D (alone W R₀ i)) ?_ _ _ _ _)
  intro a b ha hb
  have h1 : a = i := by simpa [Honest] using ha
  have h2 : b = i := by simpa [Honest] using hb
  rw [h1, h2]
end EarnedProperties.Seeds.Kem
