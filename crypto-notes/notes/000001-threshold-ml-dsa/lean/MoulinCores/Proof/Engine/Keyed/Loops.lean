import MoulinCores.Proof.Engine.Keyed.Memory
import MoulinCores.Proof.Engine.Specified.Counts

/-! # Counts of loops, of reads of keys and of code that notes the calls of the functionality -/
noncomputable section
namespace MoulinCores.Run.Loops
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open GyreHelped.Links (eachOf)
open Frame.Supply Stack
section General
variable {Q Q' α β γ δ σ : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_each {n : ℕ} {f : Fin n → Prog Q A α} {k : Fin n → ℕ} (h : ∀ i, (f i).Calls o (k i)) : (each n f).Calls o (∑ i, k i) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Calls.bind_le (h 0) (fun _ => (ih fun i => h i.succ).bind fun _ => Calls.pure _ 0) (by rw [Fin.sum_univ_succ]; omega)
theorem calls_eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q A α} {k : ℕ} (h : ∀ i, (f i).Calls o k) : (eachOf f).Calls o (Fintype.card ι * k) :=
  (Calls.each fun _ => h _).map
theorem costs_seq {c : Q → ℕ} {x : Prog Q A α} {k : α → Prog Q A β} {k' : α → Prog Q A γ} (e : ∀ a m, Costs c (k a) m → Costs c (k' a) m) {n}
    (h : Costs c (x >>= k) n) : Costs c (x >>= k') n := by
  induction x generalizing n with
  | ret a => exact e a n h
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask z f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host that only notes calls and answers costs nothing. -/
theorem costs_noting {c : Q' → ℕ} {g : (z : Q) → Prog Q' A' (A z)} (see : σ → (z : Q) → A z → σ) {x : Prog Q A α} {n} (h : Costs c (x.via g) n) (t : σ) :
    Costs c (x.serve (fun z t => (fun a => (a, see t z a)) <$> g z) t) n := by
  induction x generalizing n t with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb) t
  | ask z f ih =>
    rw [ask_eq, via_bind, via_call] at h
    rw [ask_eq, serve_seq, serve_call, bind_map_left]
    exact costs_seq (fun a m e => ih a e _) h
theorem few_via {g : (c : Q) → A c → Option δ} {f : (c : Q') → A' c → Option δ} {h : (c : Q) → Prog Q' A' (A c)} {m : ℕ}
    (hh : ∀ c S (k : A c → Prog Q' A' β), (∀ r, Few f m (k r) (S ∪ (g c r).toFinset)) → Few f m (h c >>= k) S) (j : α → β)
    {P : Prog Q A α} {S} (hP : Few g m P S) : Few f m (j <$> P.via h) S := by
  induction P generalizing S with
  | ret a => exact hP
  | draw l K ih => exact fun b => ih b (hP b)
  | ask c K ih =>
    rw [ask_eq, via_bind, via_call, _root_.map_bind]
    exact hh c S _ fun r => ih r (hP r)
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') {B : Type} {RB : B → Type}
/-- The class holds the reads of keys. -/
def streams : Class (B := B) K → Bool | .reads | .brings => true | _ => false
variable (c : Class (B := B) K)
theorem class_read (j a x) : (K.read (RB := RB) j a x).Calls (onPort K c.mark) (streams c).toNat := (Calls.call _).mono (by cases c <;> rfl)
theorem class_derive (L : K.Layer) (j) : (L.derive (RB := RB) j).Calls (onPort K c.mark) (p.N * (streams c).toNat) :=
  (Calls.each fun _ => class_read c ..).bind fun _ => Calls.pure _ 0
theorem class_barred (own z) : ((K.barring B RB own).pass z).Calls (onPort K c.mark) (c.posts z).toNat := by
  cases z
  case stream j a x => exact Calls.ite trivial (class_pass K c (.stream j a x))
  all_goals exact class_pass K c _
variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
/-- A call of the adversary that may be refused brings no call of an honest party, and at most one entry. -/
theorem barred_calls (own z s) : (((K.barring B RB own).pass z).serve (K.stack X opens Z w) s).Calls isUser 0 ∧
    (((K.barring B RB own).pass z).serve (K.stack X opens Z w) s).Calls enters z.steps.toNat := by
  have plain (z : K.Post B) : ((call (R := Port.Ans RB) z.port).serve (K.stack X opens Z w) s).Calls isUser 0 ∧
      ((call (R := Port.Ans RB) z.port).serve (K.stack X opens Z w) s).Calls enters z.steps.toNat := by
    rw [serve_call]; exact ⟨post_user K X opens Z w z s, post_enters K X opens Z w z s⟩
  cases z
  case stream j a x =>
    by_cases h : x ∈ own
    · rw [show (K.barring B RB own).pass (.stream j a x) = pure none from if_pos h]; exact ⟨trivial, trivial⟩
    · rw [show (K.barring B RB own).pass (.stream j a x) = K.read j a x from if_neg h]; exact plain (.stream j a x)
  all_goals exact plain _
/-- A derivation of keys calls nothing of the functionality. -/
theorem derive_quiet (o) (L : K.Layer) (j s) : ((L.derive (RB := RB) j).serve (K.stack X opens Z w) s).Calls o 0 := by
  rw [derive_eq]; trivial

end MoulinCores.Run.Loops
