import Refine.MoulinUnaided.Strict.Proof.Machine
/-! # The step of any set-up is the step of the lenient one, and it keeps the machine sound -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Aeneas Aeneas.Std Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Classical Function Played
open IdealSigner (Oracle)

abbrev mild (σ : Setup) : Setup := { σ with lenient := true }
variable (σ : Setup) {i n : ℕ} {U : Taken} {m : Machine} {κ : ℕ → Option Kept}
theorem online_mild (sid a msg c L) (fit : Fits (m.got sid false)) (short : Short msg) :
    online σ i n m κ sid a msg c L = online (mild σ) i n m κ sid a msg c L := by
  have ok : ¬ (¬ Fits (m.got sid false) ∨ Usize.max < msg.length) := fun h => h.elim (· fit) (not_lt.2 short)
  unfold online
  cases m.loaded sid with
  | none => rfl
  | some b => dsimp only [Option.elim]; rw [if_neg ok, if_neg ok]; rfl
theorem gather_mild (key msg k pub W' Z) (short : Short msg) : gather σ n m κ key msg k pub W' Z = gather (mild σ) n m κ key msg k pub W' Z := by
  unfold gather
  rw [if_neg (not_lt.2 short), if_neg (not_lt.2 short)]; rfl
theorem join_first (sid t g L) : join σ n m sid t g false L = m.join n sid t g false L := by
  let _ := σ.ext σ.off
  generalize e : false = b
  unfold join
  split
  · simp only [listing_eq]
    unfold Machine.join
    congr 2
    funext r
    cases r <;> rfl
  · cases e
  · rfl

variable (h : Sound i U (m, κ))
include h
theorem online_sound (sid a msg c L) (short : Short msg) (kept : c.isSome → ∃ x ∈ κ n, m.got sid false = x.1 ∧ m.loaded sid = some x.2.1) :
    Always (fun y => Sound i U y.2) (online σ i n m κ sid a msg c L) := by
  have fit := (h.fits sid false).1
  have ok : ¬ (¬ Fits (m.got sid false) ∨ Usize.max < msg.length) := fun h => h.elim (· fit) (not_lt.2 short)
  have done : Sound i U (m.set n none, κ) := Inv.set h (fun _ _ => rfl) trivial
  unfold online
  cases hb : m.loaded sid with
  | none => exact h
  | some b =>
    have there : m.loaded sid ≠ none := by rw [hb]; exact Option.some_ne_none _
    dsimp only [Option.elim]
    rw [if_neg ok]
    refine Always.any (fun A => ?_) _
    split
    · exact fun _ _ => Inv.set h (fun _ _ => rfl) ⟨short, there, fun e => nomatch e⟩
    · refine Always.any (fun r => ?_) _
      rcases r with _ | ⟨s, v⟩
      · exact done
      · exact fun _ => Inv.set h (fun _ e => update_of_ne e _ _) ⟨short, there, fun _ => ⟨_, update_self .., rfl, hb⟩⟩
    · exact fun _ => Inv.set h (fun _ _ => rfl) ⟨short, there, kept⟩
    · exact fun _ => done
    · exact h
theorem online_same (sid a msg c L) (short : Short msg) (kept : c.isSome → ∃ x ∈ κ n, m.got sid false = x.1 ∧ m.loaded sid = some x.2.1) :
    Same (asks i) (fun y U => Sound i U y.2) (online σ i n m κ sid a msg c L) (online (mild σ) i n m κ sid a msg c L) U :=
  same_always (online_mild σ sid a msg c L (h.fits _ _).1 short) (online_sound _ h sid a msg c L short kept)
theorem quiet_same : Same (asks i) (fun y U => Sound i U y.2) (keeping κ m.quiet) (keeping κ m.quiet) U := .ret h
theorem join_same (sid t g) (b : Bool) (L) (ok : t.receivers = some g.com ∧ (b → Sized g.com)) :
    Same (asks i) (fun y U => Sound i U y.2) (keeping κ (join σ n m sid t g b L)) (keeping κ (join (mild σ) n m sid t g b L)) U := by
  have e : join σ n m sid t g b L = m.join n sid t g b L := by
    cases b
    exacts [join_first σ .., join_eq σ n m _ _ _ _ _ (.inr (ok.2 rfl))]
  rw [e, join_eq (mild σ) n m _ _ _ _ _ (.inl rfl)]
  refine Same.map (P := fun y U => Sound i U (y.2, κ)) ?_ fun _ _ k => k
  unfold Machine.join
  split
  · refine .ask trivial ?_
    rintro p _ rfl
    refine .ite (fun _ => same_fetch h rfl rfl fun x _ hc _ k => ⟨rfl, fun _ => ?_⟩) fun _ => .ret h
    exact Inv.set k (fun _ _ => rfl) ⟨ok.1, fun _ => hc _ ok.1⟩
  · refine (sure_of (P := fun y => Sound i U (y.2, κ)) (stays_given h fun _ => ?_)).mono fun _ _ k => k.1.grow k.2
    show Always _ (ite _ _ _)
    split_ifs
    exacts [Inv.set (r := none) h (fun _ _ => rfl) trivial, h]
  · exact .ret h
theorem start_same (c : Command τ) (brief : Brief (.inl c)) :
    Same (asks i) (fun y U => Sound i U y.2) (start σ i n m κ c) (start (mild σ) i n m κ c) U := by
  have keyed {m' : Machine} {U sid t} (k : Sound i U (m', κ)) (hc : ∀ c ∈ t.receivers, Sized c) :
      keying σ i n m' sid t [] = keying (mild σ) i n m' sid t [] ∧ Stays i U κ (keying (mild σ) i n m' sid t []) := by
    have ok : ∀ c, t = .keygen c → Sized c := fun c e => hc c (e ▸ rfl)
    rw [keying_eq σ i n m' _ _ _ (.inr ⟨(k.fits _ _).2, ok⟩), keying_eq (mild σ) i n m' _ _ _ (.inl rfl)]
    exact ⟨rfl, keying_stays k _ _ _ ok⟩
  unfold start
  split
  · exact (same_fetch h rfl rfl fun _ _ hc _ k => keyed k hc).map fun _ _ k => k
  · split_ifs
    · exact (same_fetch h rfl rfl fun _ _ hc _ k => keyed k hc).map fun _ _ k => k
    · exact .ret h
  · cases m.stored _ with
    | none => exact .ret h
    | some x =>
      refine (same_fetch h rfl rfl fun _ _ _ first k => ?_).map fun _ _ k => k
      dsimp only
      rw [batch_eq σ i n _ _ _ _ _ _ (.inr (k.fits _ _).1), batch_eq (mild σ) i n _ _ _ _ _ _ (.inl rfl)]
      refine ⟨rfl, batch_stays k _ _ _ _ _ (not_not.1 fun e => first (h.took _ e)) (Set.mem_insert _ _) fun n' _ e => first ?_⟩
      have := h.ok n'
      change batchOn (m.runs n') = _ at e
      rcases hr : m.runs n' with _ | _ | _ | _ | _ | _ <;> rw [hr] at e <;> cases e
      change Ok _ _ _ _ _ (m.runs n') at this
      rw [hr] at this; exact this.2
  · split_ifs
    · refine online_same σ ?_ _ _ _ _ _ brief fun e => by cases e
      exact h
    · exact .ret h
  · rename_i h₁ h₂ h₃ h₄
    refine same_keeping rfl rfl ?_
    unfold _root_.MoulinUnaided.Machine.start
    split
    · exact (h₁ _ _ rfl).elim
    · exact Inv.set h (fun _ _ => rfl) ⟨rfl, fun e => nomatch e⟩
    · exact (h₂ _ _ _ _ _ rfl).elim
    · exact (h₃ _ _ _ _ rfl).elim
    · exact (h₄ _ _ _ _ _ rfl).elim
    · exact Inv.set h (fun _ _ => rfl) brief
    · exact h
theorem step_same (x : Command τ ⊕ In) (brief : Brief x) :
    Same (asks i) (fun y U => Sound i U y.2) (step σ i n m κ x) (step (mild σ) i n m κ x) U := by
  cases x with
  | inl c => exact start_same σ h c brief
  | inr x =>
    have ok : Ok i m.got m.loaded U (κ n) (m.runs n) := h.ok n
    unfold step
    dsimp only
    cases run : m.runs n with
    | none => exact .ret h
    | some r =>
      rw [run] at ok
      cases r with
      | keying sid t L =>
        exact same_keeping (keying_eq σ i n m _ _ _ (.inr ⟨(h.fits _ _).2, ok⟩)) (keying_eq _ i n m _ _ _ (.inl rfl)) (keying_stays h _ _ _ ok)
      | joining sid t g b => cases x <;> first | exact .ret h | exact join_same σ h _ _ _ _ _ ok
      | batch sid t old g L =>
        exact same_keeping (batch_eq σ i n m _ _ _ _ _ (.inr (h.fits _ _).1)) (batch_eq _ i n m _ _ _ _ _ (.inl rfl))
          (batch_stays h _ _ _ _ _ ok.1 ok.2 fun n' ne e => ne (h.once n' n sid e (congrArg batchOn run)))
      | online sid a msg c L =>
        dsimp only
        unfold later
        rw [if_neg fun k => k.2 (ok.2.2 k.1), if_neg fun k => k.2 (ok.2.2 k.1)]
        exact online_same σ h _ _ _ _ _ ok.1 ok.2.2
      | gathering key msg =>
        cases x <;> first | exact .ret h | skip
        refine same_always (gather_mild σ _ _ _ _ _ _ ok) ?_
        dsimp only
        unfold gather
        rw [if_neg (not_lt.2 ok)]
        refine Always.any (fun A => Always.any (fun r => ?_) _) _
        cases r
        exacts [h, Inv.set (r := none) h (fun _ _ => rfl) trivial]
end Refine.MoulinUnaided.Strict
