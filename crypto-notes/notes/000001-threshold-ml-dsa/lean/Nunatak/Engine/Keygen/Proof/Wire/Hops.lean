import Nunatak.Engine.Keygen.Proof.Wire.Plan
/-! # The plans of the steps for ML-KEM and `F`, on the byte game -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb X X' ω τ τ' : Type} {RX : X → Type} {RX' : X' → Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
  (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G)
  (c : Party) (expandA : Rho → Mat)

variable {F c expandA} in
/-- With tags and pads from the records on both sides, it is enough that the reads of records are tied. -/
theorem More.of_vals {Glob : ℕ → τ → τ' → Prop} {Loc : ℕ → Run G κ (Yb × Link L) → τ → Run G κ (Yb × Link L) → τ' → Prop}
    {S : GSides G κ X RX τ X' RX' τ' ω} {mode : ℕ → Mode G κ (Yb × Link L) X RX} {mode' : ℕ → Mode G κ (Yb × Link L) X' RX'}
    (plan : Plan Glob Loc F c expandA S mode mode')
    (twin : ∀ {k r t r' t'} i, Loc k r t r' t' → r'.party i = rekey (r.party i) (r'.party i).keys)
    (vals : ∀ {n k} {r r' : Run G κ (Yb × Link L)} {T t T' t'} w i x, k < n → Glob n t t' →
      Loc k { r with tables := T } t { r' with tables := T' } t' → i ≠ c → 3 ≤ (r.party i).stage →
      S.Tie (Held Glob Loc n k r r' t t') (valsRec F (mode k).vals ((r.party i).keys c) (r.party i).sid x T) (w, t)
        (valsRec F (mode' k).vals ((r'.party i).keys c) (r.party i).sid x T') (w, t'))
    (after : ∀ {k r t r' t'} i (o : Option (Outbox G κ × PState G κ)), Loc k r t r' t' → i ≠ c → 3 ≤ (r.party i).stage →
      Loc k (r.after i (r.party i).stage (o.map (Hybrids.settle (r.party i)))) t
        (r'.after i (r.party i).stage (o.map (Hybrids.settle (r'.party i)))) t') :
    More Mac F c expandA Glob Loc S mode (fun _ => .byRecord) mode' fun _ => .byRecord := by
  refine ⟨plan, twin, fun w i lt g l hi h3 => ?_, fun {n k r r' T t T' t'} w i ρ j v x lt g l hi h3 e hx => ?_, after⟩
  · simp only [answer, if_true]
    exact (vals w i _ lt g l hi h3).map fun _ _ _ _ h => ⟨congrArg Prod.snd h.1, h.2⟩
  · have sd : (r'.party i).sid = (r.party i).sid := ((plan.seen l).2 i).2.2.1
    rcases x with y | y | b
    iterate 2
      simp only [linkHost, linkAt, e, if_true, sd, Functor.map_map]
      exact (vals w i _ lt g l hi h3).map fun _ _ _ _ h => ⟨by rw [h.1], h.2⟩
    exact absurd rfl (hx b)

variable (o : (x : Call G κ) → ω → PMF (x.Reply × ω))
theorem more_shared_random : More Mac F c expandA (SharedGlob G _) (SharedLoc G κ _) (plainSides o noCalls tabled)
    (fun _ => modeV) (fun _ => .byRecord) modeS fun _ => .byRecord := by
  refine .of_vals Mac (shared_random_plan F c expandA o) (fun i l => by rw [l.1]) ?_ ?_
  · intro n k r r' T t T' U w i x lt g l hi h3
    have e : r'.party = r.party := (congrArg Run.party l.1 :)
    exact .pure ⟨by rw [e], rfl, l, .same g⟩
  · rintro k r t ⟨_, _, _, _, _, T'⟩ U i o ⟨⟨⟩, l⟩ - -
    cases o <;> exact ⟨rfl, l⟩
theorem more_shared_real : More Mac F c expandA SecretGlob (SecretLoc G κ _) (keySides o noCalls F)
    (fun _ => modeU) (fun _ => .byRecord) modeS fun _ => .byRecord := by
  refine .of_vals Mac (shared_real_plan F c expandA o) (fun i l => by rw [l.1]) ?_ ?_
  · intro n k r r' T t T' U w i x lt g l hi h3
    have e : r'.party = r.party := (congrArg Run.party l.1 :)
    exact .pure ⟨by rw [e], rfl, l, .same g⟩
  · rintro k r t ⟨_, _, _, _, _, _⟩ U i o ⟨⟨⟩, l, nm⟩ - -
    refine ⟨by cases o <;> rfl, by cases o <;> exact l, nm.after _ fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact nm i
theorem more_pair_random : More Mac F c expandA (RecGlob G _) (RecLoc G κ _) (plainSides o noCalls tabled)
    (fun _ => .sim) (fun _ => .byRecord) modeP fun _ => .byRecord := by
  refine .of_vals Mac (pair_random_plan F c expandA o) (fun i l => by rw [l.1]) ?_ ?_
  · intro n k r r' T t T' U w i x lt g l hi h3
    refine (tie_rec F o lt _ _ _ x T T' w t U g l.2.1 l.2.2).mono fun a u a' u' h => ⟨h.1, h.2.1, ⟨?_, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
    exact congrArg (fun q : Run G κ (Yb × Link L) => { q with tables := a'.2 }) l.1
  · rintro k r t ⟨_, _, _, _, _, T'⟩ U i o ⟨⟨⟩, l⟩ - -
    cases o <;> exact ⟨rfl, l⟩
theorem more_pair_real : More Mac F c expandA KeyGlob (KeyLoc c G κ _) (keySides o noCalls F)
    (fun _ => modeV) (fun _ => .byRecord) modeP fun _ => .byRecord := by
  refine .of_vals Mac (pair_real_plan F c expandA o) (fun i l => (l.2.1 i).1) ?_ ?_
  · intro n k r r' T t T' U w i x lt g l hi h3
    refine (tie_vals F o _ _ _ x T T' ((l.2.1 i).2.2.2 (.inl h3)) w t).mono ?_
    rintro ⟨_, _⟩ _ ⟨_, _⟩ _ ⟨e, rfl, rfl, rfl, rfl⟩
    exact ⟨e, rfl, l, .same g⟩
  · rintro k r t ⟨_, _, P', _, _, T'⟩ U i o ⟨⟨⟩, tw, tb⟩ - h3
    rcases o with _ | ⟨out, st⟩ <;> refine ⟨rfl, fun j => ?_, tb⟩ <;>
      simp only [Run.after, Option.map_some, Option.map_none] <;> by_cases b : j = i
    · subst b
      rw [update_self, update_self]
      exact ⟨congrArg PState.stop (tw j).1, (tw j).2⟩
    · rw [update_of_ne b, update_of_ne b]; exact tw j
    · subst b
      rw [update_self, update_self]
      exact ⟨congrArg (fun s => (Hybrids.settle s (out, st)).2) (tw j).1, (tw j).2.1, (tw j).2.2.1, fun _ => (tw j).2.2.2 (.inl h3)⟩
    · rw [update_of_ne b, update_of_ne b]; exact tw j
theorem more_kem {z : Plant κ} {k : ℕ} {km : KemMode G κ Empty fun e => e.elim} {K : Str32} (fits : Fits km K z)
    (g : (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) (P : ℕ → Prop) :
    More Mac F c expandA (fun n _ _ => P n) (KemLoc c z k) (plainSides o noCalls g) (modeL k km) (fun _ => .byRecord)
      (ccaModes k z.ek z.ct K) fun _ => .byRecord := by
  have same {j : ℕ} {r r' : Run G κ (Yb × Link L)} {t t' : Unit} (l : KemLoc c z k j r t r' t') : r'.party = r.party := by
    unfold KemLoc at l
    split at l
    · rw [l.1]; rfl
    · rw [l]
  refine .of_vals Mac (kem_plan F expandA o fits g P) (fun i l => by rw [same l]) ?_ ?_
  · intro n j r r' T t T' t' w i x lt gl l hi h3
    have a : (modeL (G := G) (Yb := Yb × Link L) k km j).vals = .byF := by unfold modeL; split_ifs <;> rfl
    have b : (ccaModes (G := G) (Yb := Yb × Link L) k z.ek z.ct K j).vals = .byF := by unfold ccaModes; split_ifs <;> rfl
    have e : r'.party = r.party := (same l :)
    rw [a, b, e]
    exact .pure ⟨rfl, rfl, l, gl, fun _ _ _ _ _ l => l⟩
  · intro j r t r' t' i o l hi h3
    unfold KemLoc at l ⊢
    split
    · rename_i e
      rw [if_pos e] at l
      obtain ⟨rfl, inv⟩ := l
      refine ⟨by cases o <;> rfl, inv.after fun x hx => ?_⟩
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      replace h3 : 3 ≤ (r'.party i).stage := h3
      exact ⟨inv.1 i, fun h => by dsimp only [plant] at h; omega, fun e h hh => inv.2.2.1 h (e ▸ hh),
        fun h => by dsimp only [plant] at h; omega⟩
    · rename_i e
      rw [if_neg e] at l
      rw [l]

/-! ## Modes of runs that have not started -/

variable {src : ℕ → LinkSource G κ X RX L}
theorem host_congr {mode₁ mode₂ : ℕ → Mode G κ (Yb × Link L) X RX} (x : Call G κ ⊕ Ask G κ Yb) {s : List (Run G κ (Yb × Link L))}
    (h : ∀ j < s.length, mode₁ j = mode₂ j) :
    host C nm Mac F c expandA mode₁ src x s = host C nm Mac F c expandA mode₂ src x s := by
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · rfl
  · rfl
  · simp only [host]
    split
    · rfl
    · rename_i r e; rw [h k (List.getElem?_eq_some_iff.1 e).1]
  · rfl
  · simp only [host, Hybrids.host_congr F c expandA (.inr (.batch k i p x)) h]
  · rfl
omit [Fintype Yb] [Nonempty Yb] in
/-- The call starts a run. -/
def isStart (x : Call G κ ⊕ Ask G κ Yb) : Bool := x matches .inr (.start _)
theorem host_length (mode : ℕ → Mode G κ (Yb × Link L) X RX) (x : Call G κ ⊕ Ask G κ Yb) (s : List (Run G κ (Yb × Link L))) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (host C nm Mac F c expandA mode src x s) := by
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Hybrids.host_length F c expandA mode (.inl x) s
  · exact Hybrids.host_length F c expandA mode (.inr (.start ρ)) s
  · simp only [host]
    split
    · rfl
    · split
      · rfl
      · exact leaves_seq _ fun _ => List.length_set
  · rfl
  · exact leaves_then (Hybrids.host_length F c expandA mode (.inr (.batch k i p x)) s) fun _ h => h
  · rfl
theorem serve_host_congr {mode₁ mode₂ : ℕ → Mode G κ (Yb × Link L) X RX} {n : ℕ} (h : ∀ j < n, mode₁ j = mode₂ j)
    (B : Adversary G κ Yb) {m : ℕ} (hB : B.Calls isStart m) {s : List (Run G κ (Yb × Link L))} (hs : s.length + m ≤ n) :
    B.serve (host C nm Mac F c expandA mode₁ src) s = B.serve (host C nm Mac F c expandA mode₂ src) s := by
  induction B generalizing m s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hB b) hs)
  | ask x k ih =>
    show host C nm Mac F c expandA mode₁ src x s >>= _ = host C nm Mac F c expandA mode₂ src x s >>= _
    rw [host_congr C nm Mac F c expandA x fun j hj => h j (by omega)]
    refine seq_congr_leaves (host_length C nm Mac F c expandA mode₂ x s) fun r hr => ih r.1 (hB.2 r.1) ?_
    have := hB.1
    omega

end Nunatak.Engine.Keygen.Wire
