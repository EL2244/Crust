import NunatakCores.Plain.Wire.Statement
import NunatakCores.Plain.Proof.Reader.Top
import NunatakCores.Wire.Proof.Send
/-! # Pads go, in the exact form -/
noncomputable section
namespace NunatakCores.Plain.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores.Wire (Rings Tag Bits Tagged Label Shared shared Links Message Notes Gaps Open Cells lift noted again Fresh Given trueValues total
  shown_lift lift_keep leaves_serve posterior)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ}

variable (p Γ) in
abbrev Base := KeyState p Γ
section Moves
variable {Λ : Type} (send : Λ → Finset Γ.Party → Γ.Party → (l : Label p) → l.Msg R → PMF (Option (Message p R) × Λ)) (kept : Λ → NunatakCores.Wire.Kept R)
variable (wd : Widths) (down : Fq →+ ZMod R.modulus) (C' : Finset Γ.Party) (Q : ℕ) (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys)
/-- The bits of the top of an attempt. -/
def topBits (s : Base p Γ) (a : Name) : Bits :=
  bitsOf p (sceneOf s.1 a).D ((s.2.1.scene wd key.1.2 a (sceneOf s.1 a).known).top (s.2.1.draw s.2.2 a))
/-- The values of an attempt. -/
def values (θ : Γ.Party → Tag R) (s : Base p Γ) (a : Name) : Shared R × Vec 5 Fq :=
  (shared key.2 k θ (topBits wd key s a) (apart wd (s.2.1.draw s.2.2 a)), modq (joint wd (s.2.1.draw s.2.2 a)))
def postOn (N : Named R) (s : Base p Γ) (W : Λ) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Λ) :=
  s.1.requests[l.attempt.1]?.elim (.pure (none, W)) fun r =>
    send W (Γ.honest r.crew) j l (term down C' r.crew j N (values wd key k N.theta s l.attempt) l)
/-- A call under the key. -/
def base (x : Call p Γ) (s : Base p Γ) : PMF (x.Reply × Base p Γ) := wholeLaw wd Q g key x s
def ended (B : Book p Γ) (a : Name) (j : Γ.Party) : Book p Γ := { B.close j a with sent := update B.sent a (insert j (B.sent a)) }
def finishOn (n i : ℕ) (j : Γ.Party) (ψ : Vec 5 Fq) (N : Named R) (s : Base p Γ) (W : Λ) :
    PMF ((Option (Option (Vec 5 ℤ)) × Option (Message p R)) × Base p Γ × Λ) := match waits s.1 (n, i) j with
  | some v => if N.reply + kept W (n, i) v j = R.tag (k j) (told s.1 (n, i) v.top v.low ψ) then
      if Passes wd key.pub.2 s.1 (n, i) v ψ then (postOn send wd down C' key k N (ended s.1 (n, i) j, s.2) W j (.release (n, i) v ψ)).map
        fun o => ((some none, o.1), (ended s.1 (n, i) j, s.2), o.2)
      else .pure ((some none, none), (s.1.close j (n, i), s.2), W)
    else .pure ((none, none), s, W)
  | none => .pure ((none, none), s, W)
def otherOn (x : Call p Γ) (N : Named R) (s : Base p Γ) (W : Λ) : PMF ((x.Reply × Option (Message p R)) × Base p Γ × Λ) :=
  (base wd Q g key x s).bind fun o => ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => postOn send wd down C' key k N o.2 W z.1 z.2).map
    fun m => ((o.1, m.1), o.2, m.2)
/-- A move, on any form of the links. -/
def moveOn : (x : Move p R) → Base p Γ × Λ → PMF (x.Reply × Base p Γ × Λ)
  | (.act n (.finish i j ψ), N), s => finishOn send kept wd down C' key k n i j ψ N s.1 s.2
  | (x, N), s => otherOn send wd down C' Q g key k x N s.1 s.2
end Moves

def Finishes : Call p Γ → Prop | .act _ (.finish ..) => True | _ => False
theorem call_cases (x : Call p Γ) : (∃ n i j ψ, x = .act n (.finish i j ψ)) ∨ ¬ Finishes x := by
  cases x with
  | act n y => cases y <;> first | exact .inr id | exact .inl ⟨_, _, _, _, rfl⟩
  | _ => exact .inr id
variable {wd : Widths} {down : Fq →+ ZMod R.modulus} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {k : Γ.Party → R.Keys}
theorem moveOn_other {Λ : Type} {send} {kept : Λ → NunatakCores.Wire.Kept R} {x : Call p Γ} (h : ¬ Finishes x) (N s) :
    moveOn send kept wd down C' Q g key k (x, N) s = otherOn send wd down C' Q g key k x N s.1 s.2 := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (h trivial).elim
  | _ => rfl
theorem lawWith_move {Q' τ : Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) (x : Move p R) (s : State p R) (t : τ) :
    lawWith h (move wd down C' g Q key k x s) t = (moveOn Links.send Links.kept wd down C' Q g key k x s).map (·, t) := by
  obtain ⟨x, N⟩ := x; obtain ⟨⟨B, s⟩, W⟩ := s
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [move, moveOn, finishOn]
    cases waits B (n, i) j with
    | none => simp only [PMF.pure_map]; rfl
    | some v =>
      simp only []; split_ifs
      · rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
      all_goals rw [PMF.pure_map]; rfl
  · rw [moveOn_other no]
    have : move (Q' := Q') (R' := R') wd down C' g Q key k (x, N) ((B, s), W) = whole wd g Q key x (B, s) >>= fun o => (fun m => ((o.1, m.1), o.2, m.2)) <$>
        sample ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => post wd down C' key k N (o.2, W) z.1 z.2) := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (no trivial).elim
      | _ => rfl
    rw [this, lawWith_seq, lawWith_whole, PMF.bind_map, otherOn, PMF.map_bind]
    simp only [lawWith_map, lawWith_sample, PMF.map_comp, comp_def]; rfl

/-! ## Requests stay -/
set_option maxRecDepth 8000 in
theorem requests_step (x : Call p Γ) (B : Book p Γ) : Leaves (fun o => ∀ n r, B.At n r → o.2.At n r) (Book.step wd g Q key.pub x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Asker p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  have r : ∀ n r, B.At n r → B.At n r := fun _ _ => id
  cases x with
  | propose r₀ => exact fun n r e => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
  | restart j => exact r
  | drop => simp only [Book.step]; split <;> exact r
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | close => exact r
      | join | fail | pass | spoil => exact ite r r
      | round => simp only [Book.act]; split; exacts [ite r r, r]
      | nonce | early | arc | block | enter | showNonce | showBlock | showAttempt => exact ite (fun o => by cases o <;> exact r) r
      | hear => simp only [Book.act]; split; exacts [r, r]
      | tell => simp only [Book.act]; split; exacts [ite r r, r]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o <;> exact r) r, r]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o <;> exact r) r) r, r]
      | finish => simp only [Book.act]; split; exacts [ite (ite (ite (fun o => by cases o <;> exact r) r) r) r, r]
    · exact r
theorem leaves_law {Q' σ α : Type} {R' : Q' → Type} {P : α → Prop} {c : Prog Q' R' α} (hc : Leaves P c) (h : (x : Q') → σ → PMF (R' x × σ)) (s : σ) :
    ∀ r ∈ (lawWith h c s).support, P r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b) s r hb
  | ask x f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih _ (hc _) _ r hb
theorem mem_base {x : Call p Γ} {s : Base p Γ} {o} (h : o ∈ (base wd Q g key x s).support) :
    ((o.1, o.2.1), o.2.2) ∈ (lawWith (keeper wd g key) (Book.step wd g Q key.pub x s.1) s.2).support := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact hr
theorem base_requests {x : Call p Γ} {s : Base p Γ} {o} (h : o ∈ (base wd Q g key x s).support) (n r) : s.1.At n r → o.2.1.At n r :=
  leaves_law (requests_step x s.1) _ _ _ (mem_base h) n r

/-! ## The step -/
/-- The honest signers under a label. -/
def crowd (B : Book p Γ) (l : Label p) : Finset Γ.Party := B.requests[l.attempt.1]?.elim ∅ fun r => Γ.honest r.crew
theorem crowd_at {B : Book p Γ} {l : Label p} {r} (h : B.At l.attempt.1 r) : crowd B l = Γ.honest r.crew := by
  rw [crowd, show B.requests[l.attempt.1]? = some r from h]; rfl
theorem crowd_stays {B B' : Book p Γ} (h : ∀ n r, B.At n r → B'.At n r) {l : Label p} {i} (hi : i ∈ crowd B l) : crowd B' l = crowd B l := by
  rcases e : B.requests[l.attempt.1]? with _ | r
  · simp [crowd, e] at hi
  · rw [crowd_at e, crowd_at (h _ _ e)]
theorem open_post {s : Base p Γ} {W : Links p R} {G} (o : Open (crowd s.1) W G) (N j) (l : Label p) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Open (crowd s.1) r.2 r'.2) 1 0 (postOn Links.send wd down C' key k N s W j l) (postOn Gaps.send wd down C' key k N s G j l) := by
  unfold postOn
  rcases e : s.1.requests[l.attempt.1]? with _ | r
  · exact .pure ⟨rfl, o⟩
  · simp only [Option.elim, ← crowd_at e]; exact o.send j l _

theorem pads_step (x) (s : Base p Γ × Links p R) (t : Base p Γ × Gaps p R) (h : s.1 = t.1 ∧ Open (crowd s.1.1) s.2 t.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Open (crowd r.2.1.1) r.2.2 r'.2.2) 1 0
      (moveOn Links.send Links.kept wd down C' Q g key k x s) (moveOn Gaps.send Gaps.kept wd down C' Q g key k x t) := by
  obtain ⟨s, W⟩ := s; obtain ⟨_, G⟩ := t; obtain ⟨rfl, o⟩ := h
  obtain ⟨x, N⟩ := x
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
  · simp only [moveOn, finishOn, show W.kept = G.kept from o.2.1]
    cases waits s.1 (n, i) j with
    | none => exact .pure ⟨rfl, rfl, o⟩
    | some v =>
      simp only []; split_ifs
      · exact .map ((open_post (s := (ended s.1 (n, i) j, s.2)) o N j _).mono (fun r r' e => ⟨by rw [e.1], rfl, e.2⟩) le_rfl le_rfl)
      all_goals exact .pure ⟨rfl, rfl, o⟩
  · rw [moveOn_other h, moveOn_other h]
    intro F F' h1 hF
    simp only [otherOn, mean_bind, one_mul, add_zero]
    refine mean_mono _ fun b hb => ?_
    have o' : Open (crowd b.2.1) W G := o.stays fun _ _ => crowd_stays (base_requests hb)
    rcases sends b.2.1 x b.1 with _ | z
    · simp only [Option.elim, PMF.pure_map, mean_pure]; exact hF _ _ ⟨rfl, rfl, o'⟩
    · simpa only [one_mul, add_zero, Option.elim] using Coupled.map ((open_post o' N z.1 z.2).mono
        (fun r r' e => ⟨by rw [e.1], rfl, e.2⟩) le_rfl le_rfl) F F' h1 hF
end NunatakCores.Plain.Wire
