import Seed.Statement.SessionHashed
import Seed.Proof.SessionHashedTree
import Seed.Proof.SessionSignedSim
/-! # What the game reads of the table H, and the term Clash -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK Dp Rn Sg) (H H' : Msg w Dg O → Dp) (vk : Pr ⊕ P → VK) (W : World w)
  (z : Draws w Dg Y)
abbrev hs : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg := fun b => (sig b).hashed H
/-- The messages whose signatures a call checks. -/
def checks (σ : State W.fr Dg) : SCall w Dg O Rn Sg → Finset (Msg w Dg O)
  | .round π u _ _ => (p.committee (w.attempt π)).biUnion fun j =>
      ((u j).map fun y => msg vk j (viewOf W.fr z σ π).2.1 y.1).toFinset
  | .fix t _ => (p.committee t.s).image fun j => msg vk j (.sid t.s) (.show (z.hash (.root t)))
  | .vouch _ o _ => {.inr o}
  | _ => ∅
def r₀ (xs : List (SCall w Dg O Rn Sg)) (x : SCall w Dg O Rn Sg) : Finset (Msg w Dg O) :=
  checks vk W z (sAfter (hs sig H) vk W z xs) x
/-- The message that a call has signed. -/
def r₁ (xs : List (SCall w Dg O Rn Sg)) (x : SCall w Dg O Rn Sg) : Finset (Msg w Dg O) :=
  ((asked (hs sig H) vk W.fr z (sAfter (hs sig H) vk W z xs) x).map (·.1.2)).toFinset
abbrev seenS := Tree.touched (r₀ sig H vk W z) (r₁ sig H vk W z)

variable {sig H H' vk W z} {σ : State W.fr Dg} {xs ys : List (SCall w Dg O Rn Sg)} {x : SCall w Dg O Rn Sg}
theorem sOut_congr {π u sg c} (hj : ∀ j, ((σ.mem π).joins j).isSome → j ∈ p.committee (w.attempt π))
    (h : ∀ m ∈ checks vk W z σ (.round π u sg c : SCall w Dg O Rn Sg), H' m = H m) :
    sOut (hs sig H') vk W.fr z σ π u sg = sOut (hs sig H) vk W.fr z σ π u sg := by
  have e : verified (hs sig H') vk (viewOf W.fr z σ π) (W.fr.attempt π) u sg =
      verified (hs sig H) vk (viewOf W.fr z σ π) (W.fr.attempt π) u sg := by
    funext j
    unfold verified
    rcases hu : u j with _ | y
    · rfl
    simp only [Option.filter_some]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    simp only [decide_eq_true_eq]
    refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun ha => ?_
    have hm : j ∈ p.committee (w.attempt π) := by
      unfold signer at ha
      split_ifs at ha with h1 h2
      · exact h2
      · cases ha
      · obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 ha
        exact hj j (by rw [show (σ.mem π).joins j = some v from hv]; rfl)
    have := h _ (mem_biUnion.2 ⟨j, hm, by rw [hu]; exact Option.mem_toFinset.2 rfl⟩)
    cases a <;> simp only [Verifies, Sum.elim_inl, Sum.elim_inr, Sig.hashed, this]
  unfold sOut
  rw [e]
theorem step_congr (hj : ∀ π j, ((σ.mem π).joins j).isSome → j ∈ p.committee (w.attempt π))
    (h : ∀ m ∈ checks vk W z σ x, H' m = H m) :
    sStep (hs sig H') vk W.fr z σ x = sStep (hs sig H) vk W.fr z σ x ∧
      asked (hs sig H') vk W.fr z σ x = asked (hs sig H) vk W.fr z σ x ∧ ∀ real sd t s,
        sReply (hs sig H') vk W.fr real z σ sd t s x = sReply (hs sig H) vk W.fr real z σ sd t s x := by
  cases x with
  | round π u sg c => simp only [sStep, asked, sReply, sOut_congr (hj π) h, implies_true, and_self]
  | fix t sg =>
    refine ⟨ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl, rfl, fun _ _ _ _ => rfl⟩
    unfold Certified
    refine iff_of_eq (congrArg (fun A : Finset F => p.T t.s ≤ #A) (filter_congr fun j hj => ?_))
    simp only [Verifies, Sum.elim_inl, Sig.hashed, h _ (mem_image_of_mem _ hj)]
  | kem y => exact ⟨by cases y <;> rfl, rfl, fun _ _ _ _ => rfl⟩
  | vouch a o s =>
    refine ⟨rfl, rfl, fun _ _ _ _ => ?_⟩
    simp only [sReply, Verifies, Sum.elim_inl, Sig.hashed, h _ (mem_singleton_self _)]
  | _ => exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
theorem path_congr (h : ∀ m ∈ seenS sig H vk W z xs, H' m = H m) :
    sAfter (hs sig H') vk W z xs = sAfter (hs sig H) vk W z xs ∧ seenS sig H' vk W z xs = seenS sig H vk W z xs := by
  induction xs with
  | nil => exact ⟨by simp only [sAfter, List.foldr_nil], Tree.touched_nil⟩
  | cons x xs ih =>
    obtain ⟨e1, e2⟩ := ih fun m hm => h m (Tree.touched_mono (List.suffix_cons _ _) hm)
    obtain ⟨s1, s2, -⟩ := step_congr (sig := sig) (H := H) (H' := H') (vk := vk) (σ := sAfter (hs sig H) vk W z xs)
      (x := x) (fun _ _ => joins_mem) fun m hm => h m (Tree.mem_touched.2 (.inr (.inl hm)))
    exact ⟨by rw [sAfter_cons, sAfter_cons, e1, s1], 
      Tree.touched_cons e2 (by rw [r₀, r₀, e1]) (by rw [r₁, r₁, e1, s2])⟩
theorem offered_sub {o} (h : o ∈ offered vk W.fr z σ x) : o.2.1 ∈ checks vk W z σ x := by
  cases x with
  | round π u sg c =>
    obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact mem_biUnion.2 ⟨j, mem_toList.1 hj, by rw [hy]; exact Option.mem_toFinset.2 rfl⟩
  | fix t sg =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact mem_image_of_mem _ (mem_toList.1 hj)
  | vouch a o s => cases List.mem_singleton.1 h; exact mem_singleton_self _
  | _ => cases h
theorem checks_card {N : ℕ} (h1 : 1 ≤ N) (hN : ∀ s, #(p.committee s) ≤ N) : #(checks vk W z σ x) ≤ N := by
  have o1 : ∀ o : Option (Msg w Dg O), #o.toFinset ≤ 1 := fun o => by cases o <;> simp
  cases x with
  | round π u sg c => exact (card_biUnion_le_card_mul _ _ 1 fun j _ => o1 _).trans (by simpa using hN _)
  | fix t sg => exact card_image_le.trans (hN _)
  | vouch a o s => exact (card_singleton _).trans_le h1
  | _ => exact Nat.zero_le _
theorem signed_sub {a m} (h : m ∈ signedBy (hs sig H) vk W z a xs) : m ∈ seenS sig H vk W z xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact Tree.mem_touched.2 (.inr (.inr (Option.mem_toFinset.2 (by rw [(Option.filter_eq_some_iff.1 hr).1]; rfl))))
    · exact Tree.mem_touched.2 (.inl (ih h))

theorem met_seen {kem : Kem Sd Cn EK DK Ct K} {y : SDraws w Dg Y Ss} {m} (h : Met kem (hs sig H) y xs m) :
    m ∈ seenS sig H (keysOf (hs sig H) y.2) (RW kem y.1.1) y.1.2 xs := by
  obtain ⟨x, ys, hx, ⟨o, ho, rfl⟩ | ⟨r, hr, rfl⟩⟩ := h
  · exact Tree.touched_mono hx (Tree.mem_touched.2 (.inr (.inl (offered_sub ho))))
  · exact Tree.touched_mono hx (Tree.mem_touched.2 (.inr (.inr (Option.mem_toFinset.2
      (Option.mem_map_of_mem _ hr)))))

theorem asMsg_inj : (asMsg : Signable w Dg ⊕ X → Msg w Dg (X ⊕ O)).Injective :=
  Sum.map_injective.2 ⟨fun _ _ => id, Sum.inl_injective⟩
theorem route_asMsg (T : Signable w Dg ⊕ X → Dp) (m) : route (O := O) T (asMsg m) = .inl (T m) := by cases m <;> rfl
theorem msg_cases (m : Msg w Dg (X ⊕ O)) : (∃ a, m = asMsg a) ∨ ∃ o, m = .inr (.inr o) := by
  rcases m with m | x | o
  exacts [.inl ⟨.inl m, rfl⟩, .inl ⟨.inr x, rfl⟩, .inr ⟨o, rfl⟩]
/-- The inputs of H among some messages. -/
def ins (A : Finset (Msg w Dg (X ⊕ O))) : Finset (Signable w Dg ⊕ X) := A.preimage asMsg asMsg_inj.injOn
theorem mem_ins {A : Finset (Msg w Dg (X ⊕ O))} {a} : a ∈ ins A ↔ asMsg a ∈ A := mem_preimage
theorem card_ins_le {A : Finset (Msg w Dg (X ⊕ O))} : #(ins A) ≤ #A :=
  card_le_card_of_injOn asMsg (fun _ h => mem_ins.1 h) asMsg_inj.injOn

section Oracle
variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K) [Fintype Dp]
  [Nonempty Dp] [Fintype X]
abbrev HCall (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg X O Rn Sg : Type) :=
  SCall w Dg (X ⊕ O) Rn Sg ⊕ Signable w Dg ⊕ X
abbrev HDraws (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss X Dp : Type) :=
  (Signable w Dg ⊕ X → Dp) × SDraws w Dg Y Ss
instance : Fintype (HDraws w Dg Y Ss X Dp) := .ofFinite _
def plays : List (HCall w Dg X O Rn Sg) → List (SCall w Dg (X ⊕ O) Rn Sg) := List.filterMap Sum.getLeft?
abbrev mix (T : Signable w Dg ⊕ X → Dp) : Msg w Dg (X ⊕ O) → Dp ⊕ O := route T
def hRep (ω : HDraws w Dg Y Ss X Dp) (xs : List (HCall w Dg X O Rn Sg)) :
    (x : HCall w Dg X O Rn Sg) → Two (SCall.Reply Y Ss) (fun _ => Dp) x
  | .inl u => sRep (hs sig (mix ω.1)) (RW kem ω.2.1.1) real ω.2.1.2 ω.2.2 (plays xs) u
  | .inr m => ω.1 m
def l₀ (ω : HDraws w Dg Y Ss X Dp) (xs : List (HCall w Dg X O Rn Sg)) :
    HCall w Dg X O Rn Sg → Finset (Signable w Dg ⊕ X)
  | .inl u => ins (r₀ sig (mix ω.1) (keysOf (hs sig (mix ω.1)) ω.2.2) (RW kem ω.2.1.1) ω.2.1.2 (plays xs) u)
  | .inr _ => ∅
def l₁ (ω : HDraws w Dg Y Ss X Dp) (xs : List (HCall w Dg X O Rn Sg)) :
    HCall w Dg X O Rn Sg → Finset (Signable w Dg ⊕ X)
  | .inl u => ins (r₁ sig (mix ω.1) (keysOf (hs sig (mix ω.1)) ω.2.2) (RW kem ω.2.1.1) ω.2.1.2 (plays xs) u)
  | .inr m => {m}
theorem seen_plays (ω : HDraws w Dg Y Ss X Dp) (xs : List (HCall w Dg X O Rn Sg)) :
    ins (seenS sig (mix ω.1) (keysOf (hs sig (mix ω.1)) ω.2.2) (RW kem ω.2.1.1) ω.2.1.2 (plays xs)) ⊆
      Tree.touched (l₀ sig kem ω) (l₁ sig kem ω) xs := by
  induction xs with
  | nil => exact fun m h => absurd (mem_ins.1 h) (notMem_empty _)
  | cons x xs ih =>
    cases x with
    | inl u => exact fun m h => Tree.mem_touched.2 ((Tree.mem_touched.1 (mem_ins.1 h)).imp
        (fun a => ih (mem_ins.2 a)) (Or.imp mem_ins.2 mem_ins.2))
    | inr m => exact fun m h => Tree.mem_touched.2 (.inl (ih h))
theorem clash_le {N : ℕ} (h1 : 1 ≤ N) (hN : ∀ s, #(p.committee s) ≤ N)
    (𝒜 : Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) α)
    (q : ℕ) (hq : 𝒜.Calls (fun _ => true) q) : (Tree.prob (hRep sig real kem) 𝒜 fun _ ω xs =>
      ¬ Set.InjOn ω.1 (Tree.touched (l₀ sig kem ω) (l₁ sig kem ω) xs)).toReal ≤ clash Dp N q := by
  have o1 : ∀ o : Option (Msg w Dg (X ⊕ O)), #o.toFinset ≤ 1 := fun o => by cases o <;> simp
  refine (Tree.birthday _ _ _ N 1 (fun ω xs x => ?_) (fun ω xs x => ?_) (fun ω xs a g ha => ?_) 𝒜 q hq).trans_eq
    (by simp [clash])
  · rcases x with u | _
    · exact card_ins_le.trans (checks_card h1 hN)
    · exact Nat.zero_le _
  · rcases x with u | _
    · exact (card_ins_le (A := r₁ _ _ _ _ _ _ u)).trans (o1 _)
    · exact (card_singleton _).le
  have off : ∀ {A : Finset (Msg w Dg (X ⊕ O))}, a ∉ ins A → ∀ m ∈ A, mix (Tree.setAt ω a g).1 m = mix ω.1 m :=
    fun h m hm => by
    rcases msg_cases m with ⟨m, rfl⟩ | ⟨o, rfl⟩
    · simp only [route_asMsg]
      exact congrArg Sum.inl (Tree.setAt_ne fun e : m = a => h (mem_ins.2 (e ▸ hm)))
    · rfl
  have here : ∀ ys, a ∉ Tree.touched (l₀ sig kem ω) (l₁ sig kem ω) ys → ∀ x,
      l₀ sig kem (Tree.setAt ω a g) ys x = l₀ sig kem ω ys x ∧ (a ∉ l₀ sig kem ω ys x →
        l₁ sig kem (Tree.setAt ω a g) ys x = l₁ sig kem ω ys x ∧ (a ∉ l₁ sig kem ω ys x →
          hRep sig real kem (Tree.setAt ω a g) ys x = hRep sig real kem ω ys x)) := fun ys h x => by
    have e := (path_congr (off fun e => h (seen_plays sig kem ω ys e))).1
    cases x with
    | inl u =>
      refine ⟨congrArg (fun σ => ins (checks _ _ _ σ u)) e, fun h0 => ?_⟩
      obtain ⟨-, s2, s3⟩ := step_congr (sig := sig) (H := mix ω.1) (H' := mix (Tree.setAt ω a g).1)
        (vk := keysOf (hs sig (mix ω.1)) ω.2.2)
        (σ := sAfter (hs sig (mix ω.1)) _ (RW kem ω.2.1.1) ω.2.1.2 (plays ys)) (x := u)
        (fun _ _ => joins_mem) (off h0)
      have e2 := (congrArg (asked (hs sig (mix (Tree.setAt ω a g).1)) _ _ _ · u) e).trans s2
      refine ⟨congrArg (fun o => ins (Option.map (fun r : ((Pr ⊕ P) × Msg w Dg (X ⊕ O)) × Rn => r.1.2) o).toFinset) e2,
        fun h1 => ?_⟩
      refine (congrArg₂ (sReply (hs sig (mix (Tree.setAt ω a g).1)) _ _ real _ · _ _ · u) e (?_ : _ = _)).trans (s3 ..)
      refine (congrArg (Option.map _) e2).trans (Option.map_congr fun r hr => ?_)
      exact congrArg (Sig.sign _ _ · _) (off h1 _ (Option.mem_toFinset.2 (by rw [Option.mem_def.1 hr]; rfl)))
    | inr m => exact ⟨rfl, fun _ => ⟨rfl, fun h1 => Tree.setAt_ne fun e => h1 (e ▸ mem_singleton_self _)⟩⟩
  refine ⟨fun y ys hy => ?_, ?_, fun x => ⟨(here xs ha x).1, fun h => ((here xs ha x).2 h).1⟩⟩
  · have h := fun e => ha (Tree.touched_mono hy e)
    exact (((here ys (fun e => h (Tree.mem_touched.2 (.inl e))) y).2
      fun e => h (Tree.mem_touched.2 (.inr (.inl e)))).2 fun e => h (Tree.mem_touched.2 (.inr (.inr e))))
  · induction xs with
    | nil => exact Tree.touched_nil
    | cons x xs ih =>
      have h0 := fun e => ha (Tree.mem_touched.2 (.inl e))
      exact Tree.touched_cons (ih h0) (here xs h0 x).1
        ((here xs h0 x).2 fun e => ha (Tree.mem_touched.2 (.inr (.inl e)))).1
end Oracle
end Seed.Session.Real
