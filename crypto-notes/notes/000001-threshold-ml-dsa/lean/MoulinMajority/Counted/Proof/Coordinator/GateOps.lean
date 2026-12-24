import MoulinMajority.Counted.Proof.Coordinator.GateTwin
import MoulinMajority.Counted.Proof.Programs.WirePay
open Cost MoulinMajority.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (Report Grant Trace)
variable {G : Setup} {E : Library} {A B C D X Y Y' : Type} {v w : Val} {c c₁ c₂ c₃ c₄ c₅ : Code} {b₁ b₂ b₃ b₄ m m₁ m₂ m₃ m₄ m₅ s β : ℕ}

section
variable {_ : Data A} {_ : Data B} {_ : Data C} {_ : Data D} {f : A → B → C → D → Y} {x₁ : A} {x₂ : B} {x₃ : C} {x₄ : D} {y : Y} {r : _root_.Cost.Rep Y}
  (h : Ev E v f (table (table (table (table r)))) c m) (h₁ : Ev E v x₁ (sized b₁) c₁ m₁) (h₂ : Ev E v x₂ (sized b₂) c₂ m₂)
  (h₃ : Ev E v x₃ (sized b₃) c₃ m₃) (h₄ : Ev E v x₄ (sized b₄) c₄ m₄)
include h h₁ h₂ h₃ h₄
theorem evRead4 : Ev E v (f x₁ x₂ x₃ x₄) r (ap .get (ap .get (ap .get (ap .get c c₁) c₂) c₃) c₄)
    (m + m₁ + m₂ + m₃ + m₄ + 2 * (b₁ + b₂ + b₃ + b₄) + 8) := (evRead (evRead (evRead (evRead h h₁) h₂) h₃) h₄).le (by omega)
theorem evPut4 [Inj A] [Inj B] [Inj C] [Inj D] (h₅ : Ev E v y r c₅ m₅) : Ev E v (put4 f x₁ x₂ x₃ x₄ y) (table (table (table (table r))))
    (ap .put c (.pair c₁ (ap .put (ap .get c c₁) (.pair c₂ (ap .put (ap .get (ap .get c c₁) c₂) (.pair c₃
      (ap .put (ap .get (ap .get (ap .get c c₁) c₂) c₃) (.pair c₄ c₅))))))))
    (4 * (m + m₁ + m₂ + m₃ + m₄) + m₅ + 8 * (b₁ + b₂ + b₃ + b₄) + 32) :=
  (evPut h h₁ (evPut (evRead h h₁) h₂ (evPut (evRead (evRead h h₁) h₂) h₃ (evPut (evRead (evRead (evRead h h₁) h₂) h₃) h₄ h₅)))).le
    (by omega)
end
theorem evIte {P : Prop} {d : Decidable P} {x y : X} {r : _root_.Cost.Rep X} (h : Ev E v P (sized b₁) c m) (h' : Ev E v x r c₁ m₁)
    (h'' : Ev E v y r c₂ m₂) : Ev E v (ite P x y) r (.ite c c₁ c₂) (m + max m₁ m₂ + 1) :=
  h.branch (fun _ => test_zero) (fun e => (if_pos e).symm ▸ h') fun e => (if_neg e).symm ▸ h''
theorem _root_.Cost.Ev.first {x : X × Y} {r r'} (h : Ev E v x (_root_.Cost.both r r') c m) : Ev E v x.1 r (.comp .fst c) (m + 2) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem _root_.Cost.Ev.second {x : X × Y} {r r'} (h : Ev E v x (_root_.Cost.both r r') c m) : Ev E v x.2 r' (.comp .snd c) (m + 2) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
theorem _root_.Cost.Ev.up {x : X} {r} (h : Ev E v x r c m) : Ev E (pair v w) x r (.comp c .fst) (1 + m + 1) :=
  Ev.comp (e := ()) (r := fun _ u => u = v) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h
theorem evSame {_ : Data X} [Inj X] {x y : X} (h : Ev E v x (sized b₁) c m) (h' : Ev E v y (sized b₂) c₁ m₁) :
    Ev E v (x = y) (sized 2) (ap .eq c c₁) (m + m₁ + 1 + (b₁ + b₂) + 1) := inferInstance
theorem evMark : Ev E v ([255] : Bytes) (sized (8 * 1 + 2)) (word [255]) (8 * 1 + 2) := ev_word _ le_rfl
theorem evMarked {y : Bytes} (h : Ev E v y (sized b₁) c m) : Ev E v (y.take 1 = [255]) (sized 2) (ap .eq (.comp (ap .add (ap .low .fst cutAt)
    (ap .shl (.num 1) cutAt)) (.pair c (.num 1))) (word [255])) (m + 8 * b₁ + 12 * wd b₁ + 200) :=
  (evSame (inferInstance : Ev E v (y.take 1) (sized (8 * 1 + 2)) _ _) evMark).le (by simp only [wd_eq 1, Nat.size_one]; omega)
theorem evNone : Ev E v ([] : Bytes) (sized 2) (.num 1) 2 := inferInstance
theorem evSome {x : X} {r} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) := inferInstance
theorem no_zero : sized 2 False (num 0) := ⟨by simp [code], by decide⟩
abbrev key4 (β : ℕ) : _root_.Cost.Rep (Party G × Bytes × Bytes × Bool) := _root_.Cost.both seat (_root_.Cost.both (sized β) (_root_.Cost.both (sized β) (sized 2)))
variable {k : Kit G}
theorem Makes.tabs {r : ℕ → _root_.Cost.Rep X} {Q : Approvals.Hosts G × X → Prop} {Q' : Tabs G × X → Prop} {f : Approvals.Hosts G × X → Y} {g : Tabs G × X → Y'}
    {r' : ℕ → Approvals.Hosts G × X → _root_.Cost.Rep Y} {r₁ : ℕ → Tabs G × X → _root_.Cost.Rep Y'} {P : Programs.Poly}
    (H : Makes k s (fun β => such (_root_.Cost.both (tabRep β) (r β)) Q') g r₁ P)
    (hQ : ∀ s z off cut, Lives k s.traces off cut → Q (s, z) → Q' (tabParts k s off cut, z))
    (e : ∀ β s z off cut w, Lives k s.traces off cut → Q (s, z) → r₁ β (tabParts k s off cut, z) (g (tabParts k s off cut, z)) w →
      r' β (s, z) (f (s, z)) w) : Makes k s (fun β => such (_root_.Cost.both (Gate.tabs k β) (r β)) Q) f r' P :=
  let ⟨c, h, l⟩ := H
  ⟨c, fun E β π _ x w ⟨⟨⟨off, cut, p, L⟩, p'⟩, q⟩ => (h E β π (_, x.2) w ⟨⟨p, p'⟩, hQ _ _ off cut L q⟩).as fun u => e β _ _ off cut u L q, l⟩
variable (k)
theorem read_makes : Makes k 200 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) (sized (α := Bytes) β))) fun _ => True) (fun x => x.1.read k x.2.1 x.2.2) (fun β _ => maybe (_root_.Cost.both seat report)) ⟨2 ^ 12, 4, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => x.1.2.2.1 x.2) (r₁ := fun β _ => maybe (_root_.Cost.both seat report)) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · exact evRead T.second.second.first (codePair (h := Z.first) (h' := Z.second))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · exact fun _ _ _ _ _ _ _ _ => id
theorem found_makes : Makes k 300 (fun β => such (_root_.Cost.both (tabs k β) (key4 (G := G) β)) fun _ => True) (fun x => (grants x.1.grants x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).head?) (fun β _ => maybe grant) ⟨2 ^ 12, 8, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).head?) (r₁ := fun β _ => maybe grant) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · exact evTop (evRead4 T.first Z.first Z.second.first Z.second.second.first Z.second.second.second)
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · exact fun _ _ _ _ _ _ _ _ => id
theorem okay_makes : Makes k 400 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) (_root_.Cost.both hash (sized (α := Bytes) β)))) fun _ => True) (fun x => x.2 ∈ x.1.approved) (fun β _ => sized 2) ⟨2 ^ 14, 16, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => x.1.2.1 x.2.1 (x.2.2.2.take 1 = [255]) x.2.2.2 x.2.2.1) (r₁ := fun β _ => sized 2) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · exact evRead4 T.second.first Z.first (evMarked Z.second.second) Z.second.second Z.second.first
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · exact fun _ _ _ _ _ _ _ _ p => by simpa [tabParts, okays] using p
theorem known_makes : Makes k 200 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (sized (α := ℕ) 257) (sized (α := Bytes) β))) fun _ => True) (fun x => x.2 ∈ x.1.committees) (fun β _ => sized 2) ⟨2 ^ 12, 4, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => x.2 ∈ x.1.2.2.2.1) (r₁ := fun β _ => sized 2) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · exact evMem (h := T.second.second.second.first) (h' := codePair (h := Z.first) (h' := Z.second))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · exact fun _ _ _ _ _ _ _ _ => id
theorem trace_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (sized (α := ℕ) β)) fun _ => True) (fun x => x.1.traces[x.2]?) (fun β _ => maybe (lively β)) ⟨2 ^ 14, 8, 0, 1, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.2.2.2.2.2.1 x.2).map fun τ => (τ, ¬ x.1.2.2.2.2.2.2.1 x.2 ∧ x.1.2.2.2.2.2.2.2 (k.host τ.party) ≤ x.2)) (r₁ := fun β _ => maybe (_root_.Cost.both (trace β) (sized 2))) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · have U := T.second.second.second.second.second
        apply Ev.caseOption (Option.map _) (evRead U.first Z) (evEmpty rfl); intro z
        have A := evRead (U.second.first.up (w := z.w)) Z.up
        have B := evRead (x := k.host z.a.party) (U.second.second.up (w := z.w)) Ev.wantCode
        have C := Z.up (w := z.w)
        exact evSome (evBoth (ev_snd z.ok) Ev.wantCode)
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · intro β s c off cut w L _ p
    dsimp only [tabParts] at p ⊢
    rcases e : s.traces[c]? with _ | τ <;> rw [e] at p
    exacts [p, ⟨p.1, p.2.1, by have := p.2.2; dsimp only at this ⊢; rw [← L.1 c τ e] at this; exact this.1 ▸ ⟨by cases τ.live <;> simp [code], this.1 ▸ this.2⟩⟩]
theorem only_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) hash)) fun _ => True) (fun x => { x.1 with grants := x.1.grants.filter fun g => ¬ (g.host = x.2.1 ∧ g.r.name = [] ∧ g.new ≠ x.2.2) }) (fun β _ => tabs k β) ⟨2 ^ 14, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (update x.1.1 x.2.1 (update (x.1.1 x.2.1) [] (update (fun _ _ => []) x.2.2 (x.1.1 x.2.1 [] x.2.2))), x.1.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · have A := evRead T.first Z.first
        exact evBoth (evPut T.first Z.first (evPut A evNone (evPut (evEmpty (table_zero fun _ => table_zero fun _ => pile_nil)) Z.second
          (evRead (evRead A evNone) Z.second)))) T.second
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, grants_key]; exact p, L⟩
theorem grant_makes : Makes k 1000 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (grant (G := G)) (sized (α := ℕ) β))) fun _ => True) (fun x => { x.1 with grants := .replicate x.2.2 x.2.1 ++ x.1.grants }) (fun β _ => tabs k β) ⟨2 ^ 16, 4, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (put4 x.1.1 x.2.1.host x.2.1.r.name x.2.1.new x.2.1.joins (.replicate x.2.2 x.2.1 ++ x.1.1 x.2.1.host x.2.1.r.name x.2.1.new x.2.1.joins), x.1.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · have A := Z.first
        exact evBoth (evPut4 T.first inferInstance (evName inferInstance) inferInstance inferInstance (evPush A Z.second
          (evRead4 T.first inferInstance (evName inferInstance) inferInstance inferInstance))) T.second
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, grants_push]; exact p, L⟩
theorem spend_makes : Makes k 1000 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (key4 (G := G) β) (any (α := Grant G)))) fun x => (grants x.1.grants x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2).head? = some x.2.2) (fun x => { x.1 with grants := x.1.grants.erase x.2.2 }) (fun β _ => tabs k β) ⟨2 ^ 16, 32, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (put4 x.1.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 (x.1.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2).tail, x.1.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · have K := Z.first
        exact evBoth (evPut4 T.first K.first K.second.first K.second.second.first K.second.second.second
          (evPop (evRead4 T.first K.first K.second.first K.second.second.first K.second.second.second))) T.second
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, grants_erase q]; exact p, L⟩
theorem approve_makes : Makes k 1000 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) (_root_.Cost.both hash (sized (α := Bytes) β)))) fun _ => True) (fun x => { x.1 with approved := x.2 :: x.1.approved }) (fun β _ => tabs k β) ⟨2 ^ 16, 64, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, put4 x.1.2.1 x.2.1 (x.2.2.2.take 1 = [255]) x.2.2.2 x.2.2.1 True, x.1.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · exact evBoth T.first (evBoth (evPut4 T.second.first Z.first (evMarked Z.second.second) Z.second.second Z.second.first
          (ev_true trivial)) T.second.second)
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, okays_cons (h := z.1) (name := z.2.1) (m := z.2.2)]; exact p, L⟩
theorem withdraw_makes : Makes k 1000 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) (sized (α := Bytes) β))) fun _ => True) (fun x => { x.1 with approved := x.1.approved.filter fun y => ¬ (y.1 = x.2.1 ∧ (y.2.2 = x.2.2 ∨ x.2.2 = [255] ∧ y.2.2.take 1 = x.2.2)) }) (fun β _ => tabs k β) ⟨2 ^ 16, 64, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, update x.1.2.1 x.2.1 (update (x.1.2.1 x.2.1) (x.2.2.take 1 = [255]) (if x.2.2 = [255] then fun _ _ => False else update (x.1.2.1 x.2.1 (x.2.2.take 1 = [255])) x.2.2 fun _ => False)), x.1.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second
      apply Ev.le
      · have A := evRead T.second.first Z.first
        exact evBoth T.first (evBoth (evPut T.second.first Z.first (evPut A (evMarked Z.second) (evIte (evSame Z.second evMark)
          (evEmpty (table_zero fun _ => table_zero fun _ => no_zero)) (evPut (evRead A (evMarked Z.second)) Z.second
          (evEmpty (table_zero fun _ => no_zero)))))) T.second.second)
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, okays_withdraw]; exact p, L⟩
end MoulinMajority.Counted.Cheaters.Gate
