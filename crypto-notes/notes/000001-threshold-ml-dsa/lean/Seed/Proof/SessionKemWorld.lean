import Seed.Statement.SessionKem
import Seed.Proof.SessionKemLocal
import Seed.Proof.SessionSplit
/-! # Worlds: secrets with a KEM, the places that a call reads, and worlds that read alike -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

/-- Secrets and a KEM. -/
abbrev World (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) := Secrets w × Kem Sd Cn EK Sd Ct K
abbrev World.fr (W : World w) : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k := withSecrets w W.1 W.2

variable (W W' : World w) (z : Draws w Dg Y) (σ : State w Dg)
/-- The state after the calls xs, over the frame w. -/
def kst (xs : List (KCall w Dg)) : State w Dg := (stateOf W.fr z xs).to w
def kstep : KCall w Dg → State w Dg
  | .game x => (step (z.to W.fr) (σ.to W.fr) Safe (x.to W.fr)).to w
  | _ => σ
def kout (π : Pr) (x : Inbox p (τ w Dg)) : Out p (τ w Dg) := out (w := W.fr) (z.to W.fr) (σ.to W.fr) π x
abbrev kplan : Plan p (τ w Dg) := plan (w := W.fr) (z.to W.fr)
abbrev kenv (π : Pr) (J : Joins (F := F) w.τ) : Env p (τ w Dg) := env (w := W.fr) (z.to W.fr) π J
theorem kst_cons (x : KCall w Dg) (xs : List (KCall w Dg)) : kst W z (x :: xs) = kstep W z (kst W z xs) x := by
  cases x <;> rfl
/-- The draws with other tables H(key; ·) and H(stream; ·). -/
abbrev Draws.re (a : Dg → V → F → F → K → K) (b : Dg → F → F → K → Point p w.τ) : Draws w Dg Y :=
  { z with key := a, stream := b }
/-- The posts that count, the join list of a round, and whether the round acts. -/
def inbox (π : Pr) (x : Inbox p (τ w Dg)) : Inbox p (τ w Dg) :=
  fun j => (x j).filter fun y => Counts z σ π j y.1 ∧ Parses z (w.attempt π) y.1
def listOf (π : Pr) (x : Inbox p (τ w Dg)) : Joins (F := F) w.τ :=
  if (σ.mem π).last = some .join then listIn (τ := τ w Dg) (w.attempt π) (inbox z σ π x) else (σ.mem π).joins
def Allowed (π : Pr) : Prop := p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧
  (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather)
def Acts (π : Pr) (x : Inbox p (τ w Dg)) : Prop := Allowed σ π ∧
  Uses (kplan W z) (kenv W z π (listOf z σ π x)) (σ.mem π) (inbox z σ π x) (listOf z σ π x)
theorem counts_to (π : Pr) (j : F) (b : Body p (τ w Dg)) :
    Counts (w := W.fr) (z.to W.fr) (σ.to W.fr) π j b ↔ Counts z σ π j b := by
  have : context (plan (w := W.fr) (z.to W.fr)) (env (w := W.fr) (z.to W.fr) π (σ.mem π).joins) (σ.mem π) =
      context (plan z) (env z π (σ.mem π).joins) (σ.mem π) := by
    unfold context
    rcases (σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  unfold Counts
  rw [← this]
  rfl
theorem parses_to (s : S) (b : Body p (τ w Dg)) : Parses (w := W.fr) (z.to W.fr) s b ↔ Parses z s b := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ <;> rfl
theorem kout_eq (π : Pr) (x : Inbox p (τ w Dg)) : kout W z σ π x = if Allowed σ π then
    round (kplan W z) (kenv W z π (listOf z σ π x)) (σ.mem π) (inbox z σ π x) else none := by
  by_cases h : Allowed σ π
  · rw [if_pos h]
    refine (if_pos h).trans ?_
    have e : (fun j => (x j).filter fun y => Counts (w := W.fr) (z.to W.fr) (σ.to W.fr) π j y.1 ∧
        Parses (w := W.fr) (z.to W.fr) (W.fr.attempt π) y.1) = inbox z σ π x := by
      funext j
      simp only [inbox, counts_to, parses_to]
      rfl
    rw [e]
    refine congrArg (fun J => round (kplan W z) (kenv W z π J) (σ.mem π) (inbox z σ π x)) ?_
    unfold listOf
    refine ite_congr rfl (fun _ => funext fun j => ?_) fun _ => rfl
    rw [← e]
    unfold listIn
    dsimp only
    split <;> rename_i h' <;> simp only [h']
    rfl
  · rw [if_neg h]
    exact if_neg h

/-- A place of the KEM or a secret that a call reads. -/
inductive Op (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k)
  | own (a : P) | slot (ek : EK) (r : w.τ.Run) (i j : F) (b : Bool) | named (ek : EK) (m : Cn)
  | dec (a : Pr ⊕ P) (c : Ct) | val (κ : K)
def Op.key : Op w → K
  | .own a => W.1.2.1 a | .slot ek r i j b => (W.2.encaps ek (W.1.2.2 r i j b)).2 | .named ek m => (W.2.encaps ek m).2
  | .dec a c => W.fr.decaps a c | .val κ => κ
def Op.ct : Op w → Option Ct
  | .slot ek r i j b => some (W.2.encaps ek (W.1.2.2 r i j b)).1 | .named ek m => some (W.2.encaps ek m).1
  | _ => none
def roundOps (π : Pr) (x : Inbox p (τ w Dg)) (J : Joins (F := F) w.τ) : Finset (Op w) :=
  insert (.own (p.party (w.attempt π) (w.point π))) ((p.committee (w.attempt π)).biUnion fun i =>
    insert (.slot (W.fr.ek (.inr (p.party (w.attempt π) i))) (w.attempt π, J) (w.point π) i true)
      (((J i).map fun y => Op.slot y.1 (w.attempt π, J) (w.point π) i false).toFinset ∪
        (((x i).bind (·.2.1)).map fun y => Op.dec (.inl π) y.1).toFinset ∪
        (p.committee (w.attempt π)).biUnion fun j => (match x i with
          | some (.answer y, _) => (y j).bind fun r => (J j).map fun a : EK × (Pr ⊕ L) => Op.named (w := w) a.1 r.1
          | _ => none).toFinset))
def ops : KCall w Dg → Finset (Op w)
  | .game (.round π x) => if Acts W z σ π x then roundOps W π x (listOf z σ π x) else ∅
  | .game (.vote r _ j h c) => {if h = 0 then .own (p.party r.1 j) else .dec (.inr (p.party r.1 j)) c}
  | .game (.hashKey _ _ _ _ κ) => {.val κ}
  | .game (.hashStream _ _ _ κ) => {.val κ}
  | _ => ∅
/-- The call shows no secret in which the worlds differ. -/
def Shows : KCall w Dg → Prop
  | .game (.round π x) => ∀ m c y a, kout W z σ π x = some (m, c, .answer y, a) → ∀ j, (y j).isSome →
      W'.1.2.2 (w.attempt π, (σ.mem π).joins) (w.point π) j false =
        W.1.2.2 (w.attempt π, (σ.mem π).joins) (w.point π) j false
  | .keySeed a => Read w σ.book a → W'.1.1 a = W.1.1 a
  | .lasting a => a ∈ σ.book.corrupt → W'.1.2.1 a = W.1.2.1 a
  | .kemCoins r i j b => i ∈ W.fr.exposedIn σ.book.exposed r → W'.1.2.2 r i j b = W.1.2.2 r i j b
  | _ => True
/-- Both worlds read alike at the place o. -/
def Agree (a : Dg → V → F → F → K → K) (b : Dg → F → F → K → Point p w.τ) (o : Op w) : Prop :=
  o.ct W' = o.ct W ∧ (∀ δ i j, b δ i j (o.key W') = z.stream δ i j (o.key W)) ∧
    ∀ δ v j h, a δ v j h (o.key W') = z.key δ v j h (o.key W)

/-- What each state keeps. -/
structure Tidy : Prop where
  joins : ∀ π j, ((σ.mem π).joins j).isSome → j ∈ p.committee (w.attempt π)
  held : ∀ π i, ((σ.mem π).held i).isSome → i ∈ p.committee (w.attempt π)
  own : ∀ π, 2 ≤ (σ.mem π).rank → (σ.mem π).joins (w.point π) = some (W.fr.keys π)
  owner : ∀ π ∈ σ.book.exposed, p.party (w.attempt π) (w.point π) ∈ σ.book.corrupt
  log : ∀ π c y, (π, c, .answer y) ∈ σ.log →
    2 ≤ (σ.mem π).rank ∧ c = .run (z.hash (.run (w.attempt π, (σ.mem π).joins)))
  named : ∀ δ r, σ.named δ = some r → z.hash (.run r) = δ

variable {W W' z σ} {a : Dg → V → F → F → K → K} {b : Dg → F → F → K → Point p w.τ}
theorem exposedIn_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) : W'.fr.exposedIn = W.fr.exposedIn := by
  funext X r
  simp only [exposedIn, keys, h]
  rfl
theorem safe_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) (β : w.Book) (r v t) :
    Safe (bookTo W'.fr β) r v t ↔ Safe (bookTo W.fr β) r v t := by
  simp only [Safe, exposedIn_congr h]
  rfl
theorem book_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) {β γ : w.Book} {x : W.fr.Call} {x' : W'.fr.Call}
    (e : (bookTo W.fr β).move x = bookTo W.fr γ) (e' : (bookTo W'.fr β).move x' = bookTo W'.fr γ) :
    bookTo w ((bookTo W'.fr β).step Safe x') = bookTo w ((bookTo W.fr β).step Safe x) := by
  unfold Book.step
  rw [e, e']
  have : ((∀ y ∈ (bookTo W'.fr γ).seedTests, Safe (bookTo W'.fr γ) y.1 (p.row y.2) false) ∧
      ∀ y ∈ (bookTo W'.fr γ).tailTests, Safe (bookTo W'.fr γ) y.1 y.2 true) ↔
      ((∀ y ∈ (bookTo W.fr γ).seedTests, Safe (bookTo W.fr γ) y.1 (p.row y.2) false) ∧
      ∀ y ∈ (bookTo W.fr γ).tailTests, Safe (bookTo W.fr γ) y.1 y.2 true) :=
    and_congr (forall₂_congr fun _ _ => safe_congr h ..) (forall₂_congr fun _ _ => safe_congr h ..)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

theorem kout_congr (ht : Tidy W z σ) (h : ∀ x, W'.fr.ek x = W.fr.ek x) {π : Pr} {x : Inbox p (τ w Dg)}
    (ho : ∀ o ∈ ops W z σ (.game (.round π x)), Agree W W' z a b o) (hs : Shows W W' z σ (.game (.round π x))) :
    kout W' (z.re a b) σ π x = kout W z σ π x := by
  rw [kout_eq, kout_eq]
  refine ite_congr rfl (fun hA => ?_) fun _ => rfl
  set J := listOf z σ π x with hJ
  refine round_near (q := kplan W z) (e := kenv W z π J) (x := inbox z σ π x)
    (o := ⟨W'.2, fun c => W'.fr.ek (.inr c), W'.1.2.1 (p.party (w.attempt π) (w.point π)), W'.1.1 (.inl π),
      fun _ j => W'.1.2.2 (w.attempt π, J) (w.point π) j false, fun _ j => W'.1.2.2 (w.attempt π, J) (w.point π) j true,
      a, b⟩) (h (.inl π)) (ht.held π) (fun J' hU => ?_) fun m c y t e j hj => ?_
  · have eJ : J' = J := by
      unfold Uses at hU
      rw [hJ, listOf]
      split_ifs at hU ⊢
      · exact hU.1
      · exact hU.2
    rw [eJ] at hU ⊢
    have ho : ∀ o ∈ roundOps W π x J, Agree W W' z a b o := by
      simpa only [ops, if_pos (show Acts W z σ π x from ⟨hA, hU⟩)] using ho
    have hm : ∀ j, (J j).isSome → j ∈ p.committee (w.attempt π) := fun j hj => by
      rw [hJ, listOf] at hj
      split_ifs at hj
      · unfold listIn at hj
        split at hj
        · by_contra hn
          simp [hn] at hj
        · cases hj
      · exact ht.joins π j hj
    have hx : ∀ i y, inbox z σ π x i = some y → x i = some y := fun i y e => (Option.filter_eq_some_iff.1 e).1
    have at' := fun i hi o h => ho o (mem_insert_of_mem (mem_biUnion.2 ⟨i, hi, h⟩))
    refine ⟨fun v => (ho _ (mem_insert_self _ _)).2.2 .., fun j y e => ?_, fun i hi t y c e => ?_,
      fun i hi y t j r κ e1 e2 e3 => ?_, fun j hj => ?_⟩
    · have := at' j (hm j (by rw [e]; rfl)) (.slot y.1 (w.attempt π, J) (w.point π) j false) (by simp [e])
      exact ⟨Option.some.inj this.1, this.2.1 ..⟩
    · exact (at' i hi (.dec (.inl π) y.1) (by simp [hx _ _ e])).2.1 ..
    · have := at' i hi (.named κ.1 r.1) (mem_insert_of_mem (mem_union_right _ (mem_biUnion.2
        ⟨j, hm j (by rw [e3]; rfl), by simp [hx _ _ e1, e2, e3]⟩)))
      exact ⟨Option.some.inj this.1, this.2.1 ..⟩
    · have := at' j hj _ (mem_insert_self _ _)
      simp only [Agree, Op.ct, Op.key, ← h] at this
      simp only [h] at this ⊢
      exact ⟨Option.some.inj this.1, fun v => this.2.2 ..⟩
  · have hl : (σ.mem π).last ≠ some .join := fun hl => by
      simp only [round, hl, deal] at e
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
    have eJ : J = (σ.mem π).joins := if_neg hl
    have := hs m c y t ((kout_eq ..).trans ((if_pos hA).trans e)) j hj
    rw [← eJ] at this
    exact this

theorem kstep_round (π : Pr) (x : Inbox p (τ w Dg)) : kstep W z σ (.game (.round π x)) =
    match kout W z σ π x with
    | some (m, y) => { σ with
        mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
        named := if m.last = some .join then σ.named else name z σ (w.attempt π, m.joins)
        record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
          some (m.counted, m.files) else σ.record r }
    | none => σ := by
  simp only [kstep, Call.to, step, kout]
  split <;> rename_i e <;> simp only [e] <;> rfl
theorem kstep_congr (ht : Tidy W z σ) (h : ∀ x, W'.fr.ek x = W.fr.ek x) {x : KCall w Dg}
    (ho : ∀ o ∈ ops W z σ x, Agree W W' z a b o) (hs : Shows W W' z σ x) :
    kstep W' (z.re a b) σ x = kstep W z σ x := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x =>
      rw [kstep_round, kstep_round, kout_congr ht h ho hs]
      rfl
    | hash x => cases x <;> rfl
    | fix t =>
      simp only [kstep, Call.to, step, apply_ite (State.to · w)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    | corrupt c =>
      exact congrArg (fun β => { σ with book := β }) (book_congr h (β := σ.book) (x := .corrupt c) (x' := .corrupt c)
        (γ := σ.book.move (.corrupt c)) rfl rfl)
    | erase π c =>
      exact congrArg (fun β => { σ with book := β }) (book_congr h (β := σ.book) (x := .erase π c) (x' := .erase π c)
        (γ := σ.book.move (.erase π c)) rfl rfl)
    | vote r v j i c =>
      exact congrArg (fun β => { σ with book := β, named := name z σ r })
        (book_congr h (β := σ.book) (x := .vote r v j i c) (x' := .vote r v j i c)
        (γ := σ.book.move (.vote r v j i c)) rfl rfl)
    | testSeed r u =>
      exact congrArg (fun β => { σ with book := β, named := name z σ r })
        (book_congr h (β := σ.book) (x := .testSeed r u) (x' := .testSeed r u)
        (γ := σ.book.move (.testSeed r u)) rfl rfl)
    | tail r v =>
      refine congrArg (fun β => { σ with book := β }) (book_congr h (β := σ.book) (x := .tail r v) (x' := .tail r v)
        (γ := σ.book.move (.tail r v)) ?_ ?_) <;>
        simp only [Book.move, apply_ite (bookTo _)] <;> rfl
    | testTail r v =>
      refine congrArg (fun β => { σ with book := β }) (book_congr h (β := σ.book) (x := .testTail r v)
          (x' := .testTail r v)
        (γ := σ.book.move (.testTail r v)) ?_ ?_) <;>
        simp only [Book.move, apply_ite (bookTo _)] <;> rfl
    | _ => rfl
  all_goals rfl
end Seed.Session.Real
