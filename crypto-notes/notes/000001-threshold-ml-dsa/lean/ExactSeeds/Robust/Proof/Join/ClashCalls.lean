import ExactSeeds.Robust.Proof.Join.Plan
import ExactSeeds.SlotBatch.Proof.Joined.ClashCalls
/-! # The calls of the preparation that can give a new name, digest or salt -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Clash
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SeedEngine SeedEngine.Setting
open SlotBatch.Joined.Proof.Clash (nc ncAdv sends_calls midStart midDraw midHash spent_three)

theorem via_zero {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Calls o 0) (p : Prog Q R α) : (p.via g).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) hg (.none p 0)

section Engine
variable {S : Setting} [S.Chosen] {E : Extra S} {X : S.Profile} {M : S.Program → S.Matching} {Q τ : Type} {R : Q → Type} {o : Q → Bool}

section Steps
variable {ask : (z : S.Hash) → Prog Q R (Setting.Hash.Ans S z)} (ha : ∀ z, (ask z).Calls o (nc z).toNat)
include ha
theorem grow_calls (g : S.Dg) (j : S.H) {part : ℕ → (ℕ → S.K.Λ) → Prog Q R (S.K.Λ × S.K.Λ)}
    (hp : ∀ i z, (part i z).Calls o 0) : ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => .bind (b := 0) (grow_calls g j hp n) fun _ => .bind (b := 0) (hp _ _) fun _ => .bind (b := 0) (ha _) fun _ => trivial
theorem trees_calls (P : S.Program) (g : S.Dg) (m : S.Msg) : ∀ l : List S.H, (trees ask P g m l).Calls o 0
  | [] => trivial
  | j :: l => .bind (b := 0) (grow_calls ha g j (fun _ _ => .pure _ _) _) fun _ => .bind (b := 0) (trees_calls P g m l) fun _ => trivial
theorem advance_calls (P : S.Program) (j : S.H) (v : S.View) (sent : S.Msg) (e : S.Str) : (advance ask X P j v sent e).Calls o 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (b := 0) (ha _) fun a => ?_)
  simp only [SeedEngine.Proof.ite_seq]
  refine .bind (b := 0) (.ite (.map (ha _)) (.ite (.map (ha _)) trivial)) fun _ => ?_
  exact .bind (b := 0) (.ite (trees_calls ha ..) trivial) fun _ => trivial
end Steps

theorem speaks_calls (L : S.Live) (t : S.Table) (j : S.H) : (Extra.speaks (E := E) X L t j).Calls nc 0 := by
  unfold Extra.speaks Live.send
  dsimp only
  split
  · refine .map ?_
    split
    · exact .bind (b := 0) (.map (grow_calls .call _ _ (fun _ _ => .pure _ _) _)) fun _ => trivial
    · trivial
  · trivial
theorem hears_calls (L : S.Live) (t : S.Table) (j : S.H) (e : S.Str) : (Extra.hears (E := E) X L t j e).Calls nc 1 := by
  unfold Extra.hears
  refine .bind (b := 0) (advance_calls .call ..) fun a => ?_
  cases a with
  | none => trivial
  | some v => exact .map (speaks_calls ..)
theorem spoils_calls (N : S.Matching) (P : S.Program) (t : S.Table) (rid : S.Dg) (T : S.Track) : (spoils N P t rid T).Calls ncAdv 0 := by
  unfold spoils
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]
theorem simulator_calls (c : S.Bare) (hc : ∀ i n e, c ≠ .reply i n e) (s : S.Sim) : (simulator X M c s).Calls ncAdv 0 := by
  have k := SlotBatch.Joined.Proof.Clash.simulator_calls X M (conditioned M) c s
  cases c <;> first | exact k | exact absurd rfl (hc _ _ _)
theorem redraws_calls (y : S.Request) (rid : S.Dg) (T : S.Track) (s : E.Sim) : (Extra.redraws X M y rid T s).Calls ncAdv 0 := by
  unfold Extra.redraws
  refine .ite trivial (.bind (b := 0) (spoils_calls ..) fun a => ?_)
  split
  · trivial
  · exact .sample_bind fun _ => trivial
theorem closes_calls (i : S.H) (u : Extra.Course S) (s : E.Sim) : (Extra.closes X M i u s).Calls ncAdv 0 := by
  unfold Extra.closes
  refine .ite trivial ?_
  cases s.track u.req.prog u.view.rid with
  | none => trivial
  | some T => exact .ite trivial (.map (redraws_calls ..))
theorem relays_calls (i : S.H) (n : ℕ) (s : E.Sim) (y : S.Sent × S.Sim) : (Extra.relays i n s y).Calls ncAdv 0 := by
  unfold Extra.relays
  split
  · dsimp only
    split
    · exact .bind (b := 0) (.map (grow_calls (fun z => .call (Adv.hash z)) _ _ (fun _ _ => .pure _ _) _)) fun _ => trivial
    · trivial
  all_goals trivial
theorem takes_calls (s : S.Sim) (i : S.H) (n : ℕ) (c : S.Copy) (e : S.Str) : (Extra.takes X M s i n c e).Calls ncAdv 1 := by
  unfold Extra.takes
  dsimp only
  split
  · refine .ite (.bind (b := 0) (advance_calls (fun z => .call (Adv.hash z)) ..) fun a => ?_) trivial
    cases a with
    | none => trivial
    | some v =>
      dsimp only
      split_ifs
      · exact .bind (b := 0) (.bind (b := 0) (SlotBatch.Joined.Proof.Clash.quiet (SeedEngine.Proof.follows_calls ..))
          fun _ => spoils_calls ..) fun _ => sends_calls ..
      · exact sends_calls ..
  · trivial

variable (o) in
/-- The marked calls of the acts behind the order of acts. -/
structure Costs (core : E.Core Q R τ) (d s r : ℕ) : Prop where
  fix : ∀ k k' x, (core.fix k k' x).Calls o 0
  draw : ∀ i x, (core.draw i x).Calls o d
  start : ∀ i y p x, (core.start i y p x).Calls o s
  go : ∀ i n x, (core.go i n x).Calls o 0
  reply : ∀ i n e x, (core.reply i n e x).Calls o r
  entry : ∀ m i n c u x, (core.entry m i n c u x).Calls o 0
  finish : ∀ i n x, (core.finish i n x).Calls o 0
  result : ∀ i n x, (core.result i n x).Calls o 0
  shows : ∀ m i n u x, (core.shows m i n u x).Calls o 0
def userCost (d s : ℕ) : S.User → ℕ | .draw _ => d | .start .. => s | _ => 0
theorem costs_simulator {up : (c : S.Both) → Prog Q R (Both.Ans S c)} {d s r : ℕ}
    (hu : ∀ c, (up (.inl c)).Calls o (userCost d s c))
    (ha : ∀ c, (up (.inr c)).Calls o (r * (ncAdv c).toNat)) : Costs o (Extra.simulator (E := E) X M up) d s r := by
  have adv {α : Type} {p : S.Acts α} (k : p.Calls ncAdv 0) : (p.via fun c => up (.inr c)).Calls o 0 := Prog.Calls.via ha k
  refine ⟨fun _ _ _ => .map (adv (simulator_calls _ (by intro _ _ _ k; cases k) _)), fun i _ => .map (hu (.draw i)),
    fun i y p x => ?_, fun i n x => ?_, fun i n e x => ?_, fun m i n c u x => ?_, fun i n x => ?_, fun i n _ => hu (.result i n),
    fun m i n u x => ?_⟩
  · refine .bind (b := 0) (hu (.start i y p)) fun a => ?_
    split
    exacts [.map (adv (simulator_calls _ (by intro _ _ _ k; cases k) _)), trivial]
  · simp only [Extra.simulator]
    split
    · exact .map (Prog.Calls.via (fun z => ha (.hash z)) (speaks_calls ..))
    · exact .ite trivial (.bind (b := 0) (hu (.give ..)) fun _ =>
        .map (adv (.bind (b := 0) (simulator_calls _ (by intro _ _ _ k; cases k) _) fun _ => relays_calls ..)))
    · trivial
  · simp only [Extra.simulator]
    split
    · exact .map ((Prog.Calls.via (fun z => ha (.hash z)) (hears_calls ..)).mono (by omega))
    · exact .ite trivial (.bind_le (a := 0) (hu (.give ..)) (fun _ =>
        Prog.Calls.via ha (.bind (b := 0) (takes_calls ..) fun _ => relays_calls ..)) (by omega))
    · trivial
  · simp only [Extra.simulator]
    split
    · exact .bind (b := 0) (adv (closes_calls ..)) fun _ => .sample_bind fun _ => trivial
    · exact .sample_bind fun _ => trivial
  · simp only [Extra.simulator]
    split
    exacts [.ite (.map (adv (simulator_calls _ (by intro _ _ _ k; cases k) _))) trivial, trivial]
  · refine .bind (a := 0) (b := 0) ?_ fun _ => .sample_bind fun _ => trivial
    cases x.track u.req.prog u.view.rid with
    | none => trivial
    | some T => exact adv (redraws_calls ..)

/-- The weight of a call of the batches. -/
def weigh (b d s r : ℕ) : E.Call → ℕ
  | .inl (.inl _) => b
  | .inr (.draw _) => d
  | .inr (.start ..) => s
  | .inr (.reply ..) => r
  | _ => 0
theorem front_calls {hash : (z : S.Hash) → Prog Q R (Setting.Hash.Ans S z)} {hash' : E.Hash → Prog Q R S.Dg} {core : E.Core Q R τ}
    {strict : Prop} {b d s r : ℕ} (k : Costs o core d s r) (h₀ : ∀ z, (hash z).Calls o b) (h' : ∀ z, (hash' z).Calls o 0) (c : E.Call)
    (x : E.Mem × τ) : (Extra.front X hash hash' core strict c x).Calls o (weigh b d s r c) := by
  obtain ⟨m, x⟩ := x
  have commits (m i n c u x) : (Extra.commits' X hash' core m i n c u x).Calls o 0 :=
    .ite (.bind (b := 0) (k.entry ..) fun _ => .bind (b := 0) (via_zero (fun z => h' (.inl z)) _) fun _ => trivial) trivial
  have latches (m a) : (Extra.latches hash' strict m a).Calls o 0 := .map (via_zero (fun z => h' (.inr z)) _)
  have run {n : ℕ} {u : Option (Extra.Course S)} {f : Extra.Course S → Prog Q R (E.Answer × E.Mem × τ)}
      (hf : ∀ u, (f u).Calls o n) : (u.elim (pure (.refused, m, x)) f).Calls o n := by
    cases u; exacts [trivial, hf _]
  rcases c with (z | z) | c
  · exact .map (h₀ z)
  · exact .map (h' z)
  cases c with
  | fix kn mk => exact .map (k.fix ..)
  | draw i => exact .map (k.draw ..)
  | start i y p =>
    refine .bind (b := 0) (k.start ..) fun a => ?_
    rcases a with ⟨_ | ⟨n, y, rid⟩, x'⟩
    exacts [trivial, .map (commits ..)]
  | list i n l =>
    exact run fun u => .ite (.bind (b := 0) (via_zero (fun z => h' (.inl z)) _) fun _ => .ite trivial (.ite trivial (.ite (.map (latches ..))
      (.bind (b := 0) (latches ..) fun _ => .bind (b := 0) (k.go ..) fun _ => trivial)))) trivial
  | reply i n e =>
    refine run fun u => .ite (.ite trivial (.bind (b := 0) (k.reply ..) fun y => ?_)) trivial
    rcases y with ⟨_ | ⟨v, _ | y⟩, x'⟩
    exacts [trivial, .map (commits ..), trivial]
  | ready i n pre => exact run fun u => .ite (.bind (b := 0) (latches ..) fun _ => .ite (.map (k.finish ..)) trivial) trivial
  | «open» i n => exact run fun u => .ite (.map (k.shows ..)) trivial
  | result i n => exact .map (k.result ..)
  | _ => exact run fun u => .ite trivial trivial
end Engine

section Layers
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
def ncAsk : SlotBatch.Prep.Ask J.E (J.ρ h) → Bool | .hash z => nc z | _ => false
def lowStart : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Bool | .inl (.start ..) => true | _ => false
def lowDraw : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Bool | .inl (.draw _) => true | _ => false
def lowHash : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Bool | .inr c => ncAsk c | _ => false
/-- The cost of a call of the preparation. -/
def lowCost (x : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) : ℕ := 2 * (lowStart x).toNat + (lowDraw x).toNat + (lowHash x).toNat

theorem mends_calls (s : J.E.Func) (rid : J.E.Dg) (y : SlotBatch.Prep.Page (J.link h)) :
    (SlotBatch.Prep.mends (J.link h) J.π.reading J.D.A s rid y).Calls ncAsk 0 := by
  unfold SlotBatch.Prep.mends
  refine .bind (b := 0) (.call_zero rfl 0) fun _ => .bind (b := 0) (.call_zero rfl 0) fun a => ?_
  split <;> trivial
theorem prep_calls (c : J.E.Adv) (pages : J.Pages h) :
    (SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).Calls ncAsk (ncAdv c).toNat := by
  have play (c : J.E.Adv) (hc : ∀ z, c ≠ .hash z) (s : J.E.Func) : ((adversary J.matching c s).via fun z =>
      (call (R := SlotBatch.Prep.Ask.Ans) (.hash z) : SlotBatch.Prep.Acts (G := J.E) (SlotBatch.Prep.Design.dealing h) _)).Calls ncAsk 0 := by
    have k := (SeedEngine.Proof.functionalityCalls J.E J.X J.matching s).2 c
    have z : (adversary J.matching c s).Calls (fun _ => true) 0 := by cases c <;> first | exact k | exact absurd rfl (hc _)
    simpa using Prog.Calls.via (o' := ncAsk (h := h)) (k := 1) (fun z => by simpa using Prog.Calls.call_one _) z
  cases c with
  | hash z => exact .map (.call _)
  | fix k => exact .map (.call_zero rfl 0)
  | points => exact .map (.call_zero rfl 0)
  | go i n => exact .map (.call_zero rfl 0)
  | _ =>
    refine .bind (a := 0) (b := 0) (.call_zero rfl 0) fun s => ?_
    have opt {α : Type} (o : Option α) (q : PMF α) :
        (o.elim (sample q) pure : SlotBatch.Prep.Acts (G := J.E) (SlotBatch.Prep.Design.dealing h) α).Calls ncAsk 0 := by
      cases o; exacts [.sample _ _, trivial]
    dsimp only
    repeat' first
      | exact .pure _ _ | exact mends_calls .. | exact opt .. | exact .call_zero (by rfl) 0 | refine .ite ?_ ?_
      | (refine .bind (a := 0) (b := 0) (play _ (by intro z k; cases k) _) fun ⟨_, _⟩ => ?_; dsimp only)
      | refine .bind (a := 0) (b := 0) ?_ fun _ => ?_ | split
def topStart : J.extra.Call → Bool | .inr (.start ..) => true | _ => false
def topDraw : J.extra.Call → Bool | .inr (.draw _) => true | _ => false
def topHash : J.extra.Call → Bool | .inl (.inl _) | .inr (.reply ..) => true | _ => false
/-- The cost of a call of the batches. -/
def topCost (c : J.extra.Call) : ℕ := 2 * (topStart c).toNat + (topDraw c).toNat + (topHash c).toNat
theorem layers_spent (c : J.extra.Call) (w : J.Inner' h) : (layers c w).Spent lowCost (topCost c) := by
  have through {o : J.E.Both → Bool} {o' : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Bool} (d s r : ℕ)
      (h₁ : ∀ c, o' (.inl c) = o (.inl c))
      (h₂ : ∀ c pages, ((SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).via fun y =>
        call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).Calls o' (o (.inr c)).toNat)
      (hu : ∀ c, (o (.inl c)).toNat ≤ userCost d s c)
      (ha : ∀ c, (o (.inr c)).toNat ≤ r * (ncAdv c).toNat) : (layers c w).Calls o' (weigh r d s r c) := by
    unfold layers
    rw [← one_mul (weigh ..)]
    have up (c : J.E.Both) :
        (call (R := Two (Both.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl c)).Calls (Sum.elim o fun _ => false) (o c).toNat := .call _
    refine Prog.Calls.serve (o := Sum.elim o fun _ => false) (fun x s => ?_) (front_calls
      (costs_simulator (fun c => (up _).mono (hu c)) fun c => (up _).mono (ha c))
      (fun z => (up _).mono ((ha (.hash z)).trans (mul_le_of_le_one_right' (Bool.toNat_le _)))) (fun z => ?_) c w.sim) _
    swap
    · exact .call_zero rfl 0
    rw [one_mul]
    rcases x with (c | c) | z
    · exact .map ((Prog.Calls.call _).mono (congrArg Bool.toNat (h₁ c)).le)
    · exact .map (h₂ c s.1)
    · refine .map ?_
      simp only [keeps]
      split
      exacts [trivial, .map (.sample _ _)]
  have none {o' : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Bool} (ho : ∀ y, o' (.inr y) = false) {α : Type}
      (p : SlotBatch.Prep.Acts (G := J.E) (SlotBatch.Prep.Design.dealing h) α) :
      (p.via fun y => call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).Calls o' 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (ho c) _) (.none p 0)
  refine spent_three
    (through (o := midStart) 0 1 0 (fun c => by cases c <;> rfl) (fun _ _ => none (fun _ => rfl) _)
      (fun c => by cases c <;> exact le_rfl) fun _ => zero_le)
    (through (o := midDraw) 1 0 0 (fun c => by cases c <;> rfl) (fun _ _ => none (fun _ => rfl) _)
      (fun c => by cases c <;> exact le_rfl) fun _ => zero_le)
    (through (o := midHash) 0 0 1 (fun c => rfl) (fun c pages => ?_) (fun _ => zero_le) fun _ => (one_mul _).ge) ?_
  · simpa [midHash] using Prog.Calls.via (o' := lowHash (h := h)) (k := 1)
      (fun y => (Prog.Calls.call (Sum.inr y)).mono (by simp [lowHash])) (prep_calls c pages)
  · rcases c with (_ | _) | c
    exacts [le_rfl, le_rfl, by cases c <;> exact le_rfl]
end Layers
end ExactSeeds.Robust.Join.Proof.Clash
