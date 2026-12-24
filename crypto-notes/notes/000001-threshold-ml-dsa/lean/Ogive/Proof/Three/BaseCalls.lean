import Ogive.Proof.Three.Base
/-! # The calls of Sec that a step makes -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α γ : Type} {U : Sec Γ → Prop} {v : Way}

/-- U holds at all calls that steps other than Release make. -/
structure Usual (U : Sec Γ → Prop) (v : Way) : Prop where
  (look : ∀ z, U (.look z)) (pub : ∀ z, U (.pub z)) (toss : ∀ pid S J, U (.toss pid S J)) (cmt : ∀ pid a K i, U (.cmt pid a K i))
  (gated : ∀ i P pid a K ct, U (.gated i P pid a K ct)) (reveal : ∀ pid S a K, U (.reveal pid S a K)) (opening : ∀ pid S d n, U (.opening pid S d n))
  (coin : ∀ pid S p d c, U (.coin pid S p d c)) (guess : ∀ S p lb x, U (.guess S p lb x)) (note : ∀ d, U (.note d)) (write : ∀ l, U (.write l))
  (num : ∀ d k, U (.cell (.num d k)))
  (parts : v.direct → ∀ A y, U (.cell (.fail A y)) ∧ U (.cell (.coins A y)) ∧ U (.cell (.noise y))) (shf : v.direct → ∀ pid S d k, U (.cell (.shf pid S d k)))
/-- U holds at the calls on masks. -/
structure Masked (U : Sec Γ → Prop) : Prop where
  (mask : ∀ pb S p lb, U (.mask pb S p lb)) (unmask : ∀ S lb l, U (.unmask S lb l)) (blind : ∀ S pid lb, U (.blind S pid lb))
theorem within_sec {c : Sec Γ} (h : U c) : Within U (sec c) := within_call h
variable (h : Usual U v)
include h
theorem Usual.run (p : Three.Code Γ α) : Within U (run p) := within_via (within_all (U := fun _ => True) p fun _ => trivial) fun z _ => within_sec (h.look z)
theorem Usual.open (p : Three.Code Γ α) : Within U (open' p) := within_via (within_all (U := fun _ => True) p fun _ => trivial) fun z _ => within_sec (h.pub z)
theorem Usual.nonceOf (A S pid toss j g) : Within U (nonceOf v A S pid toss j g) :=
  within_ite (fun c => within_map _ (within_sec (h.parts c.1 _ _).2.1)) fun _ => within_map _ (h.run _)
theorem Usual.drawnOf (A S pid toss j g) : Within U (drawnOf v A S pid toss j g) :=
  within_ite (fun c => within_map _ (within_sec (h.parts c.1 _ _).1)) fun _ => h.run _
theorem Usual.valueOf (A S pid toss j g) : Within U (valueOf v A S pid toss j g) :=
  within_ite (fun _ => within_map _ (h.nonceOf ..)) fun _ => within_map _ (h.run _)
theorem Usual.countOf (A s S x c g) : Within U (countOf v A s S x c g) :=
  within_ite (fun c => within_bind (h.nonceOf ..) fun _ => within_bind (within_sec (h.parts c.1 A _).2.2) fun _ => within_pure _) fun _ => h.run _
theorem Usual.verdictOf (A s S x c) {E : C Γ ℕ} (hE : Within U E) : Within U (verdictOf v A s S x c E) :=
  within_bind (within_each fun _ => h.countOf ..) fun _ => within_bind hE fun _ => within_pure _
theorem Usual.verdicts (d : v.direct) (A P pid s t d₁ mu) (l : List Attempt) (k live) : Within U (verdicts v A P pid s t d₁ mu l k live) := by
  induction l generalizing k live with
  | nil => trivial
  | cons x l ih =>
    unfold Proof.verdicts
    refine within_ite (fun _ => within_bind (within_sec (h.shf d _ _ _ _)) fun _ => within_bind (within_elim (within_pure _) fun _ _ => h.open _) fun _ =>
      within_bind (within_elim (within_pure _) fun _ _ => within_map _ (h.verdictOf _ _ _ _ _ (within_sec (h.num _ _)))) fun _ => ?_)
      fun _ => within_bind (within_pure _) fun _ => ?_
    all_goals exact within_map _ (ih _ _)
omit h in
theorem within_stagedC [Zero α] {l : List γ} {x : Fin 64 → γ → C Γ α} (k : ∀ m y, Within U (x m y)) : Within U (stagedC l x) :=
  within_each fun m => within_elim (within_pure _) fun y _ => k m y
theorem Usual.complete (A β P pid a K cm sum) : Within U (complete v A β P pid a K cm sum) :=
  within_ite (fun _ => within_bind (within_each fun _ => within_ite (fun _ => within_each fun _ => h.valueOf ..) fun _ => within_pure _) fun _ =>
    within_bind (within_each fun _ => within_ite (fun _ => within_pure _) fun _ => h.run _) fun _ => within_bind (within_sec (h.write _)) fun _ => within_pure _)
    fun _ => within_bind (within_sec (h.reveal _ _ _ _)) fun _ => within_pure _
theorem Usual.scoreByName (A β e i P pid r x₀ d₁ rq d₂ places noted) : Within U (scoreByName v A β e i P pid r x₀ d₁ rq d₂ places noted) := by
  refine within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (within_pure _) fun _ => ?_) fun _ =>
    within_bind (within_stagedC fun _ _ => within_map _ (h.countOf ..)) fun _ => ?_
  all_goals exact within_bind (within_sample _) fun _ => within_ite (fun _ => within_bind (within_ite (fun _ => within_pure _) fun _ => within_map _
    (within_stagedC fun _ _ => h.verdictOf _ _ _ _ _ (within_ite (fun _ => within_sec (h.num _ _)) fun _ => h.run _))) fun _ =>
      within_bind (h.run _) fun _ => within_pure _) fun _ => within_pure _
theorem Usual.scoreByDigest (A β e i P pid r x₀ d₁ rq coin d₂ places noted) : Within U (scoreByDigest v A β e i P pid r x₀ d₁ rq coin d₂ places noted) :=
  within_bind (by split; exacts [h.run _, trivial]) fun _ => within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (h.run _) fun _ =>
    within_ite (fun _ => within_bind (within_sample _) fun _ => within_ite (fun _ => within_bind (h.run _) fun _ => within_pure _) fun _ =>
      within_bind (within_pure _) fun _ => within_pure _) fun _ => within_bind (h.run _) fun _ => within_pure _) fun _ => within_pure _
theorem Usual.score (A β e i P r x₀ t d₁ l rq) : Within U (score v A β e i P r x₀ t d₁ l rq) := by
  refine within_bind (h.run _) fun _ => within_bind (h.run _) fun _ => within_bind (h.open _) fun _ =>
    within_ite (fun _ => within_bind (h.scoreByName ..) fun _ => ?_) fun _ => within_bind (h.scoreByDigest ..) fun _ => ?_
  all_goals exact within_elim (within_pure _) fun _ _ => within_bind (h.run _) fun _ => within_bind (h.run _) fun _ => within_pure _
theorem Usual.lastRelease (A β i P pid r x₀ d₁ x c pb lb noted y) : Within U (lastRelease v A β i P pid r x₀ d₁ x c pb lb noted y) :=
  within_bind (h.run _) fun _ => within_bind (h.run _) fun _ => within_bind (within_each fun _ => within_ite (fun _ => h.nonceOf ..) fun _ => within_pure _) fun _ =>
    within_bind (within_bind (within_each fun _ => within_ite (fun _ => within_pure _) fun _ => h.run _) fun _ =>
      within_ite (fun _ => within_bind (h.run _) fun _ => within_pure _) fun _ => within_bind (within_sample _) fun _ => within_pure _) fun _ =>
    within_bind (h.run _) fun _ => within_bind (within_sec (h.write _)) fun _ => within_pure _
theorem Usual.realHalves (k : Masked U) (A P pid r x₀ x c lb) : Within U (realHalves A P pid r x₀ x c lb) :=
  within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (h.run _) fun _ => within_pure _) fun _ => within_bind (within_sec (k.blind _ _ _)) fun _ => within_pure _
theorem Usual.release (k : Masked U) (A β e i P r x₀ d₁ l n told) : Within U (release v A β e i P r x₀ d₁ l n told) := by
  refine within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (within_sample _) fun _ => within_elim (within_pure _) fun _ _ =>
    within_bind (h.run _) fun _ => within_map _ (h.lastRelease ..)) fun _ => within_elim (within_pure _) fun _ _ => within_bind (h.run _) fun _ => within_bind (h.run _) fun _ =>
      within_ite (fun _ => within_map _ (within_ite (fun _ => within_bind (within_sample _) fun _ => within_ite (fun _ => h.lastRelease ..) fun _ => within_pure _) fun _ =>
        within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (h.realHalves k ..) fun _ => within_ite (fun _ => ?_) fun _ => ?_) fun _ =>
          within_ite (fun _ => ?_) fun _ => ?_)) fun _ => within_pure _
  · exact within_bind (h.run _) fun _ => within_bind (within_sec (h.write _)) fun _ => within_bind (within_pure _) fun _ => within_bind (h.open _) fun _ => within_pure _
  · exact within_bind (within_sec (k.unmask _ _ _)) fun _ => within_bind (h.open _) fun _ => within_pure _
  · exact within_bind (within_sample _) fun _ => within_pure _
  · exact within_bind (h.realHalves k ..) fun _ => within_bind (within_sec (k.mask _ _ _ _)) fun _ => within_pure _
theorem Usual.take (β e i P pid a K o sd) : Within U (take β e i P pid a K o sd) := by
  unfold Proof.take
  refine within_bind (within_each fun _ => h.open _) fun x => ?_
  dsimp only
  cases sums K o.cm o.sum x
  exacts [trivial, within_ite (fun _ => trivial) fun _ => trivial]
/-- **The calls of a step.** Only Release makes calls on masks. -/
theorem Usual.step (a x₀) (x : Op Γ) (k : ∀ i d n told, x = .release i d n told → Masked U) (β e) : Within U (step v a x₀ x β e) := by
  cases x with
  | ora => exact within_map _ (h.open _)
  | deal => trivial
  | toss => exact within_map _ (within_sec (h.toss _ _ _))
  | commit =>
    refine within_elim (within_pure _) fun _ _ => within_ite (fun _ => within_bind (within_sample _) fun _ => ?_) fun _ => within_bind (within_sec (h.cmt _ _ _ _)) fun _ => ?_
    all_goals exact within_elim (within_pure _) fun _ _ => within_bind (within_each fun _ => within_each fun _ => within_ite (fun _ => h.drawnOf ..) fun _ => within_pure _) fun _ => within_pure _
  | «open» => exact within_elim (within_pure _) fun _ _ => within_ite (fun _ => within_bind (within_map _ (within_each fun _ => within_sec (h.note _))) fun _ =>
      within_bind (h.run _) fun _ => within_ite (fun _ => within_bind (within_sec (h.gated _ _ _ _ _ _)) fun _ =>
        within_ite (fun _ => within_map _ (h.complete ..)) fun _ => within_pure _) fun _ => within_pure _) fun _ => within_pure _
  | take =>
    simp only [Proof.step]; split
    exacts [h.take .., trivial]
  | name => exact within_map _ (within_elim (within_pure _) fun _ _ => h.open _)
  | list =>
    simp only [Proof.step]; split
    · refine within_bind (h.open _) fun _ => within_ite (fun _ => within_ite (fun _ => within_bind (within_sec (h.opening _ _ _ _)) fun _ =>
        within_ite (fun d => within_bind (h.verdicts d ..) fun _ => ?_) fun _ => within_bind (within_pure _) fun _ => ?_) fun _ => ?_) fun _ => within_pure _
      all_goals exact within_bind (within_pure _) fun _ => within_map _ (h.run _)
    · trivial
  | coin => exact within_elim (within_pure _) fun _ _ => within_ite (fun _ => within_map _ (h.run _)) fun _ =>
      within_bind (within_sec (h.coin _ _ _ _ _)) fun _ => within_ite (fun _ => within_pure _) fun _ => within_pure _
  | score => simp only [Proof.step]; split; exacts [h.score .., trivial]
  | release => simp only [Proof.step]; split; exacts [h.release (k _ _ _ _ rfl) .., trivial]
  | shows => exact within_elim (within_pure _) fun _ _ => within_ite (fun _ => within_pure _) fun _ =>
      within_bind (within_sec (h.guess _ _ _ _)) fun _ => within_ite (fun _ => within_pure _) fun _ => within_pure _
theorem Usual.answer (a x₀) (x : Op Γ) (k : ∀ i d n told, x = .release i d n told → Masked U) (β e) : Within U (answer v a x₀ x β e) :=
  within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => h.step a x₀ x k β e) fun _ => within_pure _
theorem Usual.verdict (a x₀ o β e) : Within U (verdict v a x₀ o β e) :=
  within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun _ => within_elim (within_pure _) fun _ _ => h.open _
omit h
/-! ## Special cells that only some calls read -/
section
variable {sp : Cell Γ → Prop} {A : Mat}
theorem clear_all (o : ∀ z, ¬ sp (.ora z)) (s : ∀ pid G x, ¬ sp (.str pid G x)) (z : Ora .three Γ) : Clear sp .late A z := by
  by_cases h : ∃ k pid G x, z = pt (.stream k pid G x)
  · obtain ⟨k, pid, G, x, rfl⟩ := h; exact clear_late (o _) (s _ _ _)
  by_cases h' : ∃ G pid, z = ky (.pool G pid)
  · obtain ⟨G, pid, rfl⟩ := h'; exact clear_pool (o _)
  exact clear_plain ⟨fun k pid G x e => h ⟨k, pid, G, x, e⟩, fun G pid e => h' ⟨G, pid, e⟩⟩ (o _)
theorem only_writes {W : Cell Γ → Prop} {m w} {l : L Γ (Entries Γ)} (h : Only W l) : Only W (writes m w l) := only_ite (fun _ => trivial) fun _ => only_map _ h
theorem only_gather {W : Cell Γ → Prop} {n} {l : Fin n → L Γ (Entries Γ)} (h : ∀ i, Only W (l i)) : Only W (gather l) := only_map _ (only_each h)
/-- If only masks are special, no usual call of the late mode reads a special cell. -/
theorem usual_calm (d : ¬ v.direct) (h : ∀ z, sp z → (∃ pb S p lb, z = .msk pb S p lb) ∨ ∃ S pid lb, z = .bld S pid lb) : Usual (Calm sp .late A) v := by
  have no (z : Cell Γ) (a : ∀ pb S p lb, z ≠ .msk pb S p lb := by intros; nofun) (b : ∀ S pid lb, z ≠ .bld S pid lb := by intros; nofun) : ¬ sp z :=
    fun s => (h z s).elim (fun ⟨_, _, _, _, e⟩ => a _ _ _ _ e) fun ⟨_, _, _, e⟩ => b _ _ _ e
  have cl := clear_all (A := A) (fun z => no (.ora z)) fun pid G x => no (.str pid G x)
  have lo {α : Type} {p : Three.Code Γ α} (n : NoDraw p) (w) : Only (¬ sp ·) (low .late A w p) := only_low (only_of_noDraw n cl)
  exact {
    look := fun z w => only_map _ (cl z w)
    pub := fun z _ => only_map _ (only_pub (no _))
    toss := fun _ _ _ _ => only_bind (only_call (no _)) fun _ => only_map _ (only_writes (only_gather fun _ => only_gather fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (only_call (no _)) fun _ => only_bind (only_call (no _)) fun _ => only_bind (only_call (no _)) fun _ => trivial))
    cmt := fun _ _ _ _ _ => only_map _ (only_ite nofun fun _ => only_call (no _))
    gated := fun _ _ _ _ _ _ _ => only_map _ (lo (only_gated (U := fun _ => True) trivial (fun _ => trivial) fun _ _ => trivial).noDraw _)
    reveal := fun _ _ _ _ _ => only_map _ (only_writes (only_gather fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (lo (noDraw_sdOf _ _ _ _) _) fun _ => only_bind (only_call (no _)) fun _ => trivial))
    opening := fun _ _ _ _ _ => only_map _ (only_writes (only_bind (lo (noDraw_each fun _ => noDraw_halves _ _ _ _) _) fun _ =>
      only_gather fun _ => only_bind (only_call (no _)) fun _ => trivial))
    coin := fun _ _ _ _ _ _ => only_map _ (only_ite nofun fun _ => trivial)
    guess := fun _ _ _ _ _ => only_map _ (only_ite nofun fun _ => trivial)
    note := fun _ _ => trivial
    write := fun _ _ => trivial
    num := fun _ _ _ => only_map _ (only_call (no _))
    parts := fun e => absurd e d
    shf := fun e => absurd e d }
end
end Ogive.Three.Proof
