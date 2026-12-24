import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Engine.Only
import RobustTables.Proof.Batches.Over.Engine.Frame
import RobustTables.Proof.Batches.Over.Eager.Keeps

/-! # A run stays on its name, and a pass holds the digest of the first pass -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace KeepR
open MoulinTables.Run.Local (leaves_map leaves_ite)
open Batch.Over.Engine (put_apply put_self note_records loud code_calls)
variable {X : Rules F C C'} {f f₁ f₂ : (F.setting C C').Func}

/-- Each run stays on its name. -/
def Lasts (f f₁ : (F.setting C C').Func) : Prop := ∀ j m rid, Ends f j m rid → Ends f₁ j m rid
theorem Lasts.refl (f : (F.setting C C').Func) : Lasts f f := fun _ _ _ => id
theorem Lasts.trans (a : Lasts f f₁) (b : Lasts f₁ f₂) : Lasts f f₂ := fun j m rid h => b j m rid (a j m rid h)
/-- A first pass stays in its record. -/
def Firsts (f f₁ : (F.setting C C').Func) : Prop := ∀ rid B z, f.records rid = some B → B.first = some z → ∃ B₁, f₁.records rid = some B₁ ∧ B₁.first = some z
theorem firsts_same (e : f₁.records = f.records) : Firsts f f₁ := fun _ B _ a b => ⟨B, e ▸ a, b⟩
theorem firsts_note {rid B₁} (e : f₁.records = (f.note rid B₁).records) (h : ∀ B z, f.records rid = some B → B.first = some z → B₁.first = some z) :
    Firsts f f₁ := fun rid' D z a b => by
  rw [e, note_records]
  split_ifs with c
  · exact ⟨B₁, rfl, h D z (c ▸ a) b⟩
  · exact ⟨D, a, b⟩
theorem ends_same (r : Firsts f f₁) {j m rid} (e : f₁.stand j m = f.stand j m) (h : Ends f j m rid) : Ends f₁ j m rid := by
  unfold Ends
  rw [e]
  refine h.imp_right (Or.imp_right (Or.imp_right fun ⟨out, D, y, a, b, c⟩ => ?_))
  obtain ⟨B₁, b₁, c₁⟩ := r rid D _ b c
  exact ⟨out, B₁, y, a, b₁, c₁⟩
theorem lasts_same (r : Firsts f f₁) (e : f₁.stand = f.stand) : Lasts f f₁ := fun _ _ _ => ends_same r (by rw [e])
/-- One run that was under way moves on. -/
theorem lasts_put (r : Firsts f f₁) {i n st rid} (e : f₁.stand = put f.stand i n st) (h : f.stand i n = .joined rid ∨ ∃ k, f.stand i n = .going rid k)
    (h₁ : Ends f₁ i n rid) : Lasts f f₁ := fun j m rid' z => by
  by_cases c : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl : rid = rid' := by
      rcases h with u | ⟨_, u⟩ <;> rcases z with z | ⟨_, z⟩ | z | ⟨_, _, _, z, -⟩ <;> cases u.symm.trans z <;> rfl
    exact h₁
  · exact ends_same r (by rw [e, put_apply (G := F.setting C C'), if_neg c]) z
theorem adversary_lasts (z) : Leaves (fun a => Lasts f a.2) (adversary matching z f) := by
  have same := Lasts.refl f
  cases z with
  | hash z => exact leaves_map _ fun _ => same
  | fix k => exact lasts_same (firsts_same rfl) rfl
  | points => exact same
  | «show» rid places => exact same
  | go i n =>
    show Lasts f _
    split
    · rename_i rid a
      split
      · split_ifs
        exacts [lasts_put (firsts_same rfl) rfl (.inl a) (.inr (.inl ⟨1, put_self ..⟩)), same]
      · exact same
    · exact same
  | name rid v =>
    show Lasts f _
    split
    · rename_i B a
      split_ifs
      exacts [lasts_same (firsts_note rfl fun D z b c => by cases a.symm.trans b; exact c) rfl, same]
    · exact same
  | enter i n v o =>
    simp only [adversary]
    split
    · rename_i rid k y s _
      split
      · rename_i B a
        split
        · exact leaves_ite (leaves_map _ fun _ => lasts_put (firsts_note rfl fun D z b c => by cases a.symm.trans b; exact c) rfl (.inr ⟨k, s⟩)
            (.inr (.inl ⟨k + 1, put_self ..⟩))) same
        · exact same
      · exact same
    · exact same
  | spoil rid =>
    show Lasts f (Prod.snd _)
    split
    · rename_i B a
      split_ifs
      exacts [lasts_same (firsts_note rfl fun D z b c => by cases a.symm.trans b; exact c) rfl, same]
    · exact same
  | judge i n o =>
    have fail {rid} (h : f.stand i n = .joined rid ∨ ∃ k, f.stand i n = .going rid k) : Lasts f { f with stand := put f.stand i n .over } :=
      lasts_put (firsts_same rfl) rfl h (.inr (.inr (.inl (put_self ..))))
    show Lasts f _
    dsimp only
    split
    · rename_i rid k d e got y s
      split
      · rename_i B a
        split
        · split_ifs with c
          · refine lasts_put (firsts_note rfl fun D z b u => ?_) rfl (.inr ⟨k, s⟩) (.inr (.inr (.inr ⟨_, _, _, put_self .., (note_records rid _ rid).trans (if_pos rfl), rfl⟩)))
            cases a.symm.trans b
            have := c.2
            rw [u] at this ⊢
            exact congrArg some (Prod.ext this.symm rfl)
          · exact fail (.inr ⟨k, s⟩)
        · exact fail (.inr ⟨k, s⟩)
      · exact fail (.inr ⟨k, s⟩)
    · exact fail (.inr ⟨_, ‹_›⟩)
    · exact fail (.inl ‹_›)
    · exact same
/-- A quiet call. -/
theorem eng_quiet (h : Hashes E) (z : E.Call) (q : Quiet z) (e : Eng E) : ∀ a ∈ (eng X h z e).support, Lasts e.2 a.2.2 := fun a m => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have run {α : Type} (x : Prog (Lower E) Lower.Ans α) (hx : x.Calls loud 0) (f) : ∀ r ∈ (lawWith (funcHost X h) x f).support, Lasts f r.2 := by
    induction x generalizing f with
    | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl _
    | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hx b) f r hb
    | ask c k ih =>
      intro r hr
      obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
      have hc : loud c = false := by simpa using hx.1
      refine Lasts.trans ?_ (ih y.1 (by simpa [hc] using hx.2 y.1) y.2 r hb)
      rcases c with (u | z) | z
      · cases u <;> try cases hc
        rw [(PMF.mem_support_pure_iff ..).1 hy]
        exact lasts_same (firsts_same rfl) rfl
      · exact Early.fixed_leaves (adversary_lasts z) _ y hy
      · rw [(PMF.mem_support_pure_iff ..).1 hy]; exact .refl _
  exact run _ (code_calls X z q e.1) _ r hr
/-- Each call other than a start. -/
theorem eng_lasts (h : Hashes E) (z : E.Call) (q : ∀ j t v, z ≠ .inr (.start j t v)) (e : Eng E) : ∀ a ∈ (eng X h z e).support, Lasts e.2 a.2.2 := by
  obtain ⟨⟨m, s⟩, f⟩ := e
  by_cases c : Quiet z
  · exact eng_quiet h z c _
  intro a ha
  rcases z with z | z
  · exact (c trivial).elim
  cases z with
  | fix k marks => rw [eng_fix] at ha; rw [(PMF.mem_support_pure_iff ..).1 ha]; exact lasts_same (firsts_same rfl) rfl
  | draw j =>
    rw [eng_draw] at ha
    split_ifs at ha
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; exact lasts_same (firsts_same rfl) rfl
    · rw [(PMF.mem_support_pure_iff ..).1 ha]; exact .refl _
  | start j t v => exact (q j t v rfl).elim
  | result j n => rw [eng_result] at ha; rw [(PMF.mem_support_pure_iff ..).1 ha]; exact .refl _
  | _ => exact (c trivial).elim
/-- A start that is taken puts the newest run of the party on the name. -/
theorem started_ends (h : Hashes E) (j t) (f : (F.setting C C').Func) : let r := started X h j t f
    (r.1 = none → Lasts f r.2) ∧ ∀ b, r.1 = some b → Ends r.2 j (f.count j) b.1 ∧
      ∀ i m rid, ¬ (i = j ∧ m = f.count j) → Ends f i m rid → Ends r.2 i m rid := by
  unfold started
  cases X.request t with
  | none => exact ⟨fun _ => .refl _, nofun⟩
  | some o =>
    dsimp only [Option.elim]
    split_ifs
    · refine ⟨nofun, ?_⟩
      rintro _ ⟨⟩
      refine ⟨.inl (put_self ..), fun i m rid c z => ends_same (f := f) ?_ ?_ z⟩
      · refine firsts_note (rid := h (.inl (.name (.inr t)))) rfl fun D z a b => ?_
        rw [a]; exact b
      · exact (put_apply (G := F.setting C C') ..).trans (if_neg c)
    · exact ⟨fun _ => lasts_same (firsts_same rfl) rfl, nofun⟩
    · exact ⟨fun _ => .refl _, nofun⟩

end KeepR
end RobustTables.Chain.Onto
