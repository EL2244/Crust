import Sylvanite.Spec.Passwords.YardArgon
import Sylvanite.Proof.Math.Passwords.YardOff.ArgonHall
import Sylvanite.Proof.Math.Passwords.YardOff.Ticks
import Sylvanite.Proof.Math.Passwords.ArgonInst
/-! The claims about the whole web server with Argon2id as a random function. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {Leak α : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (T : Scheme Bytes H Leak)
  (hard : Stretch → Bytes → Bytes → Bytes)

theorem argued_bounds (tenant) (p : Affords T hard (fun _ => 1) lazyPrice) {A : Adv M Leak _ _ α} {b m k}
    (h : Spends A b m k) : Loud.weights.stretched.Bounds ((cast shape tenant).argued.adv T hard A) (b.playing m) ∧
      Raid.Stretching ((cast shape tenant).argued.adv T hard A) (k + b.own) := by
  obtain ⟨hb, hm, hk⟩ := h
  have c {x y n} (c : (cast shape tenant).Costs {} x y T.CK T.St T.SK)
      (h : Calls A (Sum.elim (Sum.elim y fun _ => 0) fun _ => 0) n) := (Cast.Costs.argued (a := {}) (z := 0) c).calls (hard := hard) h
  have z : (Sum.elim (fun _ : Loud => 0) fun _ : Arg => 0) = fun _ => 0 := by funext x; cases x <;> rfl
  refine ⟨⟨Cast.Costs.hashes (z ▸ Cast.Costs.argued (a := lazyPrice) (z := 0)
      (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..)) p hb.hash hm,
    c (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) hb.keys,
    c (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) hb.thefts,
    c (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) hb.own,
    c (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) hb.calls, hb.pos⟩,
    (Cast.Costs.argued (a := {}) (z := 1) (costs shape tenant _ (u := 0) ?_ Op.runs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..)).calls
      ((Cost.add hk hb.own).mono_weight (by rintro (_ | (_ | _) | _) <;> simp [Weights.stretched, Op.weights]))⟩
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) | (simp [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; done) |
        (simp only [Op.runs, Op.weights, Op.price, starts]; rename_i pw; cases pw <;> simp; done) |
        (simp only [Op.runs, Op.weights, Op.price, starts]; rename_i pw _; cases pw <;> simp))
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.fee, Op.runs, lazyPrice]

open Classical in
theorem exposed_le (hd : Steady T) {ok} (hM : M.Pointwise ok) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (rates tenant)
    {win : ∀ {K St SK}, α → Hall K St SK → Prop} {win' : ∀ {K St SK}, α → State K St SK → Prop}
    (hw : ∀ a s w t, Rel tenant s w t → win' (K := T.CK) (St := T.St) (SK := T.SK) a s → win a t)
    (ht : ∀ a (s t : Hall T.CK T.St T.SK), Trail 0 s t → win a s → win a t) (A : Adv M Leak _ _ α) :
    (yardOff shape rates tenant @win').exposed.play T hard A true ≤
      (hallOff shape rates @win).exposed.play T hard ((cast shape tenant).argued.adv T hard A) true := by
  refine ((echoesOff hs hw).argued (trails shape rates win ht) _ Op.toll (fun n _ _ _ h => h.ticked n)
    (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..)
    (costs shape tenant _ (u := 0) ?_ Op.weights.theft ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) fun q => ?_).play T hard hd hM A
  rotate_right
  · cases q <;> simp [Op.toll, Op.weights]
  all_goals first
    | (constructor <;> simp [Loud.mild])
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) | (simp [Op.toll, Op.price, starts]; done) |
        (simp only [Op.price, starts]; rename_i pw; cases pw <;> simp; done) |
        (simp only [Op.price, starts]; rename_i pw _; cases pw <;> simp))
    | simp [Loud.mild, Op.weights]

omit [Raid.Channel] in
theorem mean_le {f g : (∀ a, HardOut a) → ℝ≥0∞} {c} (h : ∀ F, f F ≤ g F + c) : mean f ≤ mean g + c := by
  let _ : ∀ q, MeasurableSpace (HardOut q) := fun _ => ⊤
  refine (MeasureTheory.lintegral_mono h).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const]
  simp [mean]

variable {T hard}
theorem stretched {Γ : (Stretch → Bytes → Bytes → Bytes) → Played M Leak} {o : Oprf M Leak} {work work' μ δ δ'}
    (st : ∀ F, Stand T F (Γ F)) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)
    (h : Raid.Stretched (Γ hard) shape o work μ δ) (h' : ∀ F, Binding (Γ F) shape work' δ') :
    Stretched shape (Γ hard) o work μ δ
      (fun b => δ' b.calls (work' { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }))
      (thiefA shape T hard) := by
  obtain ⟨ok, hM⟩ := (st hard).point
  have cv α tenant (A : Adv M Leak _ _ α) b m k t (x : Spends A b m k)
      (z : o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) t) :
      o.Covers Raid.Op.weights.stretched (b.playing m) t (thiefA shape T hard tenant A) ∧
        Raid.Stretching (thiefA shape T hard tenant A) (k + b.own) :=
    have y := argued_bounds shape T hard tenant (st hard).affords x
    have y := quietA_bounds y.1 y.2
    ⟨⟨y.1, z⟩, y.2⟩
  have key {α} r tenant (v : ∀ {K St SK}, α → Raid.Site K St SK → Prop) (w : ∀ {K St SK}, α → Hall K St SK → Prop)
      (w' : ∀ {K St SK}, α → State K St SK → Prop) (l : (yardOff shape r tenant @w').Linear) (l' : (Raid.raid shape r false @v).Linear)
      (hw : ∀ a s u t, Rel tenant s u t → w' (K := T.CK) (St := T.St) (SK := T.SK) a s → t.slipped ∨ w a t)
      (ht : ∀ a (s t : Hall T.CK T.St T.SK), Trail 0 s t → s.slipped ∨ w a s → t.slipped ∨ w a t)
      (hq : ∀ F (B : Adv M Leak _ _ α), (hallOff shape r @w).exposed.play T F B true ≤
        (Raid.raid shape r false @v).exposed.play T F (quietA.adv B) true) {A b m k} (x : Spends A b m k) :
      Γ hard (yardOff shape r tenant @w').stretched A true ≤
        Γ hard (Raid.raid shape r false @v).stretched (thiefA shape T hard tenant A) true + δ' (b.playing m).calls
          (work' { (b.playing m).playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }) := by
    rw [(st hard).play (Raid.Argon.stretched_linear l), (st hard).play (Raid.Argon.stretched_linear l'), ← Game.mean_exposed,
      ← Game.mean_exposed]
    refine mean_le fun F => (exposed_le shape T _ (st hard).steady hM hs r tenant (win := fun x s => s.slipped ∨ w x s) hw ht A).trans ?_
    rw [Cast.argued_adv _ T _ hard]
    exact (exposed_or shape r T _ _ _ _).trans (add_le_add (hq _ _)
      (exposed_slip shape r T _ (st _) (h' _) _ (argued_bounds shape T hard tenant (st hard).affords x).1))
  refine ⟨cv, fun r t g p A b m k n x z => ?_, fun r t g p A b m k n x z => ?_⟩
  · refine (key r t _ (guessedOff true g p) _ (guessingOff_linear shape r t true g p) (Raid.guessing_linear shape r true g p)
      (fun _ s _ _ h x => h.stops.imp_right fun y => ⟨h.agree.pw ▸ x.1, h.agree.fairOff x.2.1, by rwa [x.2.2] at y⟩)
      (fun _ _ _ h => h.guessed) (fun F B => ?_) x).trans
      (add_le_add (h.guessing r g p _ _ _ n (cv _ t A b m k n x z).2 (cv _ t A b m k n x z).1) le_rfl)
    exact quietA_le shape r T F _ _ (· ≠ none) (fun _ => False) (· rfl) nofun (fun _ _ _ => .inl nofun)
      (fun _ _ h => ⟨(· h.2.2), fun _ => ⟨h.1, h.2.1⟩⟩) nofun B
  · refine (key r t _ (caughtOff true g p) (fun _ s => ∃ b ∈ s.first, b.Fair true g g p) (forgingOff_linear shape r t true g p)
      (Raid.forging_linear shape r true g p) (fun _ s _ _ h ⟨b, e, f⟩ => h.stops.imp_right fun y => by
        rw [show s.first = some b from e] at y
        exact y.imp fun _ y => ⟨y.1, y.2.1, y.2.2.fairOff f⟩)
      (fun _ _ _ h => h.caught) (fun F B => ?_) x).trans
      (add_le_add (h.forging r g p _ _ _ n (cv _ t A b m k n x z).2 (cv _ t A b m k n x z).1) le_rfl)
    refine quietA_le shape r T F _ _ (fun z => z ≠ none ∧ ¬ ∃ t, z = some (some t) ∧ t.forged ∧ t.Fair true g g p)
      (fun t => t.forged ∧ t.Fair true g g p) (·.1 rfl) ⟨nofun, nofun⟩ (fun u v e => ?_)
      (fun _ _ h => ⟨(·.2 h), fun z => ?_⟩) (fun _ _ => id) B
    · by_cases c : u.forged ∧ u.Fair true g g p
      · rw [e] at c; exact .inr c
      · exact .inl ⟨nofun, by rintro ⟨_, ⟨⟩, x⟩; exact c x⟩
    · obtain ⟨_, x, -⟩ := h; cases z.symm.trans x

end Sylvanite.Pw.Yard
