import Pingo.Game.Wire.Step.AnswerVault
import Pingo.Game.Wire.Tables.Unmoved

/-! # Pingo: the step Answer keeps the likeness -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α : Type} {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s : Mir Γ} {L : Rec Γ} {v : Vault Γ} {y : Option (In Γ)} {z : Stage Γ} {msg : Bytes}

/-- Public steps inside a step of a block. -/
theorem Shows.runs {code : Acts Γ α} {P} (S : Shows X.g code P) (M : Mid X h c n Y j x m tr b s L v) {w}
    {Q : α → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (k : ∀ a s' L', Mid X h c n Y j x m tr b s' L' v → Quiet X.C s L s' L' → P a L' → Q a v w s' L') :
    X.Runs Y j y z msg code v w s L Q :=
  let ⟨a, _, p, q⟩ := S
  .pub calls unmoved p ⟨M.fine, M.tabs, M.names⟩ (.inl M.shut) fun s' L' H q' K =>
    k a s' L' (M.quiet unmoved q' H.fine H.tabs) q' (q s' L' K)

theorem answering (M : Mid X h c n Y j x m tr b s L v) (hb : b < Y.blocks) {k pick o π ct u} (B : BlockOk X.g s L Y j x.pid tr b u)
    (hu : u = .approved ct ∨ ∃ c' own π', u = .proved ct k c' own π' ∧ c'.ct = pick ∧ ∀ p, Γ.seat j b p = j → o p = own ∧ π p = π') :
    X.Runs Y j y z msg (answer Y j x m tr b k pick o π ct) v c.shared s L fun _ v' w s' L' =>
      w = c.shared ∧ Mid X h c n Y j x m tr b s' L' v' := by
  unfold answer
  split_ifs with t
  swap; · exact .pure ⟨rfl, M⟩
  refine .bind ((Shows.fips _).runs M ?_)
  rintro _ s₁ L₁ M₁ q₁ ⟨f, rfl⟩
  refine .bind ((Shows.every fun p => Shows.checked Y j x m tr b k ct _ (o p) (Γ.seat j b p) (π p)).runs M₁ fun r s₂ L₂ M₂ q₂ R => ?_)
  split_ifs with ok
  swap; · exact .pure ⟨rfl, M₂⟩
  refine .bind ((Shows.view _).runs M₂ fun a s₃ L₃ M₃ q₃ V => .map (.unbroken fun nb => ?_))
  have B₃ := (unmoved Γ X _ _ _ _ h ((q₁.trans q₂).trans q₃)).2.2.2.1 _ _ _ _ _ _ B
  have P := plain M₃.tabs fun f => nb (.inl f)
  have bm : Bound s₃ Y j x.pid b ct ∧ Mute s₃ j ct := by
    rcases hu with rfl | ⟨_, _, _, rfl, -⟩
    exacts [B₃.2, ⟨B₃.2.2.1, B₃.2.2.2.1⟩]
  obtain ⟨mu, cm, d, e⟩ := content M₃ bm.1
  have tu := M₃.own.2.2.2.2.2.2.1
  have S : Shown L₃ Y x.pid tr m b ⟨ct, k, pick, o, π⟩ a.1 a.2 fun p => (r p).2 := by
    refine ⟨V, fun p => ?_⟩
    obtain ⟨w, u, hw, hc, eq, tests⟩ := R p
    obtain ⟨len, op, void⟩ := tests (ok p)
    have hw := hw.mono q₃.record
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (((M₃.own.2.2.2.2.2.1 (Γ.seat j b p)).1 (turnOf j b)).1.2
      ⟨uses_turnOf j hb, (active_turnOf ..).2 (active_seat ..)⟩)
    show (fun z : Item Γ => _) (r p).2
    rw [eq]
    exact ⟨⟨_, _, _, _, _, _, _, w, _, tu, e, rfl, rfl, rfl, rfl, hw, (q₂.trans q₃).record.subset f, by dsimp only,
      Rec.calls_mono q₃.record hc.1, fun l => Rec.calls_mono q₃.record (hc.2.1 l), Rec.calls_mono q₃.record hc.2.2⟩,
      len, op.mono q₃.record, hκ.trans (by rw [hκ]; rfl), w, hw, void⟩
  refine .act_sure (answer_val ..) ((vault M₃ (u := ⟨ct, k, pick, o, π⟩) bm.1 bm.2 t.1 t.2 S fun act => ?_).mono ?_)
  · rcases hu with rfl | ⟨c', own', π', rfl, hc, same⟩
    · exact (B₃.1 act).elim
    obtain ⟨p, hp⟩ := act
    have rd := P.reads_on (S.item p).1 tu e
    have hj : (r p).2.p = j := rd.2.1.trans hp
    exact ⟨p, hj, by dsimp only at rd ⊢; exact (congrArg Relation.Public.c rd.2.2.2.2.2.1).trans (publicOf_c _ _ _),
      own P B₃ M₃.own.2.2.2.2.1 tu e (S.item p).1 hj (S.item p).2.2.2.1 rfl rfl hc (same p hp).1 (same p hp).2⟩
  · rintro _ s' L' ⟨rfl, M'⟩
    exact ⟨by rw [M₃.shared], rfl, M'⟩
end Answer
open Answer in
theorem keepsAnswer : KeepsAnswer := fun Γ X i n b k pick o π => by
  refine Ctx.keeps_block (b := b) rfl (fun _ => rfl) fun h c Y j x m tr s L v ok msg M hb B => ?_
  generalize x.block b = u at B
  cases u
  case approved ct => exact .map ((answering M hb B (.inl rfl)).mono fun _ _ _ _ _ q => ⟨q.1, q.2, trivial⟩)
  case proved ct k' c' own π' =>
    unfold blocking
    dsimp only
    split_ifs with t
    · obtain ⟨rfl, t⟩ := t
      exact .map ((answering M hb B (.inr ⟨_, _, _, rfl, t⟩)).mono fun _ _ _ _ _ q => ⟨q.1, q.2, trivial⟩)
    · exact .pure ⟨rfl, M, trivial⟩
  all_goals exact .pure ⟨rfl, M, trivial⟩
end Pingo.Game
