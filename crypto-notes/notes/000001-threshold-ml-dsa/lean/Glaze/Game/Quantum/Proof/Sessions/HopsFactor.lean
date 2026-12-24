import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # Pads become a function of the commitment -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {Γ : Setting} {U : Finset (Party Γ.ρ)}

theorem lateHost_via {Z : Type} {V : Z → Type} (typ : (z : Ora Γ) → Prog Z V z.Ans) (x : Desk Γ) (s : Late Γ) :
    (lateHost U call x s).via typ = lateHost U typ x s := by
  have read (z) : (readBy call s z).via typ = readBy typ s z := by
    rcases z with ⟨id, i, b, sd⟩ | ⟨id, i, b, sd, k⟩ | _ | _
    iterate 2
      · simp only [readBy]; cases s.under (id, b, i) sd; exacts [via_call .., rfl]
    all_goals exact via_call ..
  rcases x with z | z | a | a | ⟨i, l, ct, n⟩ | _
  iterate 2 simp only [lateHost, Common.via_map, read]
  iterate 2 rfl
  · simp only [lateHost, cell]; split_ifs
    · cases s.masks (min i l, max i l, ct, n) <;> rfl
    · rfl
  · rfl
abbrev Pairs : Site Γ × B32 → Type := fun _ => Crop Γ
/-- Commitments and pads go to the box, and contents and masks are private. -/
def toPairs : (z : Ora Γ) → Prog ((Site Γ × B32) ⊕ Cel U) (Two Pairs Cel.Ans) z.Ans
  | .padCommit id i b sd => Prod.fst <$> call (R := Two Pairs Cel.Ans) (.inl ((id, b, i), sd))
  | .cellPad id i b sd k => (·.2 k) <$> call (R := Two Pairs Cel.Ans) (.inl ((id, b, i), sd))
  | z => partOf z <$> call (R := Two Pairs Cel.Ans) (.inr (cellOf z))
def pairOff : Cel U → Cel U ⊕ Site Γ × B32 | .sown a sd => .inr (a, sd) | z => .inl z
def pairOff' : (z : Cel U) → Two Cel.Ans Pairs (pairOff z) → z.Ans
  | .sown .., y | .content _, y | .mask .., y | .veil .., y | .seed _, y | .own _, y => y
def pairOn : Mine Γ → Cel U ⊕ (Site Γ × B32) ⊕ Site Γ × Dig
  | .digest id i b sd => .inr (.inl ((id, b, i), sd)) | .pads id i b cm => .inr (.inr ((id, b, i), cm))
  | .content id tag b mu cms sums => .inl (.content (id, tag, b, mu, cms, sums)) | .mask key ct n => .inl (.mask key (ct, n))
def pairOn' : (z : Mine Γ) → Two Cel.Ans (SmallRange.Cell (Site Γ × B32) Dig fun _ : Site Γ => Block Γ (Pad 10)) (pairOn (U := U) z) → z.Ans
  | .digest .., y | .pads .., y | .content .., y | .mask .., y => y
/-- Typed calls on the private tables. If both holds, a call for a commitment reads its pads too. -/
def plainly (both : Bool) : (z : Ora Γ) → Prog (Mine Γ) Mine.Ans z.Ans
  | .padCommit id i b sd => if both then .ask (.digest id i b sd) fun y => .ask (.pads id i b y) fun _ => .ret y
      else call (R := Mine.Ans) (.digest id i b sd)
  | .cellPad id i b sd k => .ask (.digest id i b sd) fun y => .ask (.pads id i b y) fun z => .ret (z k)
  | .content id tag b mu cms sums => call (R := Mine.Ans) (.content id tag b mu cms sums)
  | .mask key ct n => call (R := Mine.Ans) (.mask key ct n)
theorem last_eq : last U = box Mine.law {} (lateHost U (plainly false)) (¬ ·.bad) := by
  unfold last box; congr 1
  · funext x s
    rcases x with z | z | _ | _ | _ | _
    iterate 2 cases z <;> rfl
    all_goals rfl
  · funext b s; congr
instance (z : Mine Γ) : Countable z.Ans := by cases z <;> infer_instance
theorem both_le (p : Prog (Desk Γ) Desk.Ans Bool) : won Mine.law (lateHost U (plainly true)) (¬ ·.bad) p {} ≤
    won Mine.law (lateHost U (plainly false)) (¬ ·.bad) p {} := (averages_won ..).le' (averages_won ..) fun g => by
  have e (b x s) : fixed g (lateHost U (plainly b) x s) = fixed (fun z => eval g (plainly false z)) (lateHost U call x s) := by
    rw [← lateHost_via, fixed_via]; intro z; cases z <;> cases b <;> rfl
  simp only [e, le_refl]
theorem factor_le (U) (D : Caller (Desk.Ans (Γ := Γ))) (v : Gains) (w : ℕ) (b : v.Bounds Desk.isAsk D) (c : Sess.Costs Desk.cost (D ()) w) :
    desk₅ U D ≤ (last U).chance D + v.factor 1 w (2 ^ 512) := by
  have one (s : Late Γ) (z) : (∃ r, readBy call s z = pure r) ∨ readBy call s z = call z := by
    rcases z with ⟨id, i, b, sd⟩ | ⟨id, i, b, sd, k⟩ | _ | _
    iterate 2
      · simp only [readBy]; cases s.under (id, b, i) sd; exacts [.inr rfl, .inl ⟨_, rfl⟩]
    all_goals exact .inr rfl
  have := factors (Site Γ × B32) (Site Γ) Dig (fun _ => Block Γ (Pad 10)) Prod.fst _ _ (2 ^ 512) false (by positivity)
    (by exact_mod_cast card_Dig.ge) <| bounds_layer (ν₀ := Cel.law (U := U)) (s := {}) (ok := (¬ ·.bad)) (h := lateHost U call) (r := toPairs)
    (a := fun _ => true) (k := fun _ => true) (by
      rintro (z | _ | _ | _ | _ | _) s hx <;> try cases hx
      rcases one s z with ⟨r, e⟩ | e
      exacts [.inl ⟨r, by rw [lateHost, e]; rfl⟩, .inr ⟨z, id, rfl, by rw [lateHost, e]; rfl⟩])
    (by rintro (_ | _ | _ | _) _ <;> exact ⟨_, _, fun _ _ => rfl, rfl⟩)
    (by
      rintro (_ | z | _ | _ | ⟨i, l, ct, n⟩ | _) s hx
      · cases hx rfl
      · rw [lateHost, Law.calls_map]
        rcases one s z with ⟨r, e⟩ | e <;> rw [e]
        exacts [trivial, calls_one _]
      · exact fun _ _ => trivial
      · trivial
      · simp only [lateHost, cell]; split_ifs
        · cases s.masks (min i l, max i l, ct, n)
          exacts [fun _ _ => trivial, trivial]
        · trivial
      · trivial)
    (by rintro (_ | _ | _ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩) c b
  rw [factoring, Bool.not_false, factoring,
    through_still (ν₁ := Cel.law) (e := pairOff) (m := pairOff') ⟨by
      rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) e <;> simp_all [pairOff], by
      rintro (_ | _ | _ | _ | _ | _) <;> exact PMF.map_id _⟩ typed (by rintro (_ | _ | _ | _) <;> rfl) trivial,
    through_still (ν₁ := Mine.law) (e := pairOn) (m := pairOn') ⟨by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> simp_all [pairOn], by
      rintro (_ | _ | _ | _) <;> exact PMF.map_id _⟩ (plainly true) (by rintro (_ | _ | _ | _) <;> rfl) trivial] at this
  simp only [lateHost_via, Gains.under, max_self, zero_add, one_mul] at this
  rw [last_eq, Moment.chance_box]
  exact this.trans (add_le_add (ENNReal.toReal_mono won_ne_top (both_le _)) le_rfl)
end Glaze.Game.Quantum.Sessions.Desks
