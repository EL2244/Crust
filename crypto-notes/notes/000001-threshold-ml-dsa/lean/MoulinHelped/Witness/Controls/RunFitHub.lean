import MoulinHelped.Witness.Controls.RunFitDefs
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def bodyOf {G : Setup} : Response G → Message G | .sent b => b | _ => {}
def common3 (first : Bool) (bs : Party G3 → Message G3) : Broadcast G3 :=
  { sum := ∑ j, (bs j).sum, list := fun j => (bs j).entry j,
    nonces := if first then fun j => .inl j.val else fun _ => .inr 0 }
def moved3 (c : Party G3) (b : Bool) (j : Party G3) : Vals :=
  if b = true ∧ j.val = 0 ∧ c.val = 3 then Pi.single 0 ((1, 0) : Twin) else 0
def priv3 (c : Party G3) (bs : Party G3 → Message G3) : Private G3 :=
  ⟨fun _ => none, fun b j => (bs j).deal b c + moved3 c b j, ∅⟩
def s0 : Party G3 := ⟨0, by decide⟩
def s1 : Party G3 := ⟨1, by decide⟩
def s2 : Party G3 := ⟨2, by decide⟩
def s3 : Party G3 := ⟨3, by decide⟩
def four (y0 y1 y2 y3 : Response G3) (j : Party G3) : Message G3 :=
  if j.val = 0 then bodyOf y0 else if j.val = 1 then bodyOf y1 else if j.val = 2 then bodyOf y2 else bodyOf y3
def round3 (first : Bool) (bs : Party G3 → Message G3) : Prog (Move G3) Move.Reply (Party G3 → Message G3) :=
  .ask (.reply 0 (common3 first bs) (priv3 s0 bs)) fun y0 => .ask (.reply 1 (common3 first bs) (priv3 s1 bs)) fun y1 =>
  .ask (.reply 2 (common3 first bs) (priv3 s2 bs)) fun y2 => .ask (.reply 3 (common3 first bs) (priv3 s3 bs)) fun y3 =>
  .ret (four y0 y1 y2 y3)
def rounds3 : ℕ → Bool → (Party G3 → Message G3) → Prog (Move G3) Move.Reply Unit
  | 0, _, _ => .ret ()
  | n + 1, first, bs => round3 first bs >>= fun bs' => rounds3 n false bs'
def A3 : Prog (Move G3) Move.Reply Unit :=
  .ask (.start s0 t3) fun y0 => .ask (.start s1 t3) fun y1 => .ask (.start s2 t3) fun y2 => .ask (.start s3 t3) fun y3 =>
  rounds3 12 true (four y0 y1 y2 y3)
def LosesA3 : Prop := worthC noFit true ρ0 (mode' ρ0 (U3 G3) true aim0 0) (pay3 G3) A3 false ≤ 2⁻¹
theorem loses_of (h : LosesA3) : Loses := ⟨A3, h⟩
end MoulinHelped.Ablation.Game.Fit
