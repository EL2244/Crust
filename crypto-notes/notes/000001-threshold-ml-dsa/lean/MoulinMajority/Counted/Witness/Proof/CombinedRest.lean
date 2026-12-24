import MoulinMajority.Counted.Witness.Combined
import MoulinMajority.Counted.Witness.Proof.CheatersFail
import MoulinMajority.Counted.Witness.Proof.CheatersRest
import MoulinMajority.Counted.Witness.Proof.ForgeryRest
import MoulinMajority.Proof.Combined.MetLayer
open Cost MoulinMajority.Counted.Cheaters.Witness MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Witness MoulinMajority.Counted.Witness MoulinMajority.OnBytes
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace MoulinMajority.Counted.Combined.Witness
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit
open Cost.Data (code)
open MoulinMajority.OnBytes (Aim Question)
open MoulinMajority.Counted.Cheaters.Witness (act file act_size file_size whole_pos leaves_after leaves_via)
variable {G : Setup}

def foe (G : Setup) : Quantum G := ⟨none', fun _ => 1, fun _ => .ask (.inr (.inr Cheaters.Witness.act)) fun _ => .ret (.inr (.inl file))⟩
theorem wins : Wins := fun G k z n x hM hB => by
  refine ⟨foe G, ⟨fun _ => ⟨hM, fun _ => trivial⟩, fun _ => ⟨⟨?_, fun _ => trivial⟩, le_rfl, fun _ => file_size.trans hB⟩⟩,
    ⟨?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ c => Nat.not_succ_le_zero 0 c.1, fun level => ?_⟩
  · have : (code (.inr (.inr Cheaters.Witness.act) : Call G)).size ≤ 2 ^ 20 := act_size (G := G)
    refine (congrArg Bool.toNat (decide_eq_false fun h => h.2.elim (by omega) ?_)).le
    show ¬ 2 ^ 256 ≤ 0 + 0 + 0
    norm_num
  · show ∑ _ : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · refine whole_pos k level file fun pk => ?_
    show Leaves _ (meet k (.ask (.inr (Cheaters.Witness.act.up z)) fun _ => .ret (.inr (.inl file) : OnBytes.Aim)) (coordinator n) {})
    rw [meet_act]
    exact leaves_after (fun _ => by rfl) _
theorem slot : Slot := fun G a x h =>
  ⟨⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .layer {0}
      (fun i => .ask (Sum.inl (Call.h [i.castLE (by decide)])) fun r : Out => .ret (r 0).val) (.ret a)⟩,
    ⟨Quantum.Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, trivial⟩⟩,
    fun c => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (c.2 fun _ => []).2.1),
    ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩,
      fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩⟩,
    fun _ => ⟨fun c => Nat.not_succ_le_zero 0 c.1, fun _ _ => rfl⟩⟩
instance : Faithful (Forgery.Call G) := ⟨Forgery.Witness.call_inj⟩
theorem apart : Apart :=
  ⟨fun _ => ⟨Faithful.inj, fun | .inl u => Forgery.Witness.reply_inj u | .inr (.inl _) => Faithful.inj (α := Option Unit)
                               | .inr (.inr _) => Faithful.inj (α := Option (Question _))⟩, Cheaters.Witness.apart, Forgery.Witness.apart,
    Counted.Witness.apart⟩
theorem sites : Sites := ⟨Forgery.Witness.sites, fun _ x hx => by
  rcases x with y | _
  exacts [⟨y, rfl, rfl, fun _ _ _ h => ⟨rfl, h⟩⟩, Bool.noConfusion hx]⟩
theorem answers : Answers := fun G z x hx => by
  rcases x with y | _
  exacts [leaves_via _ (Forgery.Witness.answers G y hx), Bool.noConfusion hx]
theorem laws (k : Kit G) (D z y) (below : Bool) (j : ℕ) (t u : Shape) (hu : (lends below).out (some j) t = some u) (v : Val)
    (hv : t.Holds v) : ∀ w ∈ ((setting k D z y).law j v).support, u.Holds w := lends_laws k D y.toPrices below j t u hu v hv
theorem lent_fits : Lends := ⟨Forgery.Witness.lent_fits, fun _ k D z y => laws k D z y⟩
open MoulinMajority.Counted.Forgery.Witness (lends_none lends_hash) in
theorem sound : Sound := fun _ k D z y _ _ _ _ _ _ hv =>
  ⟨fun h => ⟨lay_sound ⟨fun t _ e => absurd ((lends_none t).symm.trans e) nofun, laws k D z y false⟩ h hv,
      lay_sound ⟨fun t _ e => absurd ((lends_none t).symm.trans e) nofun, laws k D z y false⟩ h hv⟩,
    fun h => lay_sound ⟨fun t u e x hx r _ => lends_hash t u e x hx r, laws k D z y true⟩ h hv⟩
end MoulinMajority.Counted.Combined.Witness
