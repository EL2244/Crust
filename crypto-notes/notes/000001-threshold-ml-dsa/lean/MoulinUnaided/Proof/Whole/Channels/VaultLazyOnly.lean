import MoulinUnaided.Proof.Whole.Channels.VaultLazyServe
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
variable {β γ : Type}

theorem Only.map {Q : Type} {R : Q → Type} {ok : Q → Prop} {p : Common.Coin.Prog Q R β} (f : β → γ) (hp : Only ok p) : Only ok (f <$> p) :=
  hp.bind fun _ _ => trivial
end MoulinUnaided.Whole.Pairwise
