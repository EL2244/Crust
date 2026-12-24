import MoulinUnaided.Proof.Whole.Channels.VaultPlan
open Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
open Classical Finset
variable {X X' ι α β σ σ' : Type} {V : X → Type} {Q : Type} {R : Q → Type}

theorem under_def (p : Over V α) (lift : (a : Moulin.Engine.Ask) → Prog Q R a.Reply) (h : (x : X) → σ → Prog Q R (V x × σ)) (s : σ) :
    p.under lift h s = Prod.fst <$> p.serve (fun | .base a, s => (·, s) <$> lift a | .ora x, s => h x s) s := rfl
end MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
