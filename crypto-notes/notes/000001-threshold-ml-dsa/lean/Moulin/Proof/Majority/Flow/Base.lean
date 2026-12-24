import Moulin.Proof.Majority.Plan
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {α β : Type} {l l' : List (Got G)} {s : Sent G} {k : Got G → Flow G α}

@[simp] theorem Flow.after_fly (s : Sent G) (k : Got G → Flow G α) (r l) : (Flow.fly s k).after (r :: l) = (k r).after l := rfl
@[simp] theorem Flow.done_bind (a : α) (f : α → Flow G β) : (Flow.done a >>= f) = f a := rfl
@[simp] theorem Flow.pure_bind' (a : α) (f : α → Flow G β) : ((pure a : Flow G α) >>= f) = f a := rfl
@[simp] theorem Flow.fail_bind (f : α → Flow G β) : (Flow.fail >>= f) = .fail := rfl
@[simp] theorem Flow.fly_bind (s : Sent G) (k : Got G → Flow G α) (f : α → Flow G β) :
    (Flow.fly s k >>= f) = .fly s fun r => k r >>= f := rfl
end Moulin.Engine.Maj
