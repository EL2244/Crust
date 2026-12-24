import Refine.Freshet.Statement.Prepare.Game
/-! # The inputs that the game answers with ideal values

Carried does not read the list of secrets: it holds as well if no guess of a secret fails a link, since marks answer the honest calls whatever the fixed
functions give. The list has its meaning from the rule on guesses. The claim here shows that the list and the hidden values cover the marks of a dealer, so
that a call on bytes meets such a mark only through a value whose guess the game notes. Prepare.Raw plays such calls as guesses (Random, Noted). -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare _root_.Freshet

/-- **Each ideal value of a dealing stands behind a noted secret.** Let party l deal, and let N hold its notes after the step. An input that a mark of the dealer
answers is one for weights, which is a point of the tables, or one that covers or lists a lot, for which no term pays, or the stream of a corrupt receiver, which the
game shows. Any other begins with a secret on the list or with a hidden value. The key of the pads of columns to each honest party is on the list too. -/
def MarksKeyed : Prop := ∀ [Lock] (Y : Setting) g T a κ l R (x : Joined) (req : Slice U8) (y : Dealt) r got (t : Notes Y) (N : Fin Y.U → Party Y → Notes Y),
  t.sid = x.session.sid → N κ l = t.after g l R got (.joined x) (.deal req) (.dealt y) r →
  let secret := secretsOf g x (bytes req.val) R
  (∀ s z, (dealerMark g T a κ l R x (bytes req.val) s z).isSome → s = "freshet/weights" ∨ s = "freshet/cover" ∨ s = "freshet/listed" ∨
    (∃ m ∈ Y.C, s = "freshet/stream" ∧ z = pair t.sid (l + 1) (m + 1) ++ secret m) ∨
    ∃ k, k <+: z ∧ (k ∈ newSecrets l (N κ l) ∨ Hidden N (fun _ _ _ _ => False) k)) ∧
  ∀ m ∉ Y.C, link Y.O t.sid (l + 1) (m + 1) (secret m) ∈ newSecrets l (N κ l)

end Refine.Freshet.Whole
