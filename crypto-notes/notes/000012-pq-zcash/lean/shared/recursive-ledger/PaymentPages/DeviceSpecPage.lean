import PaymentPages.PageTests
import WalletProgram.DeviceLinkLaw
/-! LawL.page for any program whose device is SingleDevice.device (DSpec): the card tie is discharged, every list is a closed term. -/
namespace LedgerRules.HushGames.OnceLinks
theorem page_spec {S : Setup} {P : Prog (net S)} (V : DSpec P) {F sp} (ti : Tie S F sp) (h : PgOk S) (O : DOk F)
    (ab : ∀ s q co pg y z r, P.dev s q co = some (pg, y) → read S pg = some (.pay z r) → P.about q = (txK S (V.ask q co).2).1) :
    Gives (fun E Y => .join [nodeC F sp Y, pageF (mix S F sp) V.occ V.ask E Y, callsK V F E Y]) (PageLaw (P := P)) :=
  page_gives ti h (fun _ q co _ _ _ _ d r => let ⟨a, u, _⟩ := V.dev d; ⟨_, a, u, (ab _ _ _ _ _ _ _ d r).trans (by cases (V.ask q co).2 <;> rfl)⟩)
    ⟨fun _ _ => calls_wf fun t => (ti.tg t).a, fun E ms _ _ s g _ _ _ _ _ dr hk e _ m _ _ c d r u mu =>
      (law_tie O (of_in E ms) g s dr hk e m c d r u mu).imp_right fun w l ml B _ => w l ml B⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.page_spec
