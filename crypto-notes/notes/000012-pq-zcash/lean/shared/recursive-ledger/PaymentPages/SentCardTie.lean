import PaymentPages.SentLaw
import PaymentPages.DeviceSpecPage
/-! SentLaw with the card tie discharged. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.SingleDevice
theorem sent_spec {S : Setup} {P : Prog (net S)} (V : DSpec P) {F sp} (ti : Tie S F sp) (h : PgOk S) (O : DOk F)
    (ab : ∀ s q co pg y z r, P.dev s q co = some (pg, y) → read S pg = some (.pay z r) → P.about q = (txK S (V.ask q co).2).1) :
    Gives (fun E Y => .join [nodeC F sp Y, sentF (mix S F sp) V.occ V.ask E Y, callsK V F E Y]) (SentLaw (P := P)) :=
  sent_gives ti h (fun _ q co _ _ _ _ d r => let ⟨a, u, _⟩ := V.dev d; ⟨_, a, u, (ab _ _ _ _ _ _ _ d r).trans (by cases (V.ask q co).2 <;> rfl)⟩)
    ⟨fun _ _ => calls_wf fun t => (ti.tg t).a, fun E ms _ _ sb g _ q _ _ _ h hk e _ m co _ c d rd u ec => by
      have I := of_in E ms
      obtain ⟨x, mx, ox, rfl, k1, k2, k3, bn, tx⟩ := card_tie O I g sb h m c d ec; obtain ⟨v, n, ov, rfl, -⟩ := hon_ac (V := V) O I hk; obtain ⟨-, _, _, _, b, -⟩ := read_inv rd
      rw [← (key_eq g O.pre (acS sb mx) (acS sb n) ox ov (k3.symm.trans ((Page.acct.inj (Pg.pg.inj (Option.some.inj (bn.symm.trans b)))).1.trans e))).1]; refine ⟨k2, fun l ml B _ t mt => ?_⟩
      unfold Lq.text at mt; split at mt
      · next w =>
        cases mt; rw [k1] at w; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at w
        have := (ox.many w.1.1).2.2.2; split at this
        · exact .inl ⟨rfl, ite_eq_left ‹_›⟩
        · exact (this.2 w.1.2).elim
      obtain ⟨_, -, f⟩ := V.dev d; obtain ⟨Z, eZ⟩ := Option.isSome_iff_exists.1 (f.lq l ml); rw [eZ] at mt
      obtain ⟨rfl, nz⟩ := tx Z (by revert ml; cases (V.ask q co).2 <;> rintro ⟨⟩ <;> exact eZ) _ _ t mt; exact .inr ⟨ite_eq_right nz, rfl⟩⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.sent_spec
