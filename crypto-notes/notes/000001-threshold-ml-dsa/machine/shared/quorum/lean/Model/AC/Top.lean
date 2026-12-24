import Model.AC.Cuts
import Model.AG.Upper
/-! From the real store to the ideal store, behind the clock. -/
namespace E2E.AC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AX E2E.AG
variable {K : Kem1} {α β : Type}

attribute [local irreducible] wonN rctrlA in
theorem open_le (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (pr) {A : RAdvA K α} {B : RAdvA K (Option α × β)}
    (e : ∀ E, stopA (A E) = (B E).map (·.1)) {fin : EndA K (Option α × β)} (hf : OnlyHA fin) :
    (envLaw.E fun E => advOpen K nk cm (kemProgA cd (rprogA U cap np named pr B fin E))) ≤ advOpen K nk cm (kemA cd U cap np named A) := by
  unfold kemA rprogA
  rw [advOpen_eq, wonN_coin]
  refine E_mono _ fun E => ?_
  rw [advOpen_eq, e, Prog.map, Prog.map, SC.via_bind, SK.N.bind_assoc']
  exact drop_end cd nk cm _ (fun r => by split; exact up_bud (hf ..); trivial) {} [] {}
attribute [local irreducible] rprogA boxRA boxX kemProgA in
theorem storeT (H : HopsU K) (hC : StmtCalm K) : StmtStoreT K := fun cd U cap c named C qH qR qM qA α A δ γ fin h0 hA G hp hf => by
  have hB := (hopTimed K C _ (fun E => haltC (A E)) qH qR qM qA fun E =>
    ⟨haltC_bud (hA E).1, haltC_bud (hA E).2.1, haltC_bud (hA E).2.2.1, haltC_bud (hA E).2.2.2⟩).1
  have hf' := onlyH_calm C (onlyH_cut hf)
  have n := fun E => H.count U cap c.np named (fun _ _ => True) _ _ _ E qR qM hf' (hB E).2.1 (hB E).2.2.1
  have b := fun E m => H.bud cd (rprogA U cap c.np named (fun _ _ => True) (timedA C fun E => haltC (A E)) (calmOrA C (orCutA fin)) E) m
  have one := fun E => arU (H.fair cd U cap c.np c.nk c.cm named _ _ _ _ E (onlyH_calm C hf))
    (H.names cd δ γ G c.nk c.cm _ _ _ _ (cuts_timedA C U cap c.np named A hf E) (n E).2.1 (n E).2.2.1)
    (H.box cd δ γ G c.nk c.cm _ _ _ _ ((b E _).2.1 (n E).1) ((b E _).1 (n E).2.1).2.1 ((b E _).1 (n E).2.1).1) (fairX_le ..)
    (H.early cd c.nk c.cm _ _ ((b E _).2.1 (n E).1)) Rat.le_refl
  have z := Rat.add_nonneg (δAlias_nonneg (SK.γ_nonneg G) (c.nk * c.cm) (510 * qM) (qR + 2 ^ 15 * qM))
    (δBox_nonneg (SK.γ_nonneg G) (256 * qM) (2 * (qR + 2 ^ 15 * qM)) (2 * (qR + 2 ^ 15 * qM)))
  have all := plus_const envLaw z one
  simp only [E_add, onL_eq] at all
  have e : ∀ E, stopA (clockedA C A E) = clockedA C (fun E => haltC (A E)) E := fun E => halt_eq C (A E) _
  exact add_left_le (arV all (open_le cd U cap c.np c.nk c.cm named _ e hf'))
    (Rat.le_trans (hC cd U cap c.np c.nk c.cm named C _ _ _ h0)
      (H.nocut cd U cap c.np c.nk c.cm named _ _ _ fin hp fun E => e E ▸ stops_stopA _))

end E2E.AC
