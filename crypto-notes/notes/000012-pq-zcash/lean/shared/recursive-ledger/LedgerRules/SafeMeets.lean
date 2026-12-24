import LedgerRules.GameMeaning
import LedgerRules.SafeNum
import LedgerRules.WitnessedChains
/-! One statement (MeetsNC) that has instances on finite words and gives both MeetsAll and Solo. -/
namespace LedgerRules
open Safe
variable {W : Type}

theorem break_of_not_nc {o : Ops W} {D : List (Safe.Call W)} (h : ¬ NC o.H (o.num 0) D) :
    Break o 1 (D.map fun a => .h a.1 a.2) := by
  refine Classical.byContradiction fun n => h ⟨fun a ha b hb e => ?_, fun a ha e => ?_⟩
  · refine Classical.byContradiction fun ne => n (.inl ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, ?_, e⟩)
    exact fun s => ne (Prod.ext s.1 s.2)
  · exact n (.inr ⟨_, List.mem_map_of_mem ha, 0, by decide, e⟩)

theorem Term.ofList_inj : ∀ {a b : List Term}, Term.ofList a = Term.ofList b → a = b
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | _ :: _, _ :: _, e => by injection e with h1 h2; rw [h1, Term.ofList_inj h2]
/-- free terms have no collision and no preimage of 0 -/
theorem nc_sym (lt) (D : List (Safe.Call Term)) : NC (symOps lt).H ((symOps lt).num 0) D :=
  ⟨fun _ _ _ _ e => by injection e with h1 h2; exact Prod.ext h1 (Term.ofList_inj h2), fun _ _ e => nomatch e⟩
theorem numInj_sym (lt) : NumInj (symOps lt) := fun _ _ _ _ e => by injection e with h; exact Int.ofNat_inj.1 h

/-- parties have distinct seeds -/
def SeedInj (E : Env W) : Prop := ∀ a ∈ E.accts, ∀ b ∈ E.accts, E.seed a.1 = E.seed b.1 → a.1 = b.1
/-- all that is asked of the words and of the environment -/
structure EnvOk (o : Ops W) (E : Env W) : Prop where
  num : NumInj o
  ord : StrictTotal o.lt
  lt : E.lt = o.lt
  pub : E.pub = fun x => o.H 0 [x]
  seed : SeedInj E
  coin : ∀ t i j, i < 2 ^ 32 → j < 2 ^ 32 → E.coin t i = E.coin t j → i = j
/-- For every word type, hash, coalition (whatever it knows) and run: no collision and no preimage of 0 among the
    listed calls, no win. -/
def MeetsNC (D : Design) (mde : Mode) (g : Game)
    (calls : (W : Type) → [DecidableEq W] → (o : Ops W) → Env W → List (Move (D W o)) → List (Safe.Call W)) : Prop :=
  ∀ (W : Type) [DecidableEq W] (o : Ops W) (E : Env W), EnvOk o E →
    ∀ ms w, run E (World.start (D W o)) ms = some w → NC o.H (o.num 0) (calls W o E ms) → win mde E w g = false
/-- Meets read with win: the same for designs without joint flows -/
def Solo (D : Design) (mde : Mode) (g : Game) : Prop := ∀ lt accts roles (ms : List (Move (D Term (symOps lt)))) w, StrictTotal lt →
    run (symEnv accts roles lt) (World.start _) ms = some w → win mde (symEnv accts roles lt) w g = false
theorem solo_iff {D : Design} {mde g} (j : ∀ lt, (D Term (symOps lt)).joint = false := by intros; rfl) : Solo D mde g ↔ Meets D mde g := by
  simp only [Solo, Meets, winJ_solo _ _ _ _ (j _)]
theorem Solo.meets {D : Design} {mde g} (h : Solo D mde g) (j : ∀ lt, (D Term (symOps lt)).joint = false := by intros; rfl) : Meets D mde g := (solo_iff j).1 h
theorem MeetsNC.all {D : Design} {mde g calls} (h : MeetsNC D mde g calls) (j : ∀ (W : Type) [DecidableEq W] (o : Ops W), (D W o).joint = false := by intros; rfl) :
    MeetsAll D mde g 0 (2 ^ 256) 1 fun W _ o E ms => (calls W o E ms).map fun a => .h a.1 a.2 := by
  intro W _ o E _ l p t s _ co n ms w r a
  refine break_of_not_nc fun c => ?_
  rw [winJ_solo _ _ _ _ (j W o), h W o E ⟨fun a b x y e => Int.ofNat_inj.1 (n a b (by omega) (by omega) (by omega) (by omega) e), t, l, p, s, co⟩ ms w r c] at a
  cases a
theorem envOk_sym {lt accts roles} (t : StrictTotal lt) : EnvOk (symOps lt) (symEnv accts roles lt) :=
  ⟨numInj_sym lt, t, rfl, rfl, fun _ _ _ _ e => by injection e, fun _ _ _ _ _ e => by injection e⟩
theorem MeetsNC.sym {D mde g calls} (h : MeetsNC D mde g calls) : Solo D mde g := fun lt _ _ ms w t r =>
  h Term (symOps lt) _ (envOk_sym t) ms w r (nc_sym lt _)
/-- Sound under NC in every reachable world gives the eight integrity games, in both modes and both classes. -/
theorem meets_integrity {D : Design}
    {calls : (W : Type) → [DecidableEq W] → (o : Ops W) → Env W → List (Move (D W o)) → List (Safe.Call W)}
    (h : ∀ (W : Type) [DecidableEq W] (o : Ops W) (E : Env W), EnvOk o E →
      ∀ ms w, run E (World.start (D W o)) ms = some w → Inv E w (ghost E ms) → NC o.H (o.num 0) (calls W o E ms) → Sound E w)
    (mde : Mode) : ∀ g ∈ integrity, MeetsNC D mde g calls :=
  fun g hg W _ o E k ms w r c => run_no_win r (fun i => h W o E k ms w r i c) g hg
theorem Pressed.party_eq [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {G p s D ss} (i : SeedInj E)
    (h : Pressed E w G p s D ss) {a} (ha : a ∈ E.accts) (e : E.seed p = E.seed a.1) : p = a.1 :=
  let ⟨b, hb, q⟩ := h.party; q ▸ i b hb a ha (q ▸ e)
end LedgerRules
