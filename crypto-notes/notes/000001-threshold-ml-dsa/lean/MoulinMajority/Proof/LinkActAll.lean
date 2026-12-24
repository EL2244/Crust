import MoulinMajority.Proof.LinkActOpen
import MoulinMajority.Proof.LinkActSmall
import MoulinMajority.Proof.LinkKeepOpen
import MoulinMajority.Proof.LinkKeepReply
noncomputable section
namespace MoulinMajority.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Keep.Act
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem ok_opening (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (j data) : Ok k g (act k (.start j data)) s σ fun _ => Inv k g :=
  ok_front ok i j data fun _ _ _ _ r rd inh => ok_rest fa ok r.inv rd inh
theorem ok_replyAct (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (c common private') :
    Ok k g (act k (.reply c common private')) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases e : s.links[c]? with _ | l
  exacts [ok_fail fun _ => i, ok_reply fa ok i e]
theorem Act.runs_of {p : W G Bytes} (h : Ok k g p s σ fun _ => Inv k g) (x : ¬ Excused σ) :
    Runs k g (fun (y : Option Bytes × Wires G) σ' => Inv k g y.2 σ') (p s) σ :=
  (h x).mono fun y _ r => by rcases y with ⟨_ | b, s⟩ <;> exact r.2
theorem Act.runs_idle {β : Type} {x : Vault G} {f : x.Reply → Prog (Vault G) Vault.Reply β} {P} (i : Inv k g s σ) (x0 : Idle x)
    (h : ∀ y σ', Inv k g s σ' → Runs k g P (f y) σ') (p : ∀ y, σ.2.Places σ.1.1 (sh σ) x y := by intro; trivial) : Runs k g P (.ask x f) σ :=
  ⟨fun _ => i.1.calm.1, fun y σ' d _ => h y σ' (still_idle i x0 d (p y)).inv⟩
theorem kept_of (fa : Facts) (sound : Sound) : Kept := sound fun G k g ok =>
  ⟨Inv k g, fun _ _ => inv_init, fun _ _ i => i.1.calm, fun x s σ i e => by
    cases x with
    | ora z => exact runs_idle i trivial fun _ _ i => i
    | fn f =>
      cases f with
      | g w y =>
        refine Runs.bind (runs_idle i trivial fun z σ' i' => ?_)
        split_ifs
        exacts [runs_idle i' trivial fun _ _ i => i, i']
      | hash y => exact runs_idle i trivial fun _ _ i => i
      | prf key w y => exact runs_idle i trivial fun _ _ i => i
    | committee ρ data => exact runs_of (ok_roster ok i ρ data) e
    | outside h ct y a b lo hi => exact runs_of (ok_outsideAct fa ok i h ct y a b lo hi) e
    | start j data => exact runs_of (ok_opening fa ok i j data) e
    | reply c common private' => exact runs_of (ok_replyAct fa ok i c common private') e
    | abort c => exact runs_of (ok_stop i c) e
    | sign c data => exact runs_of (ok_wave fa ok i c data) e
    | hedge y n => exact runs_of (ok_hedge i y n) e
    | refused c o => exact runs_of (ok_refused i c o) e⟩
end MoulinMajority.Linking.Keep
