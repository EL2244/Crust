-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActAll`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActOpen
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActSmall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActWave
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepOpen
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepReply
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActFall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActLaterReply
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem ok_opening (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (j data) : Ok k g (act k (.start j data)) s σ fun _ => Inv k g :=
  ok_front ok i j data fun _ _ _ _ r rd inh => ok_rest fa ok r.inv rd inh
theorem ok_replyAct (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (t : Lat s σ) (c common private') :
    Ok k g (act k (.reply c common private')) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases e : s.links[c]? with _ | l
  exacts [ok_fail fun _ => i, ok_reply fa ok i e fun a n l' ml q => by
    have := t.2.1 l' ml l (List.mem_of_getElem? e) a q.symm; omega]
theorem Act.runs_of {p : W G Bytes} (h : Ok k g p s σ fun _ => Inv k g) (x : ¬ Excused σ) :
    Runs k g (fun (y : Option Bytes × Wires G) σ' => Inv k g y.2 σ') (p s) σ :=
  (h x).mono fun y _ r => by rcases y with ⟨_ | b, s⟩ <;> exact r.2
theorem Act.runs_idle {β : Type} {x : Vault G} {f : x.Reply → Prog (Vault G) Vault.Reply β} {P} (i : Inv k g s σ) (x0 : Idle x)
    (h : ∀ y σ', Inv k g s σ' → Runs k g P (f y) σ') (p : ∀ y, σ.2.Places σ.1.1 (sh σ) x y := by intro; trivial) : Runs k g P (.ask x f) σ :=
  ⟨fun _ => i.1.calm.1, fun y σ' d _ => h y σ' (still_idle i x0 d (p y)).inv⟩
theorem inv_step (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (t : Lat s σ) (e : ¬ Excused σ) (x : ByteMove G) (nf : ∀ h, x ≠ .fall h) :
    Runs k g (fun y σ' => Inv k g y.2 σ') (Wires.answer k x s) σ := by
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
  | reply c common private' => exact runs_of (ok_replyAct fa ok i t c common private') e
  | abort c => exact runs_of (ok_stop i c) e
  | sign c data => exact runs_of (ok_wave fa ok i c data) e
  | hedge y n => exact runs_of (ok_hedge i y n) e
  | refused c o => exact runs_of (ok_refused i c o) e
  | fall h => exact (nf h rfl).elim
theorem kept_of (fa : Facts) (sound : Sound) : Kept := sound fun G k g ok =>
  ⟨fun s σ => Inv k g s σ ∧ Lat s σ, fun _ _ => ⟨inv_init, lat_init _ _⟩, fun _ _ i => i.1.1.calm, fun x s σ i b e => by
    by_cases nf : ∀ h, x ≠ .fall h
    · exact lat_step i.1 i.2 x nf (inv_step fa ok i.1 i.2 e x nf)
    · obtain ⟨h, rfl⟩ : ∃ h, x = .fall h := by simpa using nf
      exact fall_step i.1 i.2 b h⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
