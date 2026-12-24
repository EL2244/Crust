import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.KeyOpenHead
import Refine.MoulinMajorityFull.Proof.KeyRunOnBase
import Refine.MoulinMajorityFull.Proof.KeyRunSplit
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareJoinLine
import Refine.MoulinMajorityFull.Proof.ReshareSeam
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

def keyEarlyFlow (t : MoulinMajority.Task G) (i : Party G) : PreCommit G (PrepResult G) := do
  let (out, seen, n, r) ← Batch.batchShows t i
  t.plan.check t i seen n
  let _ ← exchange { echo := t.parties, step := .commit }
  pure (Batch.keptOf t out r)

theorem keyEarlyFlow_eq (t : MoulinMajority.Task G) (i : Party G) : keyEarlyFlow t i =
    (exchange { body := fun o => { deal := fun b => t.plan.entry t i o b } } : PreCommit G _) >>= fun _ => (do
      let (out, seen, n, r) ← Key.makeShows t i
      t.plan.check t i seen n
      let _ ← exchange { echo := t.parties, step := .commit }
      pure (Batch.keptOf t out r)) := by
  unfold keyEarlyFlow
  rw [Key.makeShows_split, flow_bind_assoc]

theorem keyEarly_open (K : Kem) (d : Duty G) (H : Here G) (hnew : H.l.task.receivers = ∅) (hk : H.l.task.slots = 0) :
    (keyEarlyRun K d).run H = (((setup K d *> Here.send K ({} : Message G) ∅ false false .other :
      Run G (Last (Broadcast G × (Party G → Vals)))) >>= fun v => match v with
      | .last _ => lift (halt .fail)
      | .done _ => earlyP (partyRole K) (keyEarlyFlow H.l.task H.l.party) >>= fun e => match e with
        | .done κ => do let keep ← pass κ 0; pure (.done keep)
        | .last _ => lift (halt .fail)) : Run G (Last OutputShares)).run H := by
  simp only [keyEarlyRun, seqRight_eq_bind, StateT.run_bind, StateT.run_get, setup_normal, LawfulMonad.bind_assoc,
    pure_bind]
  refine bind_congr fun v => ?_
  simp only [setupState]
  rw [Batch.party_eq H.l.task H.l.party hnew hk]
  simp only [early]
  rw [earlyP_bind_st]
  simp only [StateT.run_bind, LawfulMonad.bind_assoc, exchange]
  simp only [earlyP, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc, partyRole, Here.send]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r, l⟩ | m, H1⟩
  · simp only [StateT.run_bind, afterLast, keyEarlyFlow, exchange]
    simp [earlyP]
    refine bind_congr fun p => ?_
    rcases p with ⟨_ | _, _⟩ <;> rfl
  · simp [StateT.run_pure, afterLast]
    done
theorem meets_then_pure {T L α β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → α → Prop}
    {R' : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {p : Prg α} {g : α → Prg β} {l : Line}
    (hm : Meets X line kind c p l R) (hg : ∀ t L a, R t L a → ∃ b, g a = pure b ∧ R' t L b) :
    Meets X line kind c (p >>= g) l R' := by
  unfold Meets at hm ⊢
  intro hq
  have hm := hm (fun z hz => hq z (by rw [pointsAsked_prg_bind]; exact List.mem_append_left _ hz))
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at hm <;> simp only
  · exact hm
  · obtain ⟨t, L', h1, h2, h3⟩ := hm
    obtain ⟨b, hb, hR⟩ := hg t L' a h3
    rw [hb]
    exact ⟨t, L', h1, h2, hR⟩
  · exact hm

theorem meets_bind_proj {T₁ T L₁ L γ β : Type} {X : Tables} {line₁ : L₁ → Line} {line : L → Line}
    {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L₁ → γ → Prop} {R : T → L → β → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L₁)} {K : T₁ × L₁ → Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X line₁ kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (K (t, L₁)) (f a) (line₁ L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t' L', K (t, L₁) = .ok (t', L') ∧ line L' = line₁ L₁ ∧ kind t' h) :
    Meets X line kind (c₁ >>= K) (p >>= f) l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have ha := pointsAsked_prg_bind X p f l
  have h₁ := h₁ fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at h₁ ha
  · obtain ⟨t, L₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, hkind⟩
  · obtain ⟨t, L₁, hc, hl, hR⟩ := h₁
    have hm := hok t L₁ a hR
    unfold Meets at hm
    rw [hl] at hm
    rw [hc, Aeneas.Std.bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, L₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, h, hkind⟩
  · trivial

theorem meets_bare {T L β : Type} {Y : Tables} {line : L → Line} {kind : T → Halt → Prop} {c : Aeneas.Std.Result (T × L)}
    {p : Prg β} {l : Line} {R : T → L → β → Prop} (m : Meets Y line kind c p l R) (hb : link.line.Line.bare l = false) :
    Meets Y line kind c p l fun t L v => R t L v ∧ link.line.Line.bare (line L) = false :=
  meets_line m fun _ _ he => exec_not_bare_of _ he hb
end Refine.MoulinMajorityFull
