import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.StartSetup
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem mapM_congr' {m : Type → Type 1} [Monad m] [LawfulMonad m] {α β : Type} {l : List α} {f g : α → m β}
    (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih (fun a' ha' => h a' (by simp [ha']))]

omit X in
theorem entry_keys (H : Here G) (k : Party G → Bytes) (b : Message G) (f : MoulinMajority.Field G) :
    ({ H with keys := k } : Here G).entry b f = H.entry b f := by
  cases f <;> rfl

omit X in
theorem message_keys (H : Here G) (k : Party G → Bytes) (b : Message G) (hnt : ∀ f ∈ H.l.fields, Tagged f = false) :
    ({ H with keys := k } : Here G).message b = H.message b := by
  unfold Here.message
  congr 1
  apply mapM_congr'
  intro f hf
  have hf' := hnt f (List.mem_of_mem_filter hf)
  rw [entry_keys]
  congr 1
  funext x
  cases f <;> simp_all [Tagged]

omit X in
theorem filterAuxM_congr' {m : Type → Type 1} [Monad m] {α : Type} {l : List α} {p q : α → m Bool}
    (h : ∀ a ∈ l, p a = q a) (acc : List α) : List.filterAuxM p l acc = List.filterAuxM q l acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterAuxM]
    rw [h a (by simp)]
    congr 1
    funext b
    exact ih (fun a' ha' => h a' (by simp [ha'])) _

omit X in
theorem filterM_congr' {m : Type → Type 1} [Monad m] {α : Type} {l : List α} {p q : α → m Bool}
    (h : ∀ a ∈ l, p a = q a) : l.filterM p = l.filterM q := by
  unfold List.filterM
  rw [filterAuxM_congr' h]

omit X in
theorem spoiled_keys (H : Here G) (k : Party G → Bytes) (x : Cut G) (hnt : ∀ p ∈ x.ps, Tagged p.1.1 = false) :
    ({ H with keys := k } : Here G).spoiled x = H.spoiled x := by
  unfold Here.spoiled
  congr 1
  apply filterM_congr'
  rintro ⟨⟨f, j⟩, y⟩ hp
  have hf := hnt _ hp
  cases f <;> simp_all [Tagged]

omit X in
theorem cutAt_ps_fields {bare : Bool} {l : Link G} {c p : Bytes} {x : Cut G} (h : cutAt bare l c p = some x) :
    ∀ q ∈ x.ps, q.1.1 ∈ l.fields := by
  unfold cutAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨z1, -, z2, -, rfl⟩ := h
  intro q hq
  have hq1 := (List.of_mem_zip hq).1
  simp only [List.mem_flatMap, List.mem_map] at hq1
  obtain ⟨f, hf, j, -, hq'⟩ := hq1
  rw [← hq']
  split at hf
  · exact List.mem_of_mem_filter hf
  · exact hf

omit X in
theorem takeHead_keys (H : Here G) (k : Party G → Bytes) (c p : Bytes) (hnt : ∀ f ∈ H.l.fields, Tagged f = false) :
    (Here.takeHead c p).run ({ H with keys := k } : Here G) =
      (Here.takeHead c p).run H >>= fun q => pure (q.1, { q.2 with keys := k }) := by
  have e1 := entry_keys H k
  unfold Here.takeHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hc : cutAt H.bare H.l c p with _ | x
  · simp [lift, StateT.run_lift, halt]
  · have hps : ∀ q ∈ x.ps, Tagged q.1.1 = false := fun q hq => hnt _ (cutAt_ps_fields hc q hq)
    have e2 := spoiled_keys H k x hps
    simp only [e1, e2]
    split <;> simp only [lift, StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind] <;>
      (repeat (refine bind_congr fun _ => ?_)) <;> split <;> (try split_ifs) <;> rfl

omit X in
theorem ended_keys {β : Type} (H : Here G) (k : Party G → Bytes) (lock : Bool) :
    (Here.ended lock : Run G β).run ({ H with keys := k } : Here G) =
      (Here.ended lock : Run G β).run H >>= fun q => pure (q.1, { q.2 with keys := k }) := by
  unfold Here.ended
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> rfl

omit X in
theorem sendHead_keys (H : Here G) (k : Party G → Bytes) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool)
    (step : Step) (hnt : ∀ f ∈ (H.staged step).l.fields, Tagged f = false) :
    (Here.sendHead b echo lists spread step).run ({ H with keys := k } : Here G) =
      (Here.sendHead b echo lists spread step).run H >>= fun q => pure (q.1, { q.2 with keys := k }) := by
  have em := message_keys (H.staged step) k b hnt
  let S0 : Here G := { H.staged step with l := { (H.staged step).l with last := b }, echo := echo, lists := lists, spread := spread }
  have hS : ∀ f ∈ S0.l.fields, Tagged f = false := by simpa [S0, Link.fields] using hnt
  unfold Here.sendHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift, LawfulMonad.bind_assoc]
  have ef : ({ H with keys := k } : Here G).staged step = { H.staged step with keys := k } := rfl
  rw [ef, em]
  refine bind_congr fun m => ?_
  simp only [StateT.run_set, pure_bind]
  split
  · rfl
  · simp only [StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
    refine bind_congr fun got => ?_
    split
    · exact ended_keys S0 k _
    · rename_i common private' _
      simp only [StateT.run_map]
      have ht := takeHead_keys S0 k common private' hS
      erw [ht]
      simp [map_eq_bind_pure_comp, LawfulMonad.bind_assoc]
      rfl

omit X in
theorem linkIs_setupH_keys {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hs : s ≠ .shows) (K : Kem)
    (d : Duty G) (u u2 : MoulinMajority.Stream) (L : Line) :
    LinkIs { x with line := L } ({ setupH K d H u u2 with keys := H.keys } : Here G) s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hx
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun e => absurd e hs, h11, h12⟩

omit X in
theorem Round.keys {Y : Tables} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {H : Here G}
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    (hF : Round Y fs dt H b echo lists spread step) (hnt : ∀ f ∈ (H.staged step).l.fields, Tagged f = false)
    (k : Party G → Bytes) : Round Y fs dt ({ H with keys := k } : Here G) b echo lists spread step := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF
  refine ⟨a1, a2, fun i hi f hf hs => ?_, a4, fun i f hf hs htc => ?_, a6, a7⟩
  · have e : ({ H with keys := k } : Here G).staged step = { H.staged step with keys := k } := rfl
    rw [e, entry_keys]
    exact a3 i hi f hf hs
  · have hT := hnt f (List.mem_of_getElem? hf)
    exfalso
    cases f <;> simp only [Tagged, reduceCtorEq] at hT <;> simp [tagCount] at htc

end Refine.MoulinMajorityFull
