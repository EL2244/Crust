import Ml87.Nilas.Proof.UBase
import Ml87.Nilas.Proof.Runs
-- A copy of `Nilas.Proof.UFrame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What a move of the layer keeps: the keys, the corrupt parties, the party and rank of each run, and the group -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- The party and the rank of run `ℓ`. -/
def who (g : State P I) (ℓ : ℕ) : Option (ℕ × ℕ) := (g.runs ℓ).map fun r => (r.p, rank r.L r.i)
/-- No run was made. -/
structure Still (g g' : State P I) : Prop where
  (keys : g'.keys = g.keys) (corrupt : ∀ p ∈ g.corrupt, p ∈ g'.corrupt) (next : g.next ≤ g'.next) (who : ∀ ℓ, who g' ℓ = who g ℓ)
theorem Still.refl (g : State P I) : Still g g := ⟨rfl, fun _ h => h, le_rfl, fun _ => rfl⟩
theorem Still.trans {g g' g'' : State P I} (h : Still g g') (h' : Still g' g'') : Still g g'' :=
  ⟨h'.keys.trans h.keys, fun p m => h'.corrupt p (h.corrupt p m), h.next.trans h'.next, fun ℓ => (h'.who ℓ).trans (h.who ℓ)⟩
theorem Still.put {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (p : r'.p = r.p) (i : r'.i = r.i) (L : r'.L = r.L) (log) :
    Still g { g with runs := update g.runs ℓ (some r'), log := log } := by
  refine ⟨rfl, fun _ h => h, le_rfl, fun m => ?_⟩
  by_cases c : m = ℓ
  · subst c; simp only [Nilas.U.who, update_self, e, Option.map_some, p, i, L]
  · simp only [Nilas.U.who, update_of_ne c]
/-- A move other than an Offer leaves the count of runs too. -/
def Calm (g g' : State P I) : Prop := Still g g' ∧ g'.next = g.next
theorem Calm.refl (g : State P I) : Calm g g := ⟨.refl g, rfl⟩
theorem Calm.trans {g g' g'' : State P I} (h : Calm g g') (h' : Calm g' g'') : Calm g g'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem calm_onRun {α : Type} (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (Keeps P r) (f r)) : Leaves (fun y => Calm g y.2) (onRun P I ℓ g f) :=
  (leaves_onRun ℓ g h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact .refl g
    · rw [e']; exact ⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩
theorem calm_fold {Q : Type} {R : Q → Type} (l : List ℕ) {f : Held P I → ℕ → Prog Q R (Held P I)}
    (hf : ∀ s k, Leaves (fun y => Calm s.2 y.2) (f s k)) (s : Held P I) : Leaves (fun y => Calm s.2 y.2) (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact Calm.refl _
  | cons k l ih => exact Leaves.bind (hf s k) fun y hy => (ih y).mono fun z hz => hy.trans hz
theorem calm_showRun (s : Held P I) (ℓ : ℕ) : Leaves (fun y => Calm s.2 y.2) (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · exact Calm.refl _
  next r e =>
  split
  · exact Leaves.map _ (leaves_seq _ fun _ => ⟨.put e (by exact rfl) (by exact rfl) (by exact rfl) _, rfl⟩)
  · refine calm_fold _ (fun s k => ?_) s
    split
    next r e =>
      split
      · split_ifs
        · exact Calm.refl _
        · exact Leaves.map _ (leaves_seq _ fun _ => ⟨.put e (by exact rfl) (by exact rfl) (by exact rfl) _, rfl⟩)
      · exact Calm.refl _
    · exact Calm.refl _
def Move.isOffer' : Move P I → Prop | .offer .. => True | _ => False
theorem calm_boxHost (x : Move P I) (hx : ¬ Move.isOffer' x) (s : Held P I) :
    Leaves (fun y => Calm s.2 y.2.2 ∧ ∀ p, x = .corrupt p → (s.2.keys[p]?).isSome → p ∈ y.2.2.corrupt) (boxHost P I U x s) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨.refl _, nofun⟩) _)
  | offer p L i => exact (hx trivial).elim
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact ⟨.refl _, nofun⟩
      · refine Leaves.bind (leaves_via (keeps_open S ds salt sum terms r) _) fun y k => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => ⟨⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩, nofun⟩)
        · exact ⟨⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩, nofun⟩
    · exact ⟨.refl _, nofun⟩
  | commit ℓ =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => ⟨.refl _, nofun⟩) fun _ => ?_
      split
      · refine leaves_ite (fun _ => leaves_seq _ fun c => ?_) fun _ => ⟨.refl _, nofun⟩
        split
        · exact ⟨⟨.put e (by exact rfl) (by exact rfl) (by exact rfl) _, rfl⟩, nofun⟩
        · exact ⟨.refl _, nofun⟩
      · exact ⟨.refl _, nofun⟩
    · exact ⟨.refl _, nofun⟩
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact ⟨.refl _, nofun⟩
      · refine Leaves.bind (leaves_via (keeps_reveal n salt ds sum ctx M r) _) fun y k => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => ⟨⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩, nofun⟩)
        · exact ⟨⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩, nofun⟩
    · exact ⟨.refl _, nofun⟩
  | finish ℓ ops =>
    refine leaves_via (Leaves.map _ (leaves_via ?_ _)) _
    refine Leaves.bind (calm_onRun ℓ s.2 fun r => (keeps_finish ops r).mono fun _ h => h.1) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => ⟨hy, nofun⟩
    · exact ⟨hy, nofun⟩
  | answer ℓ n ops =>
    exact leaves_via (Leaves.map _ (leaves_via ((calm_onRun ℓ s.2 (keeps_answer n ops)).mono fun _ h => ⟨h, nofun⟩) _)) _
  | other p ctx M =>
    refine leaves_via (Leaves.map _ (leaves_via ?_ _)) _
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => ⟨.refl _, nofun⟩) _)) fun _ => ⟨.refl _, nofun⟩
    · exact ⟨.refl _, nofun⟩
  | corrupt p =>
    simp only [boxHost]
    refine Leaves.bind (calm_fold _ calm_showRun s) fun t ht => leaves_via (Leaves.map _ (leaves_via ?_ _)) _
    simp only [Nilas.host]
    split
    · exact ⟨ht.trans ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, le_rfl, fun _ => rfl⟩, rfl⟩,
        fun q e _ => by cases e; exact List.mem_cons_self⟩
    next e => exact ⟨ht, fun q c k => by cases c; rw [← ht.1.keys, e] at k; cases k⟩
/-- An Offer that passes makes the next run, for a party with a key that is not corrupt. -/
structure Made (p : ℕ) (L : Committee I.PK) (i : ℕ) (g g' : State P I) : Prop where
  (keys : g'.keys = g.keys) (corrupt : g'.corrupt = g.corrupt) (next : g'.next = g.next + 1)
  (who : ∀ ℓ, who g' ℓ = if ℓ = g.next then some (p, rank L i) else who g ℓ) (sound : p ∉ g.corrupt) (key : (g.keys[p]?).isSome)
  (ok : L.Ok ∧ (L.key i).isSome)
theorem made_boxHost (p L i) (s : Held P I) : Leaves (fun y => if y.1.isOk then Made p L i s.2 y.2.2 else
    Still s.2 y.2.2 ∧ (y.2.2.next = s.2.next ∨ y.2.2.next = s.2.next + 1)) (boxHost P I U (.offer p L i) s) := by
  simp only [boxHost]
  split
  next k e =>
    refine leaves_ite (fun c => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) fun _ => ⟨.refl _, .inl rfl⟩
    split
    · refine ⟨rfl, rfl, rfl, fun ℓ => ?_, c.1, by rw [e]; rfl, c.2.1, by rw [c.2.2.2]; rfl⟩
      split_ifs with h
      · subst h; simp only [Nilas.U.who, update_self, Option.map_some]
      · simp only [Nilas.U.who, update_of_ne h]
    · exact ⟨⟨rfl, fun _ h => h, Nat.le_succ _, fun _ => rfl⟩, .inr rfl⟩
  · exact ⟨.refl _, .inl rfl⟩

/-! ## The desk -/
theorem raise_s (d : Desk P I U) (c f) : (d.raise c f).s = d.s := by unfold Desk.raise; split_ifs <;> rfl
theorem raise_grp (d : Desk P I U) (c f) : (d.raise c f).grp = d.grp := by unfold Desk.raise; split_ifs <;> rfl
theorem raise_flag (d : Desk P I U) (c f) (h : d.flag ≠ .fair) : (d.raise c f).flag = d.flag := by
  rw [Desk.raise, if_neg fun e => h e.1]
/-- The group stays, and so does a flag that was raised. -/
def Holds (d d' : Desk P I U) : Prop := d'.grp = d.grp ∧ (d.flag ≠ .fair → d'.flag = d.flag)
theorem Holds.raise {d d' : Desk P I U} (h : Holds d d') (c f) : Holds d (d'.raise c f) :=
  ⟨(raise_grp ..).trans h.1, fun e => (raise_flag _ _ _ (h.2 e ▸ e)).trans (h.2 e)⟩
theorem holds_after (d : Desk P I U) (s b) : Holds d (d.after s b) ∧ (d.after s b).s = s :=
  ⟨Holds.raise (d' := { d with s := s, b := b }) ⟨rfl, fun _ => rfl⟩ _ _, raise_s ..⟩
theorem Holds.record {d d' : Desk P I U} (h : Holds d d') (c ℓ n k) : Holds d (d'.record c ℓ n k) ∧ (d'.record c ℓ n k).s = d'.s :=
  ⟨by unfold Desk.record; exact Holds.raise (by exact h) _ _, raise_s ..⟩
theorem leaves_boxed {α : Type} {X : α → Prop} {p : Steps.Boxed P I U α} (h : Leaves X p) (J b) :
    Leaves (fun y => X y.1) (boxed P I U J p b) := leaves_out h _ _
theorem leaves_plain {x : Move P I} {X : x.Reply → State P I → Prop} {d : Desk P I U} (J)
    (h : Leaves (fun y => X y.1 y.2.2) (boxHost P I U x d.s)) :
    Leaves (fun y => X y.1 y.2.s.2 ∧ Holds d y.2) (plain P I J x d) :=
  Leaves.map _ ((leaves_boxed h J d.b).mono fun _ hy => ⟨(holds_after ..).2.symm ▸ hy, (holds_after ..).1⟩)
theorem calm_openTarget {d : Desk P I U} {ℓ r} (e : d.s.2.runs ℓ = some r) (S ds salt sum terms) :
    Leaves (fun y => Calm d.s.2 y.2.s.2 ∧ Holds d y.2) (openTarget P I ℓ S ds salt sum terms r d) := by
  refine Leaves.bind (leaves_boxed (leaves_via (keeps_open S ds salt sum terms r) _) _ _) fun y k => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => leaves_seq _ fun z => leaves_pure ⟨?_, ?_⟩
    · rw [(holds_after ..).2]; exact ⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩
    · exact (holds_after { d with keys := update d.keys ℓ t } ..).1
  · refine leaves_pure ⟨?_, (holds_after ..).1⟩
    rw [(holds_after ..).2]; exact ⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩
theorem calm_revealTarget {d : Desk P I U} {ℓ r} (e : d.s.2.runs ℓ = some r) (n salt ds sum ctx M) :
    Leaves (fun y => Calm d.s.2 y.2.s.2 ∧ Holds d y.2) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  refine Leaves.bind (leaves_boxed (leaves_via (keeps_reveal n salt ds sum ctx M r) _) _ _) fun y k => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => leaves_seq _ fun z => leaves_pure ⟨?_, ?_⟩
    · rw [raise_s, (holds_after ..).2]; exact ⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩
    · exact (holds_after ..).1.raise _ _
  · refine leaves_pure ⟨?_, (holds_after ..).1⟩
    rw [(holds_after ..).2]; exact ⟨.put e (by exact k.1.p) (by exact k.1.i) (by exact k.1.L) _, rfl⟩
/-- A move other than an Offer. -/
theorem calm_host (J pick start) (x : Move P I) (hx : ¬ Move.isOffer' x) (d : Desk P I U) :
    Leaves (fun y => Calm d.s.2 y.2.s.2 ∧ Holds d y.2) (host P I J pick start x d) := by
  have pl (J) : Leaves (fun y => Calm d.s.2 y.2.s.2 ∧ Holds d y.2) (plain P I J x d) :=
    leaves_plain (X := fun _ g => Calm d.s.2 g) J ((calm_boxHost x hx d.s).mono fun _ h => h.1)
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨.refl _, rfl, fun _ => rfl⟩) _)
  | offer p L i => exact (hx trivial).elim
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    next r e => exact leaves_ite (fun _ => calm_openTarget e ..) fun _ => pl J
    · exact pl J
  | commit ℓ => exact pl _
  | finish ℓ ops => exact Leaves.map _ ((pl J).mono fun y h => ⟨(raise_s ..).symm ▸ h.1, h.2.raise _ _⟩)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map _ (Leaves.mono (leaves_ite (fun _ => calm_revealTarget e ..) fun _ => pl J) fun y h => ?_)
      dsimp only
      split_ifs
      · exact ⟨(h.2.record ..).2.symm ▸ h.1, (h.2.record ..).1⟩
      · exact h
    · exact pl J
  | answer ℓ n ops => exact Leaves.bind (pl J) fun y h => leaves_ite (fun _ => leaves_seq _ fun _ => h) fun _ => h
  | corrupt p => exact Leaves.map _ ((pl J).mono fun y h => ⟨(raise_s ..).symm ▸ h.1, h.2.raise _ _⟩)
  | other p ctx M => exact pl J
/-- An Offer. -/
theorem made_host (J pick start p L i) (d : Desk P I U) : Leaves (fun y => (d.flag ≠ .fair → y.2.flag = d.flag) ∧
    if y.1.isOk then Made p L i d.s.2 y.2.s.2 ∧ y.2.grp = if d.grp = none ∧ d.s.2.next = pick then some (p, rank L i) else d.grp
    else Still d.s.2 y.2.s.2 ∧ (y.2.s.2.next = d.s.2.next ∨ y.2.s.2.next = d.s.2.next + 1) ∧ y.2.grp = d.grp)
    (host P I J pick start (.offer p L i) d) := by
  refine Leaves.map _ ((leaves_plain (x := .offer p L i) (X := fun r g => if r.isOk then Made p L i d.s.2 g else
    Still d.s.2 g ∧ (g.next = d.s.2.next ∨ g.next = d.s.2.next + 1)) _ (made_boxHost p L i d.s)).mono fun y h => ?_)
  obtain ⟨h, k⟩ := h
  dsimp only
  by_cases c : y.1.isOk
  · simp only [if_pos c] at h ⊢; exact ⟨k.2, h, trivial⟩
  · simp only [if_neg c] at h ⊢; exact ⟨k.2, h.1, h.2, k.1⟩
end Nilas.U
