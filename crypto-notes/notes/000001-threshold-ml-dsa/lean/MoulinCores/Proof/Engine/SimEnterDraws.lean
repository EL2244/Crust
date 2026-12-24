import MoulinCores.Proof.Engine.SimEnterAfter
import MoulinCores.Proof.Engine.SimEnterWire
import MoulinCores.Proof.Engine.SimEnterValues
import MoulinCores.Proof.Late.BlindFacts

/-! # The draws at an entry that sends terms -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
namespace Enter
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f : (F.setting C C').Func} {j : p.Party} {m n : ℕ} {rid : F.Dg} {B B' : (F.setting C C').Record} {o : F.Order}
  {T : Tab (ZV F C C')} {s : F.Home C C'} {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq}
  {r : MoulinCores.Request p}

theorem coupled_trans {α β γ : Type} {R : α → β → Prop} {R' : β → γ → Prop} {R'' : α → γ → Prop} {μ : PMF α} {μ' : PMF β} {μ'' : PMF γ}
    (a : Coupled R 1 0 μ μ') (b : Coupled R' 1 0 μ' μ'') (h : ∀ x y z, R x y → R' y z → R'' x z) : Coupled R'' 1 0 μ μ'' :=
  (a.trans b).mono (fun _ _ ⟨_, u, v⟩ => h _ _ _ u v) (by simp) (by simp)
theorem coupled_map_right {α β γ : Type} {R : α → γ → Prop} {μ : PMF α} {μ' : PMF β} {g : β → γ} (a : Coupled (fun x y => R x (g y)) 1 0 μ μ') :
    Coupled R 1 0 μ (μ'.map g) := by simpa only [PMF.map_id] using Coupled.map (f := id) (g := g) a
/-- The noise and the uniform terms, attempt by attempt. -/
theorem noise_terms (ν : F.Index → PMF Pair) : Coupled (fun (a : (F.Index → Pair) × F.Values) b => ∀ i, b i = (a.1 i, a.2 (.terms i))) 1 0
    ((each F.most ν).bind fun ys => (unif F.Values).map (ys, ·)) (each F.most fun i => (ν i).bind fun z => (unif (Vec 6 Fq)).map (z, ·)) := by
  rw [← each_bind]
  refine coupled_binds _ fun ys _ => ?_
  let φ : F.Values →+ (F.Index → Vec 6 Fq) := ⟨⟨fun u i => u (.terms i), rfl⟩, fun _ _ => rfl⟩
  have onto : Surjective φ := fun d => ⟨fun | .terms a => d a | _ => 0, rfl⟩
  have a : Coupled (fun (a : (F.Index → Pair) × F.Values) b => a.1 = ys ∧ φ a.2 = b) 1 0 ((unif F.Values).map (ys, ·))
      (each F.most fun _ => unif (Vec 6 Fq)) := by
    rw [← unif_pi, ← Late.unif_map_onto φ onto]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl⟩
  refine coupled_trans a (Late.coupled_each (Rel := fun i u b => b = (ys i, u)) fun i => coupled_map_right ((Coupled.refl _).mono ?_ le_rfl le_rfl)) ?_
  · rintro _ _ rfl; rfl
  · rintro a _ b ⟨rfl, rfl⟩ h; exact h
/-- The streams under the hidden stream `a`. -/
abbrev under' (f : (F.setting C C').Func) (P : (F.setting C C').Program) (rid : F.Dg) (a : F.Sources × F.Values) : F.Streams :=
  ({ f with hid := update f.hid rid a } : (F.setting C C').Func).streams P rid
/-- The hidden stream at the entry. -/
def hiddenAt (f : (F.setting C C').Func) (rid : F.Dg) (fresh : Prop) : PMF (F.Sources × F.Values) := if fresh then unif _ else pure (f.hid rid)
theorem atTerms_eq : atTerms f (rid, B, o) = (hiddenAt f rid (Unsent B o)).map fun a => { f with hid := update f.hid rid a } := by
  unfold atTerms hiddenAt
  split_ifs
  · rfl
  · rw [show (pure (f.hid rid) : PMF _) = .pure (f.hid rid) from rfl, PMF.pure_map, update_eq_self]; rfl
theorem next_unique {z z'} (a : Next f j m z) (b : Next f j m z') : z = z' := by
  obtain ⟨rid, B, o⟩ := z; obtain ⟨rid', B', o'⟩ := z'
  obtain rfl : rid = rid' := (Stand.going.inj (a.1.symm.trans b.1)).1
  obtain rfl : B = B' := Option.some.inj (a.2.1.symm.trans b.2.1)
  obtain rfl : o = o' := Sum.inl.inj (a.2.2.1.symm.trans b.2.2.1)
  rfl
theorem next_iff : Next f j m (rid, B, o) ↔ Step f j m rid o.sends B o ∧ o.program = .attempts ∧ j ∈ p.signers o.crew :=
  ⟨fun ⟨a, b, c, d, e, g⟩ => ⟨⟨a, b, c, .sends d, g⟩, d, e⟩,
    fun ⟨h, d, e⟩ => ⟨h.stand, h.record, h.x, d, e, h.stage⟩⟩

theorem given_eq (Q : RecRel B B') (j r e) : Setting.put B.given j r (some (B.extend j r e)) = Setting.put B'.given j r (some (B'.extend j r e)) := by
  unfold Record.extend; rw [Q.given, Q.req]
/-- The record with the private value of `j`. -/
def withPriv (key : Key) (B : (F.setting C C').Record) (j : p.Party) (ys : F.Index → Pair) : (F.setting C C').Record :=
  { B with priv := update B.priv j (some fun a => image key.1.2 (ys a)) }
/-- The entry at the functionality. -/
def enterL (o : F.Order) (key : Key) (B : (F.setting C C').Record) (t : F.Streams) (j : p.Party) (e offset : F.Values) (ys : F.Index → Pair) (u : F.Values) :=
  (withPriv key B j ys).enter t (fun a => image key.1.2 (ys a)) j o.sends (B.extend j o.sends e) () offset u
/-- Terms as values of places. -/
def asTerms (d : F.Index → Vec 6 Fq) : F.Values := fun | .terms a => d a | _ => 0
/-- The entry at the copy. -/
def enterR (o : F.Order) (B : (F.setting C C').Record) (t : F.Streams) (j : p.Party) (e : F.Values) (d : F.Index → Vec 6 Fq) :=
  B.enter t 0 j o.sends (B.extend j o.sends e) () (asTerms d -
    B.shownTerms t 0 j o.sends (B.req.prog.privately j (B.req.prog.own j (B.hand t) 0) (B.extend j o.sends e) ()) 0 0) (asTerms d)
variable (C C') in
/-- The offset that the translator names. -/
def offsetOf (o : F.Order) (t : F.Streams) (offset : F.Values) (i : F.Index) : Vec 6 Fq :=
  offset (.terms i) + fun l => (o.others (C' := C') t (· ∉ C) i l : Fq) * 16⁻¹
theorem shown_copy {L} (hq : B.req.prog = o.program' L) (t e d i) (hi : Sends o j o.sends i) : shownOf B t 0 j o.sends e (asTerms d -
    B.shownTerms t 0 j o.sends (B.req.prog.privately j (B.req.prog.own j (B.hand t) 0) e ()) 0 0) (asTerms d) i = d i := by
  have e₁ : (asTerms d - B.shownTerms t 0 j o.sends (B.req.prog.privately j (B.req.prog.own j (B.hand t) 0) e ()) 0 0 : F.Values) (.terms i) =
    d i - shownOf B t 0 j o.sends e 0 0 i := rfl
  rw [shownOf_eq hq _ _ _ _ _ _ hi, e₁, shownOf_eq hq _ _ _ _ _ _ hi]
  split_ifs
  · show _ + (d i - (_ + (0 : Vec 6 Fq) + _)) + _ = d i; abel
  · rfl
theorem copy_enter (a e offset) : Copy.enter { c with func := { c.func with hid := update c.func.hid rid a } } j m rid B o e offset =
    (fun d => ((enterR o B (under' c.func B.req.prog rid a) j e d).1,
      { c with func := stepTo c.func rid a (enterR o B (under' c.func B.req.prog rid a) j e d).2 j m o.sends })) <$>
      forEach o (calls (C := C) (C' := C') (c.number o) j (fun i => F.named (o.dealt (C' := C') (under' c.func B.req.prog rid a) i none))
        (offsetOf C C' o (under' c.func B.req.prog rid a) offset)) := by rw [← bind_pure_comp]; rfl

namespace Scene
variable (H : Scene N X key s f c W V y T j m n rid B o r) (h' : Step c.func j m rid o.sends B' o) (Q : RecRel B B')
include H h' Q
/-- The true stream and the noise, against the stream of the copy and the draws of the vault. -/
theorem draws (lc : LawCores) (ev : EnterValues) :
    Coupled (fun (a : (F.Sources × F.Values) × (F.Index → Pair) × F.Values) (b : (F.Sources × F.Values) × (F.Index → Draw p)) =>
        Link C' o (under' f B.req.prog rid a.1) key.2.1 (under' c.func B.req.prog rid b.1) ∧ Drawn C f (W, V, y) n rid B o r (under' f B.req.prog rid a.1) b.2 ∧
        ∀ i, o.Has .attempts i → a.2.1 i = (b.2 i).2.1 ∧ a.2.2 (.terms i) = (b.2 i).2.2) 1 0
      ((hiddenAt f rid (Unsent B o)).bind fun a => ((noiseOf s j o).bind fun ys => (unif F.Values).map (ys, ·)).map (a, ·))
      ((hiddenAt c.func rid (Unsent B o)).bind fun a => (each F.most fun i => if i.val < r.size then
        drawOf C n j r (Unsent B o) (W, V, y) (F.named (o.dealt (C' := C') (under' c.func B.req.prog rid a) i none)) i
        else pure ((fun _ => ⟨default, 0, default⟩, 0), 0, 0)).map (a, ·)) := by
  obtain ⟨pr, cr, sz, le, jn, jc, ng, hq⟩ := H.shape
  let made (a : F.Sources × F.Values) (i : F.Index) : PMF ((p.Slot → Core p) × Dither) := if i.val < r.size ∧ Unsent B o then do
      let z ← each p.slots fun b => if r.carried i b = none then coreDraw (F.named (o.dealt (C' := C') (under' c.func B.req.prog rid a) i none))
        else pure ⟨default, 0, default⟩
      pure (z, ← unif Dither)
    else pure (fun _ => ⟨default, 0, default⟩, 0)
  let rest (i : F.Index) (z : (p.Slot → Core p) × Dither) : PMF (Draw p) := if i.val < r.size then do
      let y ← Draws.law p ((planOf C n r (W, V, y) i).split.share (V.nonces (r.nonce i)).x j)
      pure (z, y, ← unif (Vec 6 Fq))
    else pure (z, 0, 0)
  have split (a) : (each F.most fun i => if i.val < r.size then
        drawOf C n j r (Unsent B o) (W, V, y) (F.named (o.dealt (C' := C') (under' c.func B.req.prog rid a) i none)) i
        else pure ((fun _ => ⟨default, 0, default⟩, 0), 0, 0)) = (each F.most (made a)).bind fun z => each F.most fun i => rest i (z i) := by
    rw [each_bind]
    refine congrArg _ (funext fun i => ?_)
    by_cases lt : i.val < r.size
    · simp only [made, rest, drawOf, lt, true_and, if_true]
      split_ifs
      · show _ = _ >>= _; simp only [bind_assoc]
      · rfl
    · simp only [made, rest, lt, false_and, if_false]
      show _ = pure _ >>= _; rw [pure_bind]
  simp only [split, PMF.map_bind]
  have first : Coupled (fun a (b : (F.Sources × F.Values) × (F.Index → (p.Slot → Core p) × Dither)) =>
      Link C' o (under' f B.req.prog rid a) key.2.1 (under' c.func B.req.prog rid b.1) ∧ Drawn C f (W, V, y) n rid B o r (under' f B.req.prog rid a) fun i => (b.2 i, 0, 0)) 1 0
      (hiddenAt f rid (Unsent B o)) ((hiddenAt c.func rid (Unsent B o)).bind fun a => (each F.most (made a)).map (a, ·)) := by
    by_cases u : Unsent B o
    · obtain ⟨k, hk⟩ : ∃ k, f.known = some k := Option.isSome_iff_exists.1 (H.rel.sound.known _ _ H.step.record)
      have e (a) : under' f B.req.prog rid a = pick (G := F.setting C C') a (k B.req.prog rid) := by simp [under', Func.streams, hk]
      have e' (a) : under' c.func B.req.prog rid a = pick (G := F.setting C C') a (k B.req.prog rid) := by
        simp [under', Func.streams, ← show f.known = c.func.known from H.rel.twin.known, hk]
      have := lc p F C C' o key.2.1 (k B.req.prog rid) H.given.profile H.given.frame H.program
      simp only [hiddenAt, if_pos u, e, e']
      convert this.mono (fun a b z => (⟨z.1, fun _ i hi => z.2 i hi, fun n => (n u).elim⟩ : _ ∧ Drawn C f (W, V, y) n rid B o r _ fun i => (b.2 i, 0, 0)))
        le_rfl le_rfl using 1
      refine congrArg _ (funext fun a => congrArg (PMF.map _) (congrArg _ (funext fun i => ?_)))
      by_cases lt : i.val < r.size
      · simp only [made, e', lt, u, ← sz, and_self, if_true, H.new (H.has.2 lt)]
      · simp only [made, lt, ← sz, false_and, if_false]
    · simp only [hiddenAt, if_neg u]
      show Coupled _ 1 0 (PMF.pure _) ((PMF.pure _).bind _)
      rw [PMF.pure_bind]
      refine coupled_right _ fun z _ => Coupled.pure ⟨?_, fun v => (u v).elim, fun _ => ?_⟩
      · simp only [under', update_eq_self]; exact H.rel.twin.link _ _ _ H.step.record H.step.x (H.born.2 u)
      · simp only [under', update_eq_self]
  have second (z : F.Index → (p.Slot → Core p) × Dither) : Coupled
      (fun (u : (F.Index → Pair) × F.Values) (x : F.Index → Draw p) =>
        ∀ i, (x i).1 = z i ∧ (o.Has .attempts i → u.1 i = (x i).2.1 ∧ u.2 (.terms i) = (x i).2.2))
      1 0 ((noiseOf s j o).bind fun ys => (unif F.Values).map (ys, ·)) (each F.most fun i => rest i (z i)) := by
    refine coupled_trans (noise_terms _) (Late.coupled_each (Rel := fun i u x => x.1 = z i ∧ (o.Has .attempts i → u = x.2)) fun i => ?_) ?_
    · by_cases lt : i.val < r.size
      · have hi := H.has.2 lt
        have sh := (ev p F C C' X N key _ _ n o rid B r i H.given H.rel H.at' H.request hi).1 j (H.status (mem_sdiff.2 ⟨H.signer, jc⟩))
        simp only [rest, if_pos lt, if_pos hi, H.rel.names.number H.at'.1, H.request, Option.getD_some]
        rw [show s.share j _ _ = _ from sh]
        refine coupled_binds _ fun v _ => ?_
        rw [bind_pure_comp]
        exact Coupled.map ((Coupled.refl _).mono (by rintro _ _ rfl; exact ⟨rfl, fun _ => rfl⟩) le_rfl le_rfl)
      · simp only [rest, if_neg lt]
        exact Coupled.of_forall _ fun b hb a => by
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact ⟨rfl, fun hi => (lt (H.has.1 hi)).elim⟩
    · intro u b x h₁ h₂ i
      exact ⟨(h₂ i).1, fun hi => by rw [← (h₂ i).2 hi, h₁ i]; exact ⟨rfl, rfl⟩⟩
  have := coupled_seq first (Rel₂ := fun (a : (F.Sources × F.Values) × (F.Index → Pair) × F.Values) (b : (F.Sources × F.Values) × (F.Index → Draw p)) =>
        Link C' o (under' f B.req.prog rid a.1) key.2.1 (under' c.func B.req.prog rid b.1) ∧ Drawn C f (W, V, y) n rid B o r (under' f B.req.prog rid a.1) b.2 ∧
        ∀ i, o.Has .attempts i → a.2.1 i = (b.2 i).2.1 ∧ a.2.2 (.terms i) = (b.2 i).2.2)
    (f := fun a => ((noiseOf s j o).bind fun ys => (unif F.Values).map (ys, ·)).map (a, ·))
    (g := fun b => (each F.most fun i => rest i (b.2 i)).map (b.1, ·)) fun a b z => by
      have h := (second b.2).mono (Rel' := fun u x => Link C' o (under' f B.req.prog rid a) key.2.1 (under' c.func B.req.prog rid b.1) ∧
        Drawn C f (W, V, y) n rid B o r (under' f B.req.prog rid a) x ∧ ∀ i, o.Has .attempts i → u.1 i = (x i).2.1 ∧ u.2 (.terms i) = (x i).2.2)
        (fun u x e => ⟨z.1, ⟨fun v i hi => by rw [(e i).1]; exact z.2.new v i hi, z.2.old⟩, fun i => (e i).2⟩) le_rfl le_rfl
      beta_reduce
      apply Coupled.map
      exact h
  simpa only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def] using this
end Scene
end Enter

end MoulinCores.Run
