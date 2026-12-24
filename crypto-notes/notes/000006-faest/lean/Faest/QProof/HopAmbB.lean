import Faest.QProof.HopAmbA
import Faest.QProof.Games
import Faest.Proof.AmbH0
import Faest.Proof.EufAux
import Faest.Proof.SimBadBody
/-! The signer of the simulated game: its queries to `H₀`, and the chance that its IV is bad. -/
namespace Faest
namespace Amb
open Prog Ctx
variable {C : Ctx}

abbrev nosel (C : Ctx) : C.Key → Bool := fun _ => false
abbrev ov0 (C : Ctx) := C.override (nosel C)
abbrev bodyS (C : Ctx) (pk : PK C.P) : C.QBody C.O := fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)
abbrev hnd (C : Ctx) (pk : PK C.P) := C.qSimOracles (ask (S := C.O)) (ov0 C) pk (bodyS C pk)
def h0q (iv : BitVec 128) : Query := ⟨.H0, toBits iv⟩

theorem tr_body (pk : PK C.P) (mu δ ch1 ch2) (l : List Query) :
    Tr (hasTag .H0) (C.qSimBody pk mu δ ch1 ch2) l fun r l' => ∀ x ∈ l', x ∈ l ∨ x = h0q r.1.iv := by
  unfold qSimBody
  simp only [bind_eq, pure_eq]
  refine tr_zero_bind (atMost_bits _ _) fun _ => tr_zero_bind (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    tr_zero_bind (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    tr_zero_bind (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    tr_zero_bind (atMost_vec0 (atMost_bits _ _) _) fun _ => tr_zero_bind (atMost_bits _ _) fun _ =>
    tr_zero_bind (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    tr_zero_bind (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    tr_zero_bind (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    tr_zero_bind (atMost_hash .H4 _ _) fun iv => (tr_bind ..).2 ?_
  have hu : Tr (hasTag .H0) (C.uhash iv) l fun _ l' => ∀ x ∈ l', x ∈ l ∨ x = h0q iv := by
    unfold uhash; split
    · exact fun x hx => .inl hx
    · intro r x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr rfl
      · exact .inl hx
  refine hu.mono fun uh l' h => tr_zero_bind ((atMost_reconstruct ..).mono (by simp [costRec, tg])) fun rc =>
    tr_zero_bind ((atMost_mapList (n := 0) fun _ _ => atMost_hash .H5 _ _).mono (by simp)) fun _ => h

theorem qrun0 {α : Type} {t : Tag} {p : Prog C.O α} (hp : AtMost (S := C.O) (hasTag t) p 0) (st) :
    AtMost (S := C.O) (hasTag t) (C.qrun (ask (S := C.O)) (ov0 C) st p) 0 :=
  atMost_qrun (P := hasTag t) atMost_ask_tag hp st

theorem ev_qrun {α : Type} (H : Fn C.P.M) (st : QSt C) (p : Prog C.O α) (f) :
    (C.qrun (ask (S := C.O)) (ov0 C) st p).ev H f = p.ev (ovr (C.override (nosel C) st) H) f := by
  unfold qrun
  exact ev_lift H _ (fun q => by unfold ov0; cases C.override (nosel C) st q <;> rfl) p f

theorem tr_qrun {α : Type} {z} (st : QSt C) {p : Prog C.O α} {l} {Q : α → List Query → Prop} (h : Tr z p l Q) :
    Tr z (C.qrun (ask (S := C.O)) (ov0 C) st p) l fun a l1 => ∃ l2, (∀ x ∈ l1, x ∈ l2) ∧ Q a l2 := by
  unfold qrun
  exact tr_lift (C.override (nosel C) st) (fun q => by unfold ov0; cases C.override (nosel C) st q <;> rfl) h fun _ h => h

theorem tr_sign (pk : PK C.P) (msg) (st : QSt C) (l : List Query) :
    Tr (hasTag .H0) (C.qSign (ask (S := C.O)) (ov0 C) pk (bodyS C pk) msg st) l fun r l' =>
      ∃ rc, r.2.recs = rc :: st.recs ∧ ∀ x ∈ l', x ∈ l ∨ x = h0q rc.masks.iv := by
  unfold qSign
  simp only [bind_eq, pure_eq, pure_bind']
  refine tr_zero_bind (qrun0 (atMost_hash .H20 _ _) st) fun mu => tr_zero_bind (atMost_bits _ _) fun _ =>
    tr_zero_bind (atMost_bits _ _) fun _ => tr_zero_bind (atMost_sampleUntil _) fun _ => (tr_bind ..).2 ?_
  refine (tr_qrun st (tr_body pk mu _ _ _ l)).mono ?_
  rintro r l1 ⟨l2, h1, h2⟩
  exact ⟨_, rfl, fun x hx => h2 x (h1 x hx)⟩

/-- No point of `H₄`, `H₀` or `H₂₀` is programmed. -/
def No4 (st : QSt C) : Prop := ∀ e ∈ st.prog, e.1.tag ≠ .H4 ∧ e.1.tag ≠ .H0 ∧ e.1.tag ≠ .H20

theorem ovr_tag {st : QSt C} (h : No4 st) (H : Fn C.P.M) {t : Tag} (ht : t = .H4 ∨ t = .H0 ∨ t = .H20) (inp) :
    ovr (C.override (nosel C) st) H ⟨t, inp⟩ = H ⟨t, inp⟩ := by
  have : st.prog.lookup (⟨t, inp⟩ : Query) = none := by
    cases e : st.prog.lookup (⟨t, inp⟩ : Query) with
    | none => rfl
    | some a =>
      have := h _ (mem_of_lookup e)
      rcases ht with rfl | rfl | rfl <;> simp at this
  rcases ht with rfl | rfl | rfl <;> simp [ovr, override, this]

theorem ovr_h4 {st : QSt C} (h : No4 st) (H : Fn C.P.M) (inp) :
    ovr (C.override (nosel C) st) H ⟨.H4, inp⟩ = H ⟨.H4, inp⟩ := ovr_tag h H (.inl rfl) inp

theorem all_true {S : Sig} {α β : Type} {p : Prog S α} {f : α → Prog S β} {Q : β → Prop}
    (h : ∀ a, All Q (f a)) : All Q (p.bind f) := all_bind.2 (all_of_forall h _)

theorem no4_step (pk : PK C.P) (q) (st : QSt C) (h : No4 st) : All (fun r => No4 r.2) (hnd C pk q st) := by
  cases q with
  | ro q => exact all_true fun _ => h
  | sign msg =>
    show All _ (C.qSign _ _ _ _ _ _)
    unfold qSign
    simp only [bind_eq, pure_eq]
    refine all_true fun _ => all_true fun _ => all_true fun _ => all_true fun _ => all_true fun _ =>
      all_true fun _ => ?_
    intro e he
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | rfl | ⟨x, -, rfl⟩ | he
    · simp
    · simp
    · simp
    · exact h e he

theorem ev_body (H : Fn C.P.M) (pk : PK C.P) (mu δ ch1 ch2) (g : BitVec 128 → Rat) :
    (C.qSimBody pk mu δ ch1 ch2).ev H (fun r => g r.1.iv)
      ≤ avg fun p : BitVec 128 => g ((H ⟨.H4, C.zH4 p mu⟩).setWidth 128) := by
  unfold qSimBody
  simp only [bind_eq, pure_eq, ev_bind]
  rw [ev_bits]
  refine avg_mono fun p => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ =>
    ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ?_
  exact ev_le H (C.uhash _) fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => Rat.le_refl

def BadIv (H : Fn C.P.M) (iv : BitVec 128) : Prop := C.BadU iv (H (h0q iv))
noncomputable def Phi (H : Fn C.P.M) (st : QSt C) : Rat := ind (∃ r ∈ st.recs, BadIv H r.masks.iv)
noncomputable def rho (H : Fn C.P.M) : Rat :=
  lsum (Enum.elems : List (BitVec 128)) fun v => ind (BadIv H v) * (C.P.lam / 2 ^ 128)
abbrev FatH (H : Fn C.P.M) : Prop := SimBad.Fat (C := C) fun x => H (SimBad.enc4 C x)

theorem lam_nn : (0 : Rat) ≤ C.P.lam / 2 ^ 128 := by
  have := div_le_div_right' (c := 2 ^ 128) (by grind) (Rat.natCast_nonneg (a := C.P.lam))
  simpa [Rat.div_def] using this

theorem rho_nn (H : Fn C.P.M) : 0 ≤ rho H := lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) lam_nn

theorem avg_badIv {H : Fn C.P.M} (hf : ¬ FatH H) (mu : C.Mu) :
    avg (fun p : BitVec 128 => ind (BadIv H ((H ⟨.H4, C.zH4 p mu⟩).setWidth 128))) ≤ rho H := by
  refine Rat.le_trans (avg_mono (g := fun p => lsum (Enum.elems : List (BitVec 128)) fun v =>
    ind (BadIv H v) * ind (¬ FatH H ∧ (H (SimBad.enc4 C (p, mu))).setWidth 128 = v)) fun p => ?_) ?_
  · refine ind_le_of (lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun hb => ?_
    refine Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (Enum.complete ((H ⟨.H4, C.zH4 p mu⟩).setWidth 128)))
    rw [ind_true hb, ind_true ⟨hf, rfl⟩]; grind
  · rw [avg_lsum]
    refine lsum_mono fun v _ => ?_
    rw [avg_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (SimBad.avg_iv (fun x => H (SimBad.enc4 C x)) mu v) (ind_nonneg _)

theorem phi_step {H : Fn C.P.M} (hf : ¬ FatH H) (pk : PK C.P) (q) (st : QSt C) (h : No4 st) :
    (hnd C pk q st).ev H (fun r => Phi H r.2) ≤ Phi H st + if WQ.isSign q then rho H else 0 := by
  cases q with
  | ro q =>
    refine Rat.le_trans ?_ (show Phi H st ≤ _ by simp [WQ.isSign])
    exact (ev_bind ..) ▸ ev_le _ _ fun _ => Rat.le_refl
  | sign msg =>
    have e : hnd C pk (.sign msg) st = C.qSign (ask (S := C.O)) (ov0 C) pk (bodyS C pk) msg st := rfl
    rw [e, ite_eq_left (show WQ.isSign (.sign msg) = true from rfl)]
    unfold qSign
    generalize 2 ^ 32 = N
    simp only [bind_eq, pure_eq, pure_bind']
    rw [ev_bind]; refine ev_le _ _ fun mu => ?_
    rw [ev_bind]; refine ev_le _ _ fun _ => ?_
    rw [ev_bind]; refine ev_le _ _ fun _ => ?_
    rw [ev_bind]; refine ev_le _ _ fun _ => ?_
    rw [ev_bind]
    refine Rat.le_trans (ev_mono _ _ (g := fun r => Phi H st + ind (BadIv H r.1.iv)) fun r => ?_) ?_
    · refine Rat.le_trans (ind_mono (q := (∃ r ∈ st.recs, BadIv H r.masks.iv) ∨ BadIv H r.1.iv) ?_) (ind_or_le ..)
      rintro ⟨x, hx, hb⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr hb
      · exact .inl ⟨x, hx, hb⟩
    · refine Rat.le_trans (le_of_eq' (ev_qrun H st _ _)) ?_
      refine Rat.le_trans (ev_body _ pk mu _ _ _ fun iv => Phi H st + ind (BadIv H iv)) ?_
      simp only [ovr_h4 h, avg_add, avg_const]
      have := avg_badIv hf mu; grind
  where le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

/-- The forger's run against the simulator. -/
abbrev sim {d : Nat} {α : Type} (B : QProg C.WSig C.P.M d α) (pk : PK C.P) := B.simulate (hnd C pk) (C.override (nosel C)) {}

theorem signer_bad {d : Nat} {α : Type} {A : QProg C.WSig C.P.M d α} {q qs} (hA : C.QBnd A q qs) (pk) (H : Fn C.P.M) :
    (sim A pk).runK H (qinit _) (fun r χ => Phi H r.2 * qnorm χ) ≤ ind (FatH H) + qs * rho H := by
  have r0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := qs)) (rho_nn H)
  have i1 := qnorm_init (d := d)
  have i0 := qnorm_nn (qinit d)
  by_cases hf : FatH H
  · rw [ind_true hf]
    refine Rat.le_trans (runK_mono H _ _ (K' := fun r χ => (fun _ => 1) r.2 * qnorm χ) fun r χ =>
      Rat.mul_le_mul_of_nonneg_right (ind_le_one _) (qnorm_nn _)) ?_
    have := runK_potential H (h := hnd C pk) (ov := C.override (nosel C)) (p := fun _ => false)
      (I := fun _ => True) (Φ := fun _ => 1) (ρ := 0) Rat.le_refl (fun _ => by decide)
      (fun _ _ _ => all_of_forall (fun _ => trivial) _) (fun _ _ _ => ev_le _ _ fun _ => by simp)
      A (QProg.atMost_false _ 0) {} trivial (qinit _)
    refine Rat.le_trans this ?_
    simp; grind
  · have := runK_potential H (h := hnd C pk) (ov := C.override (nosel C)) (Φ := Phi H) (rho_nn H)
      (fun _ => ind_nonneg _) (no4_step pk) (phi_step hf pk) A hA.2 {} (fun _ h => absurd h List.not_mem_nil) (qinit _)
    refine Rat.le_trans this ?_
    have e : Phi H ({} : QSt C) = 0 := ind_false (by simp)
    rw [e, ind_false hf]
    have := Rat.mul_le_mul_of_nonneg_left i1 r0
    grind

theorem E0_signer (hC : C.OK) (hem : C.P.em = false) {L : List Query} (qs : Nat)
    (h4 : ∀ x, SimBad.enc4 C x ∈ L) (h0 : ∀ v, h0q v ∈ L) :
    E0 L (fun H : Fn C.P.M => ind (FatH H) + qs * rho H)
      ≤ C.qEpsK + qs * C.P.lam * ((C.P.tau : Rat) / 2 ^ (C.P.lam + 1)) := by
  unfold E0
  rw [Es_add, Es_mul_left, Es_enc SimBad.enc4_inj h4 fun G => ind (SimBad.Fat G)]
  have h1 := SimBad.avg_fat hC.params
  have h2 : Es L (fun H : Fn C.P.M => rho H) (fun _ => 0)
      ≤ C.P.lam * ((C.P.tau : Rat) / 2 ^ (C.P.lam + 1)) := by
    unfold rho
    rw [Es_lsum]
    refine Rat.le_trans (lsum_le_length_mul
      (c := (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) * (C.P.lam / 2 ^ 128)) fun v _ => ?_) ?_
    · rw [Es_mul_right]
      refine Rat.mul_le_mul_of_nonneg_right ?_ lam_nn
      have := Es_read (h0 v) (fun a (_ : Fn C.P.M) => ind (C.BadU v a)) fun _ => 0
      simp only [Es_const] at this
      exact this ▸ badU_avg hC hem v
    · have : (Enum.elems : List (BitVec 128)).length = 2 ^ 128 := card_bitVec 128
      rw [this]
      generalize (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) = p
      simp; grind
  have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := qs))
  unfold qEpsK
  rw [Rat.mul_assoc]
  exact Rat.le_trans (Rat.add_le_add_right.2 h1) (Rat.add_le_add_left.2 this)

end Amb
end Faest
