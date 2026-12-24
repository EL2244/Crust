import Model.SK.Top
/-! Ends of a play that ask the store for more than H. -/
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.SK.F E2E.SK.T
variable {K : Kem1} {α : Type} {U : Setup} {fin : Env → α → RWorld K → BP K Bool} {n : Nat}

/-- fin makes fair calls at the cost of n commands, and neither tests tags nor uses the KEM nor asks for the bytes of a key. -/
def Mild (U : Setup) (fin : Env → α → RWorld K → BP K Bool) (n : Nat) : Prop := ∀ E o s, NT (fin E o s) ∧ Budget BQ.isEnc (fin E o s) 0 ∧
  Budget BQ.isDec (fin E o s) 0 ∧ ∀ cd m md h, WInv m U h s → FB cd U m md (fun _ _ => True) (fin E o s) h 0 0 (32768 * n)
theorem mild_ret (f : Env → α → RWorld K → Bool) : Mild U (fun E o s => .ret (f E o s)) n := fun _ _ _ => ⟨trivial, trivial, trivial, fun _ _ _ _ _ => trivial⟩
theorem Mild.ite {g : Env → α → RWorld K → BP K Bool} (p : Env → α → RWorld K → Prop) (a : Mild U fin n) (b : Mild U g n) :
    Mild U (fun E o s => if p E o s then fin E o s else g E o s) n := fun E o s => by
  dsimp only
  split
  · exact a E o s
  · exact b E o s
theorem Mild.orCut (a : Mild U fin n) : Mild U (orCut fin) n := fun E o s => by
  cases o with
  | none => exact ⟨trivial, trivial, trivial, fun _ _ _ _ _ => trivial⟩
  | some x => exact a E x s
theorem winv0 {m : Prop} : WInv m U ([] : BH K) {} := ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩

attribute [local irreducible] rctrl in
theorem fb_viaW {cd m md cap E h s} (np : Nat) (named : Bool) (T : Prog (RCmd K) (RAns K) α) {qR qM qF : Nat}
    (hb : ¬ m → Budget RCmd.isRo T qR ∧ Budget RCmd.isMsg T qM ∧ Budget isFirst T qF) (w : WInv m U h s) :
    FB cd U m md (fun h r => WInv m U h r.2) (T.via (rctrl U cap E np named) s) h (255 * qF) (256 * qM) (on md qR + 32768 * qM) := by
  induction T generalizing h s qR qM qF with
  | ret x => exact w
  | ask q k ih =>
    refine (ok_ctrl np named w q).bind (fun h' r _ w' => (ih r.1 (qR := qR - q.isRo) (qM := qM - q.isMsg) (qF := qF - isFirst q)
      (fun n => ⟨(hb n).1.2 _, (hb n).2.1.2 _, (hb n).2.2.2 _⟩) w').mono fun n => ?_) fun n => ?_
    all_goals (have := (hb n).1.1; have := (hb n).2.1.1; have := (hb n).2.2.1
               cases md <;> simp only [on, if_true, if_false, Bool.false_eq_true] <;> omega)
  | coin d k ih => exact fun b x => ih b (fun n => ⟨(hb n).1 b x, (hb n).2.1 b x, (hb n).2.2 b x⟩) w
section
variable (hf : Mild U fin n) (cd : Codec) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) (A : RAdv K α)
include hf
theorem Mild.fb {m md E qR qM} (hb : ¬ m → Budget RCmd.isRo (A E) qR ∧ Budget RCmd.isMsg (A E) qM) :
    FB cd U m md (fun _ _ => True) (rprog U cap np named pr A fin E) [] (255 * qM) (256 * qM) (on md qR + 32768 * (qM + n)) :=
  (fb_viaW np named (A E) (fun z => ⟨(hb z).1, (hb z).2, budget_le (fun q => by cases q <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
    (hb z).2⟩) winv0).bind fun _ r _ w => (((hf.ite (fun _ _ s => pr s) (mild_ret fun _ _ _ => false)) E r.1 r.2).2.2.2 _ _ _ _ w).mono
      fun _ => by omega
theorem Mild.fair (nk cm : Nat) : rplay U cap np named pr A fin (boxSys K cd nk cm) ≤ rplay U cap np named pr A fin (fair cd (boxSys K cd nk cm)) :=
  E_mono _ fun _ => (hf.fb cd cap np named pr A (m := True) (md := true) (qR := 0) (qM := 0) fun z => absurd trivial z).out cm _
include cd in
theorem Mild.counts {E qR qM qA} (h1 : Budget RCmd.isRo (A E) qR) (h2 : Budget RCmd.isMsg (A E) qM) (h3 : Budget RCmd.isKeyed (A E) qA) :
    Counts (rprog U cap np named pr A fin E) qR (qM + n) qA ∧ Budget BQ.isEnc (rprog U cap np named pr A fin E) (255 * qA) :=
  have b := fun md => (hf.fb cd cap np named pr A (m := False) (md := md) fun _ => ⟨h1, h2⟩).budgets
  have e := hf.ite (fun _ _ s => pr s) (mild_ret fun _ _ _ => false) E
  ⟨⟨(b true).2.1.mono (by omega), Budget.mono (b false).2.2 (by show 0 + _ ≤ _; omega), Budget.mono (b true).2.2 (by show qR + _ ≤ _; omega),
    Budget.mono ((dec_via cd np named (A E) h3 winv0).bind (m := 0) fun r => (e r.1 r.2).2.2.1) (by show 255 * (0 + 0 + qA) + 0 ≤ _; omega)⟩,
   Budget.mono ((enc_via cd np named (A E) h3 winv0).bind (m := 0) fun r => (e r.1 r.2).2.1) (by show 255 * (0 + qA) + 0 ≤ _; omega)⟩
attribute [local irreducible] rprog in
theorem Mild.kem {qH qR qM qA} (hA : RWithin A qH qR qM qA) : let T := kemProg cd (rprog U cap np named pr A fin)
    Budget (KemQ.isEnc K.toKem) T (255 * qA) ∧ Budget (KemQ.isDec K.toKem) T (255 * qA) :=
  have b := fun E => hf.counts cd cap np named pr A (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2
  ⟨kemProg_enc cd _ fun E => (b E).2, kemProg_dec cd _ fun E => (b E).1.2.2.2⟩
end
theorem cuts_nt {T : BP K Bool} (h : NT T) : Cuts T T := by
  induction T with
  | ret b => cases b; exact .lose _ rfl; exact .win _
  | coin d k ih => exact .coin d fun b _ => ih b (h b)
  | ask q k ih => exact .ask q (not_tell h.1) fun a => ih a (h.2 a)
theorem Mild.halts (hf : Mild U fin n) (E : Env) (T : Prog (RCmd K) (RAns K) α) :
    Halts (fun x s => if Borne U s then fin E x s else .ret false) (fun o s => if Borne U s then RO.orCut fin E o s else .ret false)
      T (RO.stop RCmd.isHear T) := by
  induction T with
  | ret x => exact .ret _ _ fun s => cuts_nt (hf.ite (fun _ _ s => Borne U s) (mild_ret fun _ _ _ => false) E x s).1
  | coin d k ih => exact .coin d ih
  | ask q k ih =>
    refine .ask q (fun a c => by simp only [c]; exact ih a) fun e => ⟨none, by simp only [e]; rfl, fun s => ?_⟩
    by_cases b : Borne U s
    · exact .inl (if_pos b)
    · exact .inr fun a => (SK.All.triv _).mono fun x _ t h => by rw [if_neg fun c => b (borne_back h c)]; rfl
attribute [local irreducible] boxSys boxISys in
/-- As to_store. -/
theorem Mild.to_store {simR : SimR K} {simS : SimS K} (H2 : Hops2 K simR simS) (hf : Mild U fin n) (cd : Codec) (cap : Caps) (c : Caps2)
    (named : Bool) (hp : c.np ≤ 2 ^ 120) {δ γ : Rat} (g : K.toKem.Good δ γ) {qH qR qM qA : Nat} (A : RAdv K α) (hA : RWithin A qH qR qM qA) :
    rsucc (Borne U) cd U cap c named A fin ≤
      rplay U cap c.np named (Borne U) A fin (boxESys K cd c.nk c.cm) + storeLoss (Borne U) cd U cap c named true A fin δ γ qR (qM + n) qA := by
  have a := to_ideal_gap H2.draw H2.box cd c g (rprog U cap c.np named (Borne U) A fin) _
    (fun E => (hf.halts E (A E)).cuts U cap E c.np named {})
    (fun E => (hf.counts cd cap c.np named (Borne U) A (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2).1) (hf.fair cd cap c.np named _ A c.nk c.cm)
  have b : rplay U cap c.np named (Borne U) (fun E => RO.stop RCmd.isHear (A E)) (RO.orCut fin) (boxISys K cd c.nk c.cm true false) ≤ _ :=
    env_le (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))) fun E => H2.early cd c.nk c.cm _ _
      (hf.orCut.counts cd cap c.np named (Borne U) _ (hA.stop E).2.1 (hA.stop E).2.2.1 (hA.stop E).2.2.2).1.1
  unfold rsucc storeLoss
  rw [if_pos rfl]
  exact cut_le a Rat.le_refl (add_left_le b (H2.nocut cd U cap c.np c.nk c.cm named α A _ fin hp fun E => stops_stop (A E)))
end E2E.RO
