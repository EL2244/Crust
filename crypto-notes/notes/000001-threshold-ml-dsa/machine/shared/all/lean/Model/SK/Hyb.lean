import Model.SK.CcaOf
import Model.SK.Plant
import Model.Skel.FSMain
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace E2E.QK
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem}
abbrev KK (K : Kem) := K.EK × K.DK
abbrev Law (K : Kem) := Nat → Nat → K.EK → Dist (K.CT × Ky × Bool)

def who : KemQ K → Party | .ek p => p | .enc p => p | .dec p _ => p
noncomputable def act (cm : Nat) (ov : Nat → KK K → KK K) (law : Law K) (ban : Nat → K.CT → Bool) (s : HSt K) (y : KK K) :
    KemQ K → Dist (KemA K × HSt K)
  | .ek p => .pure (.ek (ov (s.idx p) y).1, s)
  | .enc p => if cm ≤ s.cnt p then .zero else
      (law (s.idx p) (s.cnt p) (ov (s.idx p) y).1).map fun r => (.ct r.1 r.2.1, s.sent p r)
  | .dec p c => match s.find p c with
      | some e => .pure (.key e.2.2, s)
      | none => if ban (s.idx p) c then .zero else .pure (.key (K.dec (ov (s.idx p) y).2 c), s)
noncomputable def hstep (nk cm : Nat) (src : Nat → Dist (KK K)) (ov : Nat → KK K → KK K) (law : Law K)
    (ban : Nat → K.CT → Bool) : Step (HSt K) (KemQ K) (KemA K) :=
  fun s q => (ensure nk src s (who q)).bind fun y => act cm ov law ban y.1 y.2 q
noncomputable def lawM (m : Nat → Nat → Bool) : Law K := fun v c e => encM (m v c) e
def ovx (u : Nat) (x : KK K) : Nat → KK K → KK K := fun v y => if v = u then x else y
noncomputable def val (T : Prog (KemQ K) (KemA K) Bool) (st : Step (HSt K) (KemQ K) (KemA K)) : Rat :=
  (T.run st {}).E fun z => ind z.1
noncomputable def hyb (nk cm : Nat) (m : Nat → Nat → Bool) : Step (HSt K) (KemQ K) (KemA K) :=
  hstep nk cm (fun _ => K.gen) (fun _ y => y) (lawM m) fun _ _ => false

structure Inv (nk : Nat) (s : HSt K) : Prop where
  cap : s.nk ≤ nk
  lt : ∀ p, s.keys p ≠ none → s.idx p < s.nk
  inj : ∀ p p', s.keys p ≠ none → s.keys p' ≠ none → s.idx p = s.idx p' → p = p'
  zero : ∀ p, s.keys p = none → s.cnt p = 0
  len : ∀ p, (s.made.filter (·.1 = p)).length ≤ s.cnt p
theorem Inv.init (nk : Nat) : Inv nk ({} : HSt K) :=
  ⟨Nat.zero_le _, fun _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ => rfl, fun _ => Nat.le_refl _⟩

variable {nk cm : Nat} {src : Nat → Dist (KK K)} {ov : Nat → KK K → KK K} {law : Law K} {ban : Nat → K.CT → Bool}
  {s : HSt K} {p : Party} {q : KemQ K}

theorem supp_zero {α : Type} {x : α} (h : (Dist.zero : Dist α).Supp x) : False := by
  obtain ⟨w, h, _⟩ := h; cases h
theorem ensure_supp {y : HSt K × KK K} (h : (ensure nk src s p).Supp y) :
    y.1.keys p = some y.2 ∧ (y.1 = s ∨ (s.keys p = none ∧ s.nk < nk ∧ y.1 = s.add p y.2)) := by
  unfold ensure at h
  split at h
  · next x e => cases supp_pure h; exact ⟨e, .inl rfl⟩
  · next e =>
    split at h
    · exact (supp_zero h).elim
    · obtain ⟨x, _, rfl⟩ := supp_map h
      exact ⟨by simp [HSt.add, E2E.upd], .inr ⟨e, by omega, rfl⟩⟩
noncomputable def ix (s : HSt K) (p : Party) : Nat := if s.keys p = none then s.nk else s.idx p
theorem ensure_ix {y : HSt K × KK K} (h : (ensure nk src s p).Supp y) : y.1.idx p = ix s p ∧ y.1.cnt = s.cnt ∧ y.1.made = s.made := by
  obtain ⟨a, b | ⟨b, _, c⟩⟩ := ensure_supp h
  · rw [b] at a ⊢; simp [ix, a]
  · rw [c]; simp [ix, b, HSt.add, E2E.upd]
theorem Inv.add (I : Inv nk s) (h : s.keys p = none) (hl : s.nk < nk) (x : KK K) : Inv nk (s.add p x) := by
  refine ⟨hl, fun a ha => ?_, fun a b ha hb e => ?_, fun a ha => ?_, I.len⟩
  · simp only [HSt.add, E2E.upd] at ha ⊢
    split
    · omega
    · next n => rw [if_neg n] at ha; have := I.lt a ha; omega
  · simp only [HSt.add, E2E.upd] at ha hb e
    by_cases x : a = p <;> by_cases y : b = p <;> simp only [x, y, if_true, if_false] at ha hb e
    · rw [x, y]
    · have := I.lt b hb; omega
    · have := I.lt a ha; omega
    · exact I.inj a b ha hb e
  · simp only [HSt.add, E2E.upd] at ha
    split at ha
    · cases ha
    · exact I.zero a ha
theorem Inv.ensure (I : Inv nk s) {y : HSt K × KK K} (h : (ensure nk src s p).Supp y) : Inv nk y.1 := by
  obtain ⟨_, b | ⟨b, c, d⟩⟩ := ensure_supp h
  · exact b ▸ I
  · exact d ▸ I.add b c _
theorem Inv.sent (I : Inv nk s) (h : s.keys p ≠ none) (r : K.CT × Ky × Bool) : Inv nk (s.sent p r) := by
  refine ⟨I.cap, I.lt, I.inj, fun a ha => ?_, fun a => ?_⟩
  · have : a ≠ p := fun e => h (e ▸ ha)
    simp only [HSt.sent, E2E.upd, this, if_false]; exact I.zero a ha
  · have := I.len a
    simp only [HSt.sent, E2E.upd]
    by_cases x : a = p
    · subst x; split <;> simp [List.filter_cons] <;> omega
    · have x' : ¬ p = a := fun e => x e.symm
      split <;> simp [List.filter_cons, x, x', this]
theorem act_supp {y : KK K} {r : KemA K × HSt K} (h : (act cm ov law ban s y q).Supp r) :
    r.2 = s ∨ ∃ z, q = .enc (who q) ∧ r.2 = s.sent (who q) z := by
  cases q with
  | ek p => cases supp_pure h; exact .inl rfl
  | enc p =>
    simp only [act] at h
    split at h
    · exact (supp_zero h).elim
    · obtain ⟨z, _, rfl⟩ := supp_map h; exact .inr ⟨z, rfl, rfl⟩
  | dec p c =>
    simp only [act] at h
    split at h
    · cases supp_pure h; exact .inl rfl
    · split at h
      · exact (supp_zero h).elim
      · cases supp_pure h; exact .inl rfl
theorem Inv.step (I : Inv nk s) {r : KemA K × HSt K} (h : (hstep nk cm src ov law ban s q).Supp r) : Inv nk r.2 := by
  obtain ⟨y, hy, hr⟩ := supp_bind h
  rcases act_supp hr with e | ⟨z, _, e⟩ <;> rw [e]
  · exact I.ensure hy
  · exact (I.ensure hy).sent (by rw [(ensure_supp hy).1]; simp) z
theorem step_nk {r : KemA K × HSt K} (h : (hstep nk cm src ov law ban s q).Supp r) :
    r.2.nk = if s.keys (who q) = none then s.nk + 1 else s.nk := by
  obtain ⟨y, hy, hr⟩ := supp_bind h
  have e : r.2.nk = y.1.nk := by rcases act_supp hr with e | ⟨z, _, e⟩ <;> rw [e]; rfl
  obtain ⟨a, b | ⟨b, _, c⟩⟩ := ensure_supp hy
  · rw [e, b]; rw [b] at a; simp [a]
  · rw [e, c, if_pos b]; rfl

theorem hstep_congr {law' : Law K} (h : ∀ y, (ensure nk src s (who q)).Supp y → ∀ p, q = .enc p → y.1.cnt p < cm →
      law (y.1.idx p) (y.1.cnt p) = law' (y.1.idx p) (y.1.cnt p)) :
    Eqv (hstep nk cm src ov law ban s q) (hstep nk cm src ov law' ban s q) := fun G => by
  simp only [hstep, E_bind]
  refine E_congr_supp fun y hy => ?_
  cases q with
  | enc p =>
    simp only [act]
    split
    · rfl
    · rw [h y hy p rfl (by omega)]
  | _ => rfl

theorem E_ite {α : Type} (c : Prop) [Decidable c] (a b : Dist α) (G : α → Rat) :
    (if c then a else b).E G = if c then a.E G else b.E G := by split <;> rfl
def forget (s : HSt K) : RO.KSt K := { keys := s.keys, nk := s.nk, cnt := s.cnt, made := s.made }
theorem withKey_E {α : Type} (f : RO.KSt K → KK K → Dist α) (G : α → Rat) :
    (withKey K nk (forget s) p f).E G = (ensure nk (fun _ => K.gen) s p).E fun y => (f (forget y.1) y.2).E G := by
  unfold withKey ensure
  show (match s.keys p with | some x => _ | none => _ : Dist α).E G = _
  cases s.keys p with
  | some x => simp only [E_pure]
  | none =>
    show (if nk ≤ s.nk then _ else _ : Dist α).E G = _
    simp only [E_ite, E_zero_dist, E_bind, E_map]; rfl
theorem kem_step (real : Bool) (G : KemA K × RO.KSt K → Rat) :
    Dist.E (α := KemA K × RO.KSt K) ((kemSys K nk cm real).step (forget s) q) G
      = (hyb nk cm (fun _ _ => !real) s q).E fun r => G (r.1, forget r.2) := by
  unfold hyb hstep
  rw [E_bind]
  cases q with
  | ek p => exact (withKey_E _ G).trans (E_congr _ fun y => by simp only [act, E_pure])
  | enc p =>
    refine (withKey_E _ G).trans (E_congr _ fun y => ?_)
    show (if cm ≤ y.1.cnt p then _ else _ : Dist _).E G = _
    simp only [act, who, E_ite, E_zero_dist, E_bind, E_map, lawM, encM]
    cases real <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false, E_pure, Bool.false_eq_true] <;> rfl
  | dec p c =>
    refine (withKey_E _ G).trans (E_congr _ fun y => ?_)
    simp only [act, E_pure]
    show G (.key (match y.1.find p c with | some e => e.2.2 | none => K.dec y.2.2 c), _) = _
    cases y.1.find p c <;> simp only [E_pure, Bool.false_eq_true, if_false]

variable (T : Prog (KemQ K) (KemA K) Bool)
theorem kem_eq (real : Bool) : (T.out (kemSys K nk cm real)).Pr id = val T (hyb nk cm fun _ _ => !real) := by
  have := Prog.run_map (st := hyb nk cm fun _ _ => !real) (st' := (kemSys K nk cm real).step) forget
    (fun s q G => kem_step real G) T {} fun z => ind z.1
  refine Eq.trans ?_ this
  simp only [Dist.Pr, out, E_map, E_bind, id]
  exact E_pure _ _
theorem hyb_next (u : Nat) : val T (hyb nk cm (earlier u cm)) = val T (hyb nk cm (earlier (u + 1) 0)) :=
  run_post (Post := fun _ => True) (fun s q _ => ⟨hstep_congr fun y _ p _ h => by
    funext e; unfold lawM earlier; congr 1; exact decide_eq_decide.2 (by omega), fun _ _ => trivial⟩) T _ trivial _
theorem hyb_last : val T (hyb nk cm (earlier nk 0)) = val T (hyb nk cm fun _ _ => true) :=
  run_post (Post := Inv nk) (fun s q I => ⟨hstep_congr fun y hy p e _ => by
    have J := I.ensure hy
    have a := J.lt (who q) (by rw [(ensure_supp hy).1]; simp); have := J.cap
    subst e
    have a' : y.1.idx p < y.1.nk := a
    funext e; unfold lawM earlier; congr 1; exact decide_eq_true (by omega), fun _ h => I.step h⟩) T _ (Inv.init nk) _
theorem hyb_first : (earlier 0 0) = fun _ _ => false := by
  funext v c; unfold earlier; exact decide_eq_false (by omega)

end E2E.QK
