import Model.S2.Clock
import Model.S2.SharpD
import Model.SC.Cuts
namespace E2E.S2
open MM Fields Classical Skel Skel.Prog Skel.Q E2E.RO E2E.QM E2E.SK E2E.SK.T
variable {K : Kem1} {R : Reg' K} {α β σ Q : Type}

def stop2 (hr : Q → Bool) : QP2 R Q (RAns K) α → QP2 R Q (RAns K) (Option α)
  | .ret x => .ret (some x)
  | .ask q k => .ask q fun a => if hr q && a.isCut then .ret none else stop2 hr (k a)
  | .coin d k => .coin d fun b => stop2 hr (k b)
  | .meas I k => .meas I fun o => stop2 hr (k o)
  | .qry u k => .qry u (stop2 hr k)
  | .qry' u k => .qry' u (stop2 hr k)
theorem stop2_bud {c : Q → Nat} {a b n : Nat} (hr : Q → Bool) {T : QP2 R Q (RAns K) α} (h : T.Budget c a b n) :
    (stop2 hr T).Budget c a b n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    refine ⟨h.1, fun x => ?_⟩
    dsimp only
    split
    · trivial
    · exact ih x (h.2 x)
  | coin d k ih => exact fun x hx => ih x (h x hx)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
  | qry' u k ih => exact ⟨h.1, ih h.2⟩

namespace Ct
/-- After a key without bytes was asked for, the program ends with c. -/
def Tail (c : β → Prop) : BP K β → Prop
  | .ret _ => True
  | .ask q k => (∀ a, Tail c (k a)) ∧ ∀ h, q = .tell h → ∃ r, k (.bit false) = .ret r ∧ c r
  | .coin _ k => ∀ b, Tail c (k b)
theorem tail_nt {c : β → Prop} {P : BP K α} {f : α → BP K β} (h : NT P) (hf : ∀ x, Tail c (f x)) : Tail c (P.bind f) := by
  induction P with
  | ret x => exact hf x
  | ask q k ih => exact ⟨fun a => ih a (h.2 a), fun _ e => by subst e; exact absurd h.1 (Nat.succ_ne_zero 0)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Tail.map {c : α → Prop} {c' : β → Prop} {P : BP K α} (h : Tail c P) (f : α → β) (hf : ∀ r, c r → c' (f r)) : Tail c' (P.map f) := by
  induction P with
  | ret x => trivial
  | ask q k ih =>
    refine ⟨fun a => ih a (h.1 a), fun x e => ?_⟩
    obtain ⟨r, a, b⟩ := h.2 x e
    exact ⟨f r, congrArg (Prog.map f) a, hf r b⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem tail_ite {c : β → Prop} {p : Prop} [Decidable p] {a b : BP K β} (ha : Tail c a) (hb : Tail c b) : Tail c (if p then a else b) := by
  split
  · exact ha
  · exact hb
theorem tail_hear (U : Setup) (s : RWorld K) (p name x) : Tail (·.isCut = true) (rhear U s p name x) := by
  unfold rhear rhearBy
  split
  · refine tail_ite ?_ trivial
    cases x with
    | row => exact tail_nt (nt_each (fun _ => (nt_runHash ..).map _) _) fun _ => tail_nt (nt_hashP _) fun _ => tail_nt (nt_hashP _) fun _ =>
        tail_nt (nt_notes ..) fun _ => trivial
    | accuse st tk => exact tail_ite trivial (tail_nt (nt_ticketed ..) fun _ => tail_ite trivial (tail_nt (nt_agrees ..) fun _ =>
        tail_ite trivial (tail_nt ((nt_runHash ..).map _) fun _ => tail_ite trivial (tail_nt (nt_hashP _) fun _ => tail_nt (nt_hashP _) fun _ =>
          tail_nt (nt_notes ..) fun _ => trivial))))
    | witness i j dg t => exact tail_ite trivial (tail_nt (nt_hashP _) fun _ => tail_nt (nt_getBit rfl) fun _ => tail_ite trivial
        (tail_nt (nt_notes ..) fun _ => trivial))
    | «show» st sl => exact tail_ite trivial (tail_nt (nt_hashP _) fun _ => tail_nt (nt_hashP _) fun _ => tail_nt (nt_vouched ..) fun _ =>
        tail_ite trivial (tail_nt ((nt_runHash ..).map _) fun _ => tail_ite trivial (tail_nt (nt_agrees ..) fun _ => tail_ite trivial
          ⟨fun a => by cases a <;> trivial, fun _ _ => ⟨_, rfl, rfl⟩⟩)))
    | held i dg sl => exact tail_ite trivial (tail_nt (nt_hashP _) fun _ => tail_nt (nt_vouched ..) fun _ => trivial)
  · trivial
theorem tail_ctrl {γ : Type} (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) {c : γ → Prop}
    (f : RAns K × RWorld K → γ) (hf : ∀ a, q.isHear = true → a.isCut = true → c (f (a, s))) : Tail c ((rctrl U cap E np named s q).map f) := by
  cases e : q.isHear with
  | false => exact tail_nt (nt_ctrl np named q e) fun _ => trivial
  | true =>
    cases q <;> first | cases e | skip
    exact ((tail_hear U s _ _ _).map (c' := fun r => r.1.isCut = true ∧ r.2 = s) (·, s) fun _ x => ⟨x, rfl⟩).map f
      fun r x => by obtain ⟨a, t⟩ := r; obtain ⟨x, rfl⟩ := x; exact hf a rfl x
theorem borne_ctrl (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) :
    All (fun r => Borne U r.2 → Borne U s) (rctrl U cap E np named s q) :=
  (log_sub U cap E np named s q).mono fun _ => borne_back

section
variable {S : OReg K}
theorem neverQ_bind {p : β → Prop} {P : BP K β} {f : β → QP S (BQ K) (BA K) Bool} (h : All p P) (hf : ∀ r, p r → NeverQ (f r)) :
    NeverQ ((QP.ofProg P).bind f) := by
  induction P with
  | ret x => exact hf x h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun b => ih b (h b)
theorem cuts_bind {c : β → Prop} {P : BP K β} {f g : β → QP S (BQ K) (BA K) Bool} (h : Tail c P) (hf : ∀ r, CutsQ (f r) (g r))
    (hc : ∀ r, c r → g r = .ret true) : CutsQ ((QP.ofProg P).bind f) ((QP.ofProg P).bind g) := by
  induction P with
  | ret x => exact hf x
  | coin d k ih => exact .coin d fun b _ => ih b (h b)
  | ask q k ih =>
    by_cases e : ∃ x, q = .tell x
    · obtain ⟨x, rfl⟩ := e
      obtain ⟨r, a, b⟩ := h.2 x rfl
      exact .tell x (fun _ => ih _ (h.1 _)) ((congrArg (fun P => (QP.ofProg P).bind g) a).trans (hc r b))
    · exact .ask q (fun x y => e ⟨x, y⟩) fun a => ih a (h.1 a)
theorem cuts_refl {P : BP K Bool} (h : Budget BQ.isCall P 0) : CutsQ (R := S) (.ofProg P) (.ofProg P) := by
  induction P with
  | ret x => cases x; exact .lose _ rfl; exact .win _
  | coin d k ih => exact .coin d fun b x => ih b (h b x)
  | ask q k ih =>
    exact .ask q (fun x e => by subst e; exact Nat.not_succ_le_zero _ h.1) fun a => ih a ((h.2 a).mono (Nat.sub_le _ _))
end

section
variable (impl : σ → Q → BP K (RAns K × σ)) (h : Bytes → Y)
noncomputable def play (fin : α × σ → BP K Bool) (T : QP2 R Q (RAns K) α) (s : σ) : QP R.snd (BQ K) (BA K) Bool :=
  ((T.fixFst h).via impl (fun _ => []) s).bind fun r => .ofProg (fin r)
theorem play_ask (fin : α × σ → BP K Bool) (q : Q) (k : RAns K → QP2 R Q (RAns K) α) (s : σ) :
    play impl h fin (.ask q k) s = (QP.ofProg (impl s q)).bind fun r => play impl h fin (k r.1) r.2 := QP.bind_assoc ..
variable {impl} {ok : σ → Prop} (mono : ∀ s q, All (fun r => ok r.2 → ok s) (impl s q)) {fin : α × σ → BP K Bool}
  (lose : ∀ r, ¬ ok r.2 → fin r = .ret false)
include mono lose
theorem never_play (T : QP2 R Q (RAns K) α) (s : σ) (n : ¬ ok s) : NeverQ (play impl h fin T s) := by
  induction T generalizing s with
  | ret x => show NeverQ (QP.ofProg (fin (x, s))); rw [lose _ n]; rfl
  | ask q k ih => rw [play_ask]; exact neverQ_bind (mono s q) fun r x => ih r.1 r.2 fun y => n (x y)
  | coin d k ih => exact fun b => ih b s n
  | meas I k ih => exact fun b => ih b s n
  | qry u k ih => exact fun _ => ih s n
  | qry' u k ih => exact ih s n
theorem cuts_play {hr : Q → Bool} (tail : ∀ s q, Tail (fun r => (hr q && r.1.isCut) = true ∧ r.2 = s) (impl s q))
    {fin' : Option α × σ → BP K Bool} (eqv : ∀ a s, fin' (some a, s) = fin (a, s)) (win : ∀ s, ok s → fin' (none, s) = .ret true)
    (nt : ∀ r, Budget BQ.isCall (fin r) 0) (T : QP2 R Q (RAns K) α) (s : σ) :
    CutsQ (play impl h fin T s) (play impl h fin' (stop2 hr T) s) := by
  induction T generalizing s with
  | ret x => show CutsQ (QP.ofProg (fin (x, s))) (QP.ofProg (fin' (some x, s))); rw [eqv]; exact cuts_refl (nt _)
  | coin d k ih => exact .coin d fun b _ => ih b s
  | meas I k ih => exact .meas _ fun b => ih b s
  | qry u k ih => exact .meas _ fun _ => ih s
  | qry' u k ih => exact .qry _ (ih s)
  | ask q k ih =>
    have w : ∀ t, ok t → play (R := R) impl h fin' (.ret none) t = .ret true := fun t y => congrArg QP.ofProg (win t y)
    by_cases o : ok s
    · rw [stop2, play_ask, play_ask]
      refine cuts_bind (tail s q) (fun r => ?_) fun r x => by rw [if_pos x.1]; exact w _ (x.2 ▸ o)
      split
      · by_cases y : ok r.2
        · rw [w _ y]; exact .win _
        · exact .lose _ (never_play h mono lose _ _ y)
      · exact ih _ _
    · exact .lose _ (never_play h mono lose _ _ o)
end

theorem map_id' {A : Type} (P : Prog Q A α) : P.map id = P := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
end Ct

attribute [local irreducible] rctrl in
theorem cuts_game (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : Adv2 R α) {fin : Env → α → RWorld K → BP K Bool}
    (hf : OnlyH fin) (E : Env) (h : Bytes → Y) : CutsQ (gameT (Borne U) U cap c named A fin E h)
      (gameT (Borne U) U cap c named (fun E => stop2 RCmd.isHear (A E)) (orCut fin) E h) :=
  Ct.cuts_play h (ok := Borne U) (Ct.borne_ctrl U cap E c.np named) (fin := fun r => if Borne U r.2 then fin E r.1 r.2 else .ret false)
    (fun _ n => if_neg n)
    (fun s q => Ct.map_id' (rctrl U cap E c.np named s q) ▸ Ct.tail_ctrl U cap E c.np named s q id fun a x y => ⟨by rw [x]; exact y, rfl⟩)
    (fin' := fun r => if Borne U r.2 then orCut fin E r.1 r.2 else .ret false) (fun _ _ => rfl) (fun _ y => if_pos y)
    (fun r => by split; exact hf ..; trivial) (A E) {}

end E2E.S2
