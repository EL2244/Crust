import Model.SK.NoTell
import Model.SK.Levels
import Model.SK.Guard
/-! The game against an adversary that stops when a key without bytes is asked for. -/
namespace E2E.SK.T
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type}

theorem assoc {Q A γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q g ih => exact congrArg _ (funext ih)
  | coin d g ih => exact congrArg _ (funext ih)
theorem not_tell {q : BQ K} (h : q.isTell = 0) (k : Nat) : q ≠ .tell k := fun e => by subst e; cases h
/-- The bytes of a key are asked for last, and only this call gives cut. -/
def Last : BP K (RAns K) → Prop
  | .ret a => a.isCut = false
  | .coin _ k => ∀ b, Last (k b)
  | .ask q k => (q.isTell = 0 ∧ ∀ a, Last (k a)) ∨
      ∃ h, q = .tell h ∧ (∀ v, ∃ a, k (.bytes v) = .ret a ∧ a.isCut = false) ∧ k (.bit false) = .ret .cut
theorem NT.last {T : BP K α} {f : α → BP K (RAns K)} (h : NT T) (hf : ∀ x, Last (f x)) : Last (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact .inl ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem last_ite {c : Prop} [Decidable c] {a b : BP K (RAns K)} (ha : Last a) (hb : Last b) : Last (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem last_hear (U : Setup) (s : RWorld K) (p name x) : Last (rhear U s p name x) := by
  have q : Last (.ret .quiet : BP K (RAns K)) := rfl
  have pr : ∀ k st, NT (printed (K := K) k st) := fun _ _ => (nt_runHash ..).map _
  unfold rhear rhearBy
  split
  · refine last_ite ?_ q
    cases x with
    | row => exact (nt_each (fun _ => (nt_runHash ..).map _) _).last fun _ => (nt_hashP _).last fun _ => (nt_hashP _).last fun _ =>
        (nt_notes ..).last fun _ => rfl
    | accuse st tk => exact last_ite q ((nt_ticketed ..).last fun _ => last_ite q ((nt_agrees ..).last fun _ => last_ite q
        ((pr ..).last fun _ => last_ite q ((nt_hashP _).last fun _ => (nt_hashP _).last fun _ => (nt_notes ..).last fun _ => rfl))))
    | witness i j dg t => exact last_ite q ((nt_hashP _).last fun _ => (nt_getBit rfl).last fun _ => last_ite rfl
        ((nt_notes ..).last fun _ => rfl))
    | «show» st sl => exact last_ite q ((nt_hashP _).last fun _ => (nt_hashP _).last fun _ => (nt_vouched ..).last fun _ => last_ite q
        ((pr ..).last fun _ => last_ite q ((nt_agrees ..).last fun _ => last_ite q (.inr ⟨_, rfl, fun _ => ⟨_, rfl, rfl⟩, rfl⟩))))
    | held i dg sl => exact last_ite q ((nt_hashP _).last fun _ => (nt_vouched ..).last fun _ => rfl)
  · exact q
theorem ctrl_hear (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (p name x) :
    rctrl U cap E np named s (.hear p name x) = (rhear U s p name x).bind fun a => .ret (a, s) := rfl
theorem log_sub (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) :
    All (fun r => s.log ⊆ r.2.log) (rctrl U cap E np named s q) :=
  (L.rctrl_all U cap E np named s q).mono fun r h => by
    have e : (s.wake q).log = s.log := by cases q <;> rfl
    exact e ▸ h.grow.log
theorem borne_back {U : Setup} {s t : RWorld K} (h : s.log ⊆ t.log) (b : Borne U t) : Borne U s := fun hd rid L o e => by
  obtain ⟨i, m, a1, a2, a3⟩ := b hd rid L ⟨o.1, o.2.imp (fun ⟨r, th, x⟩ => ⟨r, th, fun i m => h (x i m)⟩) fun x i m => h (x i m)⟩ e
  exact ⟨i, m, fun _ _ _ _ _ x y => a1 _ _ _ _ _ (h x) (h y), fun _ _ _ x y => a2 _ _ _ (h x) (h y), fun _ _ _ x y => a3 _ _ _ (h x) (h y)⟩

theorem never_bind {Q A : Type} {p : α → Prop} {T : Prog Q A α} {f : α → Prog Q A Bool} (h : All p T) (hf : ∀ x, p x → Never (f x)) :
    Never (T.bind f) := by
  induction T with
  | ret x => exact hf x h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun b => ih b (h b)
theorem cuts_self {T : BP K Bool} (h : Budget BQ.isCall T 0) : Cuts T T := by
  induction T with
  | ret b => cases b; exact .lose _ rfl; exact .win _
  | coin d k ih => exact .coin d fun b hb => ih b (h b hb)
  | ask q k ih => exact .ask q (fun n e => by subst e; exact absurd (show 1 ≤ 0 from h.1) (by decide)) fun a => ih a ((h.2 a).mono (by omega))
theorem cuts_if {c : Prop} {i : Decidable c} {T : BP K Bool} (h : Budget BQ.isCall T 0) :
    Cuts (@ite _ c i T (.ret false)) (@ite _ c i T (.ret false)) := by
  split
  · exact cuts_self h
  · exact .lose _ rfl
theorem NT.cuts {T : BP K α} {f g : α → BP K Bool} (h : NT T) (hf : ∀ x, Cuts (f x) (g x)) : Cuts (T.bind f) (T.bind g) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact .ask q (not_tell h.1) fun a => ih a (h.2 a)
  | coin d k ih => exact .coin d fun b _ => ih b (h b)
theorem Last.cuts {T : BP K (RAns K)} {f g : RAns K → BP K Bool} (h : Last T) (hf : ∀ a, a.isCut = false → Cuts (f a) (g a))
    (hg : g .cut = .ret true) : Cuts (T.bind f) (T.bind g) := by
  induction T with
  | ret x => exact hf x h
  | coin d k ih => exact .coin d fun b _ => ih b (h b)
  | ask q k ih =>
    rcases h with h | ⟨n, rfl, h, e⟩
    · exact .ask q (not_tell h.1) fun a => ih a (h.2 a)
    · refine .tell n (fun v => ?_) (by show (k _).bind g = _; rw [e]; exact hg)
      obtain ⟨a, x, y⟩ := h v
      show Cuts ((k _).bind f) ((k _).bind g)
      rw [x]; exact hf a y

/-- Two adversaries with their ends: the second halts at cut, and has won unless the first has lost for good. -/
inductive Halts (F : α → RWorld K → BP K Bool) (G : β → RWorld K → BP K Bool) :
    Prog (RCmd K) (RAns K) α → Prog (RCmd K) (RAns K) β → Prop
  | ret (x y) : (∀ s, Cuts (F x s) (G y s)) → Halts F G (.ret x) (.ret y)
  | coin {γ : Type} (d : Dist γ) {f g} : (∀ b, Halts F G (f b) (g b)) → Halts F G (.coin d f) (.coin d g)
  | ask (q) {f g} : (∀ a, (q.isHear && a.isCut) = false → Halts F G (f a) (g a)) → (q.isHear = true → ∃ y, g .cut = .ret y ∧
      ∀ s, G y s = .ret true ∨ ∀ a, All (fun x => ∀ t, s.log ⊆ t.log → Never (F x t)) (f a)) → Halts F G (.ask q f) (.ask q g)
section
variable (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) {F : α → RWorld K → BP K Bool} {G : β → RWorld K → BP K Bool}
theorem never_rest {s : RWorld K} {T : Prog (RCmd K) (RAns K) α} (h : All (fun x => ∀ t, s.log ⊆ t.log → Never (F x t)) T) (t : RWorld K)
    (e : s.log ⊆ t.log) : Never ((T.via (rctrl U cap E np named) t).bind fun r => F r.1 r.2) := by
  induction T generalizing t with
  | ret x => exact h t e
  | coin d k ih => exact fun b => ih b (h b) t e
  | ask q k ih =>
    rw [Prog.via, assoc]
    exact never_bind (log_sub U cap E np named t q) fun r x => ih r.1 (h r.1) r.2 (List.Subset.trans e x)
theorem Halts.cuts {T T'} (h : Halts F G T T') (s : RWorld K) : Cuts ((T.via (rctrl U cap E np named) s).bind fun r => F r.1 r.2)
    ((T'.via (rctrl U cap E np named) s).bind fun r => G r.1 r.2) := by
  induction h generalizing s with
  | ret x y h => exact h s
  | coin d _ ih => exact .coin d fun b _ => ih b s
  | @ask q f g _ hc ih =>
    cases e : q.isHear
    · rw [Prog.via, Prog.via, assoc, assoc]
      exact (nt_ctrl np named q e).cuts fun r => ih r.1 (by rw [e]; rfl) r.2
    · obtain ⟨y, a, b⟩ := hc e
      rcases b s with b | b
      · cases q with
        | hear p name x =>
          rw [Prog.via, Prog.via, ctrl_hear, assoc, assoc, assoc, assoc]
          refine (last_hear U s p name x).cuts (fun u c => ih u (by rw [c]; rfl) s) ?_
          show ((g .cut).via _ s).bind _ = _
          rw [a]; exact b
        | _ => cases e
      · exact .lose _ (never_rest U cap E np named (T := .ask q f) b s (List.Subset.refl _))
end

theorem halts_stop (U : Setup) {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) (E : Env) (T : Prog (RCmd K) (RAns K) α) :
    Halts (fun x s => if Borne U s then fin E x s else .ret false) (fun o s => if Borne U s then orCut fin E o s else .ret false)
      T (stop RCmd.isHear T) := by
  induction T with
  | ret x => exact .ret _ _ fun s => cuts_if (hf E x s)
  | coin d k ih => exact .coin d ih
  | ask q k ih =>
    refine .ask q (fun a c => by simp only [c]; exact ih a) fun e => ⟨none, by simp only [e]; rfl, fun s => ?_⟩
    by_cases b : Borne U s
    · exact .inl (if_pos b)
    · exact .inr fun a => (All.triv _).mono fun x _ t h => by rw [if_neg fun c => b (borne_back h c)]; rfl
theorem stops_stop (T : Prog (RCmd K) (RAns K) α) : Stops T (stop RCmd.isHear T) := by
  induction T with
  | ret x => exact .ret x
  | coin d k ih => exact .coin d ih
  | ask q k ih => exact .ask q fun a c => by simp only [c]; exact ih a
theorem budget_stop {Q : Type} (hr : Q → Bool) {c : Q → Nat} {T : Prog Q (RAns K) α} {n : Nat} (h : Budget c T n) :
    Budget c (stop hr T) n := by
  induction T generalizing n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    refine ⟨h.1, fun a => ?_⟩
    dsimp only
    split
    · trivial
    · exact ih a (h.2 a)
theorem onlyH_orCut {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) : OnlyH (orCut fin) := fun E o s => by
  cases o with
  | none => trivial
  | some x => exact hf E x s
theorem cuts_borne (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (A : RAdv K α) {fin : Env → α → RWorld K → BP K Bool}
    (hf : OnlyH fin) (E : Env) : Cuts (rprog U cap np named (Borne U) A fin E)
      (rprog U cap np named (Borne U) (fun E => stop RCmd.isHear (A E)) (orCut fin) E) :=
  (halts_stop U hf E (A E)).cuts U cap E np named {}

end E2E.SK.T
