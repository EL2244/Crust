import Model.AX.Lost
import Model.AX.Stmt
/-! The game against an adversary that stops when a key without bytes is asked for. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.AK E2E.SK E2E.SK.T
variable {K : Kem1} {α β : Type}

/-- A key without bytes ends the call with cut. -/
def Told : BP K (RAns K) → Prop
  | .ret _ => True
  | .coin _ k => ∀ b, Told (k b)
  | .ask q k => (∀ a, Told (k a)) ∧ ((∃ h, q = .tell h) → k (.bit false) = .ret .cut)
theorem nt_told {T : BP K α} {f : α → BP K (RAns K)} (h : NT T) (hf : ∀ x, Told (f x)) : Told (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨fun a => ih a (h.2 a), fun ⟨n, e⟩ => absurd e (not_tell h.1 n)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem told_ite {c : Prop} [Decidable c] {a b : BP K (RAns K)} (ha : Told a) (hb : Told b) : Told (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem told_hear (U : Setup) (s : RWorld K) (p name x) : Told (rhear U s p name x) := by
  have q : ∀ a, Told (.ret a : BP K (RAns K)) := fun _ => trivial
  have pr : ∀ k st, NT (printed (K := K) k st) := fun _ _ => (nt_runHash ..).map _
  unfold rhear rhearBy
  split
  · refine told_ite ?_ (q _)
    cases x with
    | row => exact nt_told (nt_each (fun _ => (nt_runHash ..).map _) _) fun _ => nt_told (nt_hashP _) fun _ => nt_told (nt_hashP _) fun _ =>
        nt_told (nt_notes ..) fun _ => q _
    | accuse st tk => exact told_ite (q _) (nt_told (nt_ticketed ..) fun _ => told_ite (q _) (nt_told (nt_agrees ..) fun _ => told_ite (q _)
        (nt_told (pr ..) fun _ => told_ite (q _) (nt_told (nt_hashP _) fun _ => nt_told (nt_hashP _) fun _ => nt_told (nt_notes ..) fun _ => q _))))
    | witness i j dg t => exact told_ite (q _) (nt_told (nt_hashP _) fun _ => nt_told (nt_getBit rfl) fun _ => told_ite (q _)
        (nt_told (nt_notes ..) fun _ => q _))
    | «show» st sl => exact told_ite (q _) (nt_told (nt_hashP _) fun _ => nt_told (nt_hashP _) fun _ => nt_told (nt_vouched ..) fun _ =>
        told_ite (q _) (nt_told (pr ..) fun _ => told_ite (q _) (nt_told (nt_agrees ..) fun _ => told_ite (q _)
          ⟨fun a => by cases a <;> exact q _, fun _ => rfl⟩)))
    | held i dg sl => exact told_ite (q _) (nt_told (nt_hashP _) fun _ => nt_told (nt_vouched ..) fun _ => q _)
  · exact q _

theorem cuts_fail {f : α → AP K Bool} (T' : AP K Bool) : CutsA ((Prog.fail : AP K α).bind f) T' := .lose _ fun b => b.elim
theorem cuts_ret (b : Bool) : CutsA (K := K) (.ret b) (.ret b) := by
  cases b
  · exact .lose _ rfl
  · exact .win _
theorem cuts_up {T : BP K Bool} (h : Budget BQ.isCall T 0) : CutsA (up T) (up T) := by
  induction T with
  | ret b => rw [up]; exact cuts_ret b
  | coin d k ih => rw [up]; exact .coin fun b hb => ih b (h b hb)
  | ask q k ih =>
    rw [up]
    refine .ask (fun a => ?_) fun ⟨n, e⟩ => ?_
    · cases a <;> first | exact ih _ ((h.2 _).mono (by omega)) | exact .lose _ fun b => b.elim
    · cases e; exact absurd (show 1 ≤ 0 from h.1) (by decide)
theorem nt_cuts {T : BP K α} {f g : α → AP K Bool} (h : NT T) (hf : ∀ x, CutsA (f x) (g x)) : CutsA ((up T).bind f) ((up T).bind g) := by
  induction T with
  | ret x => rw [up]; exact hf x
  | coin d k ih => rw [up]; exact .coin fun b _ => ih b (h b)
  | ask q k ih =>
    rw [up]
    refine .ask (fun a => ?_) fun ⟨n, e⟩ => ?_
    · cases a <;> first | exact ih _ (h.2 _) | exact cuts_fail _
    · cases e; cases h.1
theorem told_cuts {T : BP K (RAns K)} {f g : RAns K → AP K Bool} (h : Told T) (hf : ∀ a, a.isCut = false → CutsA (f a) (g a))
    (hg : g .cut = .ret true) : CutsA ((up T).bind f) ((up T).bind g) := by
  induction T with
  | ret x =>
    rw [up]
    cases x <;> first | exact hf _ rfl | skip
    show CutsA _ (g .cut)
    rw [hg]; exact .win _
  | coin d k ih => rw [up]; exact .coin fun b _ => ih b (h b)
  | ask q k ih =>
    rw [up]
    refine .ask (fun a => ?_) fun ⟨n, e⟩ => ?_
    · cases a <;> first | exact ih _ (h.1 _) | exact cuts_fail _
    · cases e
      show (up (k (.bit false))).bind g = _
      rw [h.2 ⟨n, rfl⟩, up]; exact hg
theorem up_bind (T : BP K α) (f : α → BP K β) : up (T.bind f) = (up T).bind fun x => up (f x) := by
  induction T with
  | ret x => rw [up]; rfl
  | coin d k ih => rw [Prog.bind, up, up, Prog.bind]; exact congrArg _ (funext ih)
  | ask q k ih =>
    rw [Prog.bind, up, up, Prog.bind]
    refine congrArg _ (funext fun a => ?_)
    cases a <;> first | exact ih _ | exact congrArg (Prog.coin _) (funext fun b => nomatch b)

/-- Two adversaries with their ends: the second halts at cut, and has won unless the first has lost for good. -/
inductive HaltsA (F : α → ZA K → AP K Bool) (G : β → ZA K → AP K Bool) : Prog (RCmdA K) (RAnsA K) α → Prog (RCmdA K) (RAnsA K) β → Prop
  | ret (x y) : (∀ z, CutsA (F x z) (G y z)) → HaltsA F G (.ret x) (.ret y)
  | coin {γ : Type} (d : Dist γ) {f g} : (∀ b, HaltsA F G (f b) (g b)) → HaltsA F G (.coin d f) (.coin d g)
  | ask (q) {f g} : (∀ a, isCutA q a = false → HaltsA F G (f a) (g a)) → (isCutA q (.a .cut) = true → ∃ y, g (.a .cut) = .ret y ∧
      ∀ z, G y z = .ret true ∨ ∀ a, All (fun x => ∀ t, Later z t → Never (F x t)) (f a)) → HaltsA F G (.ask q f) (.ask q g)
section
variable (cap : Caps) (E : Env) (np : Nat) (named : Bool) {F : α → ZA K → AP K Bool} {G : β → ZA K → AP K Bool}
theorem never_later {z : ZA K} {T : Prog (RCmdA K) (RAnsA K) α} (h : All (fun x => ∀ t, Later z t → Never (F x t)) T) (t : ZA K)
    (e : Later z t) : Never ((T.via (rctrlA cap E np named) t).bind fun r => F r.1 r.2) := by
  induction T generalizing t with
  | ret x => exact h t e
  | coin d k ih => exact fun b => ih b (h b) t e
  | ask q k ih =>
    rw [Prog.via, assoc]
    exact never_bind (rctrlA_later cap E np named t q) fun r x => ih r.1 (h r.1) r.2 (e.trans x)
theorem hear_cases (z : ZA K) (p name x) : rctrlA cap E np named z (.c (.hear p name x)) = .ret (.a .quiet, z) ∨
    rctrlA cap E np named z (.c (.hear p name x)) = (up (rhear z.U z.s p name x)).bind fun a => .ret (.a a, z) := by
  unfold rctrlA; dsimp only
  split
  · exact .inl rfl
  · refine .inr ?_
    rw [ctrl_hear, up_bind, Prog.map, assoc]
    exact congrArg _ (funext fun a => by rw [up]; rfl)
attribute [local irreducible] rctrl in
theorem step_cuts (z : ZA K) {q : RCmdA K} (e : isCutA q (.a .cut) = false) {f g : RAnsA K × ZA K → AP K Bool} (h : ∀ r, CutsA (f r) (g r)) :
    CutsA ((rctrlA cap E np named z q).bind f) ((rctrlA cap E np named z q).bind g) := by
  cases q with
  | c x =>
    rcases ctrl_cases cap E np named z x with c | ⟨y, -, c⟩ | ⟨U, l, c⟩ <;> rw [c]
    · exact h _
    · exact .ask (fun a => by cases a <;> first | exact h _ | exact cuts_fail _) fun ⟨_, e⟩ => nomatch e
    · rw [goA, Prog.map, assoc, assoc]
      exact nt_cuts (nt_ctrl np named x (by simpa [isCutA, RAns.isCut] using e)) fun r => h _
  | corrupt p =>
    unfold rctrlA; dsimp only
    split
    · exact h _
    · split
      · exact .ask (fun a => by cases a <;> first | exact h _ | exact cuts_fail _) fun ⟨_, e⟩ => nomatch e
      · exact h _
attribute [local irreducible] rctrlA in
theorem HaltsA.cuts {T T'} (h : HaltsA F G T T') (z : ZA K) : CutsA ((T.via (rctrlA cap E np named) z).bind fun r => F r.1 r.2)
    ((T'.via (rctrlA cap E np named) z).bind fun r => G r.1 r.2) := by
  induction h generalizing z with
  | ret x y h => exact h z
  | coin d _ ih => exact .coin fun b _ => ih b z
  | @ask q f g _ hc ih =>
    cases e : isCutA q (.a .cut)
    · rw [Prog.via, Prog.via, assoc, assoc]
      refine step_cuts cap E np named z e fun r => ih r.1 ?_ r.2
      obtain ⟨a, _⟩ := r
      cases q <;> cases a <;> first | rfl | skip
      simp only [isCutA, RAns.isCut, Bool.and_true] at e
      simp only [isCutA, e, Bool.false_and]
    · obtain ⟨y, a, b⟩ := hc e
      rcases b z with b | b
      · rcases q with q | _
        · cases q with
          | hear p name x =>
            rw [Prog.via, Prog.via, assoc, assoc]
            rcases hear_cases cap E np named z p name x with c | c <;> rw [c]
            · exact ih _ rfl z
            · rw [assoc, assoc]
              refine told_cuts (told_hear ..) (fun u c => ih (.a u) (by simp only [isCutA, c, Bool.and_false]) z) ?_
              show ((g (.a .cut)).via _ z).bind _ = _
              rw [a]; exact b
          | _ => cases e
        · cases e
      · exact .lose _ (never_later cap E np named (T := .ask q f) b z (.refl z))
end

theorem halts_stopA {fin : EndA K α} (hf : OnlyHA fin) (E : Env) (T : Prog (RCmdA K) (RAnsA K) α) :
    HaltsA (fun x z => if BorneA z.U z.s then up (fin E x z.U z.s) else .ret false)
      (fun o z => if BorneA z.U z.s then up (orCutA fin E o z.U z.s) else .ret false) T (stopA T) := by
  induction T with
  | ret x =>
    refine .ret _ _ fun z => ?_
    split
    · exact cuts_up (hf E x z.U z.s)
    · exact cuts_ret false
  | coin d k ih => exact .coin d ih
  | ask q k ih =>
    refine .ask q (fun a c => by simp only [c]; exact ih a) fun e => ⟨none, by simp only [e]; rfl, fun z => ?_⟩
    by_cases b : BorneA z.U z.s
    · exact .inl ((if_pos b).trans (by rw [orCutA, up]))
    · exact .inr fun a => (All.triv _).mono fun x _ t h => by rw [if_neg fun c => b (h.borne c)]; rfl
theorem cuts_borneA (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (A : RAdvA K α) {fin : EndA K α} (hf : OnlyHA fin) (E : Env) :
    CutsA (rprogA U cap np named BorneA A fin E) (rprogA U cap np named BorneA (fun E => stopA (A E)) (orCutA fin) E) :=
  (halts_stopA hf E (A E)).cuts cap E np named { U := U }
theorem hopCutsA (K : Kem1) : StmtCutsA K := by
  unfold StmtCutsA; intros; exact cuts_borneA _ _ _ _ _ ‹_› _

end E2E.AX
