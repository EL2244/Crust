import HelpedWhiteout.Proof.SealBase
/-! # The adapter's handles, and the early box through the adapter -/
noncomputable section
namespace HelpedWhiteout.Seal
open Common Common.Hop Classical Function ShortLived
open scoped ENNReal
variable {St Sd D W P : Type} {n m : ℕ}

/-- There is room for `m` more handles, and each label that is not shown has a handle of its own among those given out. -/
structure Desk.Ok (a : Desk St D n) (m : ℕ) (u : List (Fin n)) : Prop where
  room : a.used.length + m ≤ n
  old : ∀ h ∈ u, h.val < a.used.length
  low : ∀ x e, a.live x = some e → e.1.val < a.used.length ∧ x ∈ a.used
  apart : ∀ x y e e', a.live x = some e → a.live y = some e' → e.1 = e'.1 → x = y
variable {a : Desk St D n} {u : List (Fin n)} {x : St}
theorem Desk.Ok.less (k : a.Ok (m + 1) u) : a.Ok m u := ⟨by have := k.room; omega, k.old, k.low, k.apart⟩
theorem Desk.Ok.free (k : a.Ok (m + 1) u) : a.used.length < n := by have := k.room; omega
theorem Desk.Ok.fresh (k : a.Ok m u) (h : a.used.length < n) : (⟨_, h⟩ : Fin n) ∉ u := fun c => lt_irrefl _ (k.old _ c)
theorem Desk.Ok.other (k : a.Ok m u) (h : a.used.length < n) {y e} (c : a.live y = some e) : e.1 ≠ ⟨_, h⟩ :=
  fun z => (k.low y e c).1.ne (congrArg Fin.val z)
theorem live_put {l : St → Option (Fin n × D)} {y e e₀} (c : update l x (some e₀) y = some e) :
    y = x ∧ e = e₀ ∨ y ≠ x ∧ l y = some e := by
  by_cases o : y = x
  · subst o; exact .inl ⟨rfl, by simpa using c.symm⟩
  · exact .inr ⟨o, (update_of_ne o ..).symm.trans c⟩
theorem Desk.Ok.commit (k : a.Ok (m + 1) u) (h : a.used.length < n) (d : D) (L : Prop) :
    Desk.Ok ⟨x :: a.used, update a.live x (some (⟨_, h⟩, d)), L⟩ m (⟨_, h⟩ :: u) := by
  refine ⟨by have := k.room; simp; omega, fun j c => ?_, fun y e c => ?_, fun y z e e' c c' q => ?_⟩
  · rcases List.mem_cons.1 c with rfl | c
    exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt (k.old j c)]
  · rcases live_put c with ⟨rfl, rfl⟩ | ⟨-, c⟩
    exacts [⟨Nat.lt_succ_self _, List.mem_cons_self⟩, ⟨Nat.lt_succ_of_lt (k.low y e c).1, List.mem_cons_of_mem _ (k.low y e c).2⟩]
  · rcases live_put c with ⟨o, rfl⟩ | ⟨-, c⟩ <;> rcases live_put c' with ⟨o', q'⟩ | ⟨-, c'⟩
    exacts [o.trans o'.symm, (k.other h c' q.symm).elim, (k.other h c (q' ▸ q :)).elim, k.apart y z e e' c c' q]
theorem live_shut {l : St → Option (Fin n × D)} {y e} (c : update l x none y = some e) : y ≠ x ∧ l y = some e := by
  by_cases o : y = x
  · subst o; simp at c
  · exact ⟨o, (update_of_ne o ..).symm.trans c⟩
theorem Desk.Ok.shut (k : a.Ok m u) (x : St) : Desk.Ok { a with live := update a.live x none } m u :=
  ⟨k.room, k.old, fun y e c => k.low y e (live_shut c).2, fun y z e e' c c' => k.apart y z e e' (live_shut c).2 (live_shut c').2⟩
theorem Desk.Ok.flag (k : a.Ok m u) (L : Prop) : Desk.Ok { a with hit := L } m u := ⟨k.room, k.old, k.low, k.apart⟩

variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [Fintype P] [AddCommGroup P]
variable {B : Caller (Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D)}
theorem early_le (b : Law.Calls Sealed.Call.isCommit (B ()) n) : (Sealed.early St Sd D W P).chance B ≤
    (Veiled.early (Fin n) Sd D W fun _ => P).chance ((layer St Sd D W P n False).run B) := by
  rw [Veiled.early, Hop.box, layer, Sealed.chance_plain]
  refine (chance_le_add (fun _ v => v) (fun _ => PMF.map_id _) (d := n * 0) (by simp) fun g => ?_).trans_eq (by simp; rfl)
  refine val_le_rare (fun m s (t : Desk St D n × Veiled.Early (Fin n) Sd W) => t.1.Ok m t.2.used ∧ s.1 = t.1.used ∧
    ∀ x, s.2 x = (t.1.live x).bind fun e => t.2.made e.1) 0 (fun _ _ => PMF.coe_le_one _ _) (fun _ b _ _ _ => by simp)
    (fun m c s ⟨a, t⟩ F F' k ⟨ok, us, md⟩ _ H => le_add_right ?_) _ n _ _ b
    ⟨⟨by simp, by simp, by simp, by simp⟩, rfl, fun _ => rfl⟩
  dsimp only at ok us md
  have one {r s' t'} (e : F (r, s') ≤ F' (r, t') + k) : mean (.pure (r, s')) F ≤ mean (.pure (r, t')) F' + k := by
    simpa only [mean_pure] using e
  rcases c with ⟨x, o⟩ | ⟨x, o⟩ | ⟨x, p, f⟩ | x
  · exact one (H _ _ _ ⟨ok, us, md⟩)
  · exact one (H _ _ (_, t) ⟨ok.flag _, us, md⟩)
  · by_cases c : x ∈ a.used
    · simp only [Law.nest, adapt, Sealed.earlyHost, us, c, if_true, not_true, false_and, dite_false]
      exact one (H _ _ _ ⟨ok.less, us, md⟩)
    have h := ok.free
    simp only [Law.nest, adapt, Sealed.earlyHost, us, c, h, if_false, not_false_iff, and_self, dite_true, Prog.serve,
      Veiled.earlyHost, ok.fresh h, if_true]
    show mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F ≤ mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F' + k
    simp only [mean_bind, mean_pure]
    rw [← mean_const p k, ← mean_add]
    refine mean_mono _ fun w _ => ?_
    rw [← mean_const (unif Sd) k, ← mean_add]
    refine mean_mono _ fun o _ => H _ _ _ ⟨ok.commit h _ _, rfl, fun y => ?_⟩
    by_cases e : y = x
    · subst e; simp
    · simp only [update_of_ne e, md y]
      rcases z : a.live y with _ | e'
      exacts [rfl, by simp [ok.other h z]]
  · rcases z : a.live x with _ | e
    · simp only [Law.nest, adapt, Sealed.earlyHost, md x, z]
      refine one (H _ (s.1, update s.2 x none) _ ⟨ok, us, fun y => ?_⟩)
      by_cases e : y = x
      · subst e; simp [z]
      · simp only [update_of_ne e, md y]
    · simp only [Law.nest, adapt, Sealed.earlyHost, md x, z]
      refine one (H _ _ _ ?_)
      refine ⟨ok.shut x, us, fun y => ?_⟩
      by_cases c : y = x
      · subst c; simp
      · simp only [update_of_ne c, md y]
        rcases z' : a.live y with _ | e'
        exacts [rfl, by simp [show e'.1 ≠ e.1 from fun q => c (ok.apart y x e' e z' z q)]]
end HelpedWhiteout.Seal
