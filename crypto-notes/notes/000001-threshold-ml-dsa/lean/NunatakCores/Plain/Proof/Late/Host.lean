import NunatakCores.Plain.Proof.Late.Early
import NunatakCores.Plain.Proof.Late.Lazy
import NunatakCores.Plain.Proof.Detach.Top
/-! # The rounding is drawn first, and the late answers are the forger of the shared lemma beside its parties -/
noncomputable section
namespace NunatakCores.Plain.Late
open Classical Function Common Common.KeyOnly
open NunatakCores.Late (coupled_both Cell Cells asNonce asCore blank reads sets run run_sets_late)
open NunatakCores.Store (frame)
open Plain.Store (Turn turned)
open LowerBounds.Exact (law)
open scoped ENNReal
variable {p : Profile} {ω : Widths} {α : Type} {Q : ℕ} {s : Seen p} (g : Bytes → Out) (key : Key)

/-- The draw of an attempt is not yet made while the attempt waits and `g` has not shown. -/
def Open (s : Seen p) (c : Cells p) : Prop :=
  ∀ a, Waits s a → (s.births (s.tries a).plan.nonce).arc = none → c (.inr a) = waiting ω key s a
/-- The attempt whose cell a call touches. -/
def On (s : Seen p) : Ask p → Name → Prop
  | .arc n .., a => a = s.holder n
  | .enter a' _, a | .spoil a', a | .settle a' .., a | .low a' .., a | .resp a' _, a | .release a', a => a = a'
  | _, _ => False
theorem within_code (t : Turn) (x : Ask p) (s : Seen p) {a : Name} (h : ¬ On s x a) :
    Within (· ≠ Cell.inr a) (code ω g key t x s ()) := by
  have ne {a' : Name} (e : a ≠ a') : Cell.inr a' ≠ (Cell.inr a : Cell p) := fun f => e (Cell.inr.inj f).symm
  cases x with
  | nonce | early | block => exact fun _ => ⟨nofun, fun _ => trivial⟩
  | enter => exact fun _ => ⟨ne h, fun _ => trivial⟩
  | showNonce | showBlock => exact ⟨nofun, fun _ _ => trivial⟩
  | arc n v U =>
    refine Within.bind ?_ fun _ => (Within.put nofun _).bind fun _ => trivial
    cases t
    · exact ⟨ne h, fun _ => trivial⟩
    · exact fun _ _ => ⟨ne h, fun _ => trivial⟩
    · exact fun _ => ⟨ne h, fun _ => trivial⟩
  | _ => exact ⟨ne h, fun _ _ => trivial⟩
theorem Open.step (t : Turn) {x : Ask p} (w : s.Wf ω Q) (h : s.Allows ω Q x) {c : Cells p} (o : Open (ω := ω) key s c) :
    ∀ r ∈ (lawWith (store fun _ => True) (code ω g key t x s ()) c).support, Open (ω := ω) key (s.note x r.1.1) r.2 := by
  intro r hr a l ar
  by_cases e : ∃ π, x = .enter a π
  · obtain ⟨π, rfl⟩ := e
    have : r ∈ ((unif (Vec 6 Fq)).map fun y => ((y, ()), update c (.inr a) ((s.start π).behind ω key.1.2 y))).support := by
      simp only [code, sets, lawWith, store, if_true, PMF.pure_bind] at hr
      exact hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    simp [waiting, Seen.note, Seen.start, Seen.mark]
  push Not at e
  obtain ⟨l', ns⟩ := l.back w h e
  have n := (w.held _ _ l'.2).1
  rw [(Seen.note_static (s := s) _ e).2.1] at ar
  have na (v U) : x ≠ .arc (s.tries a).plan.nonce v U := by rintro rfl; simp [Seen.note] at ar
  have st := congrArg (·.born.arc) (start_note w h r.1.1 n na)
  have ar' : (s.births (s.tries a).plan.nonce).arc = none := st.symm.trans ar
  rw [waiting_note w h _ n na, frame (within_code g key t x s (a := a) ?_) c r hr _ (not_not.2 rfl)]
  · exact o a l' ar'
  · cases x with
    | arc m v U =>
      obtain ⟨a', ha⟩ := h.1
      rintro rfl
      rw [Seen.holder_eq ha] at na
      exact na v U (by rw [(w.holder ha).2])
    | enter a' π => rintro rfl; exact e π rfl
    | spoil => rintro rfl; exact ns rfl
    | settle => rintro rfl; exact h.2.2.1 ar'
    | low | resp => rintro rfl; exact h.1 l'.1
    | release => rintro rfl; obtain ⟨_, f, -⟩ := h; rw [l'.1] at f; cases f
    | _ => exact id
theorem read_le (hr : Rounding) (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q (onStore (fun _ => True) (code ω g key .read)) blank D F ≤
      value ω Q (onStore (fun _ => True) (code ω g key .drawn)) blank D F := by
  refine value_le' (Rel := fun s u u' => u = u' ∧ Open (ω := ω) key s u.2) ?_ ⟨rfl, fun _ l => by simp [Waits] at l⟩ D one
  rintro x s ⟨⟨⟩, c⟩ _ w h ⟨rfl, o⟩
  have e : lawWith (store fun _ => True) (code ω g key .drawn x s ()) c = lawWith (store fun _ => True) (code ω g key .read x s ()) c := by
    cases x with
    | arc n v U =>
      obtain ⟨a, ha⟩ := h.1
      have pn := (w.holder ha).2
      have cell := o a ⟨by_contra fun e => (w.settled a e).1 (pn ▸ h.2.1), pn ▸ ha⟩ (pn ▸ h.2.1)
      have := congrArg (PMF.map fun z : Vec 5 (ZMod 8) × Draw p => (z.1, update c (.inr a) (.pure z.2))) (arc_law key hr w h ha)
      simp only [PMF.map_comp, PMF.map_bind, comp_def] at this
      simp only [code, lawWith_seq]
      congr 1
      simp only [arcing, Seen.holder_eq ha, lawWith_map, law_get, show c (.inr a) = _ from cell, lawWith_seq, lawWith_sample, PMF.bind_map,
        PMF.map_comp, comp_def, law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure]
      exact this.symm
    | _ => rfl
  rw [onStore, onStore, e]
  refine Coupled.map ((coupled_support (Coupled.refl _)).mono ?_ le_rfl le_rfl)
  rintro r _ ⟨rfl, hr, -⟩
  exact ⟨rfl, rfl, o.step g key .read w h r hr⟩
theorem drawn_eq_put : onStore (fun _ => False) (code (p := p) ω g key .drawn) = onStore (fun _ => False) (code ω g key .put) := by
  funext x s u
  cases x with
  | arc n v U =>
    simp only [onStore, code, arcing, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_comp, comp_def,
      law_put_early (late := fun _ => False) id, PMF.pure_map, PMF.pure_bind]
  | _ => rfl

/-! ## Beside the parties of the shared lemma -/
variable (expandA : Rho → Mat)
/-- The parties with true answers. -/
def parties (x : Empty ⊕ (prep p ω).Ask) (st : (prep p ω).State) :
    PMF (Two (fun _ => Unit) Wrapped.Prep.Ask.Reply x × (prep p ω).State) :=
  law ((prep p ω).parties (fun y => call y) (World.plain g expandA).hash key.pub.pk ((prep p ω).trueAnswer g key.1.2 key.2) x st)
theorem law_served {Q' σ : Type} {R' : Q' → Type} (H : (x : Q') → σ → Shut (R' x × σ)) (c : Prog Q' R' α) (s : σ) :
    law (c.serve H s) = lawWith (fun x s => law (H x s)) c s := by
  induction c generalizing s with
  | ret a => exact Gyre.Online.law_pure _
  | draw l k ih => exact (Gyre.Online.law_bind (sample l) _).trans (by rw [Gyre.Online.law_sample]; exact congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (Gyre.Online.law_bind (H x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- The parties have had one nonce and one attempt for each settling, and their log holds signed messages. -/
def Kept (s : Seen p) (n : ℕ) (st : (prep p ω).State) : Prop :=
  st.nonces.length = n ∧ st.attempts.length = n ∧ st.stopped = false ∧ ∀ m ∈ st.log.map Prod.fst, m ∈ s.signed
theorem front_law {x : Ask p} (O : Name → Outcome) {n : ℕ} {st : (prep p ω).State} (k : Kept s n st) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ r.2 = r'.1.2.1 ∧ Kept (s.note x r.1) r'.1.2.2 r'.2) 1 0 (lateAns ω g key x s O)
      (lawWith (parties g key expandA) (front ω g key.pub x s (O, n)) st) := by
  cases x with
  | early | block | release => exact .pure ⟨rfl, rfl, k⟩
  | settle a msg ν =>
    obtain ⟨N, T, l, z⟩ := st
    obtain ⟨rfl, k2, rfl, k4⟩ := k
    dsimp only at k2 k4
    let κ := s.scene ω key.1.2 a ν
    have e1 : parties g key expandA (.inr (.nonce κ)) ⟨N, T, l, false⟩ = .pure ((), ⟨N ++ [⟨κ, (), false, none⟩], T, l, false⟩) :=
      (Gyre.Online.law_bind (sample _) _).trans (by rw [Gyre.Online.law_sample]; exact (PMF.pure_bind _ _).trans (Gyre.Online.law_pure _))
    have e2 : parties g key expandA (.inr (.attempt N.length () msg)) ⟨N ++ [⟨κ, (), false, none⟩], T, l, false⟩ =
        ((prep p ω).real g key.1.2 key.2 κ () () (muOf g key.pub.pk msg)).map fun r => (some r.1.1,
          ⟨N ++ [⟨κ, (), false, some N.length⟩], T ++ [⟨N.length, msg, r.1.1, r.1.2, r.2, false⟩], (msg, none) :: l, false⟩) := by
      simp only [parties, Wrapped.Prep.parties, List.getElem?_concat_length, Bool.false_eq_true, if_false, k2, List.set_append_right _ _ le_rfl,
        Nat.sub_self, List.set_cons_zero]
      exact (Gyre.Online.law_bind (sample _) _).trans (by rw [Gyre.Online.law_sample]; exact congrArg _ (funext fun _ => Gyre.Online.law_pure _))
    have e3 (v rel σ) : parties g key expandA (.inr (.reveal N.length))
        ⟨N ++ [⟨κ, (), false, some N.length⟩], T ++ [⟨N.length, msg, v, rel, σ, false⟩], (msg, none) :: l, false⟩ = .pure (some ((), rel),
          ⟨N ++ [⟨κ, (), true, some N.length⟩], T ++ [⟨N.length, msg, v, rel, σ, false⟩],
            (if rel.isSome then [(msg, σ)] else []) ++ (msg, none) :: l, false⟩) := by
      have : (T ++ [⟨N.length, msg, v, rel, σ, false⟩])[N.length]? = some ⟨N.length, msg, v, rel, σ, false⟩ := k2 ▸ List.getElem?_concat_length
      simp only [parties, Wrapped.Prep.parties, this, List.getElem?_concat_length, and_self, if_true, List.set_append_right _ _ le_rfl,
        Nat.sub_self, List.set_cons_zero]
      exact Gyre.Online.law_pure _
    have e : lawWith (parties g key expandA) (front ω g key.pub (.settle a msg ν) s (O, N.length)) ⟨N, T, l, false⟩ =
        (parties g key expandA (.inr (.nonce κ)) ⟨N, T, l, false⟩).bind fun r₁ =>
          (parties g key expandA (.inr (.attempt N.length () msg)) r₁.2).bind fun r₂ =>
            (parties g key expandA (.inr (.reveal N.length)) r₂.2).bind fun r₃ => .pure (((
              (r₂.1.getD 0).1, Wrapped.chal g (muOf g key.pub.pk msg) (r₂.1.getD 0).1),
                update O a (r₂.1.getD 0, r₃.1.bind (·.2)), N.length + 1), r₃.2) := rfl
    rw [e, e1, PMF.pure_bind, e2, PMF.bind_map]
    simp only [comp_def, e3, PMF.pure_bind, PMF.monad_map_eq_map, PMF.bind_map, lateAns]
    refine coupled_both _ _ _ fun x _ => ?_
    have v : (κ.settled ω key.1.2 g key.2 (muOf g key.pub.pk msg) x).1.1.1 = κ.top x := by
      simp only [Scene.settled]; split_ifs <;> rfl
    refine ⟨by simp only [Option.getD_some, v]; rfl, rfl, by simp, by simp [k2], rfl, fun m hm => ?_⟩
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · split_ifs at hm <;> simp_all [Seen.note]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (k4 m hm)
  | _ =>
    simp only [front, lateAns, lawWith_map, lawWith_sample, PMF.map_comp]
    exact coupled_both _ _ _ fun _ _ => ⟨rfl, rfl, k⟩
theorem host_le (A : Adversary p) : value ω Q (lateAns ω g key) (fun _ => (0, none)) (A key.pub) (wins g key.pub.pk) ≤
    law ((prep p ω).play g expandA (wrap ω g expandA Q A) key.1 key.2 ((prep p ω).trueAnswer g key.1.2 key.2)) True := by
  let B : Caller p ω (Bytes × Sig) := Prod.fst <$> (A key.pub).serve (σ := Seen p × (Name → Outcome) × ℕ) (fun x s =>
    if s.1.Allows ω Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> front ω g key.pub x s.1 s.2 else pure (none, s))
    ({}, fun _ => (0, none), 0)
  let f (r : (Bytes × Sig) × (prep p ω).State) : Shut Prop := accepts (LowerBounds.Exact.fixedHash g) 55 key.pub.pk r.1.1 r.1.2 >>=
    fun b => pure (b ∧ r.1.1 ∉ r.2.log.map Prod.fst ∧ r.2.stopped = false)
  have e : law ((prep p ω).play g expandA (wrap ω g expandA Q A) key.1 key.2 ((prep p ω).trueAnswer g key.1.2 key.2)) =
      (lawWith (parties g key expandA) B .empty).bind fun r => law (f r) :=
    (Gyre.Online.law_bind _ f).trans (congrArg (PMF.bind · _) (law_served _ B _))
  rw [e, ← mean_ind_true, mean_bind]
  unfold B
  rw [mean_lawWith_map, mean_lawWith_serve, value]
  refine mean_le_until (Doom := fun _ => False)
    (Rel := fun (u : Seen p × (Name → Outcome)) t => t.1.1 = u.1 ∧ t.1.2.1 = u.2 ∧ Kept u.1 t.1.2.2 t.2) (fun _ _ d => d.elim) ?_
    (fun r => wins_le_one ..) (fun _ _ d => d.elim) ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
  · rintro x ⟨s, O⟩ ⟨⟨_, _, n⟩, st⟩ ⟨rfl, rfl, k⟩ -
    simp only [ruled, under]
    split_ifs
    · rw [lawWith_map, PMF.map_comp]
      exact Coupled.map ((front_law g key expandA _ k).mono (fun r r' e => .inr ⟨congrArg some e.1, by rw [e.1]; rfl, e.2.1.symm, e.2.2⟩)
        le_rfl le_rfl)
    · rw [lawWith_pure, PMF.pure_map]; exact .pure (.inr ⟨rfl, rfl, rfl, k⟩)
  · rintro ⟨msg, σ⟩ ⟨s, O⟩ ⟨⟨_, _, n⟩, st⟩ ⟨rfl, rfl, k⟩
    simp only [f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, wins, accepted, ← mean_ind_true, ind_and, mean_mul_const,
      ind_pos k.2.2.1, mul_one]
    gcongr
    exact ind_mono fun h m => h (k.2.2.2 _ m)
end NunatakCores.Plain.Late

namespace NunatakCores.Plain
open Common Plain.Late
theorem stepLate (hr : Rounding) (hb : Behind) : StepLate := fun p ω H expandA Q A => by
  intro W
  rw [show detached ω H expandA Q A = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
    play ω H expandA Q A (a, s) (fun _ => copyEntry ω a.2) fun _ => True : Shut Prop) from rfl, pr_matrix,
    show (prep p ω).game H expandA (wrap ω H expandA Q A) = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
      (prep p ω).play H expandA (wrap ω H expandA Q A) a s ((prep p ω).trueAnswer H a.2 s) : Shut Prop) from rfl, pr_matrix]
  refine ENNReal.toReal_mono (mean_law_ne_top _ _) (mean_mono _ fun a _ => ?_)
  rw [law_play ω H expandA Q A (fun M _ => copyEntry ω M)]
  refine (mean_mono _ fun s _ => ?_).trans (law_draw _ _).ge
  have one := wins_le_one (p := p) H (KeyOnly.Key.pub (a, s)).pk
  exact (early_le hr hb Q H (a, s) _ one).trans <| (value_late Q _ (fun _ => True) _ _ _ _).le.trans <| (read_le H _ hr _ one).trans <|
    (value_late Q _ (fun _ => False) _ _ _ _).le.trans <| (by rw [drawn_eq_put]; exact (value_late Q _ (fun _ => True) _ _ _ _).le :
      _ ≤ value ω Q (onStore (fun _ => True) (code ω H (a, s) .put)) _ _ _).trans <| (lazy_le Q H _ _ one).trans (host_le H (a, s) expandA A)
end NunatakCores.Plain
