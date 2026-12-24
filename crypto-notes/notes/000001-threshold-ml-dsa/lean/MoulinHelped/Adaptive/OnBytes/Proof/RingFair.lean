import MoulinHelped.Adaptive.OnBytes.Proof.SharpPlan
import MoulinHelped.Proof.SharpFairBase
/-! # The unseeded safe keeps a caller fair, and counts its reads -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Over
open Classical Function Shared.Games Moulin.Proof Common
open MoulinHelped.Linking.Fairly (Mon Obeys obeys_run)
variable {G : Setup} {β γ M : Type}

/-- The code makes no call of ML-KEM, and its values meet P. -/
def Aside : Sf G β → (β → Prop) → Prop
  | .ret a, P => P a
  | .draw _ k, P => ∀ b, Aside (k b) P
  | .ask (.inl _) _, _ => False
  | .ask (.inr _) k, P => ∀ r, Aside (k r) P
theorem Aside.obeys {w : Mon M (RingCall.Reply (G := G))} {m : M} {p : Sf G β} {P} (h : Aside p P) :
    Obeys (w.side _) m p fun a m' => m' = m ∧ P a := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [h.elim, ⟨trivial, fun r _ => ih r (h r)⟩]
theorem Aside.bind {p : Sf G β} {f : β → Sf G γ} {P S} (h : Aside p P) (u : ∀ a, P a → Aside (f a) S) : Aside (p >>= f) S := by
  show Aside (p.bind f) S
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [h.elim, fun r => ih r (h r)]
theorem Aside.map {p : Sf G β} {f : β → γ} {P} {S : γ → Prop} (h : Aside p P) (u : ∀ a, P a → S (f a)) : Aside (f <$> p) S := h.bind u
theorem aside_pub (f : Fun) : Aside (Safe.pub (G := G) f) fun _ => True := fun _ => trivial
theorem aside_fresh (n : ℕ) : Aside (G := G) (fresh n) fun _ => True := fun _ => trivial
theorem aside_each (n : ℕ) (f : Fin n → Sf G β) (h : ∀ i, Aside (f i) fun _ => True) : Aside (each n f) fun _ => True := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih _ fun i => h i.succ).bind fun _ _ => trivial
theorem aside_room (s : Safe G) (n : ℕ) : Aside (s.room false n) fun t => t.kems = s.kems := by
  unfold Safe.room; split_ifs <;> rfl
theorem aside_next (s : Safe G) (n : ℕ) : Aside (s.next false n) fun r => r.2.kems = s.kems :=
  (aside_room s n).bind fun _ e => (aside_fresh n).map fun _ _ => e
theorem aside_reveal (coins : ℕ → Bytes) (l : List ℕ) (s : Safe G) : Aside (l.foldlM (Safe.reveal coins) s) fun t => t.kems = s.kems := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih =>
    rw [List.foldlM_cons]
    refine Aside.bind (P := fun t => t.kems = s.kems) ?_ fun t e => e ▸ ih t
    unfold Safe.reveal
    cases (s.sources[n]?.filter (·.coin = none)) with
    | none => rfl
    | some x => exact (aside_fresh 64).map fun _ _ => rfl
/-- The calls of the safe that reach ML-KEM. -/
def Deep : SecretCall G → Prop | .ask _ | .enc _ | .pair .. | .outside .. | .fall .. => True | _ => False
theorem aside_answer (k : Kit G) (s : Safe G) (x : SecretCall G) (h : ¬ Deep x) : Aside (s.answer k false x) fun r => r.2.kems = s.kems := by
  cases x with
  | ask | enc | pair | outside | fall => exact (h trivial).elim
  | hedge | disclose | source => rfl
  | nonce => exact aside_next s 64
  | seed => exact (aside_next s 64).map fun _ e => e
  | hash | run | tag | check | commitHash | onlinePad => exact (aside_pub _).map fun _ _ => rfl
  | draws n x =>
    show Aside (x.input.elim _ _) _
    cases x.input; exacts [rfl, (aside_pub _).map fun _ _ => rfl]
  | dither | wide => refine Aside.map (P := fun _ => True) (aside_each _ _ fun _ => ?_) fun _ _ => rfl; exact aside_pub _
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · show Aside (x.input.elim _ _) _
      cases x.input; exacts [rfl, (aside_pub _).map fun _ _ => rfl]
    · exact (aside_pub _).map fun _ _ => rfl
/-- A public call is one call of the PRF at ML-KEM, or no call of it. -/
theorem ask_cases (s : Safe G) (f : Fun) : (∃ key w y, ∃ e : f = .prf key w y, s.ask f = e ▸ Safe.ringed (.ask key y)) ∨ Aside (s.ask f) fun _ => True := by
  cases f with
  | hash y => exact .inr (aside_pub _)
  | prf key w y =>
    by_cases c : w = label "pair"
    · exact .inl ⟨key, w, y, rfl, if_pos c⟩
    · refine .inr ?_; rw [show s.ask (.prf key w y) = _ from if_neg c]; exact aside_pub _
  | g w y =>
    refine .inr ?_
    simp only [Safe.ask]; split
    exacts [fun _ => trivial, aside_pub _]

/-! ## Fairness -/
abbrev Got := List (Bytes × ℕ)
def onSec : Mon Got (SecretCall.Reply (G := G)) := ⟨Sec.fair, Sec.sized, Sec.got⟩
def onRing : Mon Got (RingCall.Reply (G := G)) := ⟨Rg.fair, Rg.sized, Rg.got⟩
theorem obeys_of {l : Got} {p : Prog (SecretCall G) SecretCall.Reply β} (h : Fair l p) : Obeys onSec l p fun _ _ => True := by
  induction p generalizing l with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem fair_of {l : Got} {p : Prog (RingCall G) RingCall.Reply β} (h : Obeys onRing l p fun _ _ => True) : RingFair l p := by
  induction p generalizing l with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
/-- Each ciphertext that the caller got has its place among the KEM secrets, and its number at ML-KEM. -/
def Tied (m m' : Got) (l : List (ℕ ⊕ Bytes)) : Prop := ∀ x ∈ m, ∃ e, l[x.2]? = some e ∧ ∀ a, e = .inl a → (x.1, a) ∈ m'
theorem Tied.grow {m m' n' : Got} {l} (h : Tied m m' l) (c : Bytes) (e : ℕ ⊕ Bytes) (u : m' ⊆ n') (v : ∀ a, e = .inl a → (c, a) ∈ n') :
    Tied ((c, l.length) :: m) n' (l ++ [e]) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨e, by simp, v⟩
  · obtain ⟨e', a, b⟩ := h x hx
    exact ⟨e', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], fun c d => u (b c d)⟩
theorem fair_step (k : Kit G) (len : ∀ y m, (k.K.enc y m).1.length = 1568) (x : SecretCall G) (s : Safe G) (m m' : Got) (j : Tied m m' s.kems)
    (o : Sec.fair m x) : Obeys (onRing.side _) m' (s.answer k false x) fun r m'' => Sec.sized x r.1 ∧ Tied (Sec.got m x r.1) m'' r.2.kems := by
  by_cases d : Deep x
  swap
  · refine (aside_answer k s x d).obeys.mono fun r _ ⟨e, e'⟩ => ?_
    subst e; rw [e']
    cases x <;> first | exact ⟨trivial, j⟩ | exact (d trivial).elim
  cases x with
  | ask f =>
    rcases ask_cases s f with ⟨key, w, y, rfl, e⟩ | a
    · show Obeys _ _ (_ <$> s.ask _) _
      rw [e]; exact ⟨trivial, fun _ _ => ⟨trivial, j⟩⟩
    · exact (a.map (S := fun r => r.2 = s) fun _ _ => rfl).obeys.mono fun r _ ⟨e, e'⟩ => ⟨trivial, by subst e; rw [e']; exact j⟩
  | enc h =>
    rcases h with h | key
    · show Obeys _ _ (s.owner.elim _ _) _
      cases s.owner with
      | none => exact ⟨nofun, j⟩
      | some g =>
        refine ⟨rfl, fun r f => ?_⟩
        rcases r with _ | x
        · exact ((aside_next s 32).map (S := fun r => r.1 = none ∧ r.2.kems = s.kems) fun _ e => ⟨rfl, e⟩).obeys.mono fun r _ ⟨e, e₁, e₂⟩ => by
            subst e; rw [e₁, e₂]; exact ⟨nofun, j⟩
        · exact ((aside_room s 32).map (S := fun r => r.1 = some (x.1, s.kems.length) ∧ r.2.kems = s.kems ++ [.inl x.2])
            fun _ e => ⟨congrArg (fun l : List _ => some (x.1, l.length)) e, congrArg (· ++ _) e⟩).obeys.mono fun r _ ⟨e, e₁, e₂⟩ => by
            subst e; rw [e₁, e₂]
            exact ⟨fun y hy => by cases hy; exact f x rfl, j.grow _ _ (List.subset_cons_self ..) fun a e => by cases e; exact List.mem_cons_self ..⟩
    · exact ((aside_next s 32).map (S := fun r => ∃ c b, r.1 = some (c, s.kems.length) ∧ c.length = 1568 ∧ r.2.kems = s.kems ++ [.inr b])
        fun _ e => ⟨_, _, congrArg (fun l : List _ => some (_, l.length)) e, len .., congrArg (· ++ _) e⟩).obeys.mono
        fun r _ ⟨e, c, b, e₁, l, e₂⟩ => by
          subst e; rw [e₁, e₂]
          exact ⟨fun y hy => by cases hy; exact l, j.grow _ _ (fun _ u => u) nofun⟩
  | pair h ct n x y =>
    obtain ⟨o₁, c, hc, o₂⟩ := o
    obtain ⟨e, he, u⟩ := j _ hc
    show Obeys _ _ ((s.kems.getD n (.inr [])).elim _ _ >>= _) _
    rw [List.getD_eq_getElem?_getD, show s.kems[n]? = some e from he]
    rcases e with a | b
    · exact ⟨⟨c, u a rfl, o₂⟩, fun _ _ => ⟨o₁, fun _ _ => ⟨trivial, j⟩⟩⟩
    · exact ⟨trivial, fun _ _ => ⟨o₁, fun _ _ => ⟨trivial, j⟩⟩⟩
  | outside h ct y => exact ⟨o, fun _ _ => ⟨trivial, j⟩⟩
  | fall h set pads =>
    refine ⟨trivial, fun r _ => ?_⟩
    refine (Aside.obeys (P := fun r => r.2.kems = s.kems) ?_).mono fun r _ ⟨e, e'⟩ => ⟨trivial, by subst e; rw [e']; exact j⟩
    exact (aside_reveal r.2 _ s).bind fun _ e => by exact e
  | _ => exact d.elim

/-! ## Counts -/
def countSec : Mon (ℕ × ℕ) (SecretCall.Reply (G := G)) :=
  ⟨fun m x => (Sec.isOra x).toNat ≤ m.1 ∧ (!Sec.isOra x).toNat ≤ m.2, fun _ _ => True, fun m x _ => (m.1 - (Sec.isOra x).toNat, m.2 - (!Sec.isOra x).toNat)⟩
def countRing : Mon ℕ (RingCall.Reply (G := G)) := ⟨fun c x => (Rg.reads x).toNat ≤ c, fun _ _ => True, fun c x _ => c - (Rg.reads x).toNat⟩
theorem counted_of {q N : ℕ} {p : Prog (SecretCall G) SecretCall.Reply β} (h : Law.Calls Sec.isOra p q) (h' : Law.Calls (!Sec.isOra ·) p N) :
    Obeys countSec (q, N) p fun _ _ => True := by
  induction p generalizing q N with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨⟨h.1, h'.1⟩, fun r _ => ih r (h.2 r) (h'.2 r)⟩
theorem calls_of {c : ℕ} {p : Prog (RingCall G) RingCall.Reply β} (h : Obeys countRing c p fun _ _ => True) : Law.Calls Rg.reads p c := by
  induction p generalizing c with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
theorem count_step (k : Kit G) (x : SecretCall G) (s : Safe G) (m : ℕ × ℕ) (c : ℕ) (j : m.1 + 2 * m.2 ≤ c) (o : countSec.ok m x) :
    Obeys (countRing.side _) c (s.answer k false x) fun r c' => True ∧ (countSec.upd m x r.1).1 + 2 * (countSec.upd m x r.1).2 ≤ c' := by
  have same (r) : (countSec.upd m x r).1 + 2 * (countSec.upd m x r).2 ≤ c := by simp only [countSec]; omega
  have quiet {P} (a : Aside (s.answer k false x) P) : Obeys (countRing.side _) c (s.answer k false x)
      fun r c' => True ∧ (countSec.upd m x r.1).1 + 2 * (countSec.upd m x r.1).2 ≤ c' := a.obeys.mono fun r _ e => ⟨trivial, e.1 ▸ same _⟩
  by_cases d : Deep x
  swap
  · exact quiet (aside_answer k s x d)
  obtain ⟨o₁, o₂⟩ := o
  cases x with
  | ask f =>
    rcases ask_cases s f with ⟨key, w, y, rfl, e⟩ | a
    · show Obeys _ _ (_ <$> s.ask _) _
      rw [e]
      change 1 ≤ m.1 at o₁
      exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨trivial, show m.1 - 1 + 2 * (m.2 - 0) ≤ c - 1 by omega⟩⟩
    · exact quiet (a.map (S := fun _ => True) fun _ _ => trivial)
  | enc h =>
    rcases h with h | key
    · show Obeys _ _ (s.owner.elim _ _) _
      cases s.owner with
      | none => exact ⟨trivial, same none⟩
      | some g =>
        refine ⟨Nat.zero_le _, fun r _ => ?_⟩
        rcases r with _ | x
        · exact ((aside_next s 32).map (S := fun _ => True) fun _ _ => trivial).obeys.mono fun r _ e => ⟨trivial, e.1 ▸ same r.1⟩
        · exact ((aside_room s 32).map (S := fun _ => True) fun _ _ => trivial).obeys.mono fun r _ e => ⟨trivial, e.1 ▸ same r.1⟩
    · exact quiet ((aside_next s 32).map (S := fun _ => True) fun _ _ => trivial)
  | pair h ct n x y =>
    change 1 ≤ m.2 at o₂
    show Obeys _ _ ((s.kems.getD n (.inr [])).elim _ _ >>= _) _
    rcases s.kems.getD n (.inr []) with a | b
    all_goals exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨show 1 ≤ c - 1 by omega, fun _ _ =>
      ⟨trivial, show m.1 - 0 + 2 * (m.2 - 1) ≤ c - 1 - 1 by omega⟩⟩⟩
  | outside h ct y =>
    change 1 ≤ m.2 at o₂
    exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨trivial, show m.1 - 0 + 2 * (m.2 - 1) ≤ c - 1 by omega⟩⟩
  | fall h set pads =>
    refine ⟨Nat.zero_le _, fun r _ => ?_⟩
    refine (Aside.obeys (P := fun _ => True) ?_).mono fun r _ e => ⟨trivial, e.1 ▸ same r.1⟩
    exact (aside_reveal r.2 _ s).bind fun _ _ => by exact trivial
  | _ => exact d.elim
end MoulinHelped.Adaptive.OnBytes.Linking.Over
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Over MoulinHelped.Linking.Fairly
theorem safeFair : SafeFair := fun _ k _ =>
  ⟨fun len h pk => Over.fair_of (obeys_run (w := Over.onSec) (m := []) (safe k false) (fun m m' s => Tied m m' s.kems) (fun _ m => nomatch m)
      (fun x s m m' j o => fair_step k len x s m m' j o) (fun _ _ _ => trivial) (fun i => obeys_of (h i)) (i := pk)),
    fun q N h h' pk => calls_of (obeys_run (w := countSec) (m := (q, N)) (safe k false) (fun m c _ => m.1 + 2 * m.2 ≤ c) (le_refl _)
      (fun x s m c j o => count_step k x s m c j o) (fun _ _ _ => trivial) (fun i => counted_of (h i) (h' i)) (i := pk))⟩
end MoulinHelped.Adaptive.OnBytes.Linking
