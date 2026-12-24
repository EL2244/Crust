import Model.TR.BxE
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K]
attribute [local irreducible] unifT

def Plain : BQ K → Prop
  | .eval _ (.vtag ..) => False | .eval _ c => hid c = false | .check _ c _ _ => hid c = false | .derive _ c => hid c = false
  | .ro c => hidC c = false | .vkey .. => False | .seal .. => False | _ => True
theorem Plain.easy {q : BQ K} (h : Plain q) : Easy q := by
  cases q with
  | eval _ c => cases c <;> first | trivial | exact h.elim
  | vkey => exact h.elim
  | «seal» => exact h.elim
  | _ => trivial
noncomputable def re (s : ISt K) (t : Table Bytes Y) (pd : List (Pend K)) : ISt K :=
  { s with τ := t, ro := s.ro.filter fun e => !hidC e.1, priv := s.priv.filter fun e => !hid e.1.2, pend := pd, early := [] }
def HidEq (s s' : ISt K) : Prop := (∀ n c, hid c = true → valAt s' n c = valAt s n c) ∧ s'.early = s.early
theorem HidEq.refl (s : ISt K) : HidEq s s := ⟨fun _ _ _ => rfl, rfl⟩
theorem HidEq.trans {a b d : ISt K} (h : HidEq a b) (h' : HidEq b d) : HidEq a d :=
  ⟨fun n c e => (h'.1 n c e).trans (h.1 n c e), h'.2.trans h.2⟩
theorem Plain.echo {q : BQ K} (h : Plain q) : echoQ q = false := by
  cases q with
  | eval _ c => cases c <;> first | rfl | cases h
  | check _ c => cases c <;> first | rfl | cases h
  | _ => rfl
theorem re_ro (s : ISt K) (t pd) {c : Call K} (h : hidC c = false) : look (re s t pd).ro c = look s.ro c :=
  bx_filter (fun c => !hidC c) (by simp [h])
theorem re_priv (s : ISt K) (t pd) {k : GK K} (h : hid k.2 = false) : look (re s t pd).priv k = look s.priv k :=
  bx_filter (fun k : GK K => !hid k.2) (by simp [h])
theorem re_bytes (s : ISt K) (t pd) (n : KN K) : (re s t pd).bytes n = s.bytes n := by cases n <;> rfl
theorem hid_ro {s : ISt K} {c : Call K} (h : hidC c = false) (z : Big) (l : List Y) : HidEq s { s with ro := (c, z) :: s.ro, seen := l } :=
  ⟨fun n u e => by cases n <;> first | rfl | exact bx_ne fun q => by rw [q] at h; exact absurd (e.symm.trans h) (by decide), rfl⟩
theorem hid_priv {s : ISt K} {k : GK K} (h : hid k.2 = false) (z : Big) (l : List Y) :
    HidEq s { s with priv := (k, z) :: s.priv, seen := l } :=
  ⟨fun n u e => by cases n <;> first | rfl | exact bx_ne fun q => by rw [q] at h; exact absurd (e.symm.trans h) (by decide), rfl⟩

theorem clash_re (s : ISt K) (t pd) {c : Call K} {b : Big} (h : S2.clash (re s t pd) c b) : S2.clash s c b := by
  obtain ⟨a, c', z, a', h1, h2⟩ := h
  have : hidC c' = false := by
    cases c' with
    | pub _ => rfl
    | key v u => cases u <;> first | rfl | exact a'.elim
  exact ⟨a, c', z, a', (re_ro s t pd this).symm.trans h1, h2⟩
theorem own_re (s : ISt K) (t pd) (c : Call K) : S2.own (re s t pd) c = S2.own s c := by cases c <;> rfl
theorem peek_re (s : ISt K) (t pd) (c : Call K) : (re s t pd).peek c = s.peek c := by
  unfold ISt.peek
  split
  · rename_i h
    rw [re_ro s t pd (by
      cases c with
      | pub _ => rfl
      | key v u => cases u <;> first | rfl | exact h.elim)]
  · rfl

def PC {α β : Type} (R : α → β → Prop) (T : KP K α) (T' : KP K β) : Prop :=
  ∀ (st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)) (k : KS K) (f : α × KS K → Rat) (g : β × KS K → Rat),
    (∀ a b k', R a b → f (a, k') ≤ g (b, k')) → (∀ r, 0 ≤ g r) → (T.run st k).E f ≤ (T'.run st k).E g
namespace PC
variable {α β γ : Type} {R : α → β → Prop}
theorem ret {a : α} {b : β} (h : R a b) : PC (K := K) R (.ret a) (.ret b) := fun _ _ f g H _ => by simpa [Prog.run] using H a b _ h
theorem fail {T' : KP K β} : PC R (Prog.fail : KP K α) T' := fun _ _ f g _ H => by
  simpa [Prog.fail, Prog.run] using E_nonneg _ H
theorem ask {q} {k : KemA K.toKem → KP K α} {k' : KemA K.toKem → KP K β} (h : ∀ a, PC R (k a) (k' a)) : PC R (.ask q k) (.ask q k') :=
  fun st s f g H1 H2 => by simp only [Prog.run, E_bind]; exact E_mono _ fun r => h r.1 st r.2 f g H1 H2
theorem same {d : Dist γ} {k : γ → KP K α} {k' : γ → KP K β} (h : ∀ a, PC R (k a) (k' a)) : PC R (.coin d k) (.coin d k') :=
  fun st s f g H1 H2 => by simp only [Prog.run, E_bind]; exact E_mono _ fun r => h r st s f g H1 H2
theorem ite {p p' : Prop} [Decidable p] [Decidable p'] {T : KP K α} {T' : KP K β} (hp : p' → p) (h : ¬ p → PC R T T') :
    PC R (if p then Prog.fail else T) (if p' then Prog.fail else T') := by
  by_cases c : p
  · simp only [c, if_true]; exact fail
  · rw [if_neg c, if_neg fun q => c (hp q)]; exact h c
theorem under (s : ISt K) (t pd) (n : KN K) {c : KCall K} (hc : hid c = false) {f : ISt K → Big → KP K α} {f' : ISt K → Big → KP K β}
    (h : ∀ s₁ z, HidEq s s₁ → s₁ = { s with priv := s₁.priv } → PC R (f s₁ z) (f' (re s₁ t pd) z)) :
    PC R (s.under n c f) ((re s t pd).under n c f') := fun st k F G H1 H2 => by
  unfold ISt.under; simp only [Prog.run, E_bind]
  have e' := re_priv s t pd (k := (n, c)) hc
  cases e : look s.priv (n, c) with
  | some z => rw [E_lazy_some e, E_lazy_some (e'.trans e)]; exact h s z (.refl s) rfl st k F G H1 H2
  | none =>
    rw [E_lazy_none e, E_lazy_none (e'.trans e)]
    refine E_mono _ fun z => ?_
    have := h _ z (hid_priv (s := s) (k := (n, c)) hc z s.seen) rfl st k F G H1 H2
    rwa [show re { s with priv := ((n, c), z) :: s.priv, seen := s.seen } t pd = { re s t pd with priv := ((n, c), z) :: (re s t pd).priv } by
      simp [re, List.filter_cons, hc]] at this
theorem call (s : ISt K) (t pd) {c : Call K} (hc : hidC c = false) {f : ISt K → Big → KP K α} {f' : ISt K → Big → KP K β}
    (h : ∀ s₁ z, HidEq s s₁ → s₁ = { s with ro := s₁.ro, seen := s₁.seen, priv := s₁.priv } → PC R (f s₁ z) (f' (re s₁ t pd) z)) :
    PC R (s.callG c f) ((re s t pd).callG c f') := by
  have fl : ∀ z l, re { s with ro := (c, z) :: s.ro, seen := l } t pd = { re s t pd with ro := (c, z) :: (re s t pd).ro, seen := l } :=
    fun z l => by simp [re, hc]
  cases o : ownC s c with
  | some n =>
    cases c with
    | pub => cases o
    | key v u => rw [call_own o, call_own (s := re s t pd) o]; exact under s t pd n hc fun s₁ z a b => h s₁ z a (by rw [b])
  | none =>
  have o' : ownC (re s t pd) c = none := by cases c <;> exact o
  cases e : look s.ro c with
  | some z => rw [call_some o e, call_some o' ((re_ro s t pd hc).trans e)]; exact h s z (.refl s) rfl
  | none =>
    have e' := (re_ro s t pd hc).trans e
    cases ha : apart c with
    | true => rw [call_apart o e ha, call_apart o' e' ha]; exact same fun z => ite (clash_re s t pd) fun _ => fl z _ ▸ h _ z (hid_ro hc z _) rfl
    | false => rw [call_key o e ha, call_key o' e' ha]; exact same fun z => fl z s.seen ▸ h _ z (hid_ro hc z _) rfl
attribute [local irreducible] ISt.callG lazy
theorem half (s : ISt K) (t pd) (n : KN K) {c : KCall K} (hc : hid c = false) {f : ISt K → KN K → KP K α} {f' : ISt K → KN K → KP K β}
    (h : ∀ s₁ u, HidEq s s₁ → s₁ = { s with ro := s₁.ro, seen := s₁.seen, priv := s₁.priv } → PC R (f s₁ u) (f' (re s₁ t pd) u)) :
    PC R (s.halfG n c f) ((re s t pd).halfG n c f') := by
  cases n with
  | val v => simp only [ISt.halfG]; exact call s t pd (c := .key v c) hc fun s₁ z a b => h s₁ _ a b
  | _ => exact h s _ (.refl s) rfl
end PC
attribute [local irreducible] ISt.callG lazy

def SRel (s : ISt K) (t : Table Bytes Y) (pd : List (Pend K)) (r r' : BA K × ISt K) : Prop := r'.1 = r.1 ∧ r'.2 = re r.2 t pd ∧ HidEq s r.2
theorem SRel.of {s s' : ISt K} {t pd} {a : BA K} (h : HidEq s s') : SRel s t pd (a, s') (a, re s' t pd) := ⟨rfl, rfl, h⟩
theorem pc_boxG (cd : Codec) (s : ISt K) (t pd) (q : BQ K) (hq : Plain q) (h1 : ∀ b, q ≠ .hash b) :
    PC (SRel s t pd) (boxG cd true s q) (boxG cd true (re s t pd) q) := by
  cases q with
  | hash x => exact absurd rfl (h1 x)
  | ro c =>
    simp only [boxG, own_re, peek_re]
    split
    · exact .ret (.of (.refl s))
    · exact PC.call s t pd hq fun s₁ z e _ => .ret (.of e)
  | ek u => exact .ask fun a => by cases a <;> first | exact .fail | exact .ret (.of (.refl s))
  | mention y => exact .ret (.of (s' := { s with seen := y :: s.seen }) (.refl s))
  | hedge p => exact .ret (.of (s' := s.push _) (.refl s))
  | tell h => exact .ret (.of (.refl s))
  | vkey => exact hq.elim
  | «seal» => exact hq.elim
  | sum sk b => exact .ret ⟨by simp only [show (re s t pd).name sk = s.name sk from rfl, re_bytes], rfl, .refl s⟩
  | derive h c =>
    simp only [boxG]
    rw [show (re s t pd).name h = s.name h from rfl]
    split
    · exact PC.call s t pd (c := .key _ _) hq fun s₁ z e _ => .ret (.of (s' := s₁.push _) e)
    · exact .ret (.of (s' := s.push _) (.refl s))
    · rw [re_priv s t pd (k := (_, _)) rfl]; split <;> exact .ret (.of (s' := s.push _) (.refl s))
    · exact .ret (.of (s' := s.push _) (.refl s))
  | enc cv tk i j p =>
    simp only [boxG]
    rw [show (re s t pd).encs = s.encs from rfl, show (re s t pd).name cv = s.name cv from rfl]
    split
    · exact .ret (.of (s' := s.push _) (.refl s))
    · refine .ask fun a => ?_
      cases a with
      | ct ct k => exact .ite id fun _ => .ret ⟨rfl, rfl, .refl s⟩
      | _ => exact .fail
  | encTo cv tk i j a =>
    simp only [boxG]
    rw [show (re s t pd).encs = s.encs from rfl, show (re s t pd).name cv = s.name cv from rfl]
    split
    · exact .ret (.of (s' := s.push _) (.refl s))
    · exact .same fun r => .ret ⟨rfl, rfl, .refl s⟩
  | dec u ct =>
    refine .ask fun a => ?_
    rw [show (re s t pd).made = s.made from rfl]
    split <;> first | exact .fail | exact .ret ⟨rfl, rfl, .refl s⟩
  | pair a c i j cx l r =>
    simp only [boxG]
    refine PC.half s t pd (s.name a) rfl fun s₁ u e₁ _ => PC.half s₁ t pd (s₁.name c) rfl fun s₂ v e₂ _ => ?_
    split <;> exact .ret (.of (s' := s₂.push _) (e₁.trans e₂))
  | eval h c =>
    have h1 : ∀ i j th w, c ≠ .vtag i j th w := fun _ _ _ _ e => by subst e; exact hq
    have hc : hid c = false := by cases c <;> first | exact hq | exact hq.elim
    rcases val_or (s.name h) with ⟨v, e⟩ | hv
    · simp only [boxG, e, show (re s t pd).name h = .val v from e]
      exact PC.call s t pd (c := .key _ _) hc fun s₁ z e _ => .ret (.of e)
    · by_cases h2 : ∃ e u, c = .nonce e u
      · obtain ⟨a, u, rfl⟩ := h2
        rw [eval_nonce cd s hv, eval_nonce cd (re s t pd) hv, show (re s t pd).name h = s.name h from rfl,
          re_priv s t pd (k := (s.name h, .nonce a u)) rfl]
        split
        · exact .ret (.of (.refl s))
        · exact .same fun z => .ite id fun _ => .ret ⟨rfl, by simp [re, List.filter_cons, hid], hid_priv rfl z _⟩
      · have h2 : ∀ e u, c ≠ .nonce e u := fun e u q => h2 ⟨e, u, q⟩
        rw [eval_sec cd s hv h1 h2, eval_sec cd (re s t pd) hv h1 h2]
        exact PC.under s t pd _ hc fun s₁ z e _ => .ret (.of e)
  | check h c n tag =>
    rcases val_or (s.name h) with ⟨v, e⟩ | hv
    · simp only [boxG, e, show (re s t pd).name h = .val v from e]
      exact PC.call s t pd (c := .key _ _) hq fun s₁ z e _ => .ret (.of e)
    · rw [check_sec cd s hv, check_sec cd (re s t pd) hv, show (re s t pd).name h = s.name h from rfl, re_priv s t pd (k := (s.name h, c)) hq]
      exact .ret (.of (.refl s))
theorem Same.eq {x : SB K} {z : RW K} (h : Same x z) : z.x = (re x.1 z.x.1.τ z.x.1.pend, x.2) := h.rest
theorem st_E {c : Cx} {x : SB K} (q : BQ K) (F : BA K × SB K → Rat) : (c.st K x q).E F =
    ((RO.early (boxG c.cd true) x.1 q).run (kstep K c.nk c.cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := E_map _ _ _
theorem kst_E {cd nk cm} {x : SB K} (q : BQ K) (F : BA K × SB K → Rat) : (kst K cd nk cm x q).E F =
    ((boxG cd true x.1 q).run (kstep K nk cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := E_map _ _ _
theorem PC.kst {c : Cx} {x x' : SB K} {q : BQ K} {R : BA K × ISt K → BA K × ISt K → Prop} (e : x'.2 = x.2) (hq : echoQ q = false)
    (h : PC R (boxG c.cd true x.1 q) (boxG c.cd true x'.1 q)) (f g : BA K × SB K → Rat)
    (H : ∀ r r', (c.st K x q).Supp r → R (r.1, r.2.1) (r'.1, r'.2.1) → r'.2.2 = r.2.2 → f r ≤ g r') (hg : ∀ r, 0 ≤ g r) :
    (c.st K x q).E f ≤ (E2E.TR.kst K c.cd c.nk c.cm x' q).E g := by
  rw [E_congr_supp (g := fun r => if (c.st K x q).Supp r then f r else 0) fun r hr => by simp only [hr, if_true]]
  generalize hP : (c.st K x q).Supp = P at H ⊢
  rw [st_E, kst_E, e, early_eq hq]
  refine h _ x.2 _ _ (fun a b k' r => ?_) fun r => hg _
  dsimp only; split
  · rename_i hs; exact H _ (b.1, (b.2, k')) hs r rfl
  · exact hg _

end E2E.TR
