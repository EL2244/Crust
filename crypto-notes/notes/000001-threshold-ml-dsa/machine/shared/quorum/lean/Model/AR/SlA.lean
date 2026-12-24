import Model.AR.SlDefs
import Model.AR.BxA
set_option linter.unusedSimpArgs false
namespace E2E.AR.Se
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.AR
variable {K : Kem1} {s b d : ISt K}
attribute [local irreducible] unifT

theorem look_none {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} : look τ x = none ↔ x ∉ τ.map (·.1) := by
  induction τ with
  | nil => simp [look]
  | cons e τ ih =>
    obtain ⟨a, u⟩ := e
    by_cases c : a = x
    · simp [look, c]
    · rw [bx_ne c, ih, List.map_cons, List.mem_cons]; exact ⟨fun h q => q.elim (fun q => c q.symm) h, fun h q => h (.inr q)⟩
theorem look_of_mem {X Z : Type} [DecidableEq X] {τ : Table X Z} (nd : (τ.map (·.1)).Nodup) {e : X × Z} (h : e ∈ τ) :
    look τ e.1 = some e.2 := by
  induction τ with
  | nil => cases h
  | cons a τ ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨a1, a2⟩ := a
    rcases List.mem_cons.1 h with q | h'
    · rw [q]; exact bx_self
    · have ne : a1 ≠ e.1 := fun q => nd.1 (List.mem_map.2 ⟨e, h', q.symm⟩)
      rw [bx_ne ne]; exact ih nd.2 h'
theorem some_cons {X Z : Type} [DecidableEq X] {τ : Table X Z} {e : X × Z} {x : X} :
    (look (e :: τ) x).isSome ↔ (look τ x).isSome ∨ x = e.1 := by
  obtain ⟨a, u⟩ := e; by_cases c : a = x
  · subst c; simp [look]
  · rw [bx_ne c]; simp [Ne.symm c]

structure Fr (s b : ISt K) : Prop where
  eq : b = { s with ro := b.ro, names := b.names, priv := b.priv, pend := b.pend, opened := b.opened, link := b.link }
  ro : ∀ c z, look s.ro c = some z → look b.ro c = some z
  apart : ∀ c, apart c = true → look b.ro c = look s.ro c
  hidE : ∀ n c, hid c = true → valAt b n c = valAt s n c
  names : ∃ l, b.names = s.names ++ l
  priv : ∀ k z, look s.priv k = some z → look b.priv k = some z
  nonce : ∀ n e l, look b.priv (n, .nonce e l) = look s.priv (n, .nonce e l)
  pend : ∀ e ∈ s.pend, e ∈ b.pend
  opened : ∀ n v, look s.opened n = some v → look b.opened n = some v
  key : ∀ n c z, ans s n c = some z → gkey b n c = gkey s n c
theorem Fr.ans (h : Fr s b) {n c z} (e : ans s n c = some z) : AR.ans b n c = some z := by
  unfold AR.ans at e ⊢; rw [h.key n c z e]; exact valAt_mono h.ro h.priv e
theorem Fr.refl (s : ISt K) : Fr s s :=
  ⟨rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ _ => rfl, ⟨[], by simp⟩, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h, fun _ _ h => h,
    fun _ _ _ _ => rfl⟩
theorem Fr.trans (h : Fr s b) (h' : Fr b d) : Fr s d :=
  ⟨by rw [h'.eq, h.eq], fun c z e => h'.ro c z (h.ro c z e), fun c e => (h'.apart c e).trans (h.apart c e),
    fun n c e => (h'.hidE n c e).trans (h.hidE n c e),
    by obtain ⟨l, e⟩ := h.names; obtain ⟨l', e'⟩ := h'.names; exact ⟨l ++ l', by rw [e', e, List.append_assoc]⟩,
    fun c z e => h'.priv c z (h.priv c z e), fun n e l => (h'.nonce n e l).trans (h.nonce n e l), fun e a => h'.pend e (h.pend e a),
    fun c z e => h'.opened c z (h.opened c z e), fun n c z e => (h'.key n c z (h.ans e)).trans (h.key n c z e)⟩
theorem Fr.growL (h : Fr s b) (k : KL K) (L : AK.LSt K) (lg : LGrow s.names.length k.L L) : Grow (s, k) (b, { k with L := L }) := by
  have e1 : b.τ = s.τ := by rw [h.eq]
  have e2 : b.encs = s.encs := by rw [h.eq]
  have e3 : b.made = s.made := by rw [h.eq]
  have e4 : b.decd = s.decd := by rw [h.eq]
  have e5 : b.seen = s.seen := by rw [h.eq]
  exact { tau := fun _ _ q => e1 ▸ q, ro := h.ro, names := h.names, encs := fun _ _ q => e2 ▸ q, made := fun _ q => e3 ▸ q
          priv := h.priv, pend := h.pend, opened := h.opened, seen := fun _ q => e5 ▸ q
          dec := fun p ct n d => ⟨e4 ▸ d.1, by have := d.2; unfold decN at this ⊢; dsimp only at this ⊢; rw [e3]; exact this⟩
          keys := fun _ _ q => q, ans := fun n c z q => ⟨h.ans q, h.key n c z q⟩, old_ct := fun _ _ q _ _ => e2 ▸ q
          old_nonce := fun n e l z q _ => (h.nonce n e l).symm.trans q, decd := fun _ q => e4 ▸ q, lg := lg
          early := fun n c z a _ q => by
            unfold seenAt at q ⊢; dsimp only at q ⊢; rw [h.hidE n c (echo_hid a), show b.early = s.early by rw [h.eq]]; exact q }
theorem Fr.grow (h : Fr s b) (k : KL K) : Grow (s, k) (b, k) := h.growL k k.L (.refl _ _)
theorem Fr.known (h : Fr s b) {th i w u} (k : s.Known th i w u) : b.Known th i w u := k.imp_right (bx_isSome h.priv)
theorem Fr.shell (s : ISt K) (l : List (KN K)) {p : List (Pend K)} (hp : ∀ e ∈ s.pend, e ∈ p) (lk) :
    Fr s { s with names := s.names ++ l, pend := p, link := lk } :=
  ⟨rfl, fun _ _ h => h, fun _ _ => rfl, fun n _ _ => by cases n <;> rfl, ⟨l, rfl⟩, fun _ _ h => h, fun _ _ _ => rfl, hp, fun _ _ h => h,
    fun n c _ _ => gkey_eq rfl n c⟩
theorem Fr.pl (s : ISt K) {p : List (Pend K)} (hp : ∀ e ∈ s.pend, e ∈ p) (lk) : Fr s { s with pend := p, link := lk } := by
  have := Fr.shell s [] hp lk; rwa [List.append_nil] at this
theorem Fr.addRo {c : Call K} (z : Big) (h : look s.ro c = none) (ha : AR.apart c = false) (hh : hidC c = false) :
    Fr s { s with ro := (c, z) :: s.ro } :=
  ⟨rfl, fun _ _ q => bx_keep h q, fun c' q => bx_ne fun e => (by rw [e, q] at ha; cases ha),
    fun n u e => (by cases n <;> first | rfl | exact bx_ne fun q => by rw [q] at hh; exact absurd (e.symm.trans hh) (by decide)),
    ⟨[], by simp⟩, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h, fun _ _ h => h, fun n c _ _ => gkey_eq rfl n c⟩
theorem Fr.addTag {n : KN K} {i j th w} (z : Big) (h : look s.priv (n, .vtag i j th w) = none) :
    Fr s { s with priv := ((n, .vtag i j th w), z) :: s.priv } :=
  ⟨rfl, fun _ _ h => h, fun _ _ => rfl,
    fun m u e => (by cases m <;> first | rfl | exact bx_ne fun q => by injection q with _ q; rw [← q] at e; cases e),
    ⟨[], by simp⟩, fun _ _ q => bx_keep h q, fun _ _ _ => bx_ne fun q => (by injection q with _ q; cases q), fun _ h => h, fun _ _ h => h,
    fun n c _ _ => gkey_eq rfl n c⟩
def Taken (s : ISt K) (x : KN K × Bytes) : Prop :=
  (∃ c u, c.kind = x.1.opens ∧ (Call.key x.2 c, u) ∈ s.ro) ∨ ∃ e ∈ s.opened, e.2 = x.2 ∧ e.1.opens = x.1.opens
theorem Fr.addOp {x : KN K × Bytes} (h : look s.opened x.1 = none) (hc : x.1.opens ≠ none → ¬ Taken s x) :
    Fr s { s with opened := x :: s.opened } := by
  refine ⟨rfl, fun _ _ h => h, fun _ _ => rfl, fun n _ _ => by cases n <;> rfl, ⟨[], by simp⟩, fun _ _ h => h, fun _ _ _ => rfl,
    fun _ h => h, fun _ _ q => bx_keep h q, fun n c z e => ?_⟩
  cases n with
  | val v =>
    have : ¬ (x.2 = v ∧ x.1.opens ≠ none ∧ x.1.opens = c.kind) := fun ⟨a1, a2, a3⟩ => hc a2 (by
      unfold AR.ans gkey at e; dsimp only at e
      cases o : s.owner v c with
      | none => rw [o] at e; exact .inl ⟨c, z, a3.symm, a1 ▸ bx_mem e⟩
      | some m => obtain ⟨b1, _, b3⟩ := owner_some o; exact .inr ⟨_, b1, a1.symm, b3.trans a3.symm⟩)
    simp only [gkey, ISt.owner]; rw [List.find?_cons_of_neg (by simpa using this)]
  | _ => rfl

def Own (b : ISt K) : Prop := ∀ e ∈ b.opened, look b.opened e.1 = some e.2 ∧ (e.1.opens ≠ none →
  (∀ c u, c.kind = e.1.opens → (Call.key e.2 c, u) ∉ b.ro) ∧ ∀ e' ∈ b.opened, e'.2 = e.2 → e'.1.opens = e.1.opens → e' = e)
theorem Own.addOp (o : Own s) {x : KN K × Bytes} (h : look s.opened x.1 = none) (hc : x.1.opens ≠ none → ¬ Taken s x) :
    Own { s with opened := x :: s.opened } := fun e he => by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨bx_self, fun a => ⟨fun c u k m => hc a (.inl ⟨c, u, k, m⟩), fun e' he' a1 a2 => ?_⟩⟩
    exact (List.mem_cons.1 he').elim id fun q => absurd (.inr ⟨e', q, a1, a2⟩) (hc a)
  · refine ⟨bx_keep h (o e he).1, fun a => ⟨((o e he).2 a).1, fun e' he' a1 a2 => ?_⟩⟩
    rcases List.mem_cons.1 he' with q | he'
    · subst q; exact absurd (.inr ⟨e, ‹e ∈ s.opened›, a1.symm, a2.symm⟩) (hc (a2 ▸ a))
    · exact ((o e he).2 a).2 e' he' a1 a2
theorem Own.addRo (o : Own s) {v : Bytes} {c : KCall K} (z : Big) (h : noOwn c = true) : Own { s with ro := (.key v c, z) :: s.ro } :=
  fun e he => ⟨(o e he).1, fun a => ⟨fun c' u k m => (List.mem_cons.1 m).elim (fun q => by
    cases q; rcases (opens_cases a).2 with q | q | q <;> (rw [q] at k; simp [noOwn, k] at h)) (((o e he).2 a).1 c' u k), ((o e he).2 a).2⟩⟩
structure Wk (b : ISt K) : Prop where
  opened : ∀ n v, look b.opened n = some v → n.opens ≠ none ∨
    ∃ th i w ids l, n = .vk th i w ids l ∧ n ∈ b.names ∧ ∀ u ∈ ids.zip l, b.Known th i w u
  own : Own b
  cls : (b.link.map (·.1)).Nodup ∧ ∀ e ∈ b.link, e.1.opens = some .seed ∧ e.2.1.opens = some .seed ∧ look b.link e.2.1 = none ∧
    ((look b.opened e.1).isSome ↔ (look b.opened e.2.1).isSome)
  tagop : ∀ k i j th w, (look b.opened (.der k (.vtag i j th w))).isSome → (look b.priv (k, .vtag i j th w)).isSome
  hsec : ∀ e ∈ b.pend, ∀ a ∈ e.hs, Secret a
  sent : SentOk b

noncomputable def re (s : ISt K) (t : Table Bytes Y) (pd : List (Pend K)) : ISt K :=
  { s with τ := t, ro := s.ro.filter fun e => !hidC e.1, priv := s.priv.filter fun e => !hid e.1.2, pend := pd, early := [] }
theorem re_ro (s : ISt K) (t pd) {c : Call K} (h : hidC c = false) : look (re s t pd).ro c = look s.ro c :=
  bx_filter (fun c => !hidC c) (by simp [h])
theorem re_priv (s : ISt K) (t pd) {k : GK K} (h : hid k.2 = false) : look (re s t pd).priv k = look s.priv k :=
  bx_filter (fun k : GK K => !hid k.2) (by simp [h])
theorem re_known (s : ISt K) (t pd th i w) (a : Id × KN K) : (re s t pd).Known th i w a ↔ s.Known th i w a := by
  unfold ISt.Known; rw [re_priv s t pd (k := (a.2, .vtag a.1 i th w)) rfl]
theorem re_bytes (s : ISt K) (t pd) (n : KN K) : (re s t pd).bytes n = s.bytes n := by cases n <;> rfl
theorem re_vals (s : ISt K) (t pd) (l) : (re s t pd).vals l = s.vals l := by simp only [ISt.vals, re_bytes]
theorem re_due (s : ISt K) (t pd) : (re s t pd).due = s.due := by
  unfold ISt.due; congr 1; refine List.filter_congr fun n _ => ?_
  cases n <;> simp only [re_known, re_bytes]
theorem re_tagOf (s : ISt K) (t pd th i w) : (re s t pd).tagOf th i w = s.tagOf th i w := by
  funext ⟨j, n⟩; cases n <;> first | rfl | (simp only [ISt.tagOf]; rw [re_priv s t pd rfl])
theorem bytes_sec {n : KN K} (h : isVal n = false) : s.bytes n = look s.opened n := by cases n <;> first | rfl | cases h

def PC {α β : Type} (R : α → β → Prop) (T : KP K α) (T' : KP K β) : Prop :=
  ∀ (st : Step (RO.KSt K.toKem) (KemQ K.toKem) (KemA K.toKem)) (k : RO.KSt K.toKem) (f : α × RO.KSt K.toKem → Rat)
    (g : β × RO.KSt K.toKem → Rat),
    (∀ a b, R a b → f (a, k) ≤ g (b, k)) → (∀ r, 0 ≤ g r) → (T.run st k).E f ≤ (T'.run st k).E g
namespace PC
variable {α β γ : Type} {R : α → β → Prop}
theorem ret {a : α} {b : β} (h : R a b) : PC (K := K) R (.ret a) (.ret b) := fun _ _ f g H _ => by simpa [Prog.run] using H a b h
theorem fail {T' : KP K β} : PC R (Prog.fail : KP K α) T' := fun _ _ f g _ H => by
  simpa [Prog.fail, Prog.run] using E_nonneg _ H
theorem same {d : Dist γ} {k : γ → KP K α} {k' : γ → KP K β} (h : ∀ a, PC R (k a) (k' a)) : PC R (.coin d k) (.coin d k') :=
  fun st s f g H1 H2 => by simp only [Prog.run, E_bind]; exact E_mono _ fun r => h r st s f g H1 H2
theorem bind {δ : Type} {S : γ → δ → Prop} {T : KP K α} {T' : KP K β} {k : α → KP K γ} {k' : β → KP K δ} (h : PC R T T')
    (H : ∀ a b, R a b → PC S (k a) (k' b)) : PC S (T.bind k) (T'.bind k') := fun st s f g H1 H2 => by
  rw [Prog.E_run_bind, Prog.E_run_bind]
  exact h st s _ _ (fun a b r => H a b r st s f g H1 H2) fun _ => E_nonneg _ H2
theorem ite {p p' : Prop} [Decidable p] [Decidable p'] {T : KP K α} {T' : KP K β} (hp : p' → p) (h : ¬ p → PC R T T') :
    PC R (if p then Prog.fail else T) (if p' then Prog.fail else T') := by
  by_cases c : p
  · simp only [c, if_true]; exact fail
  · rw [if_neg c, if_neg fun q => c (hp q)]; exact h c
theorem call (t pd) {v : Bytes} {c : KCall K} (hc : hid c = false) (ho : noOwn c = true) (ha : apart (.key v c) = false) (W : Wk s)
    {f : ISt K → Big → KP K α} {f' : ISt K → Big → KP K β}
    (h : ∀ b z, Fr s b → Wk b → b = { s with ro := b.ro } → look b.ro (.key v c) = some z → PC R (f b z) (f' (re b t pd) z)) :
    PC R (s.call (.key v c) f) ((re s t pd).call (.key v c) f') := by
  have o : ∀ s : ISt K, ownC s (.key v c) = none := fun s => owner_no ho v
  cases e : look s.ro (.key v c) with
  | some z => rw [call_some (o _) e, call_some (o _) ((re_ro s t pd (c := .key v c) hc).trans e)]; exact h s z (.refl s) W rfl e
  | none =>
    rw [call_key (o _) e ha, call_key (o _) ((re_ro s t pd (c := .key v c) hc).trans e) ha]
    refine same fun z => ?_
    have := h { s with ro := (.key v c, z) :: s.ro } z (.addRo z e ha hc) ⟨W.opened, W.own.addRo z ho, W.cls, W.tagop, W.hsec, W.sent⟩ rfl bx_self
    refine cast (congrArg (fun u => PC R _ (f' u z)) ?_) this
    simp [re, hidC, hc]
end PC

end E2E.AR.Se
