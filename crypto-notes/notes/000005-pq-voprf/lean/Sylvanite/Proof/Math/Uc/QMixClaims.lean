import Sylvanite.Proof.Math.Uc.QMixClaimsPure
import Sylvanite.Proof.Math.Uc.QMixBase
import Sylvanite.Proof.Math.Uc.Defs
/-! Two keys under one reference, zeros and unfit sessions are rare in world 1. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF Privacy
open Function (partialInv)
open Sylvanite.Comp hiding pure

section Frame
variable {Q O : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S} {Y : Engine M W Leak}

def wLoadCalls : (Op R M ⊕ Q) ⊕ Call (fun _ : Q => False) → ℕ :=
  Sum.elim (fun _ => 0) fun | .cli q => q.wLoad | _ => 0
def wStartCalls : (Op R M ⊕ Q) ⊕ Call (fun _ : Q => False) → ℕ :=
  Sum.elim (fun _ => 0) fun | .cli q => q.wStart | _ => 0

/-- How a step changes the lists and the flag for zeros. -/
structure Frame (q : (Op R M ⊕ Q) ⊕ Call fun _ : Q => False) (s s' : Mid D) : Prop where
  asked : s.asked ⊆ s'.asked
  loaded : s.loaded ⊆ s'.loaded
  loads : s'.loaded.length ≤ s.loaded.length + wLoadCalls q
  starts : s'.asked.length ≤ s.asked.length + wStartCalls q
  zero : (∀ j r, q ≠ .inr (.cli (.finish j r))) → s'.flags.zero → s.flags.zero

theorem Frame.same {q : (Op R M ⊕ Q) ⊕ Call fun _ : Q => False} {s s' : Mid D} (a : s'.asked = s.asked)
    (l : s'.loaded = s.loaded) (z : (∀ j r, q ≠ .inr (.cli (.finish j r))) → s'.flags.zero → s.flags.zero) :
    Frame q s s' :=
  ⟨a ▸ fun _ h => h, l ▸ fun _ h => h, l ▸ le_self_add, a ▸ le_self_add, z⟩

theorem ends_of_map {X β γ : Type} {RX : X → Type} (c : Comp X RX β) {f : β → γ} {P : γ → Prop}
    (h : ∀ a, P (f a)) : (f <$> c).Ends P := Ends.bind' c fun a => .pure _ (h a)

theorem step_lists (v out made lim q s t) :
    (step D Y v out made lim q (s, t)).Ends fun o => Frame q s o.2.1 := by
  have id' : ∀ {q : (Op R M ⊕ Q) ⊕ Call fun _ : Q => False}, Frame q s s := .same rfl rfl fun _ h => h
  have live : ∀ q i d, (onLive D Y v q i d (s, t)).Ends fun o => Frame (M := M) (.inr q) s o.2.1 := by
    intro q i d; unfold onLive; split_ifs
    exacts [ends_of_map _ fun _ => id', .pure _ id']
  have pass : ∀ l₀ l l' r t, (passOn D Y v l l' r (s, t)).Ends fun o =>
      Frame (M := M) (.inr (.cli (.load l₀))) s o.2.1 :=
    fun _ _ _ _ _ => ends_of_map _ fun _ => .same rfl rfl fun _ h => h
  have kp : ∀ l₀ l ck (s' : Mid D), s'.asked = s.asked → s'.loaded = (l, ck) :: s.loaded →
      (s'.flags.zero → s.flags.zero) → Frame (M := M) (.inr (.cli (.load l₀))) s s' := fun _ _ _ s' a l z =>
    ⟨a ▸ fun _ h => h, l ▸ List.subset_cons_self .., l ▸ le_rfl, a ▸ le_self_add, fun _ => z⟩
  rcases q with ((I | q) | q) | q
  iterate 3 exact ends_of_map _ fun _ => id'
  rcases q with ⟨_, h⟩ | src | i | i | ⟨i, _, _⟩ | ⟨i, _, _⟩ | ⟨i, _, _, _⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tag, xs⟩ | ⟨j, r⟩
  · exact h.elim
  · exact .pure _ (.same rfl rfl fun _ h => h)
  · exact live (.corrupt i) _ _
  · exact live (.upkeep i) _ _
  · exact live (.eval i _ _) _ _
  · exact live (.value i _ _) _ _
  · exact live (.check i _ _ _) _ _
  · refine Ends.bind' _ ?_
    rintro ⟨⟨l, _ | ck⟩, t'⟩
    · exact .pure _ (.same rfl rfl fun _ h => h)
    dsimp only
    split_ifs
    · exact pass ..
    · exact .pure _ (.same rfl rfl fun _ h => h)
    · exact ends_of_map _ fun _ => kp _ _ ck _ rfl rfl id
  · simp only [step, answer]
    split_ifs
    · exact pass ..
    · refine ends_of_map _ ?_
      rintro ⟨⟨l, _ | ck⟩, t'⟩
      exacts [.same rfl rfl fun _ h => h, kp _ _ ck _ rfl rfl id]
    · exact .pure _ (.same rfl rfl fun _ h => h)
  · simp only [step, answer]
    split
    · exact .pure _ (.same rfl rfl fun _ h => h)
    · exact ends_of_map _ fun _ => .same rfl rfl fun _ h => h
    · exact ends_of_map _ fun _ => ⟨List.subset_cons_self .., fun _ h => h, le_self_add, le_rfl, fun _ h => h⟩
  · simp only [step, answer]
    split
    · exact .pure _ id'
    split_ifs
    · exact .pure _ id'
    refine Ends.bind (P := fun o => o.2.1.asked = s.asked ∧ o.2.1.loaded = s.loaded) ?_
      fun o ho => .pure _ (.same ho.1 ho.2 fun h => (h _ _ rfl).elim)
    split
    · exact ends_of_map _ fun _ => ⟨rfl, rfl⟩
    · refine Ends.bind' _ ?_
      rintro ⟨⟨⟨l, _ | ls⟩, st⟩, t'⟩
      · exact .pure _ ⟨rfl, rfl⟩
      · exact Ends.bind' _ fun _ => .pure _ ⟨rfl, rfl⟩
end Frame

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} {T : Final.Setting C (Nz C c k)} {α β : Type}
  {M : Reg Bytes} {V : Eng C c k RR M} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)}
  {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {blank : Digest} {nameOf : Site → Option (Name C)} {H : ∀ z, RZ C c k QR RR z} {τ : Fix P}

theorem Runs.of_ends {p : (Wd V blank).M.Prog α} {Q : α → Prop} (h : p.Ends Q) (τ) :
    Runs T V blank H p τ fun o => Q o.1 := by
  induction h generalizing τ with
  | pure a ha => exact .pure ha
  | query x f _ ih => exact (Runs.triv (ask x) τ).bind fun a τ' _ => ih a τ'
  | sample d f _ ih => exact .sample fun b _ => ih b τ

/-- The point of `x` is zero or cancels the key. -/
def ZeroAt (H : ∀ z, RZ C c k QR RR z) (key : Key P) (kid : Digest) (t : C.hashes.Tag) (x : C.hashes.Input) : Prop :=
  (C.suite (Nz C c k)).IsZero key (rd H (.inl (.inl (.ht kid t)))) (rd H (.inl (.inl (.h1 kid t x))))

def okZ (H : ∀ z, RZ C c k QR RR z) : ∀ x : ΩQ C c k QR, ΩR C c k RR x → Prop
  | .inl z, r => r = H z
  | _, _ => True

theorem runs_out (hN : Naming T nameOf) (s kid) (δ : P.F) (t x) :
    Runs T V blank H (outd V blank nameOf s (kref C kid, labelOf δ, T.W.tag t, T.W.input x)) τ fun o =>
      o.1 = none → (τ.lookup kid).join = none ∨ ∃ key, (τ.lookup kid).join = some key ∧
        (C.hashes.toH (rd H (.inl (.inl (.ht kid t)))) = none ∨ ZeroAt H key kid t x) := by
  simp only [outd, outWide, hN kid δ t x]
  have : (one₀ (RR := RR) T.W T.Good (.inr (kid, δ, t, x)) τ).EndsOn (fun z r => r = H z) fun o =>
      o.1 = none → (τ.lookup kid).join = none ∨ ∃ key, (τ.lookup kid).join = some key ∧
        (C.hashes.toH (rd H (.inl (.inl (.ht kid t)))) = none ∨ ZeroAt H key kid t x) := by
    simp only [one₀]
    split
    · next e => exact .pure _ fun _ => .inl e
    next key e =>
    refine EndsOn.map (EndsOn.bind (P := fun o => o = none →
      C.hashes.toH (rd H (.inl (.inl (.ht kid t)))) = none ∨ ZeroAt H key kid t x) ?_ ?_)
    · refine (EndsOn.ask _).bind ?_
      rintro _ rfl
      split
      · next h eh =>
        refine (EndsOn.ask _).bind ?_
        rintro _ rfl
        refine .pure _ fun e => .inr ⟨h, eh, ?_⟩
        by_contra n
        have := e.symm.trans (if_neg n); cases this
      · next eh => exact .pure _ fun _ => .inl (Option.eq_none_iff_forall_ne_some.2 eh)
    · rintro (_ | s) h
      · exact .pure _ fun _ => .inr ⟨key, e, h rfl⟩
      · exact EndsOn.map ((EndsOn.triv _ _).mono fun _ _ h => by cases h)
  exact EndsOn.bind ((this.subst (ok' := okZ H)
    fun z => EndsOn.ask (ok := okZ H) (.inl z)).subst
    (by rintro (z | z) <;> exact .query _ _ fun _ e => .pure _ e)) fun _ e => .pure _ e

theorem runs_outs {γ : Type} {f : γ → (Wd V blank).M.Prog (Option α)} {B : γ → Prop} (l : List γ)
    (h : ∀ a ∈ l, Runs T V blank H (f a) τ fun o => o.2 = τ ∧ (o.1 = none → B a)) :
    Runs T V blank H (l.mapM f) τ fun o => o.2 = τ ∧ (none ∈ o.1 → ∃ a ∈ l, B a) := by
  induction l with
  | nil => exact .pure ⟨rfl, by simp⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a (.head _)).bind ?_
    rintro y _ ⟨rfl, hy⟩
    refine (ih fun b hb => h b (.tail _ hb)).bind fun ys _ e => .pure ⟨e.1, fun m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · exact ⟨a, .head _, hy m.symm⟩
    · obtain ⟨b, hb, h⟩ := e.2 m; exact ⟨b, .tail _ hb, h⟩

variable (T H) in
/-- The flag for zeros names a key and a point. -/
def Zeros (s : Mid (Dum T ι code)) : Prop :=
  s.flags.zero → ∃ l ck₀ ck t xs x, (l, ck₀) ∈ s.loaded ∧ ck₀.kid = ck.kid ∧ (ck, T.W.tag t, xs) ∈ s.asked ∧
    T.W.input x ∈ xs ∧ xs.length ≤ P.nMain ∧ ZeroAt H ((C.suite _).keyOf T.Good ck₀.K) ck.kid t x

theorem kref_inj {a b : Digest} (h : kref C a = kref C b) : a = b := encD_injective (List.cons.inj h).2

variable {F : Faithful T V} {made s t}

theorem Base.exists_full (h : Base ι code blank F H made s t τ) {l ck} (hl : (l, ck) ∈ s.loaded) :
    ∃ pk r ck', (Load.full pk r, ck') ∈ s.loaded ∧ ck'.kid = ck.kid := by
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩
  · exact ⟨pk, r, ck, hl, rfl⟩
  · obtain ⟨-, -, e, hv⟩ := h.loaded _ _ hl
    obtain ⟨pk, r', ck', h1, h2⟩ := h.valid _ hv
    exact ⟨pk, r', ck', h1, kref_inj (h2.trans e.symm)⟩

theorem step_zeros (hN : Naming T nameOf) (v lim q)
    (h : Base ι code blank F H made s t τ) (hz : Zeros T H s) :
    Runs T V blank H (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim q (s, t)) τ fun o =>
      Zeros T H o.1.2.1 := by
  have keep : ∀ s' : Mid (Dum T ι code), s.asked ⊆ s'.asked → s.loaded ⊆ s'.loaded → s.flags.zero →
      ∃ l ck₀ ck t xs x, (l, ck₀) ∈ s'.loaded ∧ ck₀.kid = ck.kid ∧ (ck, T.W.tag t, xs) ∈ s'.asked ∧
        T.W.input x ∈ xs ∧ xs.length ≤ P.nMain ∧ ZeroAt H ((C.suite _).keyOf T.Good ck₀.K) ck.kid t x :=
    fun s' a b z => let ⟨l, c₀, c, t, xs, x, h1, h2, h3, h4⟩ := hz z; ⟨l, c₀, c, t, xs, x, b h1, h2, a h3, h4⟩
  by_cases hq : ∀ j r, q ≠ .inr (.cli (.finish j r))
  · exact (Runs.of_ends (step_lists ..) τ).mono fun o e z => keep _ e.asked e.loaded (e.zero hq z)
  push Not at hq
  obtain ⟨j, r, rfl⟩ := hq
  simp only [step, answer]
  split
  · exact .pure hz
  rename_i e he
  split_ifs
  · exact .pure hz
  refine Runs.map ?_
  split
  · exact .map ((Runs.triv ..).mono fun _ _ => hz)
  rename_i e st
  have mem : some (Sum.inr (e, st)) ∈ s.sessions :=
    List.mem_of_getElem? (Option.join_eq_some_iff.1 he)
  obtain ⟨ck, tg, ha, href, htag, hh, hlen, hx, -⟩ := h.sessions e st mem
  obtain ⟨val, hI, -⟩ := h.inv
  refine (runs_any F (Q := fun o => ∀ ls ∈ o.1.2, ∀ a ∈ ls, ∃ δ : P.F, a = labelOf δ)
    (EndsOn.map ((EndsOn.triv _ _).mono ?_)) hI).bind ?_
  · rintro ⟨⟨l, _ | d⟩, st'⟩ - ls hl a ha <;> cases hl
    obtain ⟨δ, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨δ, rfl⟩
  rintro ⟨⟨⟨l, _ | ls⟩, st'⟩, t'⟩ τ' ⟨hl, -, -, eτ⟩ <;> obtain rfl : τ = τ' := eτ.symm
  · exact .pure hz
  refine (runs_outs (B := fun p => ∃ x key, T.W.input x = p.1 ∧ (List.lookup ck.kid τ).join = some key ∧
    ZeroAt H key ck.kid tg x) _ ?_).bind ?_
  · rintro ⟨x, a⟩ hp
    obtain ⟨δ, rfl⟩ := hl _ rfl a (List.of_mem_zip hp).2
    obtain ⟨x, rfl⟩ : ∃ y, T.W.input y = x := ⟨⟨x, hx x (List.of_mem_zip hp).1⟩, rfl⟩
    rw [href, ← htag]
    refine ((Runs.out ..).and (runs_out hN _ ck.kid δ tg x)).mono fun o e => ⟨e.1, fun n => ?_⟩
    obtain ⟨l₀, hl₀⟩ := h.asked _ ha
    obtain ⟨pk, r', ck', h1, h2⟩ := h.exists_full hl₀
    rcases e.2 n with e | ⟨key, e, e' | e'⟩
    · exact (h.fixes _ _ _ h1 (h2 ▸ e)).elim
    · exact (hh e').elim
    · exact ⟨x, key, rfl, e, e'⟩
  · rintro ys _ ⟨-, hy⟩
    refine .pure ?_
    rintro (z | z)
    · exact hz z
    obtain ⟨p, hp, x, key, e1, e2, e3⟩ := hy z
    obtain ⟨pk, r', ck₀, h1, h2, rfl⟩ := h.fixed _ _ e2
    exact ⟨_, ck₀, ck, tg, e.inputs, x, h1, h2, htag ▸ ha, e1 ▸ (List.of_mem_zip hp).1, hlen.le, e3⟩

/-! ### The test for unfit sessions -/

theorem Reads.bind {refs} {p : Comp Bytes (RB Bytes Block) α} {p' f f'} (h : Reads T refs p p')
    (hf : ∀ a, Reads (α := β) T refs (f a) (f' a)) : Reads T refs (p >>= f) (p' >>= f') :=
  ⟨h.only.bind (m := 0) fun a => (hf a).only, fun O => by
    rw [Comp.subst_bind, Comp.eval_bind, Comp.eval_bind, h.eval]; exact congrArg _ (funext fun a => (hf a).eval O)⟩

theorem Reads.pure {refs} (a : α) : Reads T refs (.pure a) (.pure a) := ⟨.pure _ _, fun _ => rfl⟩

theorem Lowers.one (hι : Lowers T ι) {refs q kid} (h : kidOf q = some kid) (hk : kref C kid ∉ refs) :
    Reads T refs (ι (.inr q)) (ask q) :=
  ⟨(hι.keyed refs q kid h hk).1.mono_weight fun b => by
    by_cases h2 : fgn T.β refs b = true
    · have : Passed T.β (Seen refs) b := fun x hx => .inr (by
        simpa [fgn, hx, Option.any_eq_true] using h2)
      simp [wKept, this]
    · unfold wKept; rw [if_neg h2]; split_ifs <;> simp, fun O => by rw [(hι.keyed refs q kid h hk).2, subst_ask]⟩

open Classical in
theorem Lowers.keyedProg (hι : Lowers T ι) {refs kid} (hk : kref C kid ∉ refs) {p : (C.suite (Nz C c k)).M α}
    (hp : p.Cost (fun q => if kidOf (C := C) (N := Nz C c k) (.inl q) = some kid then 0 else 1) 0) :
    Reads T refs ((up p).subst ι) ((C.seeding _).lift p) := by
  induction p with
  | pure a => exact .pure a
  | sample d f ih =>
    exact ⟨.sample _ _ _ fun b => (ih b (hp.of_sample b)).only,
      fun O => congrArg d.bind (funext fun b => (ih b (hp.of_sample b)).eval O)⟩
  | query q f ih =>
    obtain ⟨h0, hf⟩ := hp.of_query
    have e : kidOf (C := C) (N := Nz C c k) (.inl q) = some kid := by by_contra n; simp [n] at h0
    have := (hι.one e hk).bind fun r => ih r ((hf r).mono (by omega))
    rcases q with (_ | _ | _ | _ | _ | _) | q <;> first | exact this | cases e

/-- The typed test. -/
noncomputable def unfitT : List (CK C c k × Bytes × List Bytes) → (C.seeding (Nz C c k)).M Bool
  | [] => .pure false
  | a :: l => (match partialInv T.W.tag a.2.1, partialInv T.W.inputs a.2.2 with
      | some t, some xs => (C.seeding _).lift (unfit (S := C.suite _) T.Good a.1 t xs)
      | _, _ => .pure false) >>= fun b => unfitT l >>= fun b' => .pure (b || b')

theorem reads_unfit (hι : Lowers T ι) {refs} {A : List (CK C c k × Bytes × List Bytes)}
    (h : ∀ a ∈ A, kref C a.1.kid ∉ refs) : Reads T refs (unfitJ T.W T.Good ι A) (unfitT (T := T) A) := by
  classical
  induction A with
  | nil => exact .pure _
  | cons a A ih =>
    refine Reads.bind ?_ fun b => (ih fun b hb => h b (.tail _ hb)).bind fun _ => .pure _
    unfold testStart
    split
    · next t xs e e' =>
      simp only [e, e']
      refine hι.keyedProg (h a (.head _)) ?_
      unfold unfit
      split_ifs
      swap; · exact .pure _ _
      refine Cost.bind (n := 0) (m := 0) ((Cost.ask _).mono (by simp [kidOf])) fun r => ?_
      split
      · refine Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
        exact (Suite.cost_forFin (m := 0) fun i =>
          Cost.map ((Cost.ask _).mono (by simp [kidOf])) _).mono (by simp)
      · exact .pure _ _
    · next n =>
      split
      · exact (n _ _ ‹_› ‹_›).elim
      · exact .pure _

theorem unfitT_true {G} {A : List (CK C c k × Bytes × List Bytes)}
    (h : true ∈ ((unfitT (T := T) A).eval G).support) : ∃ ck t xs, (ck, T.W.tag t, T.W.inputs xs) ∈ A ∧
      ((¬ ∃ w : P.PkWit, w.Encrypts ck.K ∧ T.Good w) ∨ ∃ i, (C.suite (Nz C c k)).IsZero
        ((C.suite _).keyOf T.Good ck.K) (G (.inl (.inl (.ht ck.kid t)))) (G (.inl (.inl (.h1 ck.kid t (xs i)))))) := by
  induction A with
  | nil => simp [unfitT] at h
  | cons a A ih =>
    simp only [unfitT, Comp.eval_bind, PMF.mem_support_bind_iff, eval_pure, PMF.mem_support_pure_iff] at h
    obtain ⟨b, hb, b', hb', e⟩ := h
    cases b'
    swap
    · obtain ⟨ck, t, xs, h1, h2⟩ := ih hb'; exact ⟨ck, t, xs, .tail _ h1, h2⟩
    obtain rfl : b = true := by simpa using e.symm
    split at hb
    swap; · simp at hb
    rename_i t xs e e'
    rw [Seeding.lift, eval_subst_of (Seeding.induced G) _ _ (fun q => eval_of_val (Seeding.val_base G q))] at hb
    erw [eval_unfit] at hb
    refine ⟨a.1, t, xs, by rw [partialInv_some e, partialInv_some e']; exact .head _, ?_⟩
    by_contra m
    obtain ⟨m₁, m⟩ := not_or.1 m
    obtain ⟨h, eh, n⟩ := (@of_decide_eq_true _ (_) ((PMF.mem_support_pure_iff _ _).1 hb).symm).resolve_left m₁
    exact n ⟨not_not.1 m₁, fun i => not_or.1 fun z => m ⟨i, h, eh, z⟩⟩

/-! ### The bound -/

variable {v : Bool} {u : ℕ} {lim : ℕ∞} {Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α}
  {qH qU qE qV qL qS qF Tq : ℕ}

theorem Base.gave (h : Base ι code blank F H made s t τ) (l ck) (hl : (l, ck) ∈ s.loaded) :
    Gave T (upH H) l ck := by
  have := (h.loaded l ck hl).2
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩
  exacts [this, this.1]

theorem runs_claims (F : Faithful T V) (hι : Lowers T ι) (hN : Naming T nameOf)
    (hZ : Bound Z qH u qU qE qV qL qS qF) (H) :
    Runs T V blank H (judgedGame T V ι code blank nameOf v u lim Z (unfitJ T.W T.Good ι)) [] fun o =>
      o.1.1.2.flags.bind ∨ o.1.1.2.flags.zero ∨ o.1.2 = true →
      o.1.1.2.loaded.length ≤ qL ∧ o.1.1.2.asked.length ≤ qS ∧
      (Claim.Unsound (Z := C.seeding _) T.Good (upH H) (suspect (P := P) T o.1.1.2.loaded) ∨
      Claim.Bad (Claim.keyAt (Z := C.seeding _) T.Good (upH H))
        (Claim.hasOn (Z := C.seeding _) (upH H) (listed T (upH H) o.1.1.2.loaded o.1.1.2.asked))) := by
  have e : judgedGame T V ι code blank nameOf v u lim Z (unfitJ T.W T.Good ι) =
      (firstKeys (S := Sch T ι) (Yd V blank) v u ((Yd V blank).init, {}) >>=
        fun o => (o.1, ·) <$> tell (Yd V blank) (.names (Inside.refs o.1)) o.2) >>= fun o =>
      Z.sim (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) o.1 lim) ({}, o.2) >>= fun a =>
        (fun b => ((a.1, a.2.1), b.1)) <$> onOracle (Yd V blank) a.2.1.patch (unfitJ T.W T.Good ι a.2.1.asked) a.2.2 := by
    simp only [judgedGame, midJ, bind_assoc, bind_map_left]
  rw [e]
  refine (start_base (code := code) F H).bind fun ⟨made, t⟩ τ h₀ => ?_
  have len : ∀ (μ : Mid (Dum T ι code) → ℕ) w n, Z.Cost w n → μ {} = 0 →
      (∀ q s s', Frame (M := M) q s s' → μ s' ≤ μ s + w q) →
      Runs T V blank H (Z.sim (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim) ({}, t)) τ
        fun o => μ o.1.2.1 ≤ n := fun μ w n hw h0 hμ =>
    (Runs.of_ends (Ends.sim_measure (ι := Unit) (fun s _ => μ s.1)
      (fun q s => (step_lists v _ made lim q s.1 s.2).mono fun o e _ => hμ _ _ _ e) hw _) τ).mono
      fun o e => by simpa [h0] using e ()
  refine (((len (·.loaded.length) wLoadCalls qL (hZ.load.mono_weight fun x => by
      rcases x with q | (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | _) <;> simp) rfl fun _ _ _ e => e.loads).and
    (len (·.asked.length) wStartCalls qS (hZ.start.mono_weight fun x => by
      rcases x with q | (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | _) <;> simp) rfl fun _ _ _ e => e.starts)).and
    (Runs.sim (I := fun s τ => Base ι code blank F H made s.1 s.2 τ ∧ Zeros T H s.1) Z
      (fun q s τ h => (step_base hι H made q s.1 s.2 τ h.1).and (step_zeros hN v lim q h.1 h.2))
      (s := ({}, t)) ⟨h₀, fun z => False.elim z⟩)).bind ?_
  rintro ⟨a, s, t⟩ τ ⟨⟨h1, h2⟩, hB, hz⟩
  obtain ⟨val, hI, -⟩ := hB.inv
  refine .map ((runs_reads F hB.patch (reads_unfit hι fun a ha => ?_) hI).mono fun o ho ev => ⟨h1, h2, ?_⟩)
  · obtain ⟨l, hl⟩ := hB.asked a ha
    exact (hB.loaded _ _ hl).1
  have hd := T.costPk.det
  by_cases hb : s.flags.bind
  · obtain ⟨a, ha, b, hb, e, ne⟩ := hB.bind.1 hb
    exact .inr (bad_of_two hd hB.gave ha hb e ne)
  rcases ev.resolve_left hb with z | z
  · obtain ⟨l, ck₀, ck, t, xs, x, a1, a2, a3, a4, a5, a6⟩ := hz z
    exact .inr (bad_of_point hd hB.gave a1 a2 a3 a4 a5 a6)
  obtain ⟨ck, t, xs, ha, hu⟩ := unfitT_true (T := T) ((show o.1.1 = true from z) ▸ ho.1)
  obtain ⟨l, hl⟩ := hB.asked _ ha
  rcases hu with hu | ⟨i, hu⟩
  · obtain ⟨pk, r, ck', m, e⟩ := hB.exists_full hl
    obtain rfl : ck' = ck := by_contra fun n => hb (hB.bind.2 ⟨_, m, _, hl, e, n⟩)
    exact .inl (unsound_suspect hd hB.gave ⟨pk, r, _, m, hu⟩)
  · exact .inr (bad_of_point hd hB.gave hl rfl ha (List.mem_ofFn.2 ⟨i, rfl⟩) (List.length_ofFn).le hu)

end Sylvanite.Final.Uc.Mix
