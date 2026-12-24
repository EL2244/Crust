import Gyre.Records.Quantum.Proof.ScrubBase
import Common.Tools.Calls
/-! # Honest code uses a link key only beside its ciphertext, in a mask or a gift

Two runs of the code may get different keys for one ciphertext. They make the same calls but for these keys, and return the same result. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α α' β β' : Type}

/-- A call that neither gives nor takes a link key. -/
def Keyless : Service p.N π ⊕ In p π → Prop
  | .inl (.link ..) | .inl (.wrap ..) | .inl (.decaps ..) | .inr (.mask false ..) | .inr (.give ..) => False
  | _ => True
/-- No encapsulation on both sides, or one ciphertext with related keys. -/
def Both (K : π.kem.CT → Key → Key → Prop) (e e' : Option (π.kem.CT × Key)) : Prop :=
  e = none ∧ e' = none ∨ ∃ ct v v', e = some (ct, v) ∧ e' = some (ct, v') ∧ K ct v v'
/-- The two programs make the same draws and calls, up to keys related by `K`, with at most `n` encapsulations outside the links. -/
inductive Twin (K : π.kem.CT → Key → Key → Prop) (R : α → β → Prop) : ℕ → Code p π α → Code p π β → Prop
  | ret {n a b} : R a b → Twin K R n (.ret a) (.ret b)
  | draw {n} {γ : Type} (q : PMF γ) (k k') : (∀ c, Twin K R n (k c) (k' c)) → Twin K R n (.draw q k) (.draw q k')
  | plain {n} (x) (k k') : Keyless x → (∀ r, Twin K R n (k r) (k' r)) → Twin K R n (.ask x k) (.ask x k')
  | link {n} (t a) (k k') : (∀ e e', Both K e e' → Twin K R n (k e) (k' e')) →
      Twin K R n (.ask (.inl (.link t a)) k) (.ask (.inl (.link t a)) k')
  | wrap {n} (a ek) (k k') : (∀ e e', Both K e e' → Twin K R n (k e) (k' e')) →
      Twin K R (n + 1) (.ask (.inl (.wrap a ek)) k) (.ask (.inl (.wrap a ek)) k')
  | decaps {n} (a ct) (k k') : (∀ v v', K ct v v' → Twin K R n (k v) (k' v')) →
      Twin K R n (.ask (.inl (.decaps a ct)) k) (.ask (.inl (.decaps a ct)) k')
  | mask {n} (v v' ct sid i l κ) (k k') : K ct v v' → (∀ r, Twin K R n (k r) (k' r)) →
      Twin K R n (.ask (.inr (.mask false v ct sid i l κ)) k) (.ask (.inr (.mask false v' ct sid i l κ)) k')
  | give {n} (v v' ct sid V i j) (k k') : K ct v v' → (∀ r, Twin K R n (k r) (k' r)) →
      Twin K R n (.ask (.inr (.give v ct sid V i j)) k) (.ask (.inr (.give v' ct sid V i j)) k')
variable {K : π.kem.CT → Key → Key → Prop} {R : α → β → Prop} {n n' : ℕ} {c : Code p π α} {c' : Code p π β}
theorem Twin.bind {R' : α' → β' → Prop} {f : α → Code p π α'} {f' : β → Code p π β'} (h : Twin K R n c c')
    (hf : ∀ a b, R a b → Twin K R' n' (f a) (f' b)) : ∀ {k}, n + n' ≤ k → Twin K R' k (c >>= f) (c' >>= f') := by
  have up {n k} {c : Code p π α'} {c' : Code p π β'} (h : Twin K R' n c c') (hk : n ≤ k) : Twin K R' k c c' := by
    induction h generalizing k with
    | ret h => exact .ret h
    | draw q _ _ _ ih => exact .draw q _ _ fun c => ih c hk
    | plain x _ _ h _ ih => exact .plain x _ _ h fun r => ih r hk
    | link t a _ _ _ ih => exact .link t a _ _ fun e e' h => ih e e' h hk
    | wrap a ek _ _ _ ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.lt_of_lt_of_le (Nat.succ_pos _) hk)
      exact .wrap a ek _ _ fun e e' h => ih e e' h (Nat.le_of_succ_le_succ hk)
    | decaps a ct _ _ _ ih => exact .decaps a ct _ _ fun e e' h => ih e e' h hk
    | mask v v' ct sid i l κ _ _ h _ ih => exact .mask v v' ct sid i l κ _ _ h fun r => ih r hk
    | give v v' ct sid V i j _ _ h _ ih => exact .give v v' ct sid V i j _ _ h fun r => ih r hk
  induction h with
  | ret h => exact fun hk => up (hf _ _ h) (by omega)
  | draw q _ _ _ ih => exact fun hk => .draw q _ _ fun c => ih c hk
  | plain x _ _ h _ ih => exact fun hk => .plain x _ _ h fun r => ih r hk
  | link t a _ _ _ ih => exact fun hk => .link t a _ _ fun e e' h => ih e e' h hk
  | wrap a ek _ _ _ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < k by omega)
    exact .wrap a ek _ _ fun e e' h => ih e e' h (by omega)
  | decaps a ct _ _ _ ih => exact fun hk => .decaps a ct _ _ fun e e' h => ih e e' h hk
  | mask v v' ct sid i l κ _ _ h _ ih => exact fun hk => .mask v v' ct sid i l κ _ _ h fun r => ih r hk
  | give v v' ct sid V i j _ _ h _ ih => exact fun hk => .give v v' ct sid V i j _ _ h fun r => ih r hk
theorem Twin.map {R' : α' → β' → Prop} {f : α → α'} {f' : β → β'} (h : Twin K R n c c') (hf : ∀ a b, R a b → R' (f a) (f' b)) :
    Twin K R' n (f <$> c) (f' <$> c') := h.bind (n' := 0) (fun a b r => .ret (hf a b r)) le_rfl
theorem Twin.each {k : ℕ} {R : Fin k → α → β → Prop} {f : Fin k → Code p π α} {f' : Fin k → Code p π β}
    (h : ∀ i, Twin K (R i) n (f i) (f' i)) : Twin K (fun v v' => ∀ i, R i (v i) (v' i)) (k * n) (each k f) (each k f') := by
  induction k with
  | zero => exact .ret fun i => i.elim0
  | succ k ih =>
    exact (h 0).bind (n' := k * n) (fun a b r => (ih (R := fun i => R i.succ) fun i => h i.succ).bind (n' := 0)
      (fun v v' hv => .ret fun i => Fin.cases r hv i) le_rfl) (by rw [Nat.succ_mul, Nat.add_comm])
theorem both (e : Option (π.kem.CT × Key)) : Both (fun _ v v' => v = v') e e := by
  rcases e with _ | ⟨ct, v⟩
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨ct, v, v, rfl, rfl, rfl⟩]
/-- The count of encapsulations outside the links. -/
theorem Twin.calls (h : Twin (fun _ v v' => v = v') R n c c') : c.Calls isWrap n := by
  induction h with
  | ret => trivial
  | draw _ _ _ _ ih => exact ih
  | plain x _ _ h _ ih =>
    have : isWrap x = false := by
      rcases x with x | x
      · cases x <;> first | rfl | exact h.elim
      · rfl
    exact ⟨by simp [this], fun r => by simpa [this] using ih r⟩
  | link _ _ _ _ _ ih => exact ⟨Nat.zero_le _, fun e => ih e e (both e)⟩
  | wrap _ _ _ _ _ ih => exact ⟨Nat.succ_pos _, fun e => ih e e (both e)⟩
  | decaps _ _ _ _ _ ih => exact ⟨Nat.zero_le _, fun e => ih e e rfl⟩
  | mask _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨Nat.zero_le _, ih⟩

/-- Two runs of one program return the same result. -/
def Even (K : π.kem.CT → Key → Key → Prop) (n : ℕ) (c : Code p π α) : Prop := Twin K Eq n c c
theorem Even.pure (a : α) : Even K n (pure a : Code p π α) := .ret rfl
theorem Even.seq {f : α → Code p π β} (h : Even K 0 c) (hf : ∀ a, Even K n (f a)) : Even K n (c >>= f) :=
  Twin.bind h (fun a _ e => e ▸ hf a) (Nat.zero_add n).le
theorem Even.map {f : α → β} (h : Even K n c) : Even K n (f <$> c) := Twin.map h fun _ _ e => e ▸ rfl
theorem Even.up (h : Even K 0 c) : Even K n c := by
  have := h.seq (n := n) fun a => .pure a
  rwa [bind_pure] at this
theorem Even.use {x : Service p.N π} (h : Keyless (.inl x)) : Even K n (use x) := .plain _ _ _ h fun _ => .ret rfl
theorem Even.ask {x : In p π} (h : Keyless (.inr x)) : Even K n (ask x) := .plain _ _ _ h fun _ => .ret rfl
theorem Even.hash (x : Node p π) : Even K n (hash x) := .ask trivial
theorem Even.closed (c : Prog Empty Nil α) : Even (p := p) K n (closed c) := by
  induction c with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l _ _ ih
  | ask x k ih => exact x.elim
theorem Twin.eachEq {k : ℕ} {f f' : Fin k → Code p π α} (h : ∀ i, Twin K Eq 0 (f i) (f' i)) : Twin K Eq n (Common.each k f) (Common.each k f') := by
  have := (Twin.each h).bind (R' := Eq) (n' := 0) (f := pure) (f' := pure) (fun _ _ e => .ret (funext e)) (k := n) (by simp)
  rwa [bind_pure, bind_pure] at this
theorem Even.each {k : ℕ} {f : Fin k → Code p π α} (h : ∀ i, Even K 0 (f i)) : Even K n (each k f) := Twin.eachEq h
theorem Even.elim {γ : Type} (o : Option γ) {a : Code p π α} {f : γ → Code p π α} (ha : Even K n a) (hf : ∀ c, Even K n (f c)) :
    Even K n (o.elim a f) := by cases o; exacts [ha, hf _]
theorem Even.mapM {f : β → Code p π α} (l : List β) (h : ∀ b, Even K 0 (f b)) : Even K n (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons b l ih => rw [List.mapM_cons]; exact (h b).seq fun _ => Twin.bind (n' := 0) ih (fun _ _ e => e ▸ .ret rfl) le_rfl
theorem Even.foldlM {f : α → β → Code p π α} (l : List β) (h : ∀ a b, Even K 0 (f a b)) (a : α) : Even K n (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).seq ih

variable {enc : Use × Digest → Bytes}
theorem e_signOn (i u x) : Even K n (signOn (p := p) enc i u x) := (Even.hash _).seq fun _ => .use trivial
theorem e_checked (c : Record p π) (i u d s) : Even K n (checked enc c i u d s) :=
  .elim _ (.pure _) fun _ => by split; exacts [.pure _, .use trivial]
theorem e_signedBy (c : Record p π) (i u x s) : Even K n (signedBy enc c i u x s) := (Even.hash _).seq fun _ => e_checked ..
theorem e_tagsOn (x : Proc p π) (sid y) : Even K n (tagsOn x sid y) :=
  .each fun _ => .elim _ (.pure _) fun _ => (Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).map
theorem e_valid (x : Proc p π) (b y τ) : Even K n (valid enc x b y τ) :=
  Even.map (.each fun i => by
    split
    · exact .pure _
    split
    exacts [(Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).map, e_checked .., .pure _])
theorem e_part (x : Proc p π) (sid d G b a) : Even K n (part x sid d G b a) :=
  .foldlM _ (fun _ _ => (Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).seq fun _ => .pure _) _
theorem e_gamma (sid i d) : Even K n (gamma (p := p) sid i d) := (Even.hash _).seq fun _ => .ask trivial
theorem e_named (c : Record p π) : Even K n (named c) := (Even.hash _).seq fun _ => (Even.hash _).map
theorem e_sound (u) (c : Record p π) (s) : Even K n (sound enc u c s) := Even.map (.each fun _ => by split; exacts [e_signedBy .., .pure _])
theorem e_vetted (c : Record p π) (t M s o) : Even K n (vetted enc c t M s o) :=
  (Even.each fun _ => .elim _ (.pure _) fun _ => e_signedBy ..).seq fun _ =>
    (Even.each fun _ => .each fun _ => .elim _ (.pure _) fun _ => (e_signedBy ..).map).seq fun _ => .pure _
theorem e_sharing (a b sid V v) : Even K n (sharing (p := p) a b sid V v) := (Even.hash _).seq fun _ => .hash _
theorem e_allowed (c : Record p π) (a k m σ) : Even K n (allowed enc c a k m σ) := by
  cases σ
  exacts [(Even.hash _).map, (Even.hash _).seq fun _ => Even.map (.each fun _ => e_checked ..)]
theorem e_signGifts (i) (d : Duty p π) (sid V w) : Even K n (signGifts enc i d sid V w) :=
  (Even.mapM _ fun _ => .elim _ (.pure _) fun _ => .hash _).seq fun _ => (e_signOn ..).seq fun _ => .pure _
theorem t_linkTo (σ : Drawn p π) (a i u c ek) : Twin K (Both K) 1 (linkTo σ a i u c ek) (linkTo σ a i u c ek) := by
  have one (g b) : Twin K (Both K) 1 (linkAt (π := π) c i g b) (linkAt c i g b) := by
    unfold linkAt
    cases seatOf π c i
    exacts [.ret (.inl ⟨rfl, rfl⟩), .link _ _ _ _ fun _ _ => .ret]
  unfold linkTo
  split
  exacts [one .., one .., .wrap _ _ _ _ fun _ _ => .ret]
theorem e_unmask (x : Proc p π) (b i w a) : Even K n (unmask x b i w a) := by
  unfold unmask
  generalize (if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)) = e
  obtain ⟨ct, c⟩ := e
  dsimp only
  generalize decide ((x.party, i) ∈ b.objections ∨ i ∈ x.objected ∧ a.isSome = true) = v
  cases v
  · exact .decaps _ _ _ _ fun v v' h => .mask _ _ _ _ _ _ _ _ _ h fun _ => (Even.ask (by trivial)).seq fun _ => .pure _
  · exact (Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).seq fun _ => .pure _
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem e_test (x : Proc p π) (b D h w s a) : Even K n (test enc mat x b D h w s a) := by
  unfold test
  refine Even.seq (Even.map (.each fun i => .elim _ (.pure _) fun _ => e_signedBy ..)) fun _ => ?_
  split
  · exact .pure _
  refine Even.seq ((Even.each fun _ => .hash _).seq fun _ => Even.seq (.each fun i => ?_) fun _ => .pure _) fun ⟨ok, γ⟩ => ?_
  · split
    exacts [.elim _ (.pure _) fun _ => e_gamma .., .pure _]
  dsimp only
  split
  · exact .pure _
  refine Even.seq (.each fun i => .elim _ (.pure _) fun _ => e_unmask ..) fun keys => ?_
  split
  · refine Even.seq (.each fun i => ?_) fun _ => .pure _
    split
    exacts [e_signOn .., .pure _]
  refine Even.seq (.each fun i => ?_) fun _ => ?_
  · split
    exacts [(Even.ask (by trivial)).map, .pure _]
  split
  · split
    exacts [(Even.hash _).map, (Even.hash _).map.seq fun _ => (Even.hash _).map]
  · exact .pure _
/-- The checks of a dealing give one batch, and links with related keys. -/
def Lists (K : π.kem.CT → Key → Key → Prop) (y y' : Option (Digest × (Party p → Option (π.kem.CT × Key)))) : Prop :=
  y = none ∧ y' = none ∨ ∃ sid e e', y = some (sid, e) ∧ y' = some (sid, e') ∧ ∀ l, Both K (e l) (e' l)
theorem Both.isSome {e e'} (h : Both K e e') : e.isSome = e'.isSome := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, -⟩ <;> rfl
theorem t_checkList (σ : Drawn p π) (x M a o) : Twin K (Lists K) p.N (checkList enc σ x M a o) (checkList enc σ x M a o) := by
  unfold checkList
  refine Twin.bind (e_vetted (n := 0) ..) (n' := p.N) (fun v _ e => ?_) (Nat.zero_add _).le
  subst e
  split
  · exact .ret (.inl ⟨rfl, rfl⟩)
  refine Twin.bind (Even.hash (n := 0) _) (n' := p.N) (fun sid _ e => ?_) (Nat.zero_add _).le
  subst e
  refine (Twin.each (R := fun _ => Both K) (n := 1) fun l => ?_).bind (n' := 0) (fun e e' h => .ret ?_) (by simp)
  · split
    exacts [t_linkTo .., .ret (.inl ⟨rfl, rfl⟩)]
  · simp only [fun l => (h l).isSome]
    split
    exacts [.inr ⟨_, _, _, rfl, rfl, h⟩, .inl ⟨rfl, rfl⟩]
theorem t_body {e e' : Party p → Option (π.kem.CT × Key)} (h : ∀ l, Both K (e l) (e' l)) (x sid M o k) :
    Twin K Eq 0 (bodyOf enc x sid M o e k) (bodyOf enc x sid M o e' k) := by
  unfold bodyOf
  refine Twin.bind (Even.each (n := 0) fun _ => by split; exacts [(Even.ask (by trivial)).map, .pure _]) (n' := 0) (fun s _ es => ?_) le_rfl
  subst es
  refine Twin.bind (R := Eq) (n := 0) (n' := 0) ?_ (fun ⟨w, d⟩ _ es => es ▸ (e_gamma ..).seq fun _ => (e_signOn ..).seq fun _ => .pure _) le_rfl
  unfold parcels
  refine Twin.bind (Twin.eachEq (n := 0) fun l => ?_) (n' := 0) (fun _ _ es => es ▸ Even.map (.mapM _ fun _ => .hash _)) le_rfl
  cases (M l).filter fun _ => l ≠ x.party with
  | none => exact .ret rfl
  | some a =>
    dsimp only [Option.elim]
    cases (o l x.party).isSome
    · rcases h l with ⟨h₁, h₂⟩ | ⟨ct, v, v', h₁, h₂, hk⟩ <;> simp only [h₁, h₂, Bool.false_eq_true, if_false]
      · exact .ret rfl
      · exact .plain _ _ _ trivial fun _ => .mask _ _ _ _ _ _ _ _ _ hk fun _ => .ret rfl
    · exact (Even.ask (by trivial)).seq fun _ => (Even.ask (by trivial)).map.seq fun _ => .pure _
theorem t_reach (σ : Drawn p π) (x : Proc p π) : Twin K (fun y y' => y = none ∧ y' = none ∨ ∃ e e', y = some e ∧ y' = some e' ∧ ∀ l, Both K (e l) (e' l))
    p.N (reach σ x) (reach σ x) := by
  unfold reach
  refine (Twin.each (R := fun _ => Both K) (n := 1) fun l => ?_).bind (n' := 0) (fun e e' h => .ret ?_) (by simp)
  · split
    exacts [t_linkTo .., .ret (.inl ⟨rfl, rfl⟩)]
  · have this (l : Party p) : e l = none ↔ e' l = none := by rw [← Option.not_isSome_iff_eq_none, (h l).isSome, Option.not_isSome_iff_eq_none]
    simp only [this]
    split
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, h⟩]
theorem e_step (k) (x : Proc p π) (b mv s) : Even K p.N (step enc mat Γ H E k x b mv s) := by
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  repeat' first
    | exact .pure _ | exact .hash _ | exact e_signedBy .. | exact e_tagsOn .. | exact e_valid .. | exact e_test .. | exact e_part ..
    | exact e_sharing .. | exact e_allowed .. | exact e_signGifts .. | exact .use trivial | exact .ask trivial
    | refine Twin.bind (t_reach _ _) (n' := 0) (fun y y' h => ?_) le_rfl
    | refine Even.each fun _ => ?_ | refine Even.mapM _ fun _ => ?_ | refine Even.elim _ ?_ fun _ => ?_
    | refine Even.seq ?_ fun _ => ?_ | refine Even.map ?_ | (show Even _ _ _; split)
  rcases h with ⟨rfl, rfl⟩ | ⟨e, e', rfl, rfl, h⟩
  · exact .ret rfl
  refine Twin.bind (Twin.eachEq (n := 0) fun l => ?_) (n' := 0)
    (fun _ _ es => es ▸ (Even.hash _).map.seq fun _ => (e_signGifts ..).seq fun _ => .pure _) le_rfl
  rcases h l with ⟨h₁, h₂⟩ | ⟨ct, v, v', h₁, h₂, hk⟩ <;> rw [h₁, h₂]
  exacts [.ret rfl, .give _ _ _ _ _ _ _ _ _ hk fun _ => .ret rfl]
theorem e_enlist (σ : Drawn p π) (disk i job c links) : Even K n (enlist enc σ disk i job c links) := by
  unfold enlist
  dsimp only
  repeat' first
    | exact .pure _ | exact .hash _ | exact e_named _ | exact e_sound .. | refine Even.elim _ ?_ fun _ => ?_
    | refine Even.seq ?_ fun _ => ?_ | refine Even.map ?_ | split
theorem e_welcome (σ : Drawn p π) (disk j who key c links sid V gifts cs) : Even K n (welcome enc σ disk j who key c links sid V gifts cs) := by
  unfold welcome
  repeat' first
    | exact .pure _ | exact .hash _ | exact e_named _ | exact e_sound .. | exact e_signedBy .. | refine Even.each fun _ => ?_
    | refine Even.elim _ ?_ fun _ => ?_ | refine Even.seq ?_ fun _ => ?_ | refine Even.map ?_ | split
theorem e_drive [Inhabited π.kem.EK] (keys : Public p.N π) {mv : Move p π} {s : State p π} (h : NoDeal mv s) :
    Even K p.N (drive enc mat Γ H E keys mv s) := by
  unfold drive
  split
  case h_8 n M a o x e => rw [Move.proc, h n M a o rfl] at e; cases e
  all_goals repeat' first
    | exact .pure _ | exact .hash _ | exact e_signOn .. | exact e_step .. | exact e_enlist .. | exact e_welcome .. | exact .closed _
    | exact .use trivial | exact .ask trivial | exact .decaps _ _ _ _ fun _ _ h => .give _ _ _ _ _ _ _ _ _ h fun _ => .ret rfl
    | refine Even.each fun _ => ?_ | refine Even.elim _ ?_ fun _ => ?_ | refine Even.seq ?_ fun _ => ?_ | refine Even.map ?_ | split
    | unfold purposeOf | unfold receipt
end Gyre.Records.Typed.Lifted.Scrub
