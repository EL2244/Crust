import Sylvanite.Proof.Impl.Tokens.ClientMac
import Sylvanite.Proof.Math.Tokens.Bis
/-! In the unlinkability game with the MAC, a key that nobody validated is loaded only after a forgery. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Gate
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme

variable {Q : Type} {R : Q → Type} {Leak α : Type} (S : Scheme Q R Leak) {M : Model Q R}
  (mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes) (key : Tok.Bytes) (k : Kind) (lim : ℕ∞) (b : Bool)

/-! ### The invariant -/

theorem always_fst {G σ β} {RG : G → Type} {h : ∀ q, σ → Comp Q R (RG q × σ)} {P : β → Prop} {c : M.Adv G RG β}
    (hc : c.Always P) (s) : (serve h c s).Always fun o => P o.1 := by
  induction c generalizing s with
  | pure a => exact hc
  | sample p f ih => exact fun r => ih r (hc r) s
  | query q f ih => exact (Comp.Always.triv _).bind fun o _ => ih o.1 (hc _) o.2

theorem always_map {Q'} {R' : Q' → Type} {β γ} {P : β → Prop} {P' : γ → Prop} {c : Comp Q' R' β} (h : c.Always P)
    {f : β → γ} (hf : ∀ a, P a → P' (f a)) : (f <$> c).Always P' := h.bind fun a x => hf a x

def Good (ck : List Tok.Bytes) (sl : Sealed) (o : Tok.Obj) (y : Bool × Option machine.Action) : Prop :=
  ∃ r o', Rel o.cfg r o' ∧ r.mem = o.mem ∧ r.pos = o.pos ∧ y.1 = o.cfg.sealed ∧
    (∀ a, o.todo = some a → r.act = a ∧ y.2 = some (redact a)) ∧ (∀ t, y.2 = some (.Seal t) → r.act = .Seal t) ∧
    (y.1 = true → ∀ t tag, (.check t tag, .flag true) ∈ o'.cur → sl.forged = true ∨ t ∈ sl.msgs) ∧
    ∀ x pk s, (.validate x pk, .bytes s) ∈ o'.cur → x ∈ ck

theorem Good.mono {ck ck' sl sl' o y} (h : Good ck sl o y) (h1 : ck ⊆ ck') (h2 : sl.forged = true → sl'.forged = true)
    (h3 : sl.msgs ⊆ sl'.msgs) : Good ck' sl' o y :=
  let ⟨r, o', a, b, c, d, e, f, g, i⟩ := h
  ⟨r, o', a, b, c, d, e, f, fun z t u m => (g z t u m).imp h2 (h3 ·), fun x p s m => h1 (i x p s m)⟩

structure Inv (v : Shown) (w : Tok.World) (sl : Sealed) : Prop where
  objs : List.Forall₂ (Good w.checked sl) w.objs v
  keys : ∀ e, keyText L e ∈ sl.msgs → e.key ∈ w.checked
  gate : w.gated = true → sl.forged = true ∨ lim ≤ w.rejected

theorem at_some {β γ} {P : β → γ → Prop} {l l'} (h : List.Forall₂ P l l') {n : ℕ} {a} (e : l[n]? = some a) :
    ∃ c, l'[n]? = some c ∧ P a c := by
  induction h generalizing n with
  | nil => cases e
  | cons x _ ih => cases n; exacts [⟨_, rfl, Option.some.inj e ▸ x⟩, ih e]

theorem at_some' {β γ} {P : β → γ → Prop} {l l'} (h : List.Forall₂ P l l') {n : ℕ} {c} (e : l'[n]? = some c) :
    ∃ a, l[n]? = some a ∧ P a c := at_some h.flip e

theorem set_modify {β γ} {P : β → γ → Prop} {l l'} (h : List.Forall₂ P l l') {n : ℕ} {a c} {f : γ → γ}
    (e : l'[n]? = some c) (x : P a (f c)) : List.Forall₂ P (l.set n a) (l'.modify n f) := by
  induction h generalizing n with
  | nil => cases e
  | cons y t ih => cases n; exacts [.cons (Option.some.inj e ▸ x) t, .cons y (ih e)]

theorem redact_seal {a t} (h : redact a = .Seal t) : a = .Seal t := by
  cases a <;> simp only [redact] at h <;> first | exact h | (split at h <;> cases h) | cases h

/-- A move of object `n` keeps the invariant. -/
theorem enter_inv {v w sl n o y r o'} (h : Inv lim v w sl) (hv : v[n]? = some y) (hr : Rel o.cfg r o')
    (hy : y.1 = o.cfg.sealed) (mv) {x} (hx : ∀ z, r.move o.cfg mv = some z → ∃ u, val x = some u ∧ z.mem = u.2 ∧
      z.pos = u.1.1 ∧ z.act = u.1.2)
    (h1 : y.1 = true → ∀ t tag, (.check t tag, .flag true) ∈ (o'.move (cfgV o.cfg) (moveOf o'.act mv)).cur →
      sl.forged = true ∨ t ∈ sl.msgs)
    (h2 : ∀ x pk s, (.validate x pk, .bytes s) ∈ (o'.move (cfgV o.cfg) (moveOf o'.act mv)).cur → x ∈ w.checked) :
    Inv lim ((w.enter n o x).1.elim v fun a => v.modify n fun z => (z.1, some a)) (w.enter n o x).2 sl := by
  obtain ⟨z, e, rz⟩ := hr.move mv
  obtain ⟨⟨⟨pos, a⟩, m⟩, eu, e1, e2, e3⟩ := hx z e
  simp only [World.enter, eu, Option.elim]
  refine ⟨set_modify h.objs hv ⟨z, _, rz, e1, e2, hy, fun a' ha => ?_, fun t ht => ?_, h1, h2⟩, h.keys, h.gate⟩
  · dsimp only at ha; split_ifs at ha; cases ha; exact ⟨e3, rfl⟩
  · exact e3.trans (redact_seal (Option.some.inj ht))

theorem begin_val {c r z op f og now} (e : Runs.Run.move c r (.begin op f og now) = some z) :
    ∃ u, val (machine.start c r.mem op f og now) = some u ∧ z.mem = u.2 ∧ z.pos = u.1.1 ∧ z.act = u.1.2 := by
  obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨u, a, rfl, rfl, rfl⟩

theorem got_val {c r z ev} (e : Runs.Run.move c r (.got ev) = some z) :
    ∃ u, val (machine.step c r.mem r.pos ev) = some u ∧ z.mem = u.2 ∧ z.pos = u.1.1 ∧ z.act = u.1.2 := by
  obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨u, a, rfl, rfl, rfl⟩

structure Done (w : Tok.World) (o : Tok.Obj) (ev : machine.Event) (a : machine.Action)
    (x : List Leak × machine.Event × Tok.World × Tok.Obj) : Prop where
  objs : x.2.2.1.objs = w.objs
  obj : x.2.2.2.cfg = o.cfg ∧ x.2.2.2.mem = o.mem ∧ x.2.2.2.pos = o.pos
  checked : w.checked ⊆ x.2.2.1.checked
  rejected : w.rejected ≤ x.2.2.1.rejected
  gated : x.2.2.1.gated = true → w.gated = true ∨ lim ≤ w.rejected ∨ ∃ k s, a = .Load k s ∧ bytesV k.val ∉ w.checked
  check : ∀ t u, a = .Check t u → x.2.1 = ev
  valid : ∀ k p s, a = .Validate k p → x.2.1 = .Bytes s → bytesV k.val ∈ x.2.2.1.checked

theorem perform_done (w o ev fault a) :
    (perform (M := M) (Leak := Leak) lim w o ev fault a).Always (Done lim w o ev a) := by
  have same : ∀ l e, (∀ t u, a = .Check t u → e = ev) → (∀ k p s, a = .Validate k p → e ≠ .Bytes s) →
      Done lim w o ev a ((l, e, w, o) : List Leak × _) := fun l e h1 h2 =>
    ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, le_rfl, .inl, h1, fun k p s x y => absurd y (h2 k p s x)⟩
  cases a <;> simp only [perform]
  case Read => change Done _ _ _ _ _ _; split <;> exact same _ _ nofun nofun
  case Swap =>
    change Done _ _ _ _ _ _; split
    · exact same _ _ nofun nofun
    · generalize (if fault.isSome then _ else _ : machine.Event) = e
      split
      · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, le_rfl, .inl, nofun, nofun⟩
      · exact same _ _ nofun nofun
  case Random =>
    split
    · exact same _ _ nofun nofun
    exact Comp.Always.map _ fun _ => same _ _ nofun nofun
  case Validate =>
    refine (Comp.Always.triv _).bind fun ⟨l, r⟩ _ => ?_
    change Done _ _ _ _ _ _; split
    · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, le_rfl, .inl, nofun, nofun⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, List.subset_cons_self .., le_rfl, .inl, nofun,
        by rintro _ _ _ ⟨⟩ -; exact List.mem_cons_self⟩
  case Load ref sh =>
    refine (Comp.Always.triv _).bind fun ⟨l, r⟩ _ => ?_
    have g : (w.gated || decide (bytesV ref.val ∉ w.checked)) = true → w.gated = true ∨ lim ≤ w.rejected ∨
        ∃ k s, machine.Action.Load ref sh = .Load k s ∧ bytesV k.val ∉ w.checked := fun h =>
      (Bool.or_eq_true_iff.1 h).imp_right fun h => .inr ⟨_, _, rfl, of_decide_eq_true h⟩
    change Done _ _ _ _ _ _; split <;> exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, le_rfl, g, nofun, nofun⟩
  case Blind =>
    split
    · exact same _ _ nofun nofun
    split
    · exact same _ _ nofun nofun
    · exact (Comp.Always.triv _).bind fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, le_rfl, .inl, nofun, nofun⟩
  case Finalize =>
    split
    · exact same _ _ nofun nofun
    · exact (Comp.Always.triv _).bind fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ h => h, Nat.le_add_right .., fun h =>
        (Bool.or_eq_true_iff.1 h).imp_right fun h => .inl (of_decide_eq_true h), nofun, nofun⟩
  all_goals exact same _ _ (fun _ _ _ => rfl) nofun

theorem ok_of_val {β} {x : Result β} {a} (h : val x = some a) : x = .ok a := by
  unfold val at h; split at h
  · rename_i e; cases h; simpa using e
  · cases h

theorem clients_inv {v w sl} (h : Inv lim v w sl) (q : UQ)
    (hq : ∀ n f t u, q = .step n (.Flag true) f → v[n]? = some (true, some (.Check t u)) →
      sl.forged = true ∨ bytesV t.val ∈ sl.msgs) :
    (tokenClients (M := M) (Leak := Leak) k lim b q w).Always fun o => Inv lim (v.note q o.1) o.2 sl := by
  cases q <;> simp only [tokenClients]
  case new cfg i =>
    change Inv _ _ _ _
    split
    · split
      · rename_i m e1 e2 _
        exact ⟨List.rel_append h.objs (.cons ⟨_, _, rel_init (ok_of_val e1) (ok_of_val e2), rfl, rfl, rfl, nofun, nofun,
          fun _ => nofun, nofun⟩ .nil), h.keys, h.gate⟩
      · exact h
    · exact h
  case start n op f og now =>
    change Inv _ _ _ _
    split
    · rename_i o e
      obtain ⟨y, hy, r, o', a1, a2, -, a4, -⟩ := at_some h.objs e
      exact enter_inv lim (o := { o with opened := [] }) h hy a1 a4 (.begin op f og now) (fun z ez => a2 ▸ begin_val ez)
        (fun _ => nofun) nofun
    · exact h
  case step n ev f =>
    split
    · rename_i o e
      split
      · rename_i a ea
        obtain ⟨y, hy, r, o', a1, a2, a3, a4, a5, -, a7, a8⟩ := at_some h.objs e
        obtain ⟨rfl, ey⟩ := a5 a ea
        refine always_map (perform_done lim w o ev f r.act) ?_
        rintro ⟨l, ev', w', o2⟩ d
        obtain ⟨c1, c2, c3⟩ := d.obj
        dsimp only at c1 c2 c3 ⊢
        have act := a1.act
        have h' : Inv lim v w' sl := by
          refine ⟨d.objs ▸ h.objs.imp fun _ _ g => g.mono d.checked id fun _ x => x, fun e x => d.checked (h.keys e x),
            fun g => ?_⟩
          have up : lim ≤ w.rejected → lim ≤ w'.rejected := fun x => x.trans (by exact_mod_cast d.rejected)
          rcases d.gated g with x | x | ⟨k', s, x, nx⟩
          · exact (h.gate x).imp_right up
          · exact .inr (up x)
          · rw [x] at act
            obtain ⟨s', es⟩ : ∃ s', o'.act = .load (bytesV k'.val) s' := by
              revert act; cases o'.act <;> simp +contextual [actionV, Action.bytes, eq_comm]
            obtain ⟨z, e', tag, _, ek, -, hm⟩ := (sealOk _ _ _ _ _ _ a1.reach).2 _ _ es
            exact .inl ((a7 (a4.trans z) _ _ hm).resolve_right fun m => nx (ek ▸ h.keys _ m))
        refine enter_inv lim h' hy (c1 ▸ a1) (c1 ▸ a4) (.got ev') (fun z ez => ?_) (fun z t tag m => ?_) fun x pk s m => ?_
        · rw [c2, c3, ← a2, ← a3]; exact got_val ez
        · rcases List.mem_cons.1 m with m | m
          · obtain ⟨m1, m2⟩ := Prod.mk.inj m
            rw [← m1] at act m2
            obtain ⟨t', u', et, rfl⟩ : ∃ t' u', r.act = .Check t' u' ∧ t = bytesV t'.val := by
              revert act; cases r.act <;> simp +contextual [actionV, Action.bytes, eq_comm]
            obtain rfl : ev' = .Flag true := by cases ev' <;> cases m2; rfl
            refine hq n f t' u' (by rw [← d.check _ _ et]) ?_
            rw [hy, ← z, show some (machine.Action.Check t' u') = y.2 by rw [ey, et]; rfl]
          · exact a7 z t tag m
        · rcases List.mem_cons.1 m with m | m
          · obtain ⟨m1, m2⟩ := Prod.mk.inj m
            rw [← m1] at act m2
            obtain ⟨t', u', et, rfl⟩ : ∃ t' u', r.act = .Validate t' u' ∧ x = bytesV t'.val := by
              revert act; cases r.act <;> simp +contextual [actionV, Action.bytes, eq_comm]
            obtain ⟨s', rfl⟩ : ∃ s', ev' = .Bytes s' := by cases ev' <;> cases m2; exact ⟨_, rfl⟩
            exact d.valid _ _ _ et rfl
          · exact d.checked (a8 x pk s m)
      · exact h
    · exact h
  case reveal => exact ⟨h.objs, h.keys, h.gate⟩
  case pair =>
    change Inv _ _ _ _
    split
    · split
      · exact ⟨h.objs, h.keys, h.gate⟩
      · exact h
    · exact h

theorem fill_inv {v w sl} (h : Inv lim v w sl) (q : UQ) :
    (serve (M := M) (holder mac key) (v.fill (fun q => call (RG := MacQ.Ans) q) q) sl).Always fun o =>
      Inv lim v w o.2 ∧ ∀ n f t u, (q.put (Leak := Leak) o.1).1 = .step n (.Flag true) f →
        v[n]? = some (true, some (.Check t u)) → o.2.forged = true ∨ bytesV t.val ∈ o.2.msgs := by
  cases q <;> simp only [Shown.fill] <;> try exact ⟨h, nofun⟩
  rename_i n ev f
  split
  · rename_i t e
    refine always_serve_call _ _ _ (Comp.Always.map _ fun tag => ⟨⟨h.objs.imp fun _ _ g =>
      g.mono (fun _ x => x) id (List.subset_cons_self ..), fun x hx => ?_, h.gate⟩, ?_⟩)
    · rcases List.mem_cons.1 hx with hx | hx
      · obtain ⟨o, -, r, o', a1, -, -, -, -, a6, -, a8⟩ := at_some' h.objs e
        have act := a1.act
        rw [a6 t rfl] at act
        have es : o'.act = .seal (keyText L x) := by
          rw [hx]; revert act; cases o'.act <;> simp +contextual [actionV, Action.bytes, eq_comm]
        obtain ⟨e', pk, s, he, hv, -⟩ := (sealOk _ _ _ _ _ _ a1.reach).1 _ es
        exact keyText_inj length_pd he ▸ a8 _ _ _ hv
      · exact h.keys x hx
    · intro n' f' t' u' x y
      obtain ⟨rfl, -⟩ := UQ.step.inj x
      rw [e] at y; cases y
  · rename_i t u e
    refine always_serve_call _ _ _ (Comp.Always.map _ fun tag => ⟨⟨h.objs.imp fun _ _ g =>
      g.mono (fun _ x => x) (fun x => by simp [x]) fun _ x => x, h.keys, fun g => (h.gate g).imp_left fun x => by simp [x]⟩, ?_⟩)
    intro n' f' t' u' x y
    obtain ⟨rfl, x, -⟩ := UQ.step.inj x
    rw [e] at y; cases y
    injection x with x
    by_cases m : bytesV t.val ∈ sl.msgs
    · exact .inr m
    · left; simp [of_decide_eq_true x, m]
  · rename_i h1 h2
    refine ⟨h, fun n' f' t u x y => ?_⟩
    obtain ⟨rfl, -⟩ := UQ.step.inj x
    exact absurd y (h2 t u)

end Sylvanite.Impl.Tok.Gate
