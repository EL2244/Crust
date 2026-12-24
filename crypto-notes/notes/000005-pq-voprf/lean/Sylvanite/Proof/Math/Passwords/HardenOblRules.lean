import Sylvanite.Proof.Math.Passwords.HardenOblDefs
/-! Rules for a party of the game beside a party of the symbolic game. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (ω : Fn0 O) {α β γ δ : Type}

def fn (s : Bytes) : Block := ω (.inl (.inl (domain ++ s)))
def val (p : Uc.Point) : O := ω (.inl (.inr p))
/-- The hash of these fields was read; `InP` says the same of a point. -/
def InH (l : Lg O) (lab : String) (fs : List Bytes) : Prop :=
  ⟨.inl (domain ++ frame lab fs), fn ω (frame lab fs)⟩ ∈ l
def InP (l : Lg O) (p : Uc.Point) : Prop := ⟨.inr p, val ω p⟩ ∈ l

omit [Fintype O] [Nonempty O] in
theorem inH_inj {l : Lg O} (nb : ¬ Bad ob l) {lab fs fs'} (h : InH ω l lab fs) (h' : InH ω l lab fs')
    (e : hashF (fn ω) num(digestBytes) lab fs = hashF (fn ω) num(digestBytes) lab fs') : fs = fs' := by
  by_contra n
  exact nb (.inl ⟨_, _, _, _, h, h', by simpa using n, e⟩)
omit [Fintype O] [Nonempty O] in
theorem inP_inj {l : Lg O} (nb : ¬ Bad ob l) {p p'} (h : InP ω l p) (h' : InP ω l p')
    (e : ob (val ω p) = ob (val ω p')) : p = p' := by
  by_contra n
  exact nb (.inr (.inl ⟨_, _, _, _, h, h', n, e⟩))

def Has (s : HS X) (j : ℕ) (x : Bytes) : Prop := ∃ y, s.2.2.sessions[j]?.join = some y ∧ y.inputs = [x]
def Ext (s s' : HS X) : Prop := ∀ j x, Has s j x → Has s' j x
def Res (Φ : α → β → Prop) : Except Err α → Except Err β → Prop
  | .ok a, .ok b => Φ a b
  | .error e, .error e' => e = e'
  | _, _ => False

def T (l : Lg O) (s : HS X) (c : Party ℕ ℕ ℕ α) (c' : Party ℕ ℕ ℕ β) (Φ : α → β → Lg O → HS X → Prop) : Prop :=
  PR (ef := ef) (blank := blank) ob ω
    (fun o o' l' => o'.2 = eraseH X o.2 ∧ Ext s o.2 ∧ Res (fun a b => Φ a b l' o.2) o.1 o'.1) l
    (c.run.sim (hcall hard S X ver) s) (c'.run.sim (scall hard S X ver) (eraseH X s))

theorem call_sim {Q σ : Type} {R : Q → Type} (h : ∀ q : Call ℕ ℕ ℕ, σ → Comp Q R (q.Ans × σ)) (q s) :
    (Pw.call q : Party ℕ ℕ ℕ _).run.sim h s = (fun o => (.ok o.1, o.2)) <$> h q s := rfl

variable {hard S ver ω}
namespace T
variable {l : Lg O} {s : HS X} {c : Party ℕ ℕ ℕ α} {c' : Party ℕ ℕ ℕ β} {Φ : α → β → Lg O → HS X → Prop}

theorem nb (h : ¬ Bad ob l → T hard S ver ω l s c c' Φ) : T hard S ver ω l s c c' Φ := by
  by_cases b : Bad ob l; exacts [.bad b, h b]
theorem lift {e : Except Err α} {e' : Except Err β} (h : Res (fun a b => Φ a b l s) e e') :
    T hard S ver ω l s (lift e) (lift e') Φ := .pure ⟨rfl, fun _ _ => id, h⟩
theorem ok {a b} (h : Φ a b l s) : T hard S ver ω l s (Pure.pure a) (Pure.pure b) Φ := lift (e := .ok a) (e' := .ok b) h
theorem err (e) : T hard S ver ω l s (throw e) (throw e) Φ := lift (e := .error e) (e' := .error e) rfl

theorem bind {Ψ : γ → δ → Lg O → HS X → Prop} {k : α → Party ℕ ℕ ℕ γ} {k' : β → Party ℕ ℕ ℕ δ}
    (h : T hard S ver ω l s c c' Φ)
    (hk : ∀ a b l' s', l ⊆ l' → Ext s s' → Φ a b l' s' → T hard S ver ω l' s' (k a) (k' b) Ψ) :
    T hard S ver ω l s (c >>= k) (c' >>= k') Ψ := by
  unfold T
  erw [ExceptT.run_bind, ExceptT.run_bind, sim_bind, sim_bind]
  refine PR.bind h ?_
  rintro ⟨_ | a, s'⟩ ⟨_ | b, _⟩ l' e ⟨rfl, x, r⟩
  · exact .pure ⟨rfl, x, r⟩
  · exact r.elim
  · exact r.elim
  · exact PR.mono (hk a b l' s' e x r) fun _ _ _ _ y => ⟨y.1, fun j z w => y.2.1 j z (x j z w), y.2.2⟩

theorem same {Ψ : γ → δ → Lg O → HS X → Prop} (e : Except Err α) {k : α → Party ℕ ℕ ℕ γ} {k' : α → Party ℕ ℕ ℕ δ}
    (hk : ∀ a, e = .ok a → T hard S ver ω l s (k a) (k' a) Ψ) :
    T hard S ver ω l s (Pw.lift e >>= k) (Pw.lift e >>= k') Ψ := by
  cases e; exacts [err _, hk _ rfl]
theorem need {Ψ : γ → δ → Lg O → HS X → Prop} (e) (o : Option α) {k : α → Party ℕ ℕ ℕ γ} {k' : α → Party ℕ ℕ ℕ δ}
    (hk : ∀ a, o = some a → T hard S ver ω l s (k a) (k' a) Ψ) :
    T hard S ver ω l s (Pw.need e o >>= k) (Pw.need e o >>= k') Ψ := by
  cases o; exacts [err _, hk _ rfl]
theorem check {Ψ : γ → δ → Lg O → HS X → Prop} (e) {p p' : Bool} (h : p = p') {k : Unit → Party ℕ ℕ ℕ γ}
    {k' : Unit → Party ℕ ℕ ℕ δ} (hk : p = true → T hard S ver ω l s (k ()) (k' ()) Ψ) :
    T hard S ver ω l s (Pw.check e p >>= k) (Pw.check e p' >>= k') Ψ := by
  subst h; cases p; exacts [err _, hk rfl]

theorem hashL {n lab fs} {k : Bytes → Party ℕ ℕ ℕ α}
    (h : ∀ l', l ⊆ l' → InH ω l' lab fs → T hard S ver ω l' s (k (hashF (fn ω) n lab fs)) c' Φ) :
    T hard S ver ω l s (hash n lab fs >>= k) c' Φ :=
  PR.left (.inl (domain ++ frame lab fs)) (h _ (List.subset_cons_self ..) (.head _))
theorem hardL {a b y} {k : Bytes → Party ℕ ℕ ℕ α} (h : T hard S ver ω l s (k (hard a b y)) c' Φ) :
    T hard S ver ω l s (call (.hard a b y) >>= k) c' Φ := h
theorem randL {n} {k : Bytes → Party ℕ ℕ ℕ α} (h : ∀ r, r.length = n → T hard S ver ω l s (k r) c' Φ) :
    T hard S ver ω l s (rand n >>= k) c' Φ := PR.coinL _ fun r e => h r (length_bytes e)
theorem rand {n} {k : Bytes → Party ℕ ℕ ℕ α} {k' : Bytes → Party ℕ ℕ ℕ β}
    (h : ∀ r, r.length = n → T hard S ver ω l s (k r) (k' r) Φ) :
    T hard S ver ω l s (rand n >>= k) (rand n >>= k') Φ := PR.coin _ fun r e => h r (length_bytes e)

theorem maskL {lab fs d} (hd : d.length = 32) {k : Bytes → Party ℕ ℕ ℕ α}
    (h : ∀ l', l ⊆ l' → T hard S ver ω l' s (k (maskF (fn ω) lab fs d)) c' Φ) :
    T hard S ver ω l s (mask lab fs d >>= k) c' Φ := by
  simp only [mask, hd, Nat.reduceAdd, Nat.reduceDiv, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine hashL fun l' e _ => ?_
  simpa [maskF, padF, hd] using h l' e

theorem rwL {c₀ kr tg x y} {k : Bytes → Party ℕ ℕ ℕ α} (h : ∀ l', l ⊆ l' →
    InH ω l' "rw" [kr, tg, c₀.bytes, hashF (fn ω) 32 "salt" [kr, tg], x, y, hard c₀ (hashF (fn ω) 32 "salt" [kr, tg]) y] →
    T hard S ver ω l' s (k (rwF (fn ω) hard c₀ kr tg x y)) c' Φ) : T hard S ver ω l s (rw c₀ kr tg x y >>= k) c' Φ := by
  simp only [Pw.rw, bind_assoc]
  exact hashL fun _ e _ => hardL (hashL fun _ e' i => h _ (List.Subset.trans e e') i)

/-- One call that is the same on both sides up to inputs. -/
theorem call {q q' : Call ℕ ℕ ℕ} (e : q'.Ans = q.Ans) {P : q.Ans × HS X → Prop}
    (h : scall hard S X ver q' (eraseH X s) = Prod.map (cast e.symm) (eraseH X) <$> hcall hard S X ver q s)
    (hP : Bis (fun a b => a = b ∧ Ext s a.2 ∧ P a) (hcall hard S X ver q s) (hcall hard S X ver q s)) :
    T hard S ver ω l s (call q) (call q') fun a b _ s' => b = cast e.symm a ∧ P (a, s') := by
  unfold T
  erw [call_sim, call_sim, h, Functor.map_map]
  exact (PR.of_bis hP l).map fun a b _ _ x => by obtain ⟨rfl, x, y⟩ := x; exact ⟨rfl, x, rfl, y⟩
end T

theorem has_append {s s' : HS X} {o} (h : s'.2.2.sessions = s.2.2.sessions ++ o) : Ext s s' := by
  rintro j x ⟨y, e, i⟩
  refine ⟨y, ?_, i⟩
  rw [Option.join_eq_some_iff] at e ⊢
  rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem blind_bis (k t x) (s : HS X) : Bis (fun a b => a = b ∧ Ext s a.2 ∧ ∀ r, a.1 = some r → Has a.2 r.2 x)
    (hcall hard S X ver (.oprf (.blind k t x)) s) (hcall hard S X ver (.oprf (.blind k t x)) s) := by
  obtain ⟨l, u, f⟩ := s
  simp only [hcall, fcall, Uc.functionality]
  cases f.held[k]?.join with
  | none => exact .pure ⟨rfl, has_append (o := [none]) rfl, by simp⟩
  | some ref =>
    simp only [map_bind, map_pure]
    refine (sim_lists X _ (u, f)).bind ?_
    rintro ⟨⟨l', r⟩, u', f'⟩ _ ⟨rfl, -, -, e, -⟩
    refine .pure ⟨rfl, has_append (by dsimp only at e ⊢; rw [e]), fun r' h => ?_⟩
    dsimp only at e h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨⟨ref, t, q, [x], true⟩, by dsimp only; rw [hq, e]; simp, rfl⟩

theorem load_bis (pk k) (s : HS X) : Bis (fun a b => a = b ∧ Ext s a.2 ∧ True)
    (hcall hard S X ver (.oprf (.validate pk k)) s) (hcall hard S X ver (.oprf (.validate pk k)) s) := by
  obtain ⟨l, u, f⟩ := s
  simp only [hcall, fcall, Uc.functionality, map_bind, map_pure]
  refine (sim_lists X _ (u, f)).bind ?_
  rintro ⟨⟨l', r⟩, u', f'⟩ _ ⟨rfl, -, -, e, -⟩
  exact .pure ⟨rfl, has_append (o := []) (by simpa using e), trivial⟩

theorem finS_bis (j r) (s : HS X) {x} (h : Has s j x) : Bis (fun a b => a = b ∧ Ext s a.2 ∧
    ∀ o, a.1 = some o → o.1.inputs = [x] ∧ o.2.length = 1) (finS S X ver j r s) (finS S X ver j r s) := by
  obtain ⟨y, e, i⟩ := h
  simp only [finS, e]
  refine (sim_lists X _ s.2).map ?_
  rintro ⟨⟨l', v⟩, u', f'⟩ _ ⟨rfl, -, -, e', -⟩
  have k : ∀ s' : HS X, s'.2.2.sessions = f'.sessions.set j (some { y with isOpen := false }) → Ext s s' := by
    rintro s' h j' x' ⟨y', a, b⟩
    dsimp only at e'
    rw [Option.join_eq_some_iff] at e a
    by_cases n : j = j'
    · subst n
      cases e.symm.trans a
      exact ⟨{ y with isOpen := false }, by simp [h, e', (List.getElem?_eq_some_iff.1 e).1], b⟩
    · exact ⟨y', by simp [h, e', List.getElem?_set_ne n, a], b⟩
  refine ⟨rfl, ?_⟩
  dsimp only
  split
  · exact ⟨k _ rfl, by simp⟩
  · rename_i h
    split_ifs at h
    have := settle_some ver h
    refine ⟨k _ this.2, ?_⟩
    rintro _ ⟨⟩
    exact ⟨i, by simp [this.1, i]⟩

/-- The output is the value at a point whose name the other side returns. -/
def Out (x : Bytes) (l : Lg O) (y y' : Bytes) : Prop :=
  ∃ p : Uc.Index × Bytes, y = ob (val ω (p.1, p.2, x)) ∧ InP ω l (p.1, p.2, x) ∧ y' = enc p

namespace T
variable {l : Lg O} {s : HS X}
theorem fin {j x} (r) (h : Has s j x) : T hard S ver ω l s (Pw.call (.oprf (.finalize j r)))
    (Pw.call (.oprf (.finalize j r))) fun a b l _ => Option.Rel (Out (ob := ob) (ω := ω) x l) a b := by
  unfold T
  erw [call_sim, call_sim, hcall_fin, scall, finS_erase, Functor.map_map, Functor.map_map, map_bind, map_def _ (finS ..)]
  refine (PR.of_bis (finS_bis j r s h) l).bind ?_
  rintro ⟨_ | ⟨y, is⟩, s'⟩ _ l' - ⟨rfl, e, p⟩
  · exact .pure ⟨rfl, e, .none⟩
  · obtain ⟨i, n⟩ := p _ rfl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 n
    dsimp only at i
    simp only [Option.elim, i]
    exact PR.left (.inr (a, y.tag, x)) (.pure ⟨rfl, e, .some ⟨(a, y.tag), rfl, .head _, rfl⟩⟩)

theorem finalize {x} (ps : List (Pending ℕ)) (r) (h : ∀ p ∈ ps, Has s p.1 x) :
    T hard S ver ω l s (finalize ps r) (finalize ps r) fun a b l _ =>
      List.Forall₂ (Out (ob := ob) (ω := ω) x l) a.1 b.1 ∧ a.2 = b.2 := by
  induction ps generalizing l s r with
  | nil => exact .ok ⟨.nil, rfl⟩
  | cons p ps ih =>
    obtain ⟨j, n⟩ := p
    simp only [Pw.finalize]
    refine .check _ rfl fun _ => (fin _ (h _ (.head _))).bind fun a b l₁ s₁ _ e o => ?_
    cases o with
    | none => exact .err _
    | some o =>
      refine (ih _ fun p m => e _ _ (h p (.tail _ m))).bind fun a b l₂ _ u _ o' => .ok ⟨.cons ?_ o'.1, o'.2⟩
      obtain ⟨p, a, b, c⟩ := o
      exact ⟨p, a, u b, c⟩

theorem agree {x} (ps : List (Pending ℕ)) (r) (h : ∀ p ∈ ps, Has s p.1 x) :
    T hard S ver ω l s (agree ps r) (agree ps r) fun a b l _ => Out (ob := ob) (ω := ω) x l a b := by
  refine (finalize ps r h).bind ?_
  rintro ⟨ys, r⟩ ⟨ys', _⟩ l' s' - - ⟨o, rfl⟩
  cases o with
  | nil => exact .err _
  | @cons y y' ys ys' o os =>
    refine .nb fun nb => .check _ ?_ fun _ => .ok o
    have : (∀ z ∈ ys, z = y) ↔ ∀ z ∈ ys', z = y' := by
      induction os with
      | nil => simp
      | cons a _ ih =>
        simp only [List.forall_mem_cons, ih]
        refine and_congr_left' ?_
        obtain ⟨p, rfl, i, rfl⟩ := o
        obtain ⟨q, rfl, j, rfl⟩ := a
        refine ⟨fun e => ?_, fun e => by rw [enc_inj e]⟩
        have := inP_inj ω nb j i e
        rw [show q = p by simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 this.2.1]
    simp [this]

variable (shape : Bytes → Option Shape)
theorem asks {x} (hx : x.length = num(digestBytes)) (k t) (u : List Unit) :
    T hard S ver ω l s (u.mapM fun _ => ask shape k t x) (u.mapM fun _ => ask shape k t (zeros num(digestBytes)))
      fun a b _ s => a = b ∧ ∀ p ∈ a, Has s p.2.1 x := by
  induction u generalizing l s with
  | nil => exact .ok ⟨rfl, by simp⟩
  | cons _ u ih =>
    simp only [List.mapM_cons, ask, bind_assoc]
    refine .need _ _ fun sh _ => (call (q := .oprf (.blind k.2 t x)) (q' := .oprf (.blind k.2 t (zeros num(digestBytes)))) rfl
      (hx ▸ blind_erase hard S X ver ..) (blind_bis ..)).bind ?_
    rintro a _ l₁ s₁ - - ⟨rfl, p⟩
    refine .need _ _ fun o e => .check _ rfl fun _ => ?_
    simp only [pure_bind]
    refine ih.bind ?_
    rintro a _ _ _ - x ⟨rfl, q⟩
    exact .ok ⟨rfl, List.forall_mem_cons.2 ⟨x _ _ (p _ e), q⟩⟩

theorem start {x} (hx : x.length = num(digestBytes)) {w w' : Web ℕ} (hw : w' = { w with decoy := w'.decoy }) (a) {r r' : Record}
    (hr : r' = { r with envelope := r'.envelope }) (n) :
    T hard S ver ω l s (start shape w a x r n) (start shape w' [] (zeros num(digestBytes)) r' n) fun o o' _ s =>
      o.1 = o'.1 ∧ o.2 = ⟨a, x, o'.2.tag, r, o'.2.states⟩ ∧ o'.2.record = r' ∧ ∀ p ∈ o'.2.states, Has s p.1 x := by
  rw [hw, hr]
  refine .need _ _ fun k _ => .same _ fun t _ => .same _ fun kr _ => (asks shape hx ..).bind ?_
  rintro a _ _ _ - - ⟨rfl, q⟩
  exact .ok ⟨rfl, rfl, rfl, fun p m => by obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact q _ m'⟩
end T

end Sylvanite.Pw.Obl
