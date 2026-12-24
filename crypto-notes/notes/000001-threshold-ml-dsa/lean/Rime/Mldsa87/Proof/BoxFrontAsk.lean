import Rime.Mldsa87.Proof.BoxFrontCommit
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
  {Q Z β : Type} {R : Q → Type} {V : Z → Type} {σ : Type}
theorem bind_assoc' {α γ δ : Type} (p : Prog Z V α) (k : α → Prog Z V γ) (m : γ → Prog Z V δ) :
    (p >>= k) >>= m = p >>= fun a => k a >>= m := by
  induction p with
  | ret a => rfl
  | draw q k' ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k' ih => exact congrArg (Prog.ask z) (funext ih)
theorem serve_each_const {h : (x : Q) → σ → Prog Z V (R x × σ)} {t : σ} : ∀ {n} {f : Fin n → Prog Q R β} {q : Fin n → Prog Z V β},
    (∀ k, (f k).serve h t = (·, t) <$> q k) → (each n f).serve h t = (·, t) <$> each n q
  | 0, _, _, _ => rfl
  | n + 1, f, q, hf => by
    have ih := serve_each_const (h := h) (t := t) (f := fun i => f i.succ) (q := fun i => q i.succ) fun i => hf i.succ
    have sp (a : Fin (n + 1) → β) : (pure a : Prog Q R (Fin (n + 1) → β)).serve h t = pure (a, t) := rfl
    simp only [each, serve_seq, hf, map_eq_bind_pure_comp, bind_assoc']
    refine congrArg (q 0 >>= ·) (funext fun a => ?_)
    show Prog.serve h (each n fun i => f i.succ) t >>= _ = _
    rw [ih, map_eq_bind_pure_comp, bind_assoc']
    rfl
theorem fixed_each' (g : (z : Z) → V z) {γ : Type} {n : ℕ} {f : Fin n → Prog Z V γ} {v : Fin n → γ}
    (h : ∀ i, fixed g (f i) = PMF.pure (v i)) : fixed g (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, fixed_bind, h, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => h i.succ, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem via_pick {Q' : Type} {R' : Q' → Type} (hash : Bytes → Prog Q' R' Out) (filt : ℕ) (x : Bytes) :
    pick hash filt x = (pick (fun y => (call y : Prog Bytes (fun _ => Out) Out)) filt x).via hash := by
  simp only [pick, Hop.via_bind, Hop.via_map, Hop.via_pure, via_call]
theorem serve_via_low {α γ : Type} (t : Shown ρ W.qC) (q : Prog Bytes (fun _ => Out) α)
    (K : α → Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans) γ) :
    ((q.via fun y => low' (.f y)) >>= K).serve (tok H) t = (q.via fun y => deep (.f y)) >>= fun a => (K a).serve (tok H) t := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask y k ih =>
    show ((low' (.f y) >>= fun v => (k v).via _) >>= K).serve (tok H) t = (deep (.f y) >>= fun v => (k v).via _) >>= _
    rw [bind_assoc', bind_assoc']
    exact congrArg (Prog.ask (Deep.f y)) (funext fun v => ih v)
theorem fixed_tested {γ : Type} (g : (z : Deep ρ W) → z.Ans) (tk : Fin W.qC) (mu : Dig) (k : Option (Mixes ρ) → D ρ W γ) :
    fixed g (tested tk mu >>= k) = fixed g (k (if Named tk mu (g (.gm (head mu))) ∧ low ρ.wb (g (.entry tk mu)).2 ∧
      narrow (g (.entry tk mu)).1 then some (g (.entry tk mu)).1 else none)) := rfl
theorem fixed_reads {γ : Type} (g : (z : Deep ρ W) → z.Ans) (t : Shown ρ W.qC) (tk : Fin W.qC) (mu : Dig)
    (K' : B 9 → Dig → Mixes ρ → Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans) γ) :
    fixed g ((low' (.gm (head mu)) >>= fun gv => token (.ct tk mu) >>= fun c =>
      each ρ.K (fun k => token (.digits tk mu k)) >>= fun u => K' gv c u).serve (tok H) t) =
    fixed g ((K' (g (.gm (head mu))) (g (.entry tk mu)).2 (g (.entry tk mu)).1).serve (tok H) t) := by
  have e : (each ρ.K fun k => token (W := W) (.digits tk mu k)).serve (tok H) t =
      (·, t) <$> each ρ.K fun k => (fun v => v.1 k) <$> deep (.entry tk mu) := serve_each_const fun _ => rfl
  have f : fixed g (each ρ.K fun k => (fun v => v.1 k) <$> deep (W := W) (.entry tk mu)) = PMF.pure (g (.entry tk mu)).1 :=
    fixed_each' g fun _ => rfl
  simp only [serve_seq]
  rw [fixed_bind, show fixed g ((low' (W := W) (.gm (head mu))).serve (tok H) t) = PMF.pure (g (.gm (head mu)), t) from rfl,
    PMF.pure_bind]
  dsimp only
  rw [fixed_bind, show fixed g ((token (W := W) (.ct tk mu)).serve (tok H) t) = PMF.pure ((g (.entry tk mu)).2, t) from rfl,
    PMF.pure_bind]
  dsimp only
  rw [fixed_bind, e, fixed_map, f, PMF.pure_map, PMF.pure_bind]
theorem serve_sample' {Q' Z' σ' γ : Type} {R' : Q' → Type} {V' : Z' → Type} {h : (x : Q') → σ' → Prog Z' V' (R' x × σ')}
    (q : PMF γ) (t : σ') : (sample q : Prog Q' R' γ).serve h t = (·, t) <$> sample q := rfl
theorem respond_book {b : Book ρ W} {z n a c N v x p} {r} (hr : r ∈ (respond b z n a c N v x p).support) :
    ∃ f, r.2.1 = b.give n a (.inl c) f x := by
  obtain ⟨f, -, rfl⟩ := mem_map_eq hr; exact ⟨f, rfl⟩
theorem eqv_tail (g : (z : Deep ρ W) → z.Ans) (s : Front ρ W (Kept ρ W)) (t₁ : Shown ρ W.qC) {n tk : Fin W.qC} {mu : Dig}
    {i : Fin ρ.n} {a : Slot ρ W} (hmay : s.book.may n tk mu = some (i, a)) (u : Mixes ρ)
    (hok : ∀ s₁ : Front ρ W (Kept ρ W), s₁.k = s.k → s₁.x.head = s.x.head → s₁.book.toks = s.book.toks →
      s₁.book.next = s.book.next → insert n s.book.asked ⊆ s₁.book.asked → s₁.book.Ok → Ok serves s₁ t₁)
    (hb : s.book.Ok) (v : Option (Cores ρ × Cores ρ)) :
    Eqv Dead (Dead' serves) (Rel serves)
      (fixed g (v.elim (pure (some none, { s with book := s.book.stop n })) fun v => picked s.k.A a.total tk mu u >>= fun p =>
        (fun r => (some (some r.1), { s with book := r.2.1, x := { s.x with bares := r.2.2 } })) <$>
          sample (respond s.book s.x.bares n a (tk, mu) (s.share i a.S) v p.1 p.2)))
      ((fixed g (Prog.serve (tok H) (v.elim (pure (some none, { down s with book := (down s).book.stop n })) fun v => do
        let o ← low' (.offsets tk mu)
        let p ← each ρ.K fun k => pick (fun y => low' (.f y)) ρ.filt (points (down s).k.A a.total mu o u k)
        (fun r => (some (some r.1), { down s with book := r.2.1, x := ((down s).x.1, r.2.2) })) <$>
          sample (respond (down s).book (down s).x.2 n a (tk, mu) ((down s).share i a.S) v (points (down s).k.A a.total mu o u) p)) t₁)).map
        fun r => (r.1.1, r.1.2, r.2)) := by
  have ok₁ := (Book.may_iff.1 hmay)
  rcases v with _ | v
  · show Eqv _ _ _ (PMF.pure (some none, { s with book := s.book.stop n }))
      ((PMF.pure ((some none, down { s with book := s.book.stop n }), t₁)).map _)
    rw [PMF.pure_map]
    obtain ⟨⟨S, e⟩, -⟩ := ok₁
    exact eqv_pure (.inl (rel_down fun _ => hok _ rfl rfl rfl rfl subset_rfl (hb.stop (by rw [e]; rfl))))
  · set x₀ := points s.k.A a.total mu (g (.offsets tk mu)) u
    set Q := each ρ.K fun k => pick (fun y => (call y : Prog Bytes (fun _ => Out) Out)) ρ.filt (x₀ k)
    have eL : ∀ {γ : Type} (K1 : (Fin ρ.K → Bytes) × (Fin ρ.K → Option Pick) → D ρ W γ),
        fixed g (picked s.k.A a.total tk mu u >>= K1) = (fixed g (Q.via fun y => deep (.f y))).bind fun p => fixed g (K1 (x₀, p)) := by
      intro γ K1
      rw [← fixed_bind, via_each]
      simp only [← via_pick, picked, bind_assoc']
      rfl
    have eR : ∀ {γ : Type} (K2 : (Fin ρ.K → Offsets) → (Fin ρ.K → Option Pick) →
          Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans) γ),
        fixed g (Prog.serve (tok H) (low' (.offsets tk mu) >>= fun o =>
          each ρ.K (fun k => pick (fun y => low' (.f y)) ρ.filt (points (down s).k.A a.total mu o u k)) >>= K2 o) t₁) =
        (fixed g (Q.via fun y => deep (.f y))).bind fun p => fixed g ((K2 (g (.offsets tk mu)) p).serve (tok H) t₁) := by
      intro γ K2
      rw [← fixed_bind, ← serve_via_low, via_each]
      simp only [← via_pick]
      rfl
    dsimp only [Option.elim]
    rw [eL, eR, PMF.map_bind]
    refine eqv_bind fun p _ => ?_
    rw [fixed_map, fixed_sample, serve_map, fixed_map, serve_sample', fixed_map, fixed_sample, PMF.map_comp, PMF.map_comp]
    refine eqv_map fun r hr => ⟨rfl, .inl (rel_down fun _ => ?_)⟩
    obtain ⟨f, e⟩ := respond_book hr
    refine hok _ rfl rfl ?_ ?_ ?_ ?_
    · rw [e]; rfl
    · rw [e]; rfl
    · rw [e]; exact subset_rfl
    · rw [e]; exact hb.give hmay f x₀
theorem fixed_ask (g : (z : Deep ρ W) → z.Ans) (t : Shown ρ W.qC) (θ : Fin W.qC) (mu : Dig) {h : Head ρ}
    (hh : t.heads θ = some h) (hna : θ ∉ t.asked) (hp : Tokens.Passes (g (.entry θ mu)).1 (g (.entry θ mu)).2) {γ : Type}
    (K : Option (Cores ρ × Cores ρ) → Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans) γ) :
    fixed g ((Option.join <$> token (.ask θ mu) >>= K).serve (tok H) t) =
      (h.late (g (.entry θ mu)).1).bind fun v => fixed g ((K v).serve (tok H) { t with asked := insert θ t.asked }) := by
  rw [serve_seq, fixed_bind, serve_map, fixed_map,
    show (token (W := W) (.ask θ mu)).serve (tok H) t = tok H (.inl (.ask θ mu)) t from serve_call _ _ _]
  simp only [tok, fixed_bind, fixed_sample, head_some hh, PMF.pure_bind]
  rw [show fixed g (deep (W := W) (.entry θ mu)) = PMF.pure (g (.entry θ mu)) from rfl, PMF.pure_bind, if_pos ⟨hna, hp⟩, fixed_map,
    fixed_sample, PMF.map_comp, PMF.bind_map]
  rfl
theorem cpl_ask (n tk : Fin W.qC) (mu : Dig) (s : Front ρ W (Kept ρ W)) (t) (ok : Ok serves s t) :
    Cpl serves (holding C' true H serves (.ask n tk mu) s) (Law.nest (toTokens C').host (tok H) (.ask n tk mu) (down s, t)) := by
  have hf : ((down s).book.may n tk mu).filter (fun _ => ¬ (down s).lost) = (s.book.may n tk mu).filter (fun _ => ¬ s.lost) := rfl
  cases hm : (s.book.may n tk mu).filter fun _ => ¬ s.lost with
  | none =>
    have e₁ : holding C' true H serves (.ask n tk mu) s = pure (none, s) := by simp only [holding, hm]
    have e₂ : Law.nest (toTokens C').host (tok H) (.ask n tk mu) (down s, t) = pure (none, down s, t) := by
      simp only [Law.nest, toTokens, hf, hm]; rfl
    rw [e₁, e₂]; exact cpl_pure (rel_down fun _ => ok)
  | some ia =>
    obtain ⟨i, a⟩ := ia
    obtain ⟨hmay, hd⟩ := Option.filter_eq_some_iff.1 hm
    have hl : s.lost = false := by simpa using hd
    obtain ⟨htok, -, hlead⟩ := ok.book.may_seat hmay
    obtain ⟨-, -, -, hn, -⟩ := Book.may_iff.1 hmay
    have hok (t₁ : Shown ρ W.qC) (h₁ : t₁.A = t.A) (h₂ : t₁.heads = t.heads) (h₃ : t₁.asked ⊆ insert n t.asked) :
        ∀ s₁ : Front ρ W (Kept ρ W), s₁.k = s.k → s₁.x.head = s.x.head → s₁.book.toks = s.book.toks →
          s₁.book.next = s.book.next → insert n s.book.asked ⊆ s₁.book.asked → s₁.book.Ok → Ok serves s₁ t₁ :=
      fun s₁ hk hx ht hnx ha hb => ⟨h₁.trans (ok.A.trans (congrArg Start.A hk.symm)), ⟨h₁ ▸ ok.served.1, fun θ y e => ok.served.2 θ y (h₂ ▸ e)⟩,
        fun θ y e => hx ▸ ok.heads θ y (h₂ ▸ e), fun θ j S e l => h₂ ▸ ok.lead θ j S (ht ▸ e) l,
        fun θ e => h₂ ▸ ok.fresh θ (hnx ▸ e),
        fun θ e => ha (by rcases mem_insert.1 (h₃ e) with e | e; exacts [e ▸ mem_insert_self .., mem_insert_of_mem (ok.asked θ e)]), hb⟩
    simp only [holding, hm]
    unfold Law.nest; simp only [toTokens, hf, hm]
    intro g
    rw [fixed_tested, fixed_map, fixed_reads]
    by_cases c : Named tk mu (g (.gm (head mu))) ∧ low ρ.wb (g (.entry tk mu)).2 ∧ narrow (g (.entry tk mu)).1
    · simp only [eq_true c, ↓reduceIte, Option.elim]
      by_cases e : n = tk
      · subst e
        simp only [↓reduceIte]
        obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (ok.lead n i a.S htok (hlead.1 rfl))
        have hx : s.x.head n = h := ok.heads n h hh
        rw [fixed_ask g t n mu hh (fun k => hn (ok.asked n k)) ⟨c.2.2, c.2.1⟩, fixed_bind, fixed_sample, hx, PMF.map_bind]
        exact eqv_bind fun v _ => eqv_tail g s { t with asked := insert n t.asked } hmay _ (hok _ rfl rfl subset_rfl) ok.book v
      · simp only [e, ↓reduceIte]
        rw [fixed_bind, fixed_sample, serve_seq, serve_sample', fixed_bind, fixed_map, fixed_sample,
          PMF.bind_map, PMF.map_bind]
        exact eqv_bind fun v _ => eqv_tail g s t hmay _ (hok t rfl rfl (subset_insert _ _)) ok.book v
    · simp only [eq_false c, ↓reduceIte, Option.elim]
      show Eqv _ _ _ (PMF.pure (none, s)) ((PMF.pure ((none, down s), t)).map _)
      rw [PMF.pure_map]
      exact eqv_pure (.inl (rel_down fun _ => ok))
theorem cpl_askOff (n : Fin W.qC) (ct : Dig) (c : Fin ρ.K → Option Challenge) (s : Front ρ W (Kept ρ W)) (t) (ok : Ok serves s t) :
    Cpl serves (holding C' true H serves (.askOff n ct c) s) (Law.nest (toTokens C').host (tok H) (.askOff n ct c) (down s, t)) := by
  have hf : ((down s).book.mayOff n ct).filter (fun _ => ¬ (down s).lost) = (s.book.mayOff n ct).filter (fun _ => ¬ s.lost) := rfl
  cases hm : (s.book.mayOff n ct).filter fun _ => ¬ s.lost with
  | none =>
    have e₁ : holding C' true H serves (.askOff n ct c) s = pure (none, s) := by simp only [holding, hm]
    have e₂ : Law.nest (toTokens C').host (tok H) (.askOff n ct c) (down s, t) = pure (none, down s, t) := by
      simp only [Law.nest, toTokens, hf, hm]; rfl
    rw [e₁, e₂]; exact cpl_pure (rel_down fun _ => ok)
  | some iS =>
    obtain ⟨i, S⟩ := iS
    obtain ⟨hmay, -⟩ := Option.filter_eq_some_iff.1 hm
    obtain ⟨ht, -⟩ := Book.mayOff_iff.1 hmay
    simp only [holding, hm]
    unfold Law.nest; simp only [toTokens, hf, hm]
    show Cpl serves (sample (abortLaw ρ) >>= _) (sample (abortLaw ρ) >>= _)
    refine cpl_bind fun v => ?_
    cases v
    · show Cpl serves ((fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
          sample (flags (fun k => (c k).filter (admissible ρ.filt)) (s.share i S) (s.x.body n).x))
        ((fun f => (some (some f), down { s with book := s.book.note n (.inr ct) f }, t)) <$>
          sample (flags (fun k => (c k).filter (admissible ρ.filt)) (s.share i S) (s.x.body n).x))
      exact cpl_map fun f => ⟨rfl, .inl (rel_down fun _ => ok.step rfl rfl rfl rfl (subset_insert _ _) (ok.book.note_off hmay f))⟩
    · show Cpl serves (pure (some none, { s with book := s.book.stop n })) (pure (some none, down { s with book := s.book.stop n }, t))
      exact cpl_pure (rel_down fun _ => ok.step rfl rfl rfl rfl (subset_insert _ _) (ok.book.stop (by rw [ht]; rfl)))
end Rime.Mldsa87.Box
