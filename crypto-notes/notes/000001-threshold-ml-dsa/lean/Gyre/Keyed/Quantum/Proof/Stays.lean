import Gyre.Keyed.Quantum.Proof.StaysCount
import Gyre.Engine.Proof.LuckQuantum
import Gyre.Online.Main
/-! # The solvers are circuits around the adversary's own -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog Quantum
variable {p : Setup} {π : Primitives}

section General
variable {I Q α I' Q' α' I'' Q'' α'' β Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
theorem pointwise_comp (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') {o o' a k}
    (h : Law.Pointwise o (Sum.elim o' fun _ => true) k L.host) (h' : Law.Pointwise o' (Sum.elim a fun _ => true) 1 L'.host) :
    Law.Pointwise o (Sum.elim a fun _ => true) k (L.comp L').host := fun x s hx => by
  have inner : Law.Pointwise (Sum.elim o' fun _ => true) (Sum.elim a fun _ => true) 1 (L'.inner L.V) := by
    rintro (y | z) t hy
    · obtain ⟨g, u, e⟩ := h' y t hy
      exact ⟨Common.right g, Common.plain_right u, (congrArg Common.right e).trans (Common.right_map ..)⟩
    · exact ⟨.ask (.inr (.inl z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  obtain ⟨f, u, e⟩ := h x s.1 hx
  obtain ⟨g, v, e'⟩ := Law.Plain.serve inner u s.2
  refine ⟨g, by rw [Nat.mul_one] at v; exact v, ?_⟩
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = (·, s) <$> g
  rw [e, Common.serve_map, e', Functor.map_map, Functor.map_map]; rfl
theorem aside_closed (ν : (z : Z) → PMF (V z)) (c : Prog Empty Nil α) (f : α → Prog (Q ⊕ Z) (Two R V) β) :
    aside ν (closed c >>= f) = closed c >>= fun a => aside ν (f a) := by
  induction c with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
theorem aside_then (ν : (z : Z) → PMF (V z)) (c : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Empty Nil β) :
    aside ν (c >>= fun a => closed (f a)) = aside ν c >>= fun a => closed (f a) := by
  simp only [aside, serve_seq, serve_closed, _root_.map_bind, Functor.map_map, bind_map_left]
  exact congrArg _ (funext fun r => id_map _)
theorem stays_of {o : Q → Bool} {F : (I → Prog Q R α) → I' → Prog Q' R' α'} {L : Layer I R α I' R' α'} {k c : ℕ}
    (e : ∀ A i, Quantum.Same (F A i) (L.run A i)) (pw : Law.Pointwise o own k L.host) (h₁ : ∀ i, (L.first i).Calls Sum.isRight c)
    (h₂ : ∀ x s, ¬ o x → (L.host x s).Calls Sum.isRight c) (h₃ : ∀ a s, (L.last a s).Calls Sum.isRight c) : Stays o F L k c := by
  intro J G β RG _ L' hz A q d h M caps sends n
  have right0 {γ : Type} (u : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := L.V) u).Calls own 0 := by
    induction u with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (hz.false z).elim]
  have inner {γ : Type} {u} (h : Prog.Calls Sum.isRight u c) (s) : (Prog.serve (α := γ) (L'.inner L.V) u s).Calls own c := by
    simpa using Prog.Calls.serve (k := 1) (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  have mine : (L.comp L').Own o own A.shadow (c * (M + 2)) :=
    (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A.shadow M sends).1 (fun _ => True) _ ⟨fun i =>
      Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (h₁ _) _)) (by omega)).law,
      fun x s hx _ => Law.calls_iff.1 (Prog.Calls.map (inner (h₂ x _ hx) _)).law,
      fun a s _ => ((inner (h₃ _ _) _).bind_le (fun _ => right0 _) (by omega)).law⟩
  obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A (L.comp L') o (fun _ => false) q d h _ mine).1 k caps
    (pointwise_comp L L' (o' := fun _ => false) pw fun _ _ h => nomatch h)
  obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
  refine ⟨b, fun j => Prog.Same.trans ?_ ((s' j).trans ((s'' j).aside _))⟩
  rw [Hop.run_comp]
  exact Same.aside L'.ν (Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve (e _ _) _ _) _)
/-- The premises of `stays_of`. -/
structure Frugal (o : Q → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α') (L : Layer I R α I' R' α') (k c : ℕ) : Prop where
  (same : ∀ A i, Quantum.Same (F A i) (L.run A i)) (point : Law.Pointwise o own k L.host) (first : ∀ i, (L.first i).Calls Sum.isRight c)
  (host : ∀ x s, ¬ o x → (L.host x s).Calls Sum.isRight c) (last : ∀ a s, (L.last a s).Calls Sum.isRight c)
theorem Frugal.stays {o : Q → Bool} {F : (I → Prog Q R α) → I' → Prog Q' R' α'} {L : Layer I R α I' R' α'} {k c : ℕ}
    (u : Frugal o F L k c) : Stays o F L k c := stays_of u.same u.point u.first u.host u.last
theorem maps {γ δ : Type} (f : α → γ) (g : γ → δ) (c : Prog Q R α) : g <$> f <$> c = (fun a => g (f a)) <$> c := Functor.map_map ..
theorem law_serve {σ : Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ}
    (hh : ∀ x s, (h x s).Calls o' (k * (o x).toNat)) {c : Prog Q R α} {m} (hc : Law.Calls o c m) (s) : Law.Calls o' (c.serve h s) (k * m) := by
  induction c generalizing m s with
  | ret => trivial
  | draw l f ih => exact fun b hb => ih b (hc b hb) s
  | ask x f ih =>
    refine Law.calls_bind.2 (Law.spends_of_calls (hh x s).law (Nat.mul_le_mul_left _ hc.1) fun r j l => Law.calls_mono (ih r.1 (hc.2 _) _) ?_)
    rwa [Nat.mul_sub]
end General
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
theorem simLayer_run (𝒜 : Adversary p π) : (simLayer enc mat H E).run 𝒜 () = simulator enc mat gyre H E 𝒜 := by
  unfold Layer.run simLayer simulator
  rw [LawfulMonad.bind_assoc, aside_closed]
  exact congrArg _ (funext fun z => aside_beside Side.law (fun z => respond z enc mat gyre H E) (𝒜 z.public) z .empty id)
theorem late_run {κ : Late.Kinds p} (F : Late.Format κ) (g N : ℕ) (𝒜 : Late.Adversary κ) (pk) :
    (lateLayer H E F g N).run (fun _ => 𝒜) pk = Late.toOnline F H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Late.Draws κ))) (funext fun ω => (aside_beside Late.In.law (fun k : Online.Key × Late.Draws κ =>
    Late.answer F gyre H E (Late.planted gyre H E g N k.1.1.1 k.1.2 askOnline) k.2) 𝒜 (pk, ω) _ (·.2)).trans
    (Functor.map_map (ω, ·) (fun x : Late.Draws κ × (κ.Digest × Bytes × Sig) × Late.State κ × Late.Script κ × ℕ => x.2.1.2) _).symm)
theorem client_run (NG N : ℕ) (𝒜 : Adversary p π) : (clientLayer enc mat H E NG N).run 𝒜 = client enc mat gyre H E NG N 𝒜 := by
  funext k
  unfold Layer.run clientLayer client
  rw [pure_bind, serve_beside, bind_map_left]
  refine (aside_then In.law _ (ruling H E NG N)).trans (congrArg _ (funext fun ⟨⟨a, m, σ⟩, s⟩ => ?_))
  dsimp only [ruling]
  split
  · rfl
  · cases s.disk.find? (·.name = a) <;> rfl
theorem client_point (NG N : ℕ) : Law.Pointwise Sum.isLeft (Sum.elim (fun _ => false) fun _ => true) 1
    (clientLayer (p := p) (π := π) enc mat H E NG N).host := by
  rintro (x | x) s hx
  swap; · cases hx
  have one (y : In p π) : Law.Plain (Sum.elim (fun _ => false) fun _ => true) (ask y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases x
  case nonce => exact ⟨.ret (0 : Digest), trivial, rfl⟩
  all_goals exact ⟨_, one _, rfl⟩
theorem online_frugal (g N : ℕ) :
    Frugal Sum.isLeft (online enc mat H E g N) (onlineLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p) := by
  let L := (simLayer (p := p) (π := π) enc mat H E).comp (lateLayer H E (format mat) g N)
  have less {γ : Type} {u : Prog (_ ⊕ Both p π) (Two (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) Both.Out) γ} {n}
      (h : u.Calls Sum.isRight n) : (gathered u).Calls Sum.isRight n := .map (by
    simpa using Calls.serve (k := 1) (by
      rintro (y | y | y) s
      · exact .map (.call_zero rfl _)
      · exact .map (.call_one _)
      · cases y
        case pad => simp only [cached]; generalize Option.filter _ s = o; cases o; exacts [.map (.call_one _), trivial]
        all_goals exact .map (.call_one _)) h none)
  refine ⟨fun 𝒜 pk => ?_, ?_, fun _ => less ?_, fun x s hx => less ?_, fun _ _ => trivial⟩
  · rw [show online enc mat H E g N 𝒜 pk = L.run 𝒜 pk by
      rw [Hop.run_comp, online, ← late_run]; congr 1; funext _; exact (simLayer_run ..).symm]
    exact gathered_same L.ν (fun _ _ _ _ _ _ => rfl) _ _ _ 𝒜
  · rintro (x | x) s hx
    swap; · cases hx
    let f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (_ ⊕ Both p π) (Two (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) Both.Out)
        (Two Late.In.Out Side.Out y) := fun
      | .inl y => Prod.fst <$> (lateLayer H E (format mat) g N).inner Side.Out (.inl (.inl y)) s.2
      | .inr y => call (R := Two _ Both.Out) (.inr (.inl y))
    have hl (y) : (f (.inl y) = call (R := Two _ Both.Out) (.inr (.inr y)) ∨
        ∃ sid d u i l, ∃ _ : y = .pad none sid d u i l, ∀ u, f (.inl (.pad none sid d u i l)) = pure (0 : Fq)) ∧
        (lateLayer H E (format mat) g N).inner Side.Out (.inl (.inl y)) s.2 = (·, s.2) <$> f (.inl y) := by
      rcases y with _ | _ | _ | _ | ⟨_ | _, sid, d, u, i, l⟩ <;> try exact ⟨.inl rfl, rfl⟩
      by_cases c : (i, sid) ∈ s.2.2.1.disclosed ∨ (l, sid) ∈ s.2.2.1.disclosed
      · simp only [f, Layer.inner, lateLayer, Late.answer, if_pos c]; exact ⟨.inl rfl, rfl⟩
      · simp only [f, Layer.inner, lateLayer, Late.answer, if_neg c]; exact ⟨.inr ⟨_, _, _, _, _, rfl, fun _ => by rw [if_neg c]; rfl⟩, rfl⟩
    have e {γ : Type} (c : Tabs p π γ) : (lift c).serve ((lateLayer H E (format mat) g N).inner Side.Out) s.2 = (·, s.2) <$> c.via f := by
      induction c using Prog.induction_do with
      | hp a => rfl
      | hs δ l k ih => exact congrArg (Prog.draw l) (funext ih)
      | hc y k ih =>
        simp only [lift] at ih ⊢
        rw [via_bind, via_call, serve_seq, via_bind, via_call, _root_.map_bind]
        rcases y with y | y
        · erw [serve_call, (hl y).2, bind_map_left]; exact congrArg _ (funext ih)
        · exact congrArg (Prog.ask _) (funext ih)
    refine ⟨Prod.fst <$> ((look s.1.1 0 False True s.1.2 x).via f).serve cached none,
      (plain_map _).2 (few_look (fun _ => rfl) (fun y => (hl y).1) _ _ _ _ _ _ none), ?_⟩
    have e' : L.host (.inl x) s = (·, s) <$> (look s.1.1 0 False True s.1.2 x).via f := by
      show Law.nest _ _ _ _ = _
      simp only [Law.nest, simLayer, respond]
      erw [Common.serve_map, Common.serve_map, e]
      exact ((congrArg _ (maps ..)).trans (maps ..)).trans (maps ..)
    refine (congrArg gathered e').trans ?_
    unfold gathered
    erw [Common.serve_map]
    exact (maps ..).trans (maps Prod.fst (·, s) _).symm
  · refine Calls.mono (a := 0) (fun ω => .map ?_) (Nat.zero_le _)
    show Calls _ (Prog.serve _ (closed _ >>= _) _) _
    erw [serve_seq, serve_closed, bind_map_left]
    exact (Busy.closed' _ 0).bind fun _ => .pure _ 0
  · rcases x with x | mv
    · exact (hx rfl).elim
    have w : 3 * Late.whole (kinds p π) * 1 + 1 * ((2 ^ 25 + 4) * (3 * busy p)) ≤ 2 ^ 27 * busy p := by
      simp only [Late.whole, busy, Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.zero_le p.N]
    have r {γ : Type} {u : Prog (_ ⊕ Late.In (kinds p π)) (Two (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) Late.In.Out) γ} {n}
        (h : u.Calls Sum.isRight n) : (right (V₀ := Side.Out (p := p) (π := π)) u).Calls Sum.isRight n := by
      induction u generalizing n with
      | ret => trivial
      | draw l k ih => exact fun b => ih b (h b)
      | ask y k ih => rcases y with y | y <;> exact ⟨h.1, fun v => ih v (h.2 v)⟩
    have hF (a) : ((format (p := p) (π := π) mat).code a).Calls (fun _ => true) 3 := Load.plain ((formats p π mat).choose_spec.plain a)
    refine .map ((Calls.serve_two (o := moves) ?_ (Load.mimic ..).1.map (Load.mimic ..).2.map _).mono w)
    rintro ((y | y) | y) t
    · exact r (Late.answer_whole _ _ _ _ hF _ _ (.inl y) _).map
    · exact r (Late.answer_whole _ _ _ _ hF _ _ (.inr y) _).map
    · exact ⟨le_rfl, fun _ => trivial⟩
theorem online_stays (g N : ℕ) :
    Stays Sum.isLeft (online enc mat H E g N) (onlineLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p) :=
  (online_frugal enc mat H E g N).stays
theorem staysQuantum : StaysQuantum := by
  intro p π _ enc mat H E NG N L W
  refine ⟨fun g => online_stays enc mat H E g N, stays_of (fun 𝒜 k => by rw [client_run]; exact Prog.Same.refl _) (client_point enc mat H E NG N)
    (fun _ => trivial) (fun x s hx => ?_) fun _ _ => Busy.closed' _ _, ((Engine.staysQuantum p H E 0 N).2.2 L).1,
    ((Engine.staysQuantum p H E 0 N).2.2 L).2, fun i => ?_, fun i l => ?_⟩
  · rcases x with x | mv
    exacts [(hx rfl).elim, .map (busy_drive ..)]
  · have e : ∃ (σ : Type) (s₀ : σ) (key : π.sig.PK → Seeds p.N π → Public p.N π)
        (host : π.sig.PK → Seeds p.N π → (x : Service p.N π) → σ → Prog (Empty ⊕ Bytes) (Two Nil fun _ => Option π.sig.Sig) (x.Reply × σ))
        (last : Prop × σ → Prog (Empty ⊕ Bytes) (Two Nil fun _ => Option π.sig.Sig) (Bytes × π.sig.Sig)), ∀ (B : Client p.N π) vk, forger p.C B i vk =
        closed (seeds π) >>= fun z => (B (key vk z)).serve (σ := σ) (host vk z) s₀ >>= last := ⟨_, _, _, _, _, fun _ _ => rfl⟩
    obtain ⟨σ, s₀, key, host, last, e⟩ := e
    obtain ⟨L', z, h⟩ := layer_of (fun vk => (vk, ·) <$> closed (seeds (n := p.N) π)) (fun k => key k.1 k.2) s₀ (fun k => host k.1 k.2) fun _ => last
    exact ⟨L', z, fun B => by rw [h]; funext vk; dsimp only; rw [e, bind_map_left]⟩
  · let X := π.kem.EK × π.kem.CT × Key
    let Y := Fin p.N → π.kem.CT × Key
    have e : ∃ (key : X → Seeds p.N π → Y → Public p.N π) (host : X → Seeds p.N π → Y → (x : Service p.N π) → Book p.N π →
        Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Key) (x.Reply × Book p.N π)), ∀ (B : Client p.N π) x, distinguisher p.C B i l x =
        closed (seeds π) >>= fun z => closed (each p.N fun _ => π.kem.encaps x.1) >>= fun y =>
          (B (key x z y)).serve (host x z y) Book.empty >>= fun r => pure r.1 := ⟨_, _, fun _ _ => rfl⟩
    obtain ⟨key, host, e⟩ := e
    obtain ⟨L', z, h⟩ := layer_of (fun x : X => closed (seeds (n := p.N) π) >>= fun z => (x, z, ·) <$> closed (each p.N fun _ => π.kem.encaps x.1))
      (fun k => key k.1 k.2.1 k.2.2) Book.empty (fun k => host k.1 k.2.1 k.2.2) fun _ r => pure r.1
    exact ⟨L', z, fun B => by rw [h]; funext x; simp only [e, LawfulMonad.bind_assoc, bind_map_left]⟩
end Gyre.Keyed.Typed.Lifted
