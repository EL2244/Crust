import Gyre.Band.Keyed.Quantum.Proof
import Gyre.Band.Engine.Main
import Gyre.Keyed.Quantum.Proof.StaysJoin
/-! # The solvers with wide masks are circuits around the adversary's own -/
noncomputable section
namespace Gyre.Band.Keyed.Lifted
open Common Classical Finset Gyre.Engine Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted Gyre.Band.Engine Quantum Prog
variable {p : Setup} {π : Primitives}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

theorem simLayer_run (𝒜 : Typed.Adversary p π) : (simLayer enc mat H E).run 𝒜 () = Lifted.simulator enc mat band H E 𝒜 := by
  unfold Layer.run simLayer Lifted.simulator
  rw [LawfulMonad.bind_assoc, aside_closed]
  exact congrArg _ (funext fun z => aside_beside Side.law (fun z => Lifted.respond z enc mat band H E) (𝒜 z.public) z .empty id)
theorem late_run {κ : Late.Kinds p} (F : Late.Format κ) (g N : ℕ) (𝒜 : Late.Adversary κ) (pk) :
    (lateLayer H E F g N).run (fun _ => 𝒜) pk = Late.toAny F H E band Gyre.Band.Engine.ask g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Late.Draws κ))) (funext fun ω => (aside_beside Late.In.law (fun k : Online.Key × Late.Draws κ =>
    Late.answer F band H E (Late.planted band H E g N k.1.1.1 k.1.2 Gyre.Band.Engine.ask) k.2) 𝒜 (pk, ω) _ (·.2)).trans
    (Functor.map_map (ω, ·) (fun x : Late.Draws κ × (κ.Digest × Bytes × Sig) × Late.State κ × Late.Script κ × ℕ => x.2.1.2) _).symm)
theorem client_run (NG N : ℕ) (𝒜 : Typed.Adversary p π) : (clientLayer enc mat H E NG N).run 𝒜 = Typed.client enc mat band H E NG N 𝒜 := by
  funext k
  unfold Layer.run clientLayer Typed.client
  rw [pure_bind, serve_beside, bind_map_left]
  refine (aside_then Typed.In.law _ (ruling H E NG N)).trans (congrArg _ (funext fun ⟨⟨a, m, σ⟩, s⟩ => ?_))
  dsimp only [ruling]
  split
  · rfl
  · cases s.disk.find? (·.name = a) <;> rfl
theorem client_point (NG N : ℕ) : Law.Pointwise Sum.isLeft (Sum.elim (fun _ => false) fun _ => true) 1
    (clientLayer (p := p) (π := π) enc mat H E NG N).host := by
  rintro (x | x) s hx
  swap; · cases hx
  have one (y : Typed.In p π) : Law.Plain (Sum.elim (fun _ => false) fun _ => true) (Typed.ask y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases x
  case nonce => exact ⟨.ret (0 : Digest), trivial, rfl⟩
  all_goals exact ⟨_, one _, rfl⟩
theorem band_frugal (g N : ℕ) :
    Frugal Sum.isLeft (banded enc mat H E g N) (bandLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p) := by
  let L := (simLayer (p := p) (π := π) enc mat H E).comp (lateLayer H E (format mat) g N)
  have less {γ : Type} {u : Prog (_ ⊕ Both p π) (Two (Two (World.plain H E).R fun _ : Online.Ask => Shown) Both.Out) γ} {n}
      (h : u.Calls Sum.isRight n) : (gathered u).Calls Sum.isRight n := .map (by
    simpa using Calls.serve (k := 1) (by
      rintro (y | y | y) s
      · exact .map (.call_zero rfl _)
      · exact .map (.call_one _)
      · cases y
        case pad => simp only [Typed.Lifted.cached]; generalize Option.filter _ s = o; cases o; exacts [.map (.call_one _), trivial]
        all_goals exact .map (.call_one _)) h none)
  refine ⟨fun 𝒜 pk => ?_, ?_, fun _ => less ?_, fun x s hx => less ?_, fun _ _ => trivial⟩
  · rw [show banded enc mat H E g N 𝒜 pk = L.run 𝒜 pk by
      rw [Hop.run_comp]
      exact (late_run H E _ g N _ pk).symm.trans (by congr 1; funext _; exact (simLayer_run ..).symm)]
    exact gathered_same L.ν (fun _ _ _ _ _ _ => rfl) _ _ _ 𝒜
  · rintro (x | x) s hx
    swap; · cases hx
    let f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (_ ⊕ Both p π) (Two (Two (World.plain H E).R fun _ : Online.Ask => Shown) Both.Out)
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
    have e {γ : Type} (c : Lifted.Tabs p π γ) : (Lifted.lift c).serve ((lateLayer H E (format mat) g N).inner Side.Out) s.2 = (·, s.2) <$> c.via f := by
      induction c using Prog.induction_do with
      | hp a => rfl
      | hs δ l k ih => exact congrArg (Prog.draw l) (funext ih)
      | hc y k ih =>
        simp only [Lifted.lift] at ih ⊢
        rw [via_bind, via_call, serve_seq, via_bind, via_call, _root_.map_bind]
        rcases y with y | y
        · erw [serve_call, (hl y).2, bind_map_left]; exact congrArg _ (funext ih)
        · exact congrArg (Prog.ask _) (funext ih)
    refine ⟨Prod.fst <$> ((Lifted.look s.1.1 0 False True s.1.2 x).via f).serve Typed.Lifted.cached none,
      (plain_map _).2 (few_look (fun _ => rfl) (fun y => (hl y).1) _ _ _ _ _ _ none), ?_⟩
    have e' : L.host (.inl x) s = (·, s) <$> (Lifted.look s.1.1 0 False True s.1.2 x).via f := by
      show Law.nest _ _ _ _ = _
      simp only [Law.nest, simLayer, Lifted.respond]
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
    have r {γ : Type} {u : Prog (_ ⊕ Late.In (kinds p π)) (Two (Two (World.plain H E).R fun _ : Online.Ask => Shown) Late.In.Out) γ} {n}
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
theorem band_stays (g N : ℕ) :
    Lifted.Stays Sum.isLeft (banded enc mat H E g N) (bandLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p) :=
  (band_frugal enc mat H E g N).stays
theorem staysQuantum : StaysQuantum := by
  intro p π _ enc mat H E NG N L
  have old := Typed.Lifted.staysQuantum p π enc mat H E NG N L
  refine ⟨fun g => band_stays enc mat H E g N, stays_of (fun 𝒜 k => by rw [client_run]; exact Prog.Same.refl _) (client_point enc mat H E NG N)
    (fun _ => trivial) (fun x s hx => ?_) fun _ _ => Busy.closed' _ _, (Engine.Main.staysQuantum p H E 0 N).2.2 L, old.2.2.2.2⟩
  rcases x with x | mv
  exacts [(hx rfl).elim, .map (busy_drive ..)]
theorem asks : Asks := by
  intro p π _ enc mat H E 𝒜 NG N L a ha B
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n := Law.calls_bind.2 (Law.spends_of_calls (Busy.closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨fun g => Band.asksOnce' _ L N _ (starts_banded enc mat H E g N 𝒜), fun i vk => lead _ fun z => ?_, fun i l x => lead _ fun z => lead _ fun y => ?_⟩
  · refine (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys enc mat H E true false band NG N 𝒜 ha _) _) (by simp)
    exact .ite (Busy.closed' _ _) (.ite (.pure _ _) (.call_one _))
  · refine Law.calls_map.2 ?_
    refine Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => Busy.closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys enc mat H E false true band NG N 𝒜 ha _) _) (by simp)
theorem joins : Joins := by
  intro p π _ enc mat H E A NG N L a q d h caps ha W n m on cl B S
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  obtain ⟨so, sc, -⟩ := staysQuantum p π enc mat H E NG N L
  have as := asks p π enc mat H E A.shadow NG N L a ha
  refine ⟨fun g => ?_, fun i => ?_, fun i l => ?_⟩
  · have s := so g _ _ _ _ S (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : Online.Key) : Quantum.Same (toStock W L (banded enc mat H E g N A.shadow) k)
        (Lifted.played (β' := Bytes × Sig) A (on g) S n k) := by
      have := s.2 k; rw [Band.Engine.run_stock] at this; exact this
    exact ⟨euf_same (W.mldsa true Stock.key L 55) _ e, s.1, fun k => atMost_of (as.1 g k) (e k)⟩
  · have s := sc _ _ _ _ (forgerLayer i) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : π.sig.PK) : Quantum.Same (forger p.C B i k) (Lifted.played A cl (forgerLayer i) m k) := by
      have := s.2 k; rw [forger_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨euf_same π.sig _ e, by simpa [m] using s.1, fun k => atMost_law (as.2.1 i k) (e k)⟩
  · have s := sc _ _ _ _ (distinguisherLayer i l) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (x : π.kem.EK × π.kem.CT × Key) : Quantum.Same (distinguisher p.C B i l x) (Lifted.played A cl (distinguisherLayer i l) m x) := by
      have := s.2 x; rw [distinguisher_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨cca_same π.kem _ e, by simpa [m] using s.1, fun x => atMost_law (as.2.2 i l x) (e x)⟩
theorem joinsHigh_of (high : FromHighBits) : JoinsHigh := by
  intro p π _ enc mat H E A NG N L a q d h r pre R hp hT hr he hL caps ha W n on B S
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  obtain ⟨so, -, -⟩ := staysQuantum p π enc mat H E NG N L
  obtain ⟨b, c⟩ := high p π enc mat H E A.shadow NG N L a r pre R _ _ _ _ hp hT hr he hL
    (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold Typed.Lifted.chains chainBound; positivity) (meets_shadow A caps ha)
  have s (g) := so g _ _ _ _ S (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
  have e (g) (k : Online.Key) : Quantum.Same (LowBits.reduce W pre R r (toStock W L (banded enc mat H E g N A.shadow)) k)
      (Lifted.played (β' := Bytes × Sig) A (on g) S n k) := by
    have := (s g).2 k; rw [Band.Engine.run_stock] at this
    have z := reduce_eq H E pre R r (toStock W L (banded enc mat H E g N A.shadow)) k
    exact z ▸ this
  refine ⟨?_, fun g => ⟨(s g).1, fun k => atMost_of (c g k) (e g k)⟩⟩
  have : ∀ g, W.euf65 false L (LowBits.reduce W pre R r (toStock W L (banded enc mat H E g N A.shadow))) =
      W.euf65 false L (Lifted.played (β' := Bytes × Sig) A (on g) S n) := fun g => euf_same (W.mldsa false Stock.key L 55) _ (e g)
  simp only [← this]
  exact b
end Gyre.Band.Keyed.Lifted
