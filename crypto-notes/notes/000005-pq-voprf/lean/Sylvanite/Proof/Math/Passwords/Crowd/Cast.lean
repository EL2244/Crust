import Sylvanite.Spec.Math.Passwords.Crowd.Cast
import Sylvanite.Spec.Passwords.Crowd
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Passwords.Front
import Sylvanite.Proof.Math.Passwords.BridgeCost
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Math.Final.Average
/-! An adversary that plays honest parties itself, on top of another game. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model
open Sylvanite.Comp hiding pure

variable {Leak G G' K St SK α β γ δ : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

/-! ### The layer over a game, as one program -/

abbrev Hushed (K St SK : Type) := Comp (Call K St SK ⊕ Bytes × Bytes) (SumR Call.Ans fun _ => Option K)

def aloud (p : Hon K St SK α) : Hushed K St SK α := p.subst fun c => Comp.ask (R := SumR Call.Ans fun _ => Option K) (.inl c)

/-- The entries that a call adds to the leakage. -/
def Call.leaks : Call K St SK → ℕ
  | .oprf (.corrupt _) => 0
  | .oprf _ => 1
  | _ => 0

def tally (c : Call K St SK) (n : ℕ) : Hon K St SK (c.Ans × ℕ) := (·, n + c.leaks) <$> Comp.ask c

def Act.over (g : Game G RG α) : ∀ a : Act G K St SK, g.σ K St SK → Hushed K St SK (a.Ans RG × g.σ K St SK)
  | .game q, s => (fun o => ((o.1.1, o.2), o.1.2)) <$> aloud ((g.step q s).sim tally 0)
  | .own c, s => (·, s) <$> Comp.ask (R := SumR Call.Ans fun _ => Option K) (.inl c)
  | .again pk kref, s => (·, s) <$> Comp.ask (R := SumR Call.Ans fun _ => Option K) (.inr (pk, kref))

/-- The same calls and related results; the second program may repeat a validation at once. -/
inductive Mirror (Φ : α → β → Prop) : Hon K St SK α → Hushed K St SK β → Prop
  | pure {a b} : Φ a b → Mirror Φ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Mirror Φ (k r) (k' r)) → Mirror Φ (.sample p k) (.sample p k')
  | query (c) {k k'} : (∀ r, c.fit r → Mirror Φ (k r) (k' r)) → Mirror Φ (.query c k) (.query (.inl c) k')
  | again (pk kref) {k} {k' : Option K → Option K → _} : (∀ r, Mirror Φ (k r) (k' r r)) →
      Mirror Φ (.query (.oprf (.validate pk kref)) k)
        (.query (.inl (.oprf (.validate pk kref))) fun r => .query (.inr (pk, kref)) (k' r))

namespace Mirror
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Hon K St SK α} {c' : Hushed K St SK β}

theorem bind (h : Mirror Φ c c') {f : α → Hon K St SK γ} {f' : β → Hushed K St SK δ}
    (hf : ∀ a b, Φ a b → Mirror Ψ (f a) (f' b)) : Mirror Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query q _ ih => exact .query q ih
  | again pk kref _ ih => exact .again pk kref (k' := fun r r' => _ >>= f') ih

theorem map (h : Mirror Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Mirror Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem of_bis {c' : Hon K St SK β} (h : Bis Φ c c') : Mirror Φ c (aloud c') := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query q fun r _ => ih r
  | sample p _ ih => exact .sample p fun r _ => ih r

end Mirror

theorem over_own (g : Game G RG α) (p : Hon K St SK β) (s) :
    (Acts.own p).sim (Act.over g) s = (·, s) <$> aloud p := by
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem over_game (g : Game G RG α) (q) (s : g.σ K St SK) : (Acts.game q).sim (Act.over g) s =
    (fun o => ((o.1.1, o.2), o.1.2)) <$> aloud ((g.step q s).sim tally 0) := sim_ask ..

/-- The count can be forgotten. -/
theorem bis_tally (p : Hon K St SK α) (n) : Bis (fun a b => a = b.1) p (p.sim tally n) := by
  induction p generalizing n with
  | pure a => exact .pure rfl
  | query q k ih => exact .query q fun r => ih r _
  | sample p k ih => exact .sample p fun r => ih r _

/-- The obligation: the layer over `g` plays `m`, whose verdict on `a` is that of `g` on `f a`. -/
structure Cast.Plays (C : Cast G RG G' RG') (m : Game G' RG' α) (g : Game G RG β) (f : α → β) (K St SK : Type) where
  R : m.σ K St SK → C.ω K St SK → g.σ K St SK → Prop
  init : Bis (fun s t => R s C.init t) m.init g.init
  step : ∀ q s w t, R s w t → Mirror (fun o o' => o.1 = o'.1.1 ∧ R o.2 o'.1.2 o'.2) (m.step q s)
    ((C.step q w).sim (Act.over g) t)
  tick : ∀ n (s : m.σ K St SK), m.tick n s = s
  judge : ∀ a s w t, R s w t → m.judge a s = g.judge (f a) t

/-- The game that does not count hash queries. -/
@[reducible] def Game.still (g : Game G RG α) : Game G RG α := { g with tick := fun _ s => s }

/-- The count of hash queries changes nothing. -/
def Game.Untimed (g : Game G RG α) : Prop := ∀ K St SK, ∃ E : g.σ K St SK → g.σ K St SK → Prop,
  (∀ s, E s s) ∧ (∀ q s t, E s t → Bis (fun o o' => o.1 = o'.1 ∧ E o.2 o'.2) (g.step q s) (g.step q t)) ∧
  (∀ n s t, E s t → E (g.tick n s) t) ∧ ∀ a s t, E s t → g.judge a s = g.judge a t

variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

noncomputable def Game.replies (g : Game G RG α) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit),
    g.σ T.CK T.St T.SK × List Leak → M.Prog (Adv.R M Leak RG q × g.σ T.CK T.St T.SK × List Leak)
  | .inl q, s => (·, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, s.2) <$> Comp.ask q
  | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (world T hard) s.2)
  | .inr (.inr _), s => pure (s.2, s)

noncomputable def Game.whole (g : Game G RG α) (A : Adv M Leak G RG β) : M.Prog (β × g.σ T.CK T.St T.SK × List Leak) :=
  hon (g.init.sim (world T hard) []) >>= A.sim (g.replies T hard)

theorem Game.play_whole (g : Game G RG α) (A : Adv M Leak G RG α) :
    g.play T hard A = M.run ((fun o => g.judge o.1 o.2.1) <$> g.whole T hard A) := by
  rw [Game.play, Game.whole, map_bind]
  congr 2; funext ⟨s, l⟩; dsimp only; congr 2; funext q s; rcases q with _ | _ | _ <;> rfl

theorem Game.Untimed.play {g : Game G RG α} (h : g.Untimed) (A : Adv M Leak G RG α) :
    g.play T hard A = g.still.play T hard A := by
  obtain ⟨E, r, st, tk, ju⟩ := h T.CK T.St T.SK
  rw [Game.play_whole, Game.play_whole]
  refine congrArg _ (Bis.eq (Bis.map (Φ := fun o o' => o.1 = o'.1 ∧ E o.2.1 o'.2.1 ∧ o.2.2 = o'.2.2) ?_
    fun a b x => x.1 ▸ ju _ _ _ x.2.1))
  refine (Bis.refl _).bind fun a _ e => e ▸ Bis.sim (fun (s t : g.σ T.CK T.St T.SK × List Leak) => E s.1 t.1 ∧ s.2 = t.2) ?_ A ⟨r _, rfl⟩
  rintro (q | q | q) ⟨s, l⟩ ⟨t, _⟩ ⟨x, rfl⟩
  · exact Bis.both _ fun _ => ⟨rfl, tk _ _ _ x, rfl⟩
  · refine Bis.subst (Bis.map (Φ := fun o o' => (o.1.1 = o'.1.1 ∧ E o.1.2 o'.1.2) ∧ o.2 = o'.2) ?_
      fun _ _ y => ⟨y.1.1, y.1.2, y.2⟩) _
    have := st q s t x
    clear x
    dsimp only [Game.still]
    generalize g.step q s = c, g.step q t = c' at this
    induction this generalizing l with
    | pure y => exact .pure ⟨y, rfl⟩
    | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
    | sample p _ ih => exact .sample p fun r => ih r _
  · exact .pure ⟨rfl, x, rfl⟩

theorem Game.play_pruned (g : Game G RG α) (A : Adv M Leak G RG α) : g.play T hard A.prune = g.play T hard A := by
  simp only [Game.play_whole, Game.whole, Model.run, run_map, run_bind, Comp.run_sim_prune]

theorem Game.play_mapped (g : Game G RG α) (f : β → α) (A : Adv M Leak G RG β) :
    g.play T hard (f <$> A) = M.run ((fun o => g.judge (f o.1) o.2.1) <$> g.whole T hard A) := by
  simp only [Game.play_whole, Game.whole, map_bind, funext (sim_map _ f A), Functor.map_map]

/-! ### Soundness -/

theorem bis_symm {Q : Type} {R : Q → Type} {Φ : γ → δ → Prop} {c : Comp Q R γ} {c' : Comp Q R δ}
    (h : Bis Φ c c') : Bis (fun a b => Φ b a) c' c := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem bis_lift {Q σ : Type} {R : Q → Type} {Φ : γ → δ → Prop} {c : Comp Q R γ} {c' : Comp Q R δ}
    (h : Bis Φ c c') (k : ∀ q, σ → PMF (R q × σ)) (t : σ) :
    Lift (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run k t) (c'.run k t) := by
  induction h generalizing t with
  | pure h => exact .pure ⟨h, rfl⟩
  | query q _ ih => exact .bind_same _ fun o _ => ih o.1 o.2
  | sample p _ ih => exact .bind_same _ fun o _ => ih o t

noncomputable def hush : ∀ q : Call T.CK T.St T.SK ⊕ Bytes × Bytes, List Leak →
    Comp Bytes H (SumR Call.Ans (fun _ => Option T.CK) q × List Leak)
  | .inl c, l => world T hard c l
  | .inr k, l => (fun o => (o.2, l)) <$> T.validate k.1 (some k.2)

theorem world_log (c : Call T.CK T.St T.SK) (l l') : Bis (fun o o' => ∃ d, o.1 = o'.1 ∧ o.2 = d ++ l ∧
    o'.2 = d ++ l' ∧ d.length = c.leaks) (world T hard c l) (world T hard c l') := by
  rcases c with _ | _ | _ | (_ | _ | _ | _ | _ | _)
  case hard | corrupt => exact .pure ⟨[], rfl, rfl, rfl, rfl⟩
  case block | rand => exact Bis.both _ fun _ => ⟨[], rfl, rfl, rfl, rfl⟩
  case gen => exact (Bis.refl _).bind fun _ _ e => e ▸ (Bis.refl _).bind fun a _ e => e ▸ .pure ⟨[a.1], rfl, rfl, rfl, rfl⟩
  all_goals exact Bis.both _ fun _ => ⟨[_], rfl, rfl, rfl, rfl⟩

theorem party_log (p : Hon T.CK T.St T.SK α) (n l l') : Bis (fun o o' => ∃ d, o.1 = o'.1.1 ∧ o.2 = d ++ l ∧
    o'.2 = d ++ l' ∧ o'.1.2 = n + d.length) (p.sim (world T hard) l) ((aloud (p.sim tally n)).sim (hush T hard) l') := by
  induction p generalizing n l l' with
  | pure a => exact .pure ⟨[], rfl, rfl, rfl, rfl⟩
  | sample p k ih => exact .sample p fun r => ih r _ _ _
  | query c k ih =>
    refine (world_log T hard c l l').bind ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ ⟨d, rfl, rfl, rfl, e⟩
    refine (ih a (n + c.leaks) _ _).mono ?_
    rintro _ _ ⟨d', x, y, z, u⟩
    exact ⟨d' ++ d, x, by simp [y], by simp [z], by simp [u, e]; omega⟩

theorem world_fit (O) (c : Call T.CK T.St T.SK) (l) : ∀ o ∈ ((world T hard c l).eval O).support, c.fit o.1 := by
  rcases c with _ | n | _ | _
  case rand =>
    intro o ho
    simp only [world, eval_map, eval_coin, PMF.mem_support_map_iff] at ho
    obtain ⟨_, h, rfl⟩ := ho
    exact length_bytes h
  all_goals exact fun _ _ => trivial

/-- Validation tosses no coins. -/
def Steady : Prop := ∀ O pk r, ∃ x, (T.validate pk (some r)).eval O = PMF.pure x

theorem Mirror.lift {Φ : α → β → Prop} {c c'} (h : Mirror Φ c c') (hd : Steady T) (O l) :
    Lift (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) 0 ((c.sim (world T hard) l).eval O) ((c'.sim (hush T hard) l).eval O) := by
  induction h generalizing l with
  | pure h => exact .pure ⟨h, rfl⟩
  | sample p _ ih => exact .bind_same _ fun o e => ih o e l
  | query q _ ih =>
    simp only [sim_query, eval_bind, hush]
    exact .bind_same _ fun o e => ih _ (world_fit T hard O q l o e) _
  | again pk kref _ ih =>
    obtain ⟨x, e⟩ := hd O pk kref
    simp only [sim_query, eval_bind, hush, world, scheme, eval_map, e, PMF.pure_map, PMF.pure_bind]
    exact ih _ _

theorem acts_bis (g : Game G RG α) (p : Acts G RG T.CK T.St T.SK β) (L t l) :
    Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = (o'.2, o.2.2.length) ∧ o.2.1 = o'.1.2)
      ((p.sim (Act.run T hard) (L, l.length)).sim (g.still.replies T hard (M := M)) (t, l))
      (hon ((p.sim (Act.over g) t).sim (hush T hard) L)) := by
  have al : ∀ {β} (c : Comp Bytes H β) s, (alone (hon c) : Adv M Leak G RG β).sim (g.still.replies T hard) s =
      (·, s) <$> hon c := fun c s => by
    induction c with
    | pure a => rfl
    | query q k ih => exact congrArg (Comp.query _) (funext ih)
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  induction p generalizing L t l with
  | pure a => exact .pure ⟨rfl, rfl, rfl⟩
  | sample p k ih => exact .sample p fun r => ih r _ _ _
  | query a k ih =>
    rw [sim_query, sim_query, sim_bind, sim_bind, hon_bind]
    refine Bis.bind (Φ := fun (o : (a.Ans RG × List Leak × ℕ) × g.σ T.CK T.St T.SK × List Leak)
      (o' : (a.Ans RG × g.σ T.CK T.St T.SK) × List Leak) =>
        o.1.1 = o'.1.1 ∧ o.1.2 = (o'.2, o.2.2.length) ∧ o.2.1 = o'.1.2) ?_ ?_
    swap
    · rintro ⟨⟨a, _⟩, t, l⟩ ⟨⟨_, _⟩, L⟩ ⟨x, y, z⟩
      dsimp only at x y z
      subst x y z
      exact ih a L t l
    cases a with
    | game q =>
      simp only [Act.run, Act.over, sim_bind, sim_ask, Game.replies, pure_def,
        pure_bind', sim_pure, map_def, bind_assoc', hon_bind, hon_pure]
      refine ((party_log T hard (g.step q t) 0 l L).subst _).bind ?_
      rintro ⟨⟨a, t⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨d, rfl, rfl, rfl, rfl⟩
      exact .pure ⟨by simp, by simp, rfl⟩
    | own c =>
      simp only [Act.run, Act.over, sim_map, al, sim_ask, hush, hon_map, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
    | again pk kref =>
      simp only [Act.run, Act.over, sim_map, al, sim_ask, hush, hon_map, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩

/-- **The game of the many is the game of the one** against the adversary that plays the others. -/
theorem Cast.Plays.play {C : Cast G RG G' RG'} {m : Game G' RG' α} {g : Game G RG β} {f}
    (P : C.Plays m g f T.CK T.St T.SK) (u : g.Untimed) (hd : Steady T) {ok} (hM : M.Pointwise ok)
    (A : Adv M Leak G' RG' α) : m.play T hard A = g.play T hard (f <$> C.adv T hard A) := by
  have e : g.play T hard (f <$> C.adv T hard A) = g.still.play T hard (f <$> C.raw T hard A) := by
    rw [u.play, Game.play_mapped, Game.play_mapped]
    simp only [Cast.adv, Game.whole, Model.run, run_map, run_bind, Comp.run_sim_prune]
  rw [e, Game.play_mapped, Game.play_whole]
  refine hM.run_eq fun O _ τ e t₀ => ?_
  have hF : (M.at O e t₀).Fixed O := Fixed.at e t₀
  rw [run_map', run_map']
  refine Lift.eq_of (Φ := fun o o' => o.1 = o'.1 ∧ ∃ w, P.R o.2.1 w o'.2.1) (run_lift_of fun t => ?_)
    fun a b ⟨x, w, y⟩ => x ▸ P.judge _ _ _ _ y
  have i : Bis (fun o o' => P.R o.1 C.init o'.1 ∧ o.2 = o'.2) (m.init.sim (world T hard) []) (g.init.sim (world T hard) []) := by
    have := P.init
    generalize ([] : List Leak) = l
    generalize m.init = c, g.init = c' at this
    induction this generalizing l with
    | pure y => exact .pure ⟨y, rfl⟩
    | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
    | sample p _ ih => exact .sample p fun r => ih r _
  simp only [Game.whole, run_bind]
  refine Final.Lift.bind0 (bis_lift (i.subst _) _ t) ?_
  rintro ⟨⟨s, l⟩, t⟩ - ⟨⟨s', _⟩, _⟩ ⟨⟨r, rfl⟩, rfl⟩
  have e₀ : (C.raw T hard A).sim (g.still.replies T hard) (s', l) = Prod.map Prod.fst id <$>
      (A.sim (C.handler T hard) (C.init, l, l.length)).sim (g.still.replies T hard) (s', l) := by
    simp only [Cast.raw, sim_bind, sim_ask, sim_map]; rfl
  dsimp only
  rw [e₀, sim_sim, run_map, run_map, run_sim, run_sim]
  simp only [PMF.map_comp]
  refine Lift.map_iff ((Comp.run_lift_zero (fun x y => P.R x.1.1 y.1.1.1 y.1.2.1 ∧ y.1.1.2 = (x.1.2, y.1.2.2.length) ∧
    x.2 = y.2) ?_ A ⟨r, rfl, rfl⟩).mono (fun _ _ x => ⟨x.1, _, x.2.1⟩) le_rfl)
  rintro (q | q | q) ⟨⟨s, L⟩, t⟩ ⟨⟨⟨w, z⟩, s', l⟩, t'⟩ ⟨r, hz, ht⟩ <;> dsimp only at r hz ht <;> subst hz ht
  · simp only [Comp.compose, Cast.handler, Game.replies, sim_map, sim_ask, run_map, run_ask, PMF.map_comp, P.tick]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, r, rfl, rfl⟩
  · simp only [Comp.compose, Cast.handler, sim_map, run_map, PMF.map_comp]
    have a := hF.lift_hon ((P.step q s w s' r).lift T hard hd O L) t
    have b := bis_lift (bis_symm (acts_bis T hard (M := M) g (C.step q w) L s' l)) (M.at O e t₀).step t
    rw [Game.replies, hon_map, run_map, PMF.map_comp]
    refine Lift.map_iff ((a.trans b).mono ?_ (by simp))
    rintro x z ⟨y, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
    exact ⟨h1.trans (congrArg Prod.fst h5).symm, by rw [← h5, ← h7] at h2; exact h2, h3 ▸ h6, h4.trans h8⟩
  · simp only [Comp.compose, Cast.handler, Game.replies, pure_def, sim_pure, map_def, pure_bind', run_pure, PMF.pure_map]
    exact Lift.pure ⟨rfl, r, rfl, rfl⟩

/-! ### Costs -/

def Act.weight (a : Price) (x : G → ℕ) : Act G K St SK → ℕ
  | .game q => x q
  | .own c => a.of c
  | .again .. => a.load

def Act.fit : ∀ q : Act G K St SK, q.Ans RG → Prop
  | .own c, r => c.fit r
  | _, _ => True

/-- With the price `a` for the parties and `x` for calls of the game. -/
abbrev Spa (a : Price) (x : G → ℕ) (P : α → Prop) (c : Acts G RG K St SK α) (n : ℕ) : Prop :=
  SP (Act.weight a x) Act.fit P c n

theorem Spa.own {a : Price} {x : G → ℕ} {P : α → Prop} {p : Hon K St SK α} {n} (h : Sp a P p n) :
    Spa (RG := RG) a x P (Acts.own p) n := SP.subst (fun c => SP.ask (w := Act.weight a x) (.own c)) h
theorem Spa.game (a : Price) (x : G → ℕ) (q) : Spa (RG := RG) (K := K) (St := St) (SK := SK) a x (fun _ => True)
    (Acts.game q) (x q) := SP.ask (w := Act.weight a x) (.game q)
theorem Spa.again (a : Price) (x : G → ℕ) (pk r) : Spa (RG := RG) (K := K) (St := St) (SK := SK) a x (fun _ => True)
    (Acts.again pk r) a.load := SP.ask (w := Act.weight a x) (.again pk r)

/-- The calls of `T` weigh at most `a`. -/
def Affords (v : Bytes → ℕ) (a : Price) : Prop := ∀ c l, (world T hard c l).Cost v (a.of c)

/-- Under the invariant `I`, the answer to `q` weighs at most `y q`. -/
structure Cast.Costs (C : Cast G RG G' RG') (a : Price) (x : G → ℕ) (y : G' → ℕ) (K St SK : Type) where
  I : C.ω K St SK → Prop
  init : I C.init
  step : ∀ q w, I w → Spa a x (fun o => I o.2) (C.step q w) (y q)

theorem cost_unmap {Q R} {w : Q → ℕ} {c : Comp Q R α} {f : α → β} {n} (h : (f <$> c).Cost w n) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure ..
  | query q k ih => exact Cost.query' (fun r => ih r (h.of_query.2 r)) (by have := h.of_query.1; omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)

variable {T hard}
theorem Cast.Costs.adv {C : Cast G RG G' RG'} {a x y} (c : C.Costs a x y T.CK T.St T.SK) {v : M.E ⊕ Bytes → ℕ}
    (p : Affords T hard (fun b => v (.inr b)) a) {A : Adv M Leak G' RG' α} {n}
    (h : A.Cost (Sum.elim v (Sum.elim y fun _ => 0)) n) :
    (C.adv T hard A).Cost (Sum.elim v (Sum.elim x fun _ => 0)) n := by
  refine SP.prune (P := fun _ => True) ((SP.ask _).bind (fun l _ => ?_) (Nat.zero_le _))
  refine (SP.sim (fit := fun _ _ => True) (fun s => c.I s.1) ?_ (.of_cost h) c.init).map (fun _ _ => trivial) le_rfl
  have al : ∀ {β} {P : β → Prop} {c : Comp Bytes H β} {n}, SP (fun b => v (.inr b)) (fun _ _ => True) P c n →
      SP (Sum.elim v (Sum.elim x fun _ => 0)) (fun _ _ => True) P (alone (hon c) : Adv M Leak G RG β) n := fun h =>
    SP.subst (fit := fun _ _ => True) (w := v) (fun _ => SP.ask _) (SP.subst (fun b => SP.ask (w := v) (.inr b)) h)
  rintro (q | q | q) s hs
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, hs⟩) le_rfl
  · refine (SP.sim (fun _ => True) (fun b s _ => ?_) (c.step q _ hs) trivial).map (fun _ e => ⟨trivial, e.1⟩) le_rfl
    cases b with
    | game q => exact (SP.ask _).bind (fun _ _ => (SP.ask _).bind (fun _ _ => ⟨trivial, trivial⟩) (Nat.zero_le _)) le_rfl
    | own d =>
      refine (al (P := fun o => d.fit o.1) (n := a.of d) ?_).map (fun _ e => ⟨by exact e, trivial⟩) le_rfl
      rcases d with _ | n | _ | _
      case rand => exact ((SP.coin _).map fun _ e => length_bytes e)
      all_goals exact (SP.of_cost (p _ _)).mono fun _ _ => trivial
    | again pk r =>
      have := p (.oprf (.validate pk r)) []
      exact (al (.of_cost (cost_unmap this))).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact ⟨trivial, hs⟩

theorem Affords.zero : Affords T hard (fun _ => 0) {} := fun _ _ => (Cost.zero _).mono (Nat.zero_le _)

theorem Cast.Costs.calls {C : Cast G RG G' RG'} {x y} (c : C.Costs {} x y T.CK T.St T.SK) {A : Adv M Leak G' RG' α} {n}
    (h : Calls A (Sum.elim y fun _ => 0) n) : Calls (C.adv T hard A) (Sum.elim x fun _ => 0) n :=
  c.adv (v := fun _ => 0) Affords.zero h

theorem Cast.Costs.hashes {C : Cast G RG G' RG'} {a y} (c : C.Costs a (fun _ => 0) y T.CK T.St T.SK)
    (p : Affords T hard (fun _ => 1) a) {A : Adv M Leak G' RG' α} {n m} (h : Model.Hashes A n)
    (h' : Calls A (Sum.elim y fun _ => 0) m) : Model.Hashes (C.adv T hard A) (n + m) :=
  (c.adv (v := Sum.elim M.cost fun _ => 1) p ((Cost.add h h').mono_weight (by rintro (_ | _ | _) <;> simp))).mono_weight
    (by rintro (_ | _ | _) <;> simp)

/-- The prices of the lazy parties. -/
def lazyPrice : Price := { block := 1, gen := 2 ^ 41, eval := 2 ^ 23, load := 2 ^ 30, start := 2 ^ 38, fin := 32 }

theorem adv_via {a a' b b' : PMF Bool} {x y z} (h : adv a a' ≤ x) (h' : adv b b' ≤ y) (e : adv a' b' ≤ z) :
    adv a b ≤ z + x + y :=
  (adv_triangle a a' b).trans ((add_le_add h ((adv_triangle a' b' b).trans (add_le_add e (adv_comm .. ▸ h')))).trans_eq
    (by ring))

variable (T hard) in
/-- `Γ` plays linear games as `T` does, whose parties are cheap. -/
structure Stand (Γ : Played M Leak) : Prop where
  play : ∀ {G RG α} {g : Game G RG α}, g.Linear → ∀ A, Γ g A = g.play T hard A
  point : ∃ ok, M.Pointwise ok
  steady : Steady T
  affords : Affords T hard (fun _ => 1) lazyPrice

end Sylvanite.Pw
