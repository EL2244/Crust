import Gyre.Reshare.Proof.Hook
/-! # The middle game is the online game of the reduction -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext gyre opensOf Valid liftHost up_lift
  aside_serve aside_map Within via_mapM within_mapM ahead padded ahead_law askOnline run run_map run_sample
  run_serve_abs accepts_eq Opens ask_law)
variable {p : Setup} {Q : Type} {R : Q → Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)

/-- The engine under the planted hook, with each attempt as an open call. -/
def core (𝒜 : Adversary p) (rho : Rho) (t : Vec 6 Fq) (ω : Coins p) : Prog (List Fq × Bytes) (fun _ => List (List Fq))
    ((Name p × Bytes × Sig) × State p × List (Sid p × View p × List Fq) × ℕ) :=
  aside Ask.law (𝒜.serve (answer Γ H E (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call ω) ω)
    (⟨[], [], [], [], []⟩, [], 0))
theorem planted_via (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) (s sid j V note v z) :
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call ω s sid j V note v z).via f =
      planted Γ H E g N rho t f ω s sid j V note v z := by
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind
  · rfl
  · simp only [planted, via_ite, via_bind, via_pure, via_map, via_mapM]
  · rfl
theorem core_via (𝒜 : Adversary p) (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    (core Γ H E g N 𝒜 rho t ω).via f =
      aside Ask.law (𝒜.serve (answer Γ H E (planted Γ H E g N rho t f ω) ω) (⟨[], [], [], [], []⟩, [], 0)) := by
  rw [← game_serve (fun x (u : Unit) => (·, u) <$> f x) (fun z _ => z) Γ H E ω (fun s sid j V note v z u => by
    rw [serve_still, Functor.map_map, planted_via]; exact id_map _) 𝒜 _ _ (), serve_still, Functor.map_map]
  exact (id_map _).symm
theorem core_calls (𝒜 : Adversary p) (rho t) (ω : Coins p) : (core Γ H E g N 𝒜 rho t ω).Calls (fun _ => true) N := by
  refine game_calls Γ H E ω (I := fun z m => N ≤ z.2 + m) (fun s sid j V note v z m hz => ?_) 𝒜 _ (by simp)
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind
  rotate_left 2
  · exact hz
  · exact hz
  · simp only [planted]
    split
    · exact hz
    · split
      · exact hz
      · rename_i h
        have h' : note.length ≤ m := by have := not_lt.1 fun x => h (.inr (.inr x)); omega
        rw [bind_map_left]
        refine (within_mapM note h').bind fun a n hn => ?_
        show N ≤ z.2 + note.length + n
        omega
variable {Γ}
theorem middle_eq (G : Γ.Good) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) :
    middle Γ H E G g N 𝒜 ω k δ = (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)) <$>
      (core Γ H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).serve
        (ahead (fun x d => opensOf G H E k x d) Prod.snd (padded G.inh.some δ)) (0, []) :=
  (game_serve _ Prod.mk Γ H E ω (fun _ _ _ _ _ _ _ _ => rfl) 𝒜 _ _ _).symm

theorem toOnline_eq (𝒜 : Adversary p) (pk : Online.Key) : toOnline H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> (core gyre H E g N 𝒜 pk.1.1 pk.2 ω).via askOnline := by
  simp only [core_via]
  rfl
theorem starts (𝒜 : Adversary p) : Online.Starts (.plain H E) (toOnline H E g N 𝒜) N := fun pk => by
  rw [toOnline_eq]
  intro ω
  refine Prog.Calls.map ?_
  rw [← one_mul N]
  exact Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call _).map) (by rw [one_mul]; exact core_calls ..)

/-- With one key and one set of coins. -/
theorem keyed (G : gyre.Good) (hG : Opens G) (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    letI := G.fin; letI := G.inh
    ((unif (Fin N → G.Draw)).bind fun δ => run (middle gyre H E G g N 𝒜 ω k δ >>= fun y =>
      pure (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2))) =
    run (((·.1.2) <$> (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).via askOnline).serve
      (Reduce.host H (k.2.2, E k.2.2) k.key) [] >>= fun r =>
        Reduce.last H false (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) r.1 r.2) := by
  let _ := G.fin; let _ := G.inh
  have h1 := ahead_law (fun x d => opensOf G H E k x d) Prod.snd G.inh.some
    (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) [] (core_calls gyre H E g N ..) (j := 0) (N := N) (by omega)
  have h2 := run_serve_abs (List.map Prod.fst) (ask_law H E G hG k) (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) []
  have h3 := congrArg (PMF.bind · fun y => PMF.pure
    (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1.2.1 y.1.1.2.2 ∧ y.1.1.2.1 ∉ y.2)) (h1.trans h2.symm)
  simp only [run_map, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h3
  simp only [middle_eq, serve_map, serve_via, Engine.run_bind, run_map, Engine.run_pure, PMF.bind_map, Function.comp_def, Reduce.last,
    accepts_eq, PMF.pure_bind, Bool.false_eq_true, if_false]
  exact h3
theorem middle_online (G : gyre.Good) (hG : Opens G) (𝒜 : Adversary p) :
    middleWins gyre H E G g N 𝒜 = (World.plain H E).Pr (Online.game _ false (toOnline H E g N 𝒜)) := by
  let _ := G.fin; let _ := G.inh
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [Reduce.online_eq, Engine.run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Reduce.unif_key, Engine.run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [Engine.run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toOnline_eq, serve_seq, serve_sample, bind_map_left, bind_assoc, Engine.run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N G hG 𝒜 (a, b, rho) ω)
theorem realizes_of (G : gyre.Good) (hG : Opens G) (h : ToMiddleAll) (hL : LuckBound) : Realizes := fun p H E 𝒜 NG N qG a hb =>
  ⟨((h p gyre G H E 𝒜 NG N).trans (add_le_add_right (hL p gyre H E 𝒜 qG a hb) _)).trans_eq
    (by simp only [middle_online H E _ N G hG]), fun g => starts H E g N 𝒜⟩
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (h2 g) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Gyre.Reshare
