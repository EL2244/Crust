import Sylvanite.Proof.Math.Passwords.Aided.MidJoin
/-! The charged game of the many in the ideal world is the layer over the game of the one. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {G G' α β γ : Type} {RG : G → Type} {RG' : G' → Type} (g : Game G RG β)

def overL : ∀ a : Act G ℕ Tagged ℕ ⊕ ℕ, g.σ ℕ Tagged ℕ → Lab (SumR (Act.Ans RG) (fun _ => Unit) a × g.σ ℕ Tagged ℕ)
  | .inr n, t => pure ((), g.tick n t)
  | .inl (.game q), t => (fun o => ((o.1.1, o.2), o.1.2)) <$> theirs ((g.step q t).sim tally 0)
  | .inl (.again pk r), t => (·, t) <$> Comp.ask (R := LabR) (.inr (pk, r))
  | .inl (.own c), t => (·, if (Act.own (G := G) c).fins = 0 then t else g.tick 1 t) <$>
      Comp.ask (R := LabR) (.inl (true, c))

theorem bis_tally₂ {K St SK} {Φ : α → γ → Prop} {p : Hon K St SK α} {p'} (h : Bis Φ p p') (n) :
    Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (p.sim tally n) (p'.sim tally n) := by
  induction h generalizing n with
  | pure h => exact .pure ⟨h, rfl⟩
  | query q _ ih => exact .query q fun r => ih r _
  | sample p _ ih => exact .sample p fun r => ih r _

abbrev counting (a : Act G ℕ Tagged ℕ) (n : ℕ) : Paid G RG ℕ Tagged ℕ (a.Ans RG × ℕ) :=
  (·, n + a.fins) <$> Comp.ask (R := SumR (Act.Ans RG) fun _ : ℕ => Unit) (.inl a)

variable {g} {mild : G → Prop} {r} (L : g.Lag mild r)

theorem lagging {ok : G → Prop} {P : γ → Prop} (p : Acts G RG ℕ Tagged ℕ γ) : ∀ {n d k s t},
    SP (Act.alien ok) Act.tagged P p 0 → SP Act.fins Act.tagged (fun _ => True) p n → n ≤ d →
    (d = 0 ∨ ∀ q, ok q → mild q) → L.E d s t →
    Fb (fun o o' => o.1 = o'.1.1 ∧ P o.1 ∧ ∃ d', L.E d' o.2 o'.2 ∧ d' + o'.1.2 = d + k)
      (p.sim (Act.over g) s) ((p.sim counting k).sim (overL g) t) := by
  induction p with
  | pure a => exact fun x _ _ _ e => .pure ⟨rfl, x, _, e, rfl⟩
  | sample p k ih => exact fun x y z u e => .sample p fun b h => ih b (x b h) (y b h) z u e
  | query a f ih =>
    intro n d k s t x y z u e
    have x' b (h : a.tagged b) : SP (Act.alien ok) Act.tagged P (f b) 0 := by simpa using x.2 b h
    simp only [sim_query, sim_bind, counting, sim_ask, bind_map_left]
    cases a with
    | game q =>
      have o : ok q := by by_contra h; simpa [Act.alien, h] using x.1
      simp only [Act.over, overL, bind_map_left]
      refine (Fb.of_bis (bis_tally₂ (L.step q (u.imp_right (· q o)) e) 0)).bind ?_
      rintro ⟨⟨a, s'⟩, m⟩ ⟨⟨_, t'⟩, _⟩ ⟨⟨rfl, e⟩, rfl⟩
      exact ih _ (x' _ trivial) (y.2 _ trivial) z u e
    | again pk kref => exact .again _ fun b => ih _ (x' _ trivial) (y.2 _ trivial) z u e
    | own c =>
      have m : c.mine := by
        have := x.1
        rcases c with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> simp_all [Act.alien, Call.mine]
      refine .query true c (fun _ => m) fun b h => ?_
      have h' : (Act.own (G := G) c).tagged (RG := RG) b := by
        rcases c with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> exact h
      by_cases v : (Act.own (G := G) c).fins = 0
      · have := ih b (k := k + (Act.own (G := G) c).fins) (x' _ h') (y.2 _ h') (by omega) u e
        refine (if_pos v).symm ▸ this.mono ?_
        rintro _ _ ⟨a₁, a₂, d', a₃, a₄⟩
        exact ⟨a₁, a₂, d', a₃, by omega⟩
      · have w : (Act.own (G := G) c).fins = 1 := by
          rcases c with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl v
        have y₁ := y.1
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have := ih b (k := k + (Act.own (G := G) c).fins) (x' _ h') (y.2 _ h') (by omega)
          (u.imp_left (by omega)) (L.pay 1 e)
        refine (if_neg v).symm ▸ this.mono ?_
        rintro _ _ ⟨a₁, a₂, d', a₃, a₄⟩
        exact ⟨a₁, a₂, d', a₃, by omega⟩

theorem uncounted (p : Acts G RG ℕ Tagged ℕ γ) (k) :
    p.subst (fun a => Comp.ask (R := SumR (Act.Ans RG) fun _ : ℕ => Unit) (.inl a)) = Prod.fst <$> p.sim counting k := by
  induction p generalizing k with
  | pure a => rfl
  | query a f ih => exact congrArg (Comp.query _) (funext fun b => ih b _)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b _)

theorem paying {C : Cast G RG G' RG'} {soft fee} (F : C.Fair soft fee mild) (q w) (hw : F.I w) {s t} (e : L.E 0 s t) :
    Fb (fun o o' => o.1 = o'.1 ∧ F.I o.1.2 ∧ L.E 0 o.2 o'.2) ((C.step q w).sim (Act.over g) (g.tick (fee q) s))
      ((C.paid soft fee q w).sim (overL g) t) := by
  have e' := L.charge (fee q) e
  have x := F.owns q w hw
  have y := F.fins q w hw
  unfold Cast.paid
  dsimp only
  split <;> rename_i h
  · rw [if_pos h] at y
    rw [sim_bind, ← bind_pure' ((C.step q w).sim _ _)]
    refine (lagging L _ (k := 0) x y (by omega) (.inr fun _ u => u h) e').bind ?_
    rintro ⟨a, s'⟩ ⟨⟨_, m⟩, t'⟩ ⟨rfl, i, d, u, v⟩
    dsimp only at v
    exact .pure ⟨rfl, i, L.pay _ (by rwa [show 0 + (fee q - m) = d by omega])⟩
  · rw [if_neg h] at y
    rw [uncounted _ 0, sim_bind, sim_ask, ← id_map ((C.step q w).sim _ _)]
    show Fb _ _ (Comp.sim _ (_ <$> _) _)
    rw [sim_map]
    refine (lagging L _ (k := 0) x y le_rfl (.inl rfl) (L.pay _ e')).map ?_
    rintro ⟨a, s'⟩ ⟨⟨_, m⟩, t'⟩ ⟨rfl, i, d, u, v⟩
    obtain rfl : d = 0 := by omega
    exact ⟨rfl, i, u⟩

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} (hard : Stretch → Bytes → Bytes → Bytes)
  (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

theorem mid_lab (p : Paid G RG ℕ Tagged ℕ γ) (t μ) : p.sim (midAct hard S X ver g) (t, μ) =
    (fun o => (o.1.1, o.1.2, o.2)) <$> (p.sim (overL g) t).sim (lab hard S X ver) μ := by
  rw [sim_sim, Functor.map_map]
  refine ((congrArg (p.sim · (t, μ)) (funext fun a => funext fun s => ?_))).trans (id_map _).symm
  rcases a with (q | c | _) | n
  · simp only [midAct, overL, sim_map, lab_theirs, Functor.map_map]
  · simp only [midAct, overL, sim_map, sim_ask, lab, Functor.map_map]
  · rfl
  · rfl

end Sylvanite.Pw
