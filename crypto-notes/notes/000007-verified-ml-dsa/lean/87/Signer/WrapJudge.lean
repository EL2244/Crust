import Signer.WrapReal
/-! The verdict on streams implies the verdict on attempts. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf unifT envLaw sigW1 solOf)
variable {E : Env} {O h : XQ → Y} {ρ : Rho} {s : Nat → Int} {K : Bytes}

attribute [local irreducible] upTo runTo tOf Problems.Key.pk Problems.tab skAt Fips.verify seedsOf
theorem keyAt_rho : (keyAt E ρ s).ρ = ρ := rfl
theorem keyAt_t : (keyAt E ρ s).t = tOf (E.xa ρ) s := rfl
theorem won_gives (O : XQ → Y) (strong : Bool) (o : Forgery) (w : World) :
    let pk := (w.keys.getD o.1 ([], [])).1
    let tr := O (hpt pk)
    ∃ b, Gives O (wonMu strong o w) b ∧ (b = true → Gives O (Fips.verify pk o.2.1.nat o.2.2.nat) (some true) ∧
      ∀ f ∈ w.log, ¬ (f.1 = o.1 ∧ muOf O tr f.2.1 f.2.2.1 = bytesOf (O (hpt (bytesOf tr ++ o.2.1.nat))) ∧
        (strong = true → f.2.2.2 = o.2.2.nat))) := by
  intro pk tr
  obtain ⟨r, hr⟩ := (Orc.verify_noCoin pk o.2.1.nat o.2.2.nat).gives O
  let l := w.log.map fun f => (f.1, muOf O tr f.2.1 f.2.2.1, f.2.2.2)
  let t := l.any fun f => decide (f.1 = o.1 ∧ f.2.1 = bytesOf (O (hpt (bytesOf tr ++ o.2.1.nat))) ∧ (strong = true → f.2.2 = o.2.2.nat))
  refine ⟨if t then false else r == some true, ?_, fun b => ?_⟩
  · unfold wonMu
    refine (Orc.gives_64 O _).bind ((Orc.gives_64 O _).bind (Gives.bind (x := l) (Orc.gives_mapM _ fun f _ => ?_) ?_))
    · obtain ⟨g', ext, m, σ'⟩ := f
      cases ext with
      | true => rfl
      | false => exact (Orc.gives_64 O _).bind rfl
    · show Gives O (if t = true then _ else _) _
      split
      · rfl
      · exact hr.bind rfl
  · by_cases c : t = true
    · rw [if_pos c] at b; cases b
    · rw [if_neg c] at b
      refine ⟨eq_of_beq b ▸ hr, fun f hf x => c (List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨f, hf, rfl⟩, decide_eq_true x⟩)⟩
theorem verify_nil (M σ : Bytes) : ¬ Gives O (Fips.verify [] M σ) (some true) := fun e => by
  rw [Orc.verify_eq, if_pos (.inl (by decide))] at e
  exact absurd (Orc.gives_ret e) (by decide)

theorem judge_le (T : Tab E O h) (hs : Problems.Short s) (strong : Bool) (o : Forgery) {w : World} {z : Both × MSt Nm Y}
    (k : Tied E h ρ s K w z) : pv O ind (wonMu strong o w) ≤ judged E ρ s h strong (o, z.1) := by
  obtain ⟨b, hb, H⟩ := won_gives O strong o w
  rw [pv_gives ind hb]
  cases b with
  | false => exact judged_nonneg ..
  | true =>
    obtain ⟨g, M, σ⟩ := o
    obtain ⟨v, fr⟩ := H rfl
    rcases k with k | k | k
    · rw [k.1] at v; exact absurd v (verify_nil _ _)
    · rw [k.1] at v
      cases g <;> exact absurd v (verify_nil _ _)
    · rw [k.keys] at v fr
      cases g with
      | succ g => exact absurd v (verify_nil _ _)
      | zero =>
        obtain ⟨w1, e, c, full, ok, sh⟩ := verify_facts T (keyAt E ρ s) M.nat σ.nat v
        have n : O (hpt (keyAt E ρ s).pk) = h (hpt (keyAt E ρ s).pk) := T.H _ _ (by rw [(Orc.pk_facts _).1]; decide)
        have n' : ∀ y x, x ≠ [] → O (hpt (bytesOf y ++ x)) = h (hpt (bytesOf y ++ x)) := fun y x a => T.H _ _ (length_bytes y x a)
        simp only [List.getD_cons_zero, n, n' _ _ (Fc.msg_ne v)] at fr
        have mu : ∀ y (f : Nat × Bool × Bytes × Bytes), (f.2.1 = false → f.2.2.1 ≠ []) → muOf O y f.2.1 f.2.2.1 = muOf h y f.2.1 f.2.2.1 :=
          fun y f a => by
            unfold muOf
            split
            · rfl
            · next c => rw [n' _ _ (a (Bool.eq_false_iff.2 c))]
        have tr := k.tr
        rw [keyAt_rho, keyAt_t] at ok
        simp only [judged, tr, e]
        refine le_of_eq' (congrArg ind (decide_eq_true ⟨ok, ?_⟩).symm)
        unfold Fresh
        cases strong with
        | false =>
          rw [if_neg Bool.false_ne_true]
          intro a ha x
          obtain ⟨p, y, -, f, hf, f0, fm, -, ne⟩ := k.log a ha
          exact fr f hf ⟨f0, ((mu _ f ne).trans fm).trans (by rw [y] at x; exact x), fun u => nomatch u⟩
        | true =>
          rw [if_pos rfl]
          refine ⟨sh, fun a ha ⟨x1, x2, x3⟩ => ?_⟩
          obtain ⟨p, y, mem, f, hf, f0, fm, fs, ne⟩ := k.log a ha
          obtain ⟨⟨j, ej⟩, last⟩ := mem_runTo mem
          rw [y] at x1
          have x1 : bytesOf p.2 = bytesOf (h (hpt (bytesOf (h (hpt (keyAt E ρ s).pk)) ++ M.nat))) := x1
          have ey : a.2.y = h (hpt (bytesOf p.2 ++ a.2.w1)) := by rw [ej]; rfl
          rw [x1, x2] at ey
          have rs := real_shown (E := E) (ρ := ρ) hs (bytesOf p.2) _ _ (ej ▸ x3 :)
          have ev : realView (E.xa ρ) E.chal s { μ := bytesOf p.2 } _ _ = a.2 := ej.symm
          have ey' : a.2.y = _ := congrArg View.y ej
          dsimp only at rs
          rw [ev] at rs
          obtain ⟨acc, sg⟩ := shown_sig (keyAt E ρ s) (octets_lt σ) e _ (v := a.2) (ey ▸ c) (ey ▸ full) rs.1 x3 x2
            (rs.2.trans (by rw [ey']; rfl))
          refine fr f hf ⟨f0, ((mu _ f ne).trans fm).trans x1, fun _ => fs.trans ?_⟩
          unfold sigAt
          rw [List.getLast?_map, show (viewsAt E h ρ s K p).getLast? = some a.2 from last (by simp [Pass.stops, acc])]
          exact sg

/-- **From the game on streams to the signer over seeds from the oracle.** -/
theorem real_le_seeded {G : Reg XQ Y} {pad : Orc.Pad} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : XQ → Y) (strong : Bool)
    (A : AdvQ G) (hP : Quant.Plain A) (v : G.V) : ev (landed E pad h) ind (gameMu strong A) v ≤ ev (R := reg G) h ind
      (seeded Nm.enc fun ρ ss => signer E pad ρ (secret ss) strong A (ss.map pattern) (Short (ss.map Fips.halves))) v := by
  have T := tab_landed hE hp h
  unfold gameMu seeded
  rw [ev_bind_ofProg, ← early_seed]
  refine E_mono _ fun ξ => ?_
  have nc : NoCoin (seedsOf (bytesOf ξ)) := by
    unfold seedsOf
    exact NoCoin.bind (Lang.hash_noCoin ..) fun _ => NoCoin.bind (Orc.noCoin_mapM (fun _ => Lang.hash_noCoin ..) _) fun _ => trivial
  obtain ⟨⟨ρ, K, ss⟩, e⟩ := nc.gives h
  have e1 : ev (R := reg G) h ind ((QP.ofProg (seedsOf (bytesOf ξ))).bind fun x => served (preK Nm.enc x.2.1) mskS
      (signer E pad x.1 (secret x.2.2) strong A (x.2.2.map pattern) (Short (x.2.2.map Fips.halves)))) v = ev (R := reg G) h ind
      (served (preK Nm.enc K) mskS (signer E pad ρ (secret ss) strong A (ss.map pattern) (Short (ss.map Fips.halves)))) v :=
    (ev_ofProg_bind (R := reg G) h ind _ _ v).trans (pv_gives _ e)
  have e2 := ev_served E pad ρ (secret ss) (preK Nm.enc K) mskS h strong A (ss.map pattern) (Short (ss.map Fips.halves)) v
  refine Rat.le_trans ?_ (le_of_eq' (e1.trans e2).symm)
  refine ev_land_via E pad h (f := stepX ξ) (f' := comb E pad ρ (secret ss) (preK Nm.enc K) mskS (ss.map pattern)
    (Short (ss.map Fips.halves)) (h (hpt (keyAt E ρ (secret ss)).pk))) (Tied E h ρ (secret ss) K) (fun w z q g g' k _ hg => ?_)
    (g := fun x => pv (landed E pad h) ind (wonMu strong x.1 x.2)) (g' := fun a => judged E ρ (secret ss) h strong (a.1, a.2.1))
    (fun a => judged_nonneg E ρ (secret ss) h strong (a.1, a.2.1)) (fun o w z k => judge_le T (secret_short ss) strong o k) A hP
    (t := {}) (s := (({}, []), ⟨[], none, 0⟩)) (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) v
  by_cases c : ∃ g, q = .again g ∨ q = .expose g
  · obtain ⟨_, rfl | rfl⟩ := c <;> exact Rat.le_refl (a := 0)
  obtain ⟨a, w', z', k', x, y⟩ := real_step T (landed_eq E pad h) e k q fun g => ⟨fun x => c ⟨g, .inl x⟩, fun x => c ⟨g, .inr x⟩⟩
  rw [pv_gives _ x, pv_gives _ y]
  exact hg a w' z' k'
end MlDsa.Signer.Sd
