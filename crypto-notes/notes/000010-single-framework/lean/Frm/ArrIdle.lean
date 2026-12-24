import Frm.ArrWitness
namespace Frm.Dl
open Skel Comp Classical
variable {Pt Pb X : Type}

theorem std_total {gen : Dist X} {D : X → Dist X} (hg : gen.mass = 1) (hD : ∀ k, gen.Supp k → (D k).mass = 1) (pub : X → Pb)
    (mk : List Pt → Pb) (n : Nat) : Answers (Std.stdSrc gen pub D mk n) := by
  refine ⟨fun s _ => gen.Supp s.k, fun _ _ _ i _ => i, (Unif.map_mass _ _).trans hg, fun s h => ?_,
    fun _ s q i _ => ⟨mass_pure _, fun r h => ⟨by rw [Dist.supp_pure h]; exact i, trivial⟩⟩, fun _ s q i _ _ => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Dist.supp_map h; exact hk
  have p : ∀ r : (Pb ⊕ Bool) × Std.SSt Pt X, gen.Supp r.2.k → (Dist.pure r).mass = 1 ∧ ∀ r', (Dist.pure r).Supp r' → gen.Supp r'.2.k :=
    fun r h => ⟨mass_pure _, fun r' e => by rw [Dist.supp_pure e]; exact h⟩
  cases q <;> simp only [Std.stdSrc]
  · exact p _ i
  · exact p _ i
  · split
    · exact ⟨(Unif.map_mass _ _).trans (hD _ i), fun r h => by obtain ⟨x, -, rfl⟩ := Dist.supp_map h; exact i⟩
    · exact p _ i
  · split <;> exact p _ i

end Frm.Dl

namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
section
variable {K Pt Pb In Sl X O HX HY A C : Type}

/-- The network of a configuration on the dealer is the same for all sources: it does not read the key or the slots. -/
theorem net_blind [CommRing K] [Mod K X] [Mod K O] {a : Arr} (w : World a) (E : Env a K X O) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY)
    (uY : List HY) (S S' : Src (Fin a.N) Pb X A C) (Z Z') (u G uM) :
    HEq (fullDealt a w E Γ uY S Z u G uM).net (fullDealt a w E Γ uY S' Z' u G uM).net := by
  obtain ⟨c, f, e, _⟩ := a
  cases f <;> cases e <;> rfl

/-- Parties that take approvals and output the public key, and run no session. -/
def idler (Pt Pb In X HX HY : Type) : Proto (SH Pt In HX) (SB Pb HY) Empty Empty ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) where
  τ := Unit
  t0 := ()
  hon _ q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, ())
    | .approve _ => .ret (.unit, ())
    | .key i => (inL (call (i, 0))).map fun x => (.key (x.map (·.1)), ())
  net _ q := q.elim
noncomputable def idle (In HX : Type) (uY : List HY) (S : Src Pt Pb X A C) := (idler Pt Pb In X HX HY).on (S.par (oracle uY))
theorem idle_init (uY : List HY) (S : Src Pt Pb X A C) (G) : (idle In HX uY S).init.E G = S.init.E fun s => G ((), s, []) :=
  (E_map ..).trans ((E_bind ..).trans (E_congr _ fun s => (E_map ..).trans (E_pure ..)))
theorem idle_src (uY : List HY) (S : Src Pt Pb X A C) (s τ q G) : ((idle In HX uY S).adv ((), s, τ) (.inr (.inl q))).E G =
    (S.adv s q).E fun r => G (.inr (.inl r.1), ((), r.2, τ)) :=
  (E_map ..).trans (E_map (fun r : C × S.σ => ((.inl r.1 : C ⊕ HY), (r.2, τ))) _ fun x => G (.inr x.1, ((), x.2)))
theorem idle_hash (uY : List HY) (S : Src Pt Pb X A C) (s τ q G) : ((idle In HX uY S).adv ((), s, τ) (.inr (.inr q))).E G =
    (lazy uY τ q).E fun r => G (.inr (.inr r.1), ((), s, r.2)) :=
  (E_map ..).trans (E_map (fun r : HY × Table HX HY => ((.inr r.1 : C ⊕ HY), (s, r.2))) _ fun x => G (.inr x.1, ((), x.2)))
theorem idle_le {k k' : X} {pub : X → Pb} (h : pub k = pub k') (D : Dist X) (mk : List Pt → Pb) (n : Nat) (uY : List HY) :
    Le 0 (idle In HX uY (Std.stdSrc (.pure k) pub (fun _ => D) mk n)) (idle In HX uY (Std.stdSrc (.pure k') pub (fun _ => D) mk n)) := by
  refine Le.of_sim (fun s s' => s.2.1.k = k ∧ s' = ((), { s.2.1 with k := k' }, s.2.2)) (fun f f' hf _ => ?_)
    (fun ⟨_, s, τ⟩ _ q ⟨e, e'⟩ f f' hf _ => ?_) fun ⟨_, s, τ⟩ _ q ⟨e, e'⟩ f f' hf _ => ?_
  · refine le2 (idle_init ..) (idle_init ..) ?_
    simp only [Std.stdSrc, E_map, E_pure]; exact hf _ _ ⟨rfl, rfl⟩
  · subst e'
    refine le2 (E_wrap ..) (E_wrap ..) ?_
    cases q with
    | hash x =>
      refine le2 ((E_run_map ..).trans ((Sum.E_lowR _ uY ..).trans (E_call ..))) ((E_run_map ..).trans ((Sum.E_lowR _ uY ..).trans (E_call ..))) ?_
      exact E_mono _ fun r => hf _ _ _ ⟨e, rfl⟩
    | approve x => exact le2 (E_ret ..) (E_ret ..) (hf _ _ _ ⟨e, rfl⟩)
    | key i =>
      refine le2 ((E_run_map ..).trans ((Sum.E_lowL _ uY ..).trans ((E_call ..).trans (E_pure ..))))
        ((E_run_map ..).trans ((Sum.E_lowL _ uY ..).trans ((E_call ..).trans (E_pure ..)))) ?_
      dsimp only at e ⊢
      split <;> simp only [Option.map_some, Option.map_none, e, h] <;> exact hf _ _ _ ⟨e, rfl⟩
  · subst e'
    dsimp only at e
    rcases q with q | q | q
    · exact q.elim
    · refine le2 (idle_src ..) (idle_src ..) ?_
      cases q <;> simp only [Std.stdSrc]
      · simp only [E_pure, e, h]; exact hf _ _ _ ⟨e, rfl⟩
      · simp only [E_pure]; exact hf _ _ _ ⟨e, rfl⟩
      · split
        · simp only [E_map]; exact E_mono _ fun r => hf _ _ _ ⟨e, rfl⟩
        · simp only [E_pure]; exact hf _ _ _ ⟨e, rfl⟩
      · split <;> simp only [E_pure] <;> exact hf _ _ _ ⟨e, rfl⟩
    · exact le2 (idle_hash ..) (idle_hash ..) (E_mono _ fun r => hf _ _ _ ⟨e, rfl⟩)
end

variable {K : Type} [Field K]
/-- **Idle parties do not serve.** In the setting of witness, with keys that have the same public data, the network of the
configuration serves the sessions from the system on the dealer for every key, and no network does so from idle parties. -/
theorem idle_unserved {a : Arr} (hv : a.valid = true) {u : List K} (hu : Lists u) (hN : a.N < u.length) (hc : Within (cap a) (a.N * 3)) :
    let S := fun k : K × K => Std.stdSrc (Pt := Fin a.N) (.pure k) (fun _ => .inl ()) (fun _ => .pure (0, 0)) .inr 1
    ∃ (w : World a) (E : Env a K (K × K) K) (G : a.form = .gated → Gate a K K Nat (K × K) K E.pad) (uX : _) (uM : _),
      let I := fun k => sessions (twoStep a Unit) (cor a w) (rule a w E (twoStep a Unit) G) (0, 0) [()] (S k)
      (∀ k, (fullDealt a w E (twoStep a Unit) [()] (S k) (Dl.stdBorn _ _ _ _ _) uX G uM).Serves (I k)) ∧
      ∀ net, ¬ ∀ k, Realizes 0 (I k) net (idle K Unit [()] (S k)) := by
  intro S
  obtain ⟨w, H, W, V, hs, -, -, -⟩ := sets_full hv
  obtain ⟨uX, hX⟩ := lists_prod hu.2 hu.2
  obtain ⟨E, tot, -⟩ := env_exists (O := K) a hu hN hX hu 0 0
  obtain ⟨⟨uC, hC⟩, uM, hM⟩ := gate_lists hu.2 hX.2 2 1
  have ser := finGate_serves (In := K) (kind := Sum.first) (pad := E.pad) hC (fun _ => W) (Γ := twoStep a Unit) (j := 2)
    fun s p m vs φ y g => by
      match vs, y, g with
      | [_], _, _ => rfl
      | _ :: _ :: _, y, _ => cases y
  refine ⟨w, E, fun _ => finGate a Sum.first E.pad hC fun _ => W, uX, fun _ => uM, fun k =>
    complete_dealt hv _ hX.2 (fun _ => hM.2) tot (twoStep_fits a) fun _ => ser.1, fun net h => ?_⟩
  have nd : V.Nodup := by
    obtain ⟨b, h⟩ := hs
    split at h
    · exact h.2 ▸ b.1
    · exact h.2.1
    · exact h.2 ▸ b.1
  have l : (honest (cor a w) V).length ≤ a.N := by
    simpa [honest] using count_in (p := fun j => !cor a w j) nd fun i _ => List.mem_finRange i
  have run := fun k => ((trace_std (w := w) (E := E) (G := fun _ => finGate a Sum.first E.pad hC fun _ => W) (s := 0) (g := 0)
    (p := ⟨⟨_, _, idle K Unit [()] (S k), ⟨Unit, (), fun _ _ => Prog.fail⟩⟩, any, fun _ => 0, net⟩) hv (twoStep_fits a)
    (List.cons_ne_nil _ _) hs 1 Nat.one_pos (fun _ => 0) (fun q e => Nat.le_trans (by omega) (hc q e)) (mass_pure k) (h k)
    (fun _ _ => mass_pure _) Nat.one_pos rfl (fun _ _ => rfl) fun k _ _ => ser.2 _ (by simp [twoStep]) (Nat.lt_succ_self _)
      (Nat.le_succ _) rfl).all fun vs _ => kept_of (fun _ k z => by
        change Sum.first _ = _ at z; unfold Sum.first at z; split at z <;> cases z) vs).2
    (fun vs => ind (decide (vs = [1]))) fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  have le := idle_le (In := K) (HX := Unit) (k := ((1 : K), (0 : K))) (k' := (0, 0)) (pub := fun _ => Sum.inl ()) rfl (.pure (0, 0))
    (Sum.inr : List (Fin a.N) → Unit ⊕ _) 1 [()] _ (net.absorb (session w (prepare .inr 0 H (honest (cor a w) V)) 0 W V 1 1 fun _ => 0))
    (fun vs => ind (decide (vs = [1]))) fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  have le' := le2 (run (1, 0)).symm ((Rat.add_zero _).symm.trans (congrArg (· + 0) (run (0, 0)).symm)) le
  have n : ¬ (0 : K) + 1 * 0 = 1 := fun e => Field.zero_ne_one (α := K) (by grind)
  have y : (0 : K) + 1 * 1 = 1 := by grind
  simp only [values, E_bind, E_map, E_pure, Std.trace, twoStep, Std.hbind, HP.prog, E_ret, Std.two, List.nil_append, y,
    List.cons.injEq, n, false_and, decide_false, decide_true, and_self] at le'
  exact absurd le' (by decide)

end Frm.Arr
