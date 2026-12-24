import Aggregate.Statement.Relaxed
import Common.Ladder.Proof.RulesTop
/-! # Relaxed forgery under the simulator -/
noncomputable section
namespace Aggregate.Relaxed
open Classical Common Common.Ladder Common.Ladder.Sim
open scoped ENNReal

/-- The test after the reads. -/
def Short (k : PK) (s : Forgery) (o : Out) : Prop := size (centred s.2) < 524288 - 196 ∧
  size (centred ((fun i => (523776 * (s.1 i).val : Fq)) - (k.A.app s.2 - scale (sampleInBall o) (scaleUp k.t1)))) ≤ 523777
theorem accepts_eq {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k m s) : accepts hash k m s =
    digest hash k m >>= fun mu => hash (mu ++ w1Encode s.1) >>= fun o => hash (take 48 o) >>= fun o' => pure (Short k s o') := by
  simp only [accepts, challengeOf_eq, LawfulMonad.bind_assoc, pure_bind]; rfl
/-- A relaxed forgery is within the bound of SelfTargetMSIS, for each vector with the key's high part. -/
theorem Short.solves {a : Rho × Mat} {t s o} (h : Short (.of a t) s o) : size (centred s.2) ≤ 724481 ∧
    size (centred ((fun i => (523776 * (s.1 i).val : Fq)) - (a.2.app s.2 - scale (sampleInBall o) t))) ≤ 724481 := by
  refine ⟨by have := h.1; omega, ?_⟩
  rw [gap_eq a t ⟨[], s.2, 0⟩]
  have h1 := h.2
  have h2 := (size_scale_modq o (low t)).trans (Nat.mul_le_mul_left 49 (size_low t))
  exact (Ladder.size_add _ _).trans (by simp only [PK.of] at h1 ⊢; omega)
theorem key_only (W : World) (F) : W.env.Pr (do let a ← W.matrix; toMlwe W F a (image a.2 (← sample Stock.key))) ≤
    W.mlwe65 (toMlwe W F) + W.stmsis65 (toStmsis W F) := by
  have : W.env.Pr (do let a ← W.matrix; toMlwe W F a (← sample (unif _))) ≤ W.stmsis65 (toStmsis W F) := by
    refine pr_mono _ fun st => win_bind_mono _ _ _ fun a _ => win_bind_mono _ _ _ fun t _ => ?_
    simp only [toMlwe, toStmsis, accepts_eq, challengeOf_eq, LawfulMonad.bind_assoc, pure_bind]
    refine win_bind_mono _ _ _ fun f _ => win_bind_mono _ _ _ fun mu hmu => win_bind_mono _ _ _ fun o _ =>
      win_bind_mono _ _ _ fun o' _ => win_pure_le fun hw => ?_
    exact (win_bind_pure (p := pure ()) (P := fun _ => _) fun _ _ => ⟨digest_length hmu, hw.solves⟩).ge
  simp only [World.mlwe65, World.mlwe, lwe]; linarith

variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {k : PK} {l : Log} {T : Written} {G : Tab ν}
/-- A fresh forgery under the forger's view passes under the oracle, or the hash collides. -/
theorem final_le (g : Good k l T G) (m : Bytes) (s : Forgery) :
    run ν (accepts (overlay ν T) k m s) G (fun v _ => ind (v ∧ m ∉ l.map Prod.fst)) ≤
      run ν (accepts (World.romWith ν).hash k m s) G fun v G' => ind v + ind (Bad k.encode G') := by
  simp only [accepts_eq, digest_eq, LawfulMonad.bind_assoc, pure_bind]
  rw [g.overlay (x := k.encode) (by rw [encode_length]; omega), run_bind, run_bind]
  refine run_mono _ fun tr htr => ?_
  replace g := g.keeps _ htr (List.Subset.refl _)
  have ctr := (cell_hash htr).1
  cases e : T.lookup (take 64 tr.1 ++ m) with
  | some v => exact (run_le _ fun _ _ => ind_le_one _).trans (one_le_bad (g.bad_of_tr ctr e) _ _)
  | none =>
    rw [overlay_of_none e, run_bind, run_bind]
    refine run_mono _ fun om hom => ?_
    replace g := g.keeps _ hom (List.Subset.refl _)
    replace ctr := cell_keeps _ ctr hom
    have com := (cell_hash hom).1
    cases e' : T.lookup (take 64 om.1 ++ w1Encode s.1) with
    | none =>
      rw [overlay_of_none e', run_bind, run_bind]
      refine run_mono _ fun o ho => ?_
      rw [(g.keeps _ ho (List.Subset.refl _)).overlay (by rw [take_length _ (by omega)]; omega), run_bind, run_bind]
      exact run_mono _ fun r _ => (run_pure _).le.trans (le_trans (by exact le_add_right (ind_mono And.left)) (run_pure _).ge)
    | some v =>
      obtain ⟨m', tr', om', o'', a, b, c, -, -, -, p⟩ := g _ (mem_of_lookup e')
      obtain rfl : tr' = tr.1 := Option.some.inj (b.symm.trans ctr)
      by_cases q : m' = m
      · exact (run_le _ fun _ _ => (ind_neg fun w => w.2 (List.mem_map.2 ⟨_, a, q⟩)).le).trans zero_le
      · exact (run_le _ fun _ _ => ind_le_one _).trans (one_le_bad ⟨_, _, com, .inl ⟨_, _, fun e => q (List.append_cancel_left e),
          c, (List.append_inj p (by rw [take_length _ (by omega), take_length _ (by omega)])).1⟩⟩ _ _)
theorem one_key {a : Rho × Mat} {s : Pair} (hA : Regularity.fine a.2 ≤ 1) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4)
    {L qh qs N : ℕ} (hN : qh + (2 * L + 2) * qs + 4 = N) {p : Prog (Ask Z) (Reply V) (Bytes × Forgery)}
    (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs) :
    run ν (p.serve (((World.romWith ν).mldsa true Stock.key L 55).oracle (a, s)) []) empty (fun r G =>
      run ν (accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind (v ∧ r.1.1 ∉ r.2.map Prod.fst)) ≤
    run ν (p.serve (simHost ν L (a, image a.2 s)) []) empty (fun r G =>
      run ν (accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind v) + 0 +
    (qs * (L * (2 * N * tiny)) + (N * N : ℕ) / 2 ^ 512) := by
  have small : Sim.Small 0 (empty : Tab ν) := by simp [Sim.Small, cell, empty]
  generalize hk : PK.of a (image a.2 s) = k
  have h := hybrid Stock.key hA hs (N := N) (L := L) (m := 4)
    (φ := fun (f : Bytes × Forgery) l T G => run ν (accepts (overlay ν T) k f.1 f.2) G fun v _ => ind (v ∧ f.1 ∉ l.map Prod.fst))
    (fun f l => by
      simp only [accepts_eq, run_bind, run_pure]
      exact Smooth.digest (n := 2) (fun mu => Smooth.read (fun o => Smooth.read (n := 0)
        (fun o' => Smooth.const (ind_le_one _)) _) _) k f.1) h1 h2 [] small (by omega)
  rw [overlay_nil] at h
  have v := val_le (a := a) (t := image a.2 s) (L := L) (l := []) (T := []) (G := (empty : Tab ν))
    (φ := fun f l T G => run ν (accepts (overlay ν T) k f.1 f.2) G fun v _ => ind (v ∧ f.1 ∉ l.map Prod.fst))
    (φ' := fun f _ _ G => run ν (accepts (World.romWith ν).hash k f.1 f.2) G fun v G' => ind v + ind (Bad k.encode G'))
    (φ'' := fun _ _ _ _ => 0) (fun f l T G g => by
      rw [hk] at g
      exact le_add_right (g.elim (fun b => (run_le _ fun _ _ => ind_le_one _).trans (one_le_bad b _ _))
        fun g => final_le g f.1 f.2)) p (.inr fun _ h => absurd h List.not_mem_nil)
  rw [val_eq (φ := fun (f : Bytes × Forgery) _ G => run ν (accepts (World.romWith ν).hash k f.1 f.2) G
    fun v G' => ind v + ind (Bad k.encode G')), val_eq (φ := fun (_ : Bytes × Forgery) _ _ => 0)] at v
  simp only [run_add] at v
  have bad := bad_le k.encode (calls_bind (calls_sim (L := L) (k := (a, image a.2 s)) h1 h2 []) (m := 4) fun r => by
    rw [accepts_eq]
    exact calls_bind (calls_digest _ _ calls_hash) (m := 2) fun _ => calls_bind (calls_hash _) (m := 1) fun _ =>
      calls_bind (calls_hash _) (m := 0) fun _ => calls_pure _ 0 : Prog.Calls _ (_ >>= fun r =>
        accepts (World.romWith ν).hash k r.1.1 r.1.2) _) small
  replace bad := (run_bind _ _).ge.trans bad
  rw [ind_neg (p := Bad _ empty) (by rintro ⟨x, o, e, -⟩; cases e), zero_add] at bad
  have le : qh + (L + 2) * qs + 4 ≤ N := by
    have : (L + 2) * qs ≤ (2 * L + 2) * qs := Nat.mul_le_mul_right _ (by omega)
    omega
  exact join h (v.trans (add_le_add_right (run_le _ fun _ _ => le_rfl) _))
    (bad.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul le (by simpa using le))) _))

theorem onIdealDraws : OnIdealDraws := fun Z V ν μ L qh qs B hB => by
  intro W F
  refine le_trans ?_ (add_le_add_left (key_only W F) _)
  have ho : @Eq (Host ν) (W.mldsa true Stock.key L 55).oracle ((World.romWith ν).mldsa true Stock.key L 55).oracle :=
    (show _ = signer ν L by funext k x l; cases x <;> rfl).trans (show signer ν L = _ by funext k x l; cases x <;> rfl)
  have game : chance W L B = (mean μ fun a => mean Stock.key fun s =>
      run ν ((B (a, image a.2 s)).serve (((World.romWith ν).mldsa true Stock.key L 55).oracle (a, s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ =>
          ind (v ∧ r.1.1 ∉ r.2.map Prod.fst)).toReal := by
    refine (congrArg (fun o : Host ν => (World.romWith ν).env.Pr (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (B (a, image a.2 s)).serve (o (a, s)) [] >>= fun r => accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2 >>=
        fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst))) ho).trans ((pr_eq_run _).trans ?_)
    simp only [run_bind, run_sample, run_pure]
    rfl
  have only : W.env.Pr (do let a ← W.matrix; toMlwe W F a (image a.2 (← sample Stock.key))) = (mean μ fun a =>
      mean Stock.key fun s => run ν ((B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind v).toReal := by
    refine (pr_eq_run (ν := ν) (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (Prod.fst <$> (B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) >>= fun f =>
        accepts (World.romWith ν).hash (.of a (image a.2 s)) f.1 f.2)).trans ?_
    simp only [run_bind, run_sample, run_map]
  rw [game, only, ← mean_ind, ← add_assoc]
  refine over_keys' μ _ (loss_nonneg L qh qs) (fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _)
    (fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _) fun a ha s hs => ?_
  have := one_key (ν := ν) ha (key_short s hs) rfl (hB (a, image a.2 s)).1 (hB _).2 (L := L)
  rwa [loss_eq] at this

/-! ## By rules on oracles -/
open Rules
def test : Test Forgery := ⟨fun s mu => mu ++ w1Encode s.1, fun _ _ _ o => take 48 o, fun k s _ o' => Short k s o',
  fun f l => f.1 ∉ l.map Prod.fst⟩
theorem forged {H p f l T} (g : Clash H (pkOf p) l ∨ Fine H (pkOf p) l T) (w : wins test (rdL H T) p f l)
    (c : Clear H (pkOf p) f l) : test.val H (pkOf p) f ∨ False := by
  replace g := g.resolve_left c.no
  simp only [wins, Test.val, test, (g.digest f.1).resolve_left c.no] at w ⊢
  rw [g.rd (x := take 48 _) (by rw [take_length _ (by omega)]; omega)] at w
  cases e : T.lookup (digestF H (pkOf p) f.1 ++ w1Encode f.2.1) with
  | none => rw [rdL, e] at w; exact .inl w.1
  | some v =>
    obtain ⟨m, a, -, -, pe⟩ := g _ (mem_of_lookup e)
    obtain rfl : f.1 = m := List.append_cancel_left (c.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (mem_inputs a)
      (List.append_inj pe (by rw [digestF_length, digestF_length])).1)
    exact absurd (List.mem_map.2 ⟨_, a, rfl⟩) w.2.1
theorem byRules : ByRules := fun Z V _ ν μ L qs B v hv hB => by
  intro W F
  have run (k) (f : Bytes × Forgery) : accepts (World.romWith ν).hash k f.1 f.2 = test.run hashW k f := accepts_eq ..
  have ho : @Eq (Host ν) (W.mldsa true Stock.key L 55).oracle (realStep L) := by funext k x l; cases x <;> rfl
  have game : chance W L B = (ch ν (dec (realProg μ Stock.key L test B))).toReal := by
    refine (congrArg (fun o : Host ν => (World.romWith ν).env.Pr (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (B (a, image a.2 s)).serve (o (a, s)) [] >>= fun r => accepts (World.romWith ν).hash (.of a (image a.2 s)) r.1.1 r.1.2 >>=
        fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst))) ho).trans ?_
    simp only [run]
    exact pr_eq_ch ν (realProg μ Stock.key L test B)
  have only : W.env.Pr (do let a ← W.matrix; toMlwe W F a (image a.2 (← sample Stock.key))) =
      (ch ν (dec (nmaProg ν μ Stock.key L test B))).toReal := by
    refine Eq.trans (b := (World.romWith ν).env.Pr (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (Prod.fst <$> (B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) >>= fun f =>
        accepts (World.romWith ν).hash (.of a (image a.2 s)) f.1 f.2)) rfl ?_
    simp only [run]
    exact pr_eq_ch ν (nmaProg ν μ Stock.key L test B)
  rw [game, ← mean_ind]
  refine chain ν μ Stock.key L test hB key_short (S := fun _ _ _ _ => False) forged hv (p' := pure false) (fun g => ?_) ?_
  · exact le_trans (mean_le _ fun k _ => value_le_const (c := 0) (fun _ _ _ => ind_false.le)
      (fun _ _ _ h => simLoop_le h L) _ _ _) zero_le
  · rw [show (ch ν (pure false)).toReal = 0 by simp [ch, lazy_pure], add_zero, ← only]
    exact key_only W F
end Aggregate.Relaxed
