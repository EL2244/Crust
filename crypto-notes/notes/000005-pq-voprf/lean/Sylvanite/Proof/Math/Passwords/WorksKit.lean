import Sylvanite.Proof.Math.Passwords.WorksDefs
import Sylvanite.Proof.Math.Passwords.Login.Live
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Final.TransferVia
/-! From stories on keys made beforehand to `Works`, and linearity of `told`. -/
open ENNReal
namespace Sylvanite.Pw
open Final Login Recover Privacy
open Sylvanite.Comp hiding pure
variable {Leak Leak' α β K St SK K' St' SK' : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
  (O : Bytes → Block)

/-- The law of the result under `O`. -/
noncomputable def lawAt (c : Hon S.CK S.St S.SK α) : PMF α := ((c.sim (world S hard) []).eval O).map Prod.fst

theorem sim_congr_fst {σ τ : Type} {w : ∀ q : Call K St SK, σ → Comp Bytes H (q.Ans × σ)}
    {w' : ∀ q : Call K St SK, τ → Comp Bytes H (q.Ans × τ)}
    (h : ∀ q l l', ((w q l).eval O).map Prod.fst = ((w' q l').eval O).map Prod.fst)
    (h' : ∀ q l l', ((w' q l).eval O).map Prod.fst = ((w' q l').eval O).map Prod.fst) (c : Hon K St SK α) (l l') :
    ((c.sim w l).eval O).map Prod.fst = ((c.sim w' l').eval O).map Prod.fst := by
  suffices ∀ {σ : Type} {w : ∀ q : Call K St SK, σ → Comp Bytes H (q.Ans × σ)},
      (∀ q l l', ((w q l).eval O).map Prod.fst = ((w' q l').eval O).map Prod.fst) → ∀ l,
      ((c.sim w l).eval O).map Prod.fst = ((c.sim w' l').eval O).map Prod.fst from this h l
  intro σ w h l
  induction c generalizing l l' σ with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp only [sim_sample, eval_sample, PMF.map_bind, ih _ l' h l]
  | query q k ih =>
    simp only [sim_query, eval_bind, PMF.map_bind]
    have e := congrArg (PMF.bind · fun r => (((k r).sim w' l').eval O).map Prod.fst) (h q l l')
    simp only [PMF.bind_map, Function.comp_def] at e
    simp only [fun r => ih r l' h, fun r => ih r l' h', e]

theorem world_fst (f : Leak → Leak') (q l l') :
    ((world (S.mapLeak f) hard q l').eval O).map Prod.fst = ((world S hard q l).eval O).map Prod.fst := by
  rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [world, scheme, eval_map, eval_bind, eval_coin, eval_pure, pure_def, PMF.map_comp, PMF.map_bind,
      PMF.bind_map, PMF.pure_map, Function.comp_def] <;> rfl
theorem world_fst' (q l l') :
    ((world S hard q l').eval O).map Prod.fst = ((world S hard q l).eval O).map Prod.fst := by
  rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [world, scheme, eval_map, eval_bind, eval_coin, eval_pure, pure_def, PMF.map_comp, PMF.map_bind,
      PMF.bind_map, PMF.pure_map, Function.comp_def]

theorem lawAt_eq (c : Hon S.CK S.St S.SK α) (l) : ((c.sim (world S hard) l).eval O).map Prod.fst = lawAt S hard O c :=
  sim_congr_fst O (fun _ _ _ => world_fst' ..) (fun _ _ _ => world_fst' ..) c ..
theorem lawAt_mapLeak (f : Leak → Leak') (c : Hon S.CK S.St S.SK α) : lawAt (S.mapLeak f) hard O c = lawAt S hard O c :=
  sim_congr_fst O (fun _ _ _ => world_fst ..) (fun _ _ _ => world_fst' ..) c ..
theorem lawAt_bind (c : Hon S.CK S.St S.SK α) (k : α → Hon S.CK S.St S.SK β) :
    lawAt S hard O (c >>= k) = (lawAt S hard O c).bind fun a => lawAt S hard O (k a) := by
  simp only [lawAt, sim_bind, eval_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext o; exact lawAt_eq ..
theorem lawAt_pure (a : α) : lawAt S hard O (pure a) = PMF.pure a := PMF.pure_map ..

def orOprf : Option α → Except Err α | some a => .ok a | none => .error .oprf

theorem lawAt_newKey (c) : lawAt S hard O (newKey c).run =
    S.seed.bind fun s => ((generated S c s).eval O).map orOprf := by
  have g : lawAt S hard O (call (.oprf .gen)).run = S.seed.bind fun s => ((S.keyGen s).eval O).map fun o =>
      .ok (o.2.map fun k => (k.1, k.2, S.ref k.1)) := by
    simp [lawAt, call, ExceptT.lift, ExceptT.mk, ExceptT.run, world, scheme, PMF.map_bind, PMF.map_comp, PMF.pure_map,
      Function.comp_def, ← PMF.bind_pure_comp]
  have v : ∀ pk r, lawAt S hard O (call (.oprf (.validate pk r))).run =
      ((S.validate pk (some r)).eval O).map fun o => .ok o.2 := fun pk r => by
    simp [lawAt, call, ExceptT.lift, ExceptT.mk, ExceptT.run, world, scheme, PMF.map_comp, Function.comp_def]
  simp only [newKey, ExceptT.run_bind, lawAt_bind, g, PMF.bind_bind, PMF.bind_map, Function.comp_def, generated,
    eval_bind, PMF.map_bind]
  congr 1; funext s; congr 1; funext ⟨_, o⟩
  rcases o with _ | ⟨sk, pk⟩
  · exact ((congrArg (PMF.bind · _) (lawAt_pure ..)).trans ((PMF.pure_bind ..).trans
      ((lawAt_pure ..).trans (PMF.pure_map orOprf none).symm)))
  · refine ((congrArg (PMF.bind · _) (lawAt_pure ..)).trans ((PMF.pure_bind ..).trans ?_))
    simp only [lawAt_bind, v, PMF.bind_map, Function.comp_def, eval_bind, PMF.map_bind]
    congr 1; funext ⟨_, o⟩
    cases o <;> exact ((congrArg (PMF.bind · _) (lawAt_pure ..)).trans ((PMF.pure_bind ..).trans
      ((lawAt_pure ..).trans (by rw [pure_def, eval_pure, PMF.pure_map]; rfl))))

/-- New keys, one after the other. -/
noncomputable def newKeys : List Stretch → PMF (Option (List (Both S.CK S.SK)))
  | [] => .pure (some [])
  | c :: cs => S.seed.bind fun s => ((generated S c s).eval O).bind fun o => (newKeys cs).map fun l => o.bind fun b => l.map (b :: ·)

theorem lawAt_keys (cs : List Stretch) : lawAt S hard O (cs.mapM newKey).run = (newKeys S O cs).map orOprf := by
  induction cs with
  | nil => exact (lawAt_pure ..).trans (PMF.pure_map orOprf (some [])).symm
  | cons c cs ih =>
    simp only [List.mapM_cons, ExceptT.run_bind, lawAt_bind, lawAt_newKey, newKeys, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind, Function.comp_def, PMF.map_comp]
    congr 1; funext s; congr 1; funext o
    rcases o with _ | b
    · exact (lawAt_pure ..).trans (PMF.map_const ..).symm
    · simp only [orOprf, lawAt_bind, ih, PMF.bind_map, Function.comp_def]
      rw [PMF.map]; congr 1; funext l
      cases l <;> exact lawAt_pure ..

/-- The probability that these keys have distinct references and the story fails on them; 1 if the keys were not
made. -/
noncomputable def fails (p : Story) (ks : Option (List (Both S.CK S.SK))) : ℝ≥0∞ :=
  ks.elim 1 fun ks => Pr (((p ks).run.sim (world S hard) []).eval O) fun o =>
    (ks.map (·.kref.take num(digestBytes + 1))).Nodup ∧ o.1 ≠ .ok True

/-- The mean of `f` at the reference of a new key. -/
noncomputable def atRef (f : Bytes → ℝ≥0∞) : ℝ≥0∞ :=
  Ex ((Comp.coin S.seed >>= S.keyGen).eval O) fun k => k.2.elim 0 fun k => f (S.ref k.1)

theorem generated_ref (c) (f : Bytes → ℝ≥0∞) :
    (Ex S.seed fun s => Ex ((generated S c s).eval O) fun o => o.elim 0 (f ·.kref)) ≤ atRef S O f := by
  simp only [atRef, generated, eval_bind, eval_coin, ex_bind]
  refine ex_mono _ fun s _ => ex_mono _ ?_
  rintro ⟨_, _ | ⟨sk, pk⟩⟩ -
  · simp [ex_pure]
  · simp only [eval_bind, ex_bind]
    refine ex_le_of_le _ ?_
    rintro ⟨_, _ | k⟩ - <;> simp [ex_pure]

theorem newKeys_sum (f : Bytes → ℝ≥0∞) (cs) :
    Ex (newKeys S O cs) (fun o => o.elim 0 fun l => (l.map (f ·.kref)).sum) ≤ cs.length * atRef S O f := by
  induction cs with
  | nil => simp [newKeys, ex_pure]
  | cons c cs ih =>
    simp only [newKeys, ex_bind, ex_map, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine le_trans (ex_mono (g := fun s => Ex ((generated S c s).eval O) (fun o => o.elim 0 (f ·.kref)) + _) _
      fun s _ => ex_le_add _ fun o _ => ?_) (by rw [ex_add, ex_const, add_comm]; exact add_le_add ih (generated_ref ..))
    rw [add_comm]
    refine le_trans (ex_mono _ fun l _ => ?_) ((ex_add ..).trans (congrArg _ (ex_const ..))).le
    rcases o with _ | b <;> rcases l with _ | l <;> simp [add_comm]

open Classical in
theorem newKeys_clash (cs) :
    Ex (newKeys S O cs) (fun o => o.elim 0 fun l => if (l.map (·.kref.take num(digestBytes + 1))).Nodup then 0 else 1) ≤
      cs.length.choose 2 * atRef S O fun r => atRef S O fun r' => if r.take num(digestBytes + 1) = r'.take num(digestBytes + 1) then 1 else 0 := by
  induction cs with
  | nil => simp [newKeys, ex_pure]
  | cons c cs ih =>
    simp only [newKeys, ex_bind, ex_map, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add,
      add_mul]
    refine le_trans (ex_mono (g := fun s => Ex ((generated S c s).eval O) (fun o => o.elim 0 fun b =>
      (atRef S O fun r' => if b.kref.take num(digestBytes + 1) = r'.take num(digestBytes + 1) then 1 else 0) * cs.length) +
      Ex (newKeys S O cs) fun o => o.elim 0 fun l => if (l.map (·.kref.take num(digestBytes + 1))).Nodup then 0 else 1) _
      fun s _ => ex_le_add _ fun o _ => ?_) ?_
    · rcases o with _ | b
      · simp [ex_const]
      refine le_trans (ex_mono _ fun l _ => ?_) ((ex_add ..).le.trans (add_le_add
        ((newKeys_sum S O (fun r' => if b.kref.take num(digestBytes + 1) = r'.take num(digestBytes + 1) then 1 else 0) cs).trans_eq (mul_comm ..)) le_rfl))
      rcases l with _ | l
      · simp
      simp only [Option.map_some, Option.bind_some, Option.elim_some, List.map_cons, List.nodup_cons]
      by_cases h : b.kref.take num(digestBytes + 1) ∉ l.map (·.kref.take num(digestBytes + 1)) ∧ (l.map (·.kref.take num(digestBytes + 1))).Nodup
      · rw [if_pos h]; exact zero_le
      rw [if_neg h]
      by_cases h' : (l.map (·.kref.take num(digestBytes + 1))).Nodup
      swap; · rw [if_neg h']; exact le_add_self
      obtain ⟨x, hx, e⟩ := List.mem_map.1 (not_not.1 fun a => h ⟨a, h'⟩)
      exact le_add_right (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.2 ⟨x, hx, if_pos e.symm⟩))
    rw [ex_add, ex_const]
    refine add_le_add ((generated_ref S O c fun r => (atRef S O fun r' =>
      if r.take num(digestBytes + 1) = r'.take num(digestBytes + 1) then 1 else 0) * cs.length).trans_eq ?_) ih
    rw [mul_comm, atRef, atRef.eq_1 S O fun r => atRef .., ← ex_mul_const]
    congr 1; funext k; cases k.2 <;> simp

theorem told_eval (cs) (p : Story) : Pr (lawAt S hard O (onNew cs p).run) (· ≠ .ok True) ≤
    Ex (newKeys S O cs) (fails S hard O p) +
      Ex (newKeys S O cs) fun o => o.elim 0 fun l => if (l.map (·.kref.take num(digestBytes + 1))).Nodup then 0 else 1 := by
  simp only [onNew, ExceptT.run_bind, lawAt_bind, lawAt_keys, pr_bind_ex, ex_map, ← ex_add]
  refine ex_mono _ fun o _ => ?_
  rcases o with _ | ks
  · exact (Pr_le_one ..).trans le_self_add
  · simp only [orOprf, fails, Option.elim_some]
    split_ifs with h
    · simp only [lawAt, Pr_map, h, true_and, add_zero, le_refl]
    · exact (Pr_le_one ..).trans le_add_self

/-- References have one length, and those of two new keys are equal with probability at most `δ`. -/
def Spread (δ : ℝ≥0∞) : Prop := (∀ k, (S.ref k).length = num(digestBytes + 1)) ∧ S.FreshCore (rom Bytes H) δ

theorem works_of (f : Leak → Leak') {cs} {p : Story} {ε δ} {c : Comp Bytes H Prop} (hδ : Spread S δ)
    (h : ∀ O, Ex (newKeys S O cs) (fails S hard O p) ≤ Pr (c.eval O) (¬ ·))
    (hc : Pr ((rom Bytes H).run (Model.hon c)) (¬ ·) ≤ ε) :
    Works (S.mapLeak f) hard cs p (ε + cs.length.choose 2 * δ) := by
  classical
  have e : (told cs p).play (M := rom Bytes H) (S.mapLeak f) hard (pure ()) = (rom Bytes H).run (Model.hon
      ((fun o => decide (o.1 = .ok True)) <$> (onNew cs p).run.sim (world (S.mapLeak f) hard) [])) := by
    simp only [Game.play, told, sim_map, Model.hon_map, sim_pure, pure_def, bind_map_left, map_pure, bind_pure_comp]
    rfl
  rw [Works, e, show ∀ p : PMF Bool, p false = Pr p (· = false) from fun p => by
    rw [Pr_eq_tsum, tsum_eq_single false (by simp +contextual), if_pos rfl]]
  let E (o : Option (S.SK × Bytes) × Option (S.SK × Bytes)) := ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1
  let d : Comp Bytes H Prop := E <$> do
    let k ← Comp.coin S.seed >>= S.keyGen
    let k' ← Comp.coin S.seed >>= S.keyGen
    pure (k.2, k'.2)
  refine (Model.Pointwise.rom.pr_le_sum Finset.univ (B := fun _ : Bool => Prop) (ε := 0)
    (d := fun b => Model.hon (bif b then (¬ ·) <$> c else d)) (F := fun _ p => p)
    (a := fun b => bif b then 1 else cs.length.choose 2) fun O _ _ _ _ => ?_).trans ?_
  · simp only [Model.at_run_hon, Fintype.sum_bool, cond_true, cond_false, one_mul, add_zero, eval_map, Pr_map, d]
    refine le_trans (le_of_eq ?_) ((told_eval S hard O cs p).trans (add_le_add (h O)
      ((newKeys_clash S O cs).trans (mul_le_mul_right (le_of_eq ?_) _))))
    · rw [← lawAt_mapLeak S hard O f, lawAt, Pr_map]; simp
    · rw [eval_bind, pr_bind_ex, atRef]
      congr 1; funext ⟨_, k⟩
      rw [eval_bind, pr_bind_ex]
      rcases k with _ | k
      · simp [E, Pr_pure, ex_const]
      rw [Option.elim_some, atRef]
      congr 1; funext ⟨_, k'⟩
      rcases k with ⟨k, _⟩
      rcases k' with _ | ⟨k', _⟩ <;> simp [E, List.take_of_length_le, hδ.1, and_assoc]
  · simp only [Fintype.sum_bool, cond_true, cond_false, one_mul, add_zero, d, Model.hon_map, Model.run_map', Pr_map]
    exact add_le_add hc (mul_le_mul_right hδ.2 _)

theorem Works.mono {S : Scheme Bytes H Leak} {hard cs ε ε'} {p : Story} (h : Works S hard cs p ε) (e : ε ≤ ε') :
    Works S hard cs p ε' := le_trans h e

theorem works_two (f : Leak → Leak') {c₁ c₂ ε δ} (hδ : Spread S δ) {p : ∀ {K St SK : Type}, (old new : Both K SK) → Party K St SK Prop}
    (h : Pr ((rom Bytes H).run (Model.hon (onFresh S hard c₁ c₂ p))) (¬ ·) ≤ ε) :
    Works (S.mapLeak f) hard [c₁, c₂] (ofTwo p) (ε + (Nat.choose 2 2 : ℕ) * δ) := works_of S hard f hδ (fun O => by
  simp only [newKeys, onFresh, eval_bind, eval_coin, pr_bind_ex, ex_bind, ex_map, ex_pure]
  refine ex_mono _ fun s₁ _ => ?_
  rw [show ∀ {A B} (p : PMF A) (q : PMF B) (g : A → B → ℝ≥0∞), (Ex p fun a => Ex q (g a)) = Ex q fun b => Ex p (g · b)
    from fun p q g => by simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]; simp only [mul_left_comm]]
  refine ex_mono _ fun s₂ _ => ex_mono _ fun a _ => ex_mono _ fun b _ => ?_
  rcases a with _ | a <;> rcases b with _ | b
  iterate 3 simp [fails, Pr_pure, -PMF.toOuterMeasure_apply_fintype]
  simp only [fails, Option.map_some, Option.bind_some, Option.elim_some, eval_map, Pr_map]
  exact Pr_mono _ fun o _ e x => e.2 (x fun y => by simpa [y] using e.1)) h

theorem keys_lin (cs : List Stretch) (T : Tab K St SK) : Lin (fun a b T' => T'.sts = T.sts ∧ T.Le T' ∧ match a, b with
      | .ok a, .ok b => ∃ l : List (Both (In T'.ks) (In T'.sks)),
          a = l.map (·.map (toReal (S := St) _ _)) ∧ b = l.map (·.map (toNum (S := St) _ _))
      | .error e, .error e' => e = e'
      | _, _ => False) T (cs.mapM newKey).run (cs.mapM newKey).run := by
  induction cs generalizing T with
  | nil => exact .pure ⟨rfl, ⟨List.prefix_rfl, List.prefix_rfl⟩, [], rfl, rfl⟩
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine .gen fun r => ?_
    rcases r with _ | ⟨sk, pk, kref⟩
    · exact .pure ⟨rfl, ⟨List.prefix_append .., List.prefix_rfl⟩, rfl⟩
    refine .validate _ _ fun k => ?_
    rcases k with _ | k
    · exact .pure ⟨rfl, ⟨List.prefix_append .., List.prefix_append ..⟩, rfl⟩
    refine (ih _).bind ?_
    rintro a b ⟨sks, ks, sts⟩ ⟨e, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, h⟩
    have le : T.Le ⟨_, _, sts⟩ := ⟨(List.prefix_append T.sks [some sk]).trans (List.prefix_append _ x),
      (List.prefix_append T.ks [some k]).trans (List.prefix_append _ y)⟩
    rcases a with _ | a <;> rcases b with _ | b
    · exact .pure ⟨e, le, h⟩
    · exact h.elim
    · exact h.elim
    obtain ⟨l, rfl, rfl⟩ := h
    exact .pure ⟨e, le, ⟨kref, (In.new _ k).up y, (In.new _ sk).up x, c⟩ :: l, rfl, rfl⟩

theorem told_linear (cs) {p : Story}
    (hn : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') ks, NatP F id (p ks) (p (ks.map (·.map F))))
    (ht : ∀ {K S SK} ks, CalmP (p ks : Party K (S × ℕ) SK _)) : (told cs p).Linear := fun K St SK => by
  refine ⟨fun a b _ => a = b, ?_, fun q => q.elim, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  refine Lin.bind (Φ := fun a b _ => a = b) (Lin.bind (keys_lin cs {}) ?_) fun _ _ _ e => .pure (by rw [e])
  rintro a b ⟨sks, ks, sts⟩ ⟨-, -, h⟩
  rcases a with _ | a <;> rcases b with _ | b
  · exact .pure (congrArg _ h)
  · exact h.elim
  · exact h.elim
  obtain ⟨l, rfl, rfl⟩ := h
  exact (lin_of (hn (toReal ks sks) l) (hn (toNum ks sks) l) ((ht l).out sts [] ⟨by simp, by simp⟩)).mono
    fun _ _ _ ⟨_, _, _, a, b, _⟩ => a.trans b.symm

theorem two_linear (cs) {p : ∀ {K St SK : Type}, (old new : Both K SK) → Party K St SK Prop}
    (hn : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') a b, NatP F id (p a b) (p (a.map F) (b.map F)))
    (ht : ∀ {K S SK} a b, CalmP (p a b : Party K (S × ℕ) SK _)) : (told cs (ofTwo p)).Linear :=
  told_linear cs (fun F ks => by
      rcases ks with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      exacts [.pure' rfl, .pure' rfl, hn F a b, .pure' rfl])
    fun ks => by
      rcases ks with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      exacts [.calm_pure _, .calm_pure _, ht a b, .calm_pure _]

theorem spread_of {P} {C : Consts P} {N} {T : Setting C N} {δ}
    (h : (typed T.W (attempts T.W) T.Good).FreshCore T.model δ) :
    Spread (Final.scheme T.W (attempts T.W) T.Good T.β) δ := by
  refine ⟨fun k => congrArg (· + 1) (length_encD _), ?_⟩
  rw [Scheme.FreshCore, ← Model.run_down, Model.down_hon] at h
  simp only [subst_bind, subst_coin, pure_def, subst_pure] at h
  exact h

end Sylvanite.Pw
