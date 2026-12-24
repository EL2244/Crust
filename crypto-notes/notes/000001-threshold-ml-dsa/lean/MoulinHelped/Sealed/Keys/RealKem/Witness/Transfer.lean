import MoulinHelped.Sealed.Keys.RealKem.Witness
import MoulinHelped.Sealed.Keys.RealKem.Proof.Opens
import MoulinHelped.Sealed.Keys.RealKem.Proof.Spread
import MoulinHelped.Sealed.Keys.Witness.Eval
/-! # A stand-in for the KEM, and runs of the scheme with it at a fixed table -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen.Stand
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret fixed_bind avg_const)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf)
open RealKem (Purse real NoCoins Sized spread encaps asCt pad head publicKeys)
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Wire G}

theorem bytes_exist (c : Ct) : ∃ b : Bytes, b.length = 1568 ∧ asCt b = c := ⟨List.ofFn c, by rw [List.length_ofFn], RealKem.asCt_ofFn c⟩
def toBytes (c : Ct) : Bytes := (bytes_exist c).choose
theorem toBytes_length (c : Ct) : (toBytes c).length = 1568 := (bytes_exist c).choose_spec.1
theorem asCt_toBytes (c : Ct) : asCt (toBytes c) = c := (bytes_exist c).choose_spec.2
/-- The ciphertext shows the coins, which are the secret. -/
def stand : MoulinHelped.Kem where
  gen _ := ([], [])
  enc _ m := (toBytes fun n => ct₀ n + pad m n, m)
  dec _ b := head fun n => asCt b n - ct₀ n
  key _ := True
  ct _ := True
theorem stand_sized : Sized stand := fun _ _ => toBytes_length _
theorem stand_dec (d e) (m : Short) : stand.dec d (stand.enc e m).1 = m := by
  show head (fun n => asCt (toBytes fun n => ct₀ n + pad m n) n - ct₀ n) = m
  rw [asCt_toBytes]; simp only [add_sub_cancel_left]; exact RealKem.head_pad m
theorem stand_fail : stand.fail = 0 := by
  have : {x : Dig × Coins | stand.dec (stand.gen x.1).2 (stand.enc (stand.gen x.1).1 x.2).1 ≠ (stand.enc (stand.gen x.1).1 x.2).2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x h => h (stand_dec _ _ _)
  rw [MoulinHelped.Kem.fail, this]; simp
theorem stand_spread : spread stand = 1 / 2 ^ 256 := by
  have one (m : Short) : (unif Short).toOuterMeasure {m} = (Fintype.card Short : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply]
  have all (d : Dig) : RealKem.spreadAt stand d = (Fintype.card Short : ℝ≥0∞)⁻¹ := by
    refine le_antisymm (iSup_le fun ct => le_of_le_of_eq (PMF.toOuterMeasure_mono _ fun c h => ?_) (one (stand.dec [] ct)))
      (le_iSup_of_le (stand.enc (stand.gen d).1 0).1 (le_of_eq_of_le (one 0).symm (PMF.toOuterMeasure_mono _ fun c h => ?_)))
    · exact (stand_dec [] _ c).symm.trans (congrArg _ h.1)
    · exact congrArg (fun c => (stand.enc (stand.gen d).1 c).1) h.1
  rw [RealKem.spread_eq, funext all, avg_const, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div]
  norm_num
theorem stand_zero (pk) : (encaps stand pk 0).1 = ct₀ := by
  show asCt (toBytes fun n => ct₀ n + pad 0 n) = ct₀
  rw [asCt_toBytes]; funext n; unfold pad; split_ifs <;> exact add_zero _

variable (o : Tables G)
def did (i : Party G) (p : Real G α) (b : Purse G) : α × Purse G := eval o (p.serve (Purse.use stand i) b)
theorem did_bind (i) (p : Real G α) (f : α → Real G β) (b) : did o i (p >>= f) b = did o i (f (did o i p b).1) (did o i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
/-- The code gives a and forgets no ciphertext. If new holds, it has made one. -/
def Gives (i : Party G) (p : Real G α) (a : α) (new : Prop := False) : Prop := ∀ b, (did o i p b).1 = a ∧ (b.made ≠ [] ∨ new → (did o i p b).2.made ≠ [])
variable {o} {i : Party G}
theorem Gives.pure (a : α) : Gives o i (pure a) a := fun _ => ⟨rfl, fun h => h.resolve_right id⟩
theorem Gives.bind {p : Real G α} {f : α → Real G β} {a b n n'} (h : Gives o i p a n) (h' : Gives o i (f a) b n') : Gives o i (p >>= f) b (n ∨ n') := fun z => by
  rw [did_bind, (h z).1]
  exact ⟨(h' _).1, fun u => (h' _).2 (u.elim (fun u => .inl ((h z).2 (.inl u))) fun u => u.imp_left fun u => (h z).2 (.inr u))⟩
theorem Gives.less {p : Real G α} {a n n'} (h : Gives o i p a n) (l : n' → n) : Gives o i p a n' := fun z => ⟨(h z).1, fun u => (h z).2 (u.imp_right l)⟩
theorem Gives.then {p : Real G α} {f : α → Real G β} {a b} (h : Gives o i p a) (h' : Gives o i (f a) b) : Gives o i (p >>= f) b := (h.bind h').less False.elim
theorem Gives.secret {j c} {f : Short → Real G β} {b} (h : ∀ a, Gives o i (f a) b) : Gives o i (kem (.secret j c) >>= f) b := fun z => by
  rw [did_bind]; exact h _ z
theorem gives_point (x : Point G) : Gives o i (point x) (o (.inl (.inr x))) := fun _ => ⟨rfl, fun h => h.resolve_right id⟩
theorem gives_more (x : More G) : Gives o i (more x) (o (.inr x)) := fun _ => ⟨rfl, fun h => h.resolve_right id⟩
theorem gives_encaps (j) : Gives o i (kem (.encaps j 0)) ct₀ True := fun z =>
  ⟨stand_zero _, fun _ => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩
theorem gives_lift (p : Prog (Sealed.Oracle G) (Sealed.Oracle.Ans G) α) :
    Gives o i (p.via fun z => .ask (.inl (.inl z)) .ret) (eval (inner o) p) := fun z => by
  have : did o i (p.via fun z => .ask (.inl (.inl z)) .ret) z = (eval (inner o) p, z) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih _
    | ask x k ih => exact ih _
  rw [this]; exact ⟨rfl, fun h => h.resolve_right id⟩
theorem gives_key (f : Flat o) (j h) : Gives o i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    refine .secret fun k => (gives_more _).then (.secret fun k' => (gives_more _).then ?_)
    rw [f, f]; exact .pure _
theorem gives_keys (f : Flat o) (κ : Ring G) (l : List (Party G)) :
    Gives o i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Gives.then (Gives.then (gives_key f j _) (.pure _)) (ih.then (.pure _))
theorem gives_send (n : NoCoins o) (s t j) : Gives o i ((Wish.send s t j).real i 0 0) ct₀ True := by
  have e (sv) : Gives o i (kem (.encaps j (o (.inr (.coins sv t i j))))) ct₀ True := by rw [n]; exact gives_encaps _
  exact Gives.less (n := False ∨ False ∨ True) (Gives.bind ((gives_point _).then (gives_point _)) ((gives_more _).bind (e _))) fun _ => .inr (.inr trivial)
theorem gives_wish (f : Flat o) (n : NoCoins o) (x : Wish G) : Gives o i (x.real i 0 0) (wishes o i x) := by
  cases x with
  | old κ x =>
    refine (gives_keys f κ _).then ?_
    have : (fun j => (((peers i x).map (·, (0 : Dig))).lookup j).getD 0) = 0 := funext fun j => by
      cases u : ((peers i x).map (·, (0 : Dig))).lookup j with
      | none => rfl
      | some c => obtain ⟨_, -, e⟩ := List.mem_map.1 (lookup_mem u); cases e; rfl
    rw [this]; exact gives_lift _
  | cts c => exact gives_more _
  | send s t j => exact (gives_send n s t j).less False.elim
  | flow j h rid out => refine (gives_key f j h).then ((gives_point _).then ?_); cases out <;> exact gives_point _
  | wide s th => exact Gives.then ((gives_point _).then (gives_point _)) ((gives_point _).then ((gives_more _).then (.pure _)))
theorem gives_acts (f : Flat o) (n : NoCoins o) (p : Acts G α) : Gives o i (p.via (Wish.real i 0 0)) (eval (wishes o i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish f n x).then (ih _)
/-- A step that shows a ciphertext has made one. -/
theorem gives_step (f : Flat o) (n : NoCoins o) (d : Desk G) (x) :
    Gives o i ((d.step i W x).via (Wish.real i 0 0)) (eval (wishes o i) (d.step i W x)) ((eval (wishes o i) (d.step i W x)).1.cts ≠ []) := by
  have plain' (h : (eval (wishes o i) (d.step i W x)).1.cts = []) := (gives_acts (i := i) f n (d.step i W x)).less (n' := _ ≠ []) fun u => u h
  rcases x with x | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, x⟩
  · cases x <;> exact plain' rfl
  · rw [Desk.step] at plain' ⊢
    split
    swap; · exact (Gives.pure _).less fun u => u rfl
    split_ifs
    swap; · exact (Gives.pure _).less fun u => u rfl
    refine fun b => ⟨(gives_acts f n _ b).1, ?_⟩
    dsimp only
    generalize (mates i t).sort (· ≤ ·) = l
    cases l with
    | nil => exact fun u => (gives_acts f n _ b).2 (u.imp_right fun u => u rfl)
    | cons j l =>
      rw [List.mapM_cons]
      exact fun _ => (((gives_wish f n (.old _ (.nonce s))).bind ((gives_send n s t j).bind (gives_acts f n _))) b).2 (.inr (.inr (.inl trivial)))
  · exact plain' rfl
  · refine plain' ?_
    rw [Desk.step]; split
    swap; · rfl
    rw [eval_bind]; split <;> rfl

/-! ## The game -/
variable (o) in
def ran (p : Prog (Threshold.Move (real stand W)) Threshold.Move.Reply α) (c : Config (real stand W)) : α × Config (real stand W) :=
  eval o (p.serve (Model.static fun c => c.T - 1 : Model (real stand W)).answer c)
def mute : Threshold.Move (layered W) → Bool | .oracle _ | .step .. => true | _ => false
/-- The program calls neither the ideal KEM nor a corruption. -/
def Mute : Net W α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask x k => mute x ∧ ∀ r, Mute (k r)
theorem Mute.bind {p : Net W α} {f : α → Net W β} (h : Mute p) (h' : ∀ a, Mute (f a)) : Mute (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mute_each {n : ℕ} {f : Fin n → Net W α} (h : ∀ i, Mute (f i)) : Mute (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem mute_embed (n) (p : Sealed.Net (formOf W) α) : Mute (p.via (embed W n)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih =>
    refine Mute.bind (p := embed W n x) ?_ ih
    cases x with
    | oracle => exact ⟨rfl, fun _ => trivial⟩
    | step => exact ⟨rfl, fun _ => trivial⟩
    | corrupt => trivial
    | ideal _ x => exact x.elim
theorem mute_tell (i run x) : Mute (tell W i run x) := ⟨rfl, fun _ => trivial⟩
theorem mute_meet (t) : Mute (meet W t) := by
  refine (mute_each fun _ => mute_tell ..).bind fun _ => Mute.bind (mute_each fun _ => ?_) fun _ => (mute_embed _ _).bind fun _ => Mute.bind (mute_each fun _ => ?_) fun _ => trivial
  · exact ⟨rfl, fun _ => trivial⟩
  · exact (mute_tell ..).bind fun _ => trivial
theorem mute_whole (dec key K N N' extra j p r) : Mute (whole W dec key K N N' extra j p r) :=
  Mute.bind (Mute.bind (mute_meet _) fun _ => mute_embed _ _) fun _ => mute_embed _ _
/-- Both games show one log and one state, and a machine that has shown a ciphertext holds one. -/
structure Twin (c : Config (layered W)) (c' : Config (real stand W)) : Prop where
  (clear : Clear c) (log : (RealKem.plain c').log = c.log) (state : (RealKem.plain c').state = c.state)
  made : ∀ i run x y n, .step i run x y n ∈ c.log.events → y.cts ≠ [] → (c'.state i).2.made ≠ []
theorem twin_step (f : Flat o) (n : NoCoins o) {c : Config (layered W)} {c'} (h : Twin c c') (i run x) :
    let y := eval o ((model W).answer (.step i run x) c); let y' := eval o ((Model.static fun c => c.T - 1 : Model (real stand W)).answer (.step i run x) c')
    y'.1 = y.1 ∧ Twin y.2 y'.2 ∧ c.log.events ⊆ y.2.log.events := by
  intro y y'
  have st (t) : c'.log.Started i run t ↔ c.log.Started i run t := by rw [← h.log]; exact RealKem.plain_started.symm
  have cl : ¬ c'.log.Corrupt i := fun u => h.clear.clean i (h.log ▸ RealKem.plain_corrupt.2 u)
  by_cases u : x.isLeft → ∀ t, ¬ c.log.Started i run t
  swap
  · have e : y = (none, c) := by simp only [y]; rw [Model.answer, if_neg fun v => u v.2.2]; rfl
    have e' : y' = (none, c') := by simp only [y']; rw [Model.answer, if_neg fun v => u fun l t => mt (st t).2 (v.2.2 l t)]; rfl
    rw [e, e']; exact ⟨rfl, h, List.Subset.refl _⟩
  obtain ⟨z, pz, e⟩ := answer_step f h.clear u
  have si : (c'.state i).1 = ((0, 0), (c.state i).2) := (congrFun h.state i).trans (by rw [← h.clear.zero i])
  obtain ⟨g₁, g₂⟩ := gives_step (W := W) (i := i) f n (c.state i).2 x (c'.state i).2
  generalize hb : (did o i (((c.state i).2.step i W x).via (Wish.real i 0 0)) (c'.state i).2).2 = b at g₂
  have e' : y' = (some ((stepAt o c i x).1, []), ⟨c'.log.add (.step i run x (stepAt o c i x).1 []), update c'.state i (((0, 0), (stepAt o c i x).2), b), c'.shared⟩) := by
    simp only [y']
    rw [Model.answer, if_pos ⟨cl, trivial, fun l t => mt (st t).1 (u l t)⟩, eval_bind, eval_bind]
    have : eval o (((real stand W).step i run x () (c'.state i)).serve ((real stand W).link c'.log.Corrupt i) c'.shared) =
        ((((stepAt o c i x).1, []), ((0, 0), (stepAt o c i x).2), b), c'.shared) := by
      refine (congrArg _ (RealKem.serve_link ..)).trans ?_
      rw [eval_map, eval_map, si]
      have e₀ : eval o ((((c.state i).2.step i W x).via (Wish.real i 0 0)).serve (Purse.use stand i) (c'.state i).2) = (stepAt o c i x, b) := Prod.ext g₁ hb
      rw [← show (c'.state i).2 = _ from rfl] at e₀
      erw [e₀]
    erw [this]
    dsimp only [eval_pure]; congr!
  rw [show y = _ from e, e']
  refine ⟨rfl, ⟨h.clear.step _ _ _ _ _ pz, ?_, funext fun j => ?_, fun j r x' y₁ l m ne => ?_⟩, List.subset_cons_self ..⟩
  · rw [← h.log]; rfl
  · by_cases v : j = i
    · subst v; simp only [RealKem.plain, update_self]
    · simp only [RealKem.plain, update_of_ne v]; exact congrFun h.state j
  · by_cases v : j = i
    · subst v
      simp only [update_self]
      exact g₂ ((List.mem_cons.1 m).symm.imp (fun m => h.made _ _ _ _ _ m ne) fun m => by cases m; exact ne)
    · simp only [update_of_ne v]
      exact h.made _ _ _ _ _ ((List.mem_cons.1 m).resolve_left fun m => v (by injection m)) ne
theorem twin_ran (f : Flat o) (n : NoCoins o) {p : Net W α} (m : Mute p) {c : Config (layered W)} {c'} (h : Twin c c') :
    (ran o (p.via RealKem.carried) c').1 = (Seen.ran o p c).1 ∧ Twin (Seen.ran o p c).2 (ran o (p.via RealKem.carried) c').2 ∧ c.log.events ⊆ (Seen.ran o p c).2.log.events := by
  induction p generalizing c c' with
  | ret a => exact ⟨rfl, h, List.Subset.refl _⟩
  | draw q k ih => exact ih _ (m _) h
  | ask x k ih =>
    cases x with
    | oracle z => exact ih _ (m.2 _) h
    | step i run x =>
      obtain ⟨e, t, s⟩ := twin_step f n h i run x
      have l : Seen.ran o (.ask (.step i run x) k) c = Seen.ran o (k (eval o ((model W).answer (.step i run x) c)).1) (eval o ((model W).answer (.step i run x) c)).2 := eval_bind ..
      have r : ran o ((Prog.ask (.step i run x) k : Net W α).via RealKem.carried) c' = ran o ((k _).via RealKem.carried) _ := eval_bind ..
      rw [l, r, e]
      exact (ih _ (m.2 _) t).imp_right (And.imp_right (List.Subset.trans s))
    | corrupt => cases m.1
    | ideal => cases m.1
/-- The start with spare keys, hedges and seeds 0. -/
def start (W : Wire G) : Config (real stand W) := ⟨⟨([], ()), []⟩, fun _ => (((0, 0), {}), { seed := 0, pk := publicKeys stand 0 }), publicKeys stand 0⟩
theorem twin_start : Twin ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ (start W) := ⟨clear_start, rfl, rfl, nofun⟩
theorem play_mem (hC : G.corrupt = ∅) (p : Prog (Threshold.Move (real stand W)) Threshold.Move.Reply α) :
    ran o p (start W) ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (real stand W)).play G.corrupt fun _ => p)).support := by
  rw [Model.play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), (start W).state, publicKeys stand 0), ?_, by rw [hC, toList_empty]; exact Sealed.Seen.eval_mem o _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinHelped.Sealed.Keys.Seen.Stand
