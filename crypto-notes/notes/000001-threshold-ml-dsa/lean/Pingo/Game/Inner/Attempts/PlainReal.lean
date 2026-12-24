import Pingo.Game.Inner.Attempts.PlainSwap
import JointTest.Proof.Routing

/-! # Pingo: one call of the game on attempts in the plain form -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Pingo.Game (Fips fipsRo)
variable {T : Test} (κ : T.Known) (k : Key)

/-- The draws of the game itself. -/
def own : T.Drawer := fun A i tw => (T.draw κ k A i tw).map fun d => (fun c => (T.score κ k A i d.1 c).map (·.1), d.2)
/-- An attempt, read in the plain form. -/
def Slot.flat (z : T.Slot) : T.Clean where
  toSeen := z.toSeen
  nonce j := (z.drawn j).elim 0 (·.2.2)
  law j := (z.drawn j).elim (fun _ => pure 0) fun d c => (T.score κ k z.team j d.2.1 c).map (·.1)
  score j := (z.scores j).elim 0 (·.1)
variable {κ k}
theorem flat_opened (z : T.Slot) (i tw d) : (z.opened k.1.2 i tw d).flat κ k =
    (z.flat κ k).opened k.1.2 i (fun c => (T.score κ k z.team i d.1 c).map (·.1), d.2) := by
  simp only [Slot.flat, Slot.opened, Clean.opened]
  congr 1 <;> funext j <;> by_cases e : j = i <;> simp [e]
theorem flat_scores (f : T.Member → Option (ℤ × Bool)) (i n) :
    (fun j => (update f i (some n) j).elim 0 (·.1)) = update (fun j => (f j).elim 0 (·.1)) i n.1 := by
  funext j; by_cases e : j = i <;> simp [e]
theorem mapM_ofFn {Q α β : Type} {R : Q → Type} {n : ℕ} (f : Fin n → α) (g : α → Prog Q R β) :
    (List.ofFn f).mapM g = List.ofFn <$> each n fun j => g (f j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.mapM_cons, ih, each_succ, map_bind, map_pure, bind_map_left, Fin.cons_zero, Fin.cons_succ]
theorem serve_each {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α} (e : ∀ j, (f j).serve h s = (·, s) <$> g j) :
    (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, ih fun j => e j.succ, bind_map_left, map_bind, map_pure, serve_pure]
theorem serve_challenges {S : Type} (C : Caps) (pk : PK) (y : Fin 64 → Out) (l : List Bytes) :
    (challenges (fun ct => call (R := Ask.Ans) (Ask.ball (S := S) ct)) y).serve (answerAll C pk) l =
      (·, l) <$> challenges (fun ct => call (List.ofFn ct)) y :=
  serve_each fun j => by simp only [serve_map, serve_call, answerAll, Functor.map_map]
theorem opened_values (f : Fin 64 → High) (y : Fin 64 → Out) :
    (fun j : Fin 64 => ((List.ofFn fun i => (f i, y i))[j.val]?.map (·.2)).getD 0) = y := by
  funext j; rw [List.getElem?_ofFn, dif_pos j.2]; rfl

/-- One allowed call. -/
theorem act_eq {Q : ℕ} {x : T.Act} {z : T.Slot} (good : ∀ i, z.images i ≠ none → z.drawn i ≠ none) (ok : z.Allows x)
    {l : List Bytes} (cap : x.msgs ≠ [] → l.length < Q) (t : Fips) (G : x.Reply → T.Clean → List Bytes → Fips → ℝ≥0∞) :
    mean (lawWith fipsRo ((T.act κ k x z).serve (answerAll ⟨Q, 64, 0⟩ k.pub.pk) l) t) (fun r => G r.1.1.1 (r.1.1.2.flat κ k) r.1.2 r.2) =
      mean (lawWith fipsRo (T.cleanAct k (own κ k) x (z.flat κ k)) t) fun r => G r.1.1 r.1.2 (x.msgs ++ l) r.2 := by
  cases x with
  | start => exact ok.elim
  | toss e => simp only [act, cleanAct, serve_seq, serve_sample, bind_map_left, serve_pure, mean_lawWith_sample_seq, mean_lawWith_map,
      mean_lawWith_pure, mean_lawWith_sample]; rfl
  | draw i tw =>
    simp only [act, cleanAct, serve_seq, serve_sample, bind_map_left, serve_pure, mean_lawWith_sample_seq, mean_lawWith_map,
      mean_lawWith_pure, mean_lawWith_sample, own, mean_map, flat_opened]; rfl
  | release => simp only [act, cleanAct, serve_pure, mean_lawWith_pure]; rfl
  | score i c =>
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 (good i ok.1)
    have law : (z.flat κ k).law i c = (T.score κ k z.team i d.2.1 c).map (·.1) := by simp only [Slot.flat, e, Option.elim_some]
    simp only [act, cleanAct, e, law, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, mean_map]
    refine mean_congr _ fun n _ => ?_
    by_cases o : z.Others i (z.scored · ≠ none)
    · have o' : ((z.flat κ k).Others i ((z.flat κ k).scored · ≠ none)) = True := eq_true o
      simp only [o', o, if_true, serve_seq, serve_sample, bind_map_left, serve_pure, mean_lawWith_sample_seq, mean_lawWith_map,
        mean_lawWith_pure, mean_lawWith_sample, Slot.flat, flat_scores]
      rfl
    · have o' : ((z.flat κ k).Others i ((z.flat κ k).scored · ≠ none)) = False := eq_false o
      simp only [o', o, if_false, serve_pure, mean_lawWith_pure, Slot.flat, flat_scores]
      rfl
  | last i tw msg shift =>
    have take (f : Fin 64 → High) : (List.ofFn f).take 64 = List.ofFn f := List.take_of_length_le (by simp)
    simp only [act, serve_seq, serve_call, answerAll, if_pos (cap (List.cons_ne_nil _ _)), bind_assoc, pure_bind, mean_lawWith_seq,
      mean_lawWith_sample, mean_map, take, mapM_ofFn, each_map, mean_lawWith_map, serve_challenges, opened_values, serve_pure,
      mean_lawWith_pure]
    rw [mean_comm]
    simp only [cleanAct, Pingo.steer, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_sample, mean_map, own, mean_lawWith_pure,
      Option.map_map]
    refine mean_congr _ fun d _ => mean_congr _ fun u _ => mean_congr _ fun v _ => mean_congr _ fun w _ => ?_
    exact congrArg (fun y : T.Clean => G (some (image k.1.2 d.2)) { y with closed := (some (Option.map w.1
      (T.rules.pick k.pub (cells (image k.1.2 d.2) + shift) w.1), z.Others i (z.images · ≠ none))) } (msg :: l) w.2) (flat_opened z i tw d)
/-- A signer that has shown its image has drawn. -/
theorem good_act {τ : Type} {h : (y : Ask (T.Latent × Pair)) → τ → PMF (y.Ans × τ)} {x : T.Act} {z : T.Slot} {t : τ} {r}
    (hr : r ∈ (lawWith h (T.act κ k x z) t).support) (good : ∀ i, z.images i ≠ none → z.drawn i ≠ none) :
    ∀ i, r.1.2.images i ≠ none → r.1.2.drawn i ≠ none := by
  have op (i tw d) : ∀ j, (z.opened k.1.2 i tw d).images j ≠ none → (z.opened k.1.2 i tw d).drawn j ≠ none := fun j => by
    by_cases e : j = i
    · simp [Slot.opened, e]
    · simpa only [Slot.opened, update_of_ne e] using good j
  cases x with
  | start | release => obtain rfl := mem_lawWith_pure.1 hr; exact good
  | toss => obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr; obtain rfl := mem_lawWith_pure.1 hr; exact good
  | draw => obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr; obtain rfl := mem_lawWith_pure.1 hr; exact op _ _ _
  | last =>
    obtain ⟨⟨_ | ⟨o, d⟩, _⟩, -, hr⟩ := mem_lawWith_seq.1 hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact good
    · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr; obtain rfl := mem_lawWith_pure.1 hr; exact op _ _ _
  | score i c =>
    rw [act] at hr
    split at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact good
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr; obtain rfl := mem_lawWith_pure.1 hr; exact good
    · obtain rfl := mem_lawWith_pure.1 hr; exact good
end JointTest.Test
