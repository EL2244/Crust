import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.NameHigh
import Rime.Estimates.Repair.Proof.KeyGeneration.NameMove
import Rime.Proof.Functions
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {Z Z' τ : Type} {V : Z → Type} {V' : Z' → Type} (C' : PieceSet G) (ld : Party G)
def mark (s : Box' T) (a j : Party G) (ct : G.W.kem.CT) (v : Dig) : Box' T :=
  { s with sent := update s.sent a (update (s.sent a) j (some (ct, 0, v))) }
def pre (s : Box' T) (a j : Party G) (rest : List Key) : Act T (G.W.kem.CT × List Key) := do
  let m ← starOf s a; let k ← kemOf 5 s (← starOf s j)
  must (a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ rest.length = (sent a j).length)
  let e ← up (cell (.enc a j))
  let y ← seedsOf C' 5 s (sent a j) (fun _ => m) (fill (sent a j) rest)
  pure ((G.W.kem.enc k.1 e).1, y)
abbrev Fin' (G : Setting) (V : Z → Type) := Party G → Party G → Dig → G.W.kem.CT → List Key → Prog Z V (List Key × Dig)
def sendBy (r : Route T V) (fin : Fin' G V) (s : Box' T) (a j : Party G) (v : Dig) (rest : List Key) :
    Prog Z V (Option (Parcel G × Dig) × Box' T) :=
  if s.lost ∨ s.won then pure (none, s) else (pre C' s a j rest).run.via r >>= fun o => o.elim (pure (none, { s with lost := true }))
    fun y => (fun x => (some ((y.1, x.1), x.2), mark s a j y.1 v)) <$> fin a j v y.1 y.2
def hostBy (r : Route T V) (lv : ℕ) (fin : Fin' G V) : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)
  | .send a j v rest, s => sendBy C' r fin s a j v rest
  | x, s => (answer C' ld lv x s).via r
variable {C' ld} {s : Box' T} {lv lv' : ℕ}
theorem hostBy_eq {r : Route T V} {fin : Fin' G V} (x : Op T) (h : ∀ a j v y, x ≠ .send a j v y) :
    hostBy C' ld r lv fin x s = (answer C' ld lv x s).via r := by
  cases x <;> first | rfl | exact (h _ _ _ _ rfl).elim
theorem send_or (x : Op T) : (∀ a j v y, x ≠ .send a j v y) ∨ ∃ a j v y, x = .send a j v y := by
  by_contra h; simp only [not_or, not_forall, not_not, not_exists] at h
  obtain ⟨⟨a, j, v, y, e⟩, h⟩ := h; exact h a j v y e
theorem sendBy_via (r : Route T V) (fin : Fin' G V) (e : (z : Z) → Prog Z' V' (V z)) (a j v y) :
    (sendBy C' r fin s a j v y).via e = sendBy C' (fun z => (r z).via e) (fun a j v c y => (fin a j v c y).via e) s a j v y := by
  unfold sendBy; split; · rfl
  rw [Hop.via_bind, via_via]; congr 1; funext o; cases o with
  | none => rfl
  | some y => exact Hop.via_map ..
theorem hostBy_via (r : Route T V) (fin : Fin' G V) (e : (z : Z) → Prog Z' V' (V z)) (x : Op T) :
    (hostBy C' ld r lv fin x s).via e = hostBy C' ld (fun z => (r z).via e) lv (fun a j v c y => (fin a j v c y).via e) x s := by
  rcases send_or x with h | ⟨a, j, v, y, rfl⟩
  · rw [hostBy_eq x h, hostBy_eq x h, via_via]
  · exact sendBy_via r fin e a j v y
theorem pre_eqv {r r' : Route T V} (hc : ∀ c : Cell G, (c matches .kem _ | .enc .. | .deal ..) → r (.inr c) = r' (.inr c)) (a j rest) :
    Eqv r r' (pre C' s a j rest) (pre C' s a j rest) := by
  have cl {c : Cell G} (k : c matches .kem _ | .enc .. | .deal ..) : Eqv r r' (up (cell c)) (up (cell c)) :=
    eqv_up ((via_call ..).trans ((hc _ k).trans (via_call ..).symm))
  refine eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_bind (eqv_got _) fun _ => eqv_map _ (cl rfl))
    fun _ => eqv_bind (eqv_must _) fun _ => eqv_bind (cl rfl) fun _ => eqv_bind (eqv_mapM _ fun C => ?_) fun _ => rfl
  by_cases hc : C ∈ cover C' <;> simp only [hc, if_true, if_false]
  · exact eqv_bind (eqv_discard (eqv_got _)) fun _ => cl rfl
  · exact eqv_pure _
theorem hostBy_congr {r r' : Route T V} {fin : Fin' G V} (lo : 5 ≤ lv) (hi : lv ≤ 7) (lo' : 5 ≤ lv') (hi' : lv' ≤ 7)
    (hb : ∀ z, r (.inl z) = r' (.inl z)) (hc : ∀ c, Kept c → r (.inr c) = r' (.inr c))
    (x : Op T) :
    hostBy C' ld r lv fin x s = hostBy C' ld r' lv' fin x s := by
  rcases send_or x with h | ⟨a, j, v, y, rfl⟩
  · rw [hostBy_eq x h, hostBy_eq x h]; exact high_via lo hi lo' hi' hb hc x fun _ _ _ _ e => (h _ _ _ _ e).elim
  · show sendBy .. = sendBy ..; unfold sendBy
    rw [show (pre C' s a j y).run.via r = _ from pre_eqv (fun c k => hc c (by cases c <;> first | exact trivial | exact nomatch k)) ..]
theorem pre_ends (a j rest) : Ends' (fun _ => s.sent a j = none) (pre C' s a j rest) := by
  refine ends_bind fun _ => ends_bind fun _ => ends_bind fun _ => ?_
  unfold must; split
  · rename_i h; exact leaves_mono (leaves_true _) fun _ _ _ _ => h.2.1
  · exact ends_fail_bind
theorem on_same [∀ z, Countable (V z)] {Q α γ σ : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (μ : PMF γ) (init : γ → σ)
    {h h' : (x : Q) → σ → Prog Z V (R x × σ)} (l : α → σ → Prog Z V Bool) (e : ∀ g x s, fixed g (h x s) = fixed g (h' x s))
    (B : Unit → Prog Q R α) : (Game.on ν (begin μ init) h l).chance B ≤ (Game.on ν (begin μ init) h' l).chance B :=
  on_le ν (fun _ s t => s = t) (fun _ _ _ k => avg_le_avg fun y _ => k y.1 y.2 y.2 rfl)
    (fun g x s t _ _ r k => by subst r; rw [e]; exact avg_le_avg fun y _ => k y.1 y.2 y.2 rfl) (fun _ _ _ _ r => by subst r; rfl) B
def fin₅ : Fin' G (Below T) := fun a j v ct y => do
  let u ← base (.h (.pad (← cell (.pair a j v (number a) ct)))); let t ← base (.h (.tag (← cell (.pair a j v (number a) ct)) (hide y u)))
  pure (hide y u, t)
def fin₆ : Fin' G V := fun _ _ _ _ y => do
  let u ← sample (unif (Fin G.width → Key)); let t ← sample (unif Dig); pure (hide y u, t)
theorem fixed_bind₂ {α β : Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg _ (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
section
variable {α β : Type} (g : (z : Ora T ⊕ Cell G) → Below T z)
def fixO (p : Act T α) : PMF (Option α) := fixed g p.run
theorem fixO_bind (p : Act T α) (f : α → Act T β) :
    fixO g (p >>= f) = (fixO g p).bind fun o => o.elim (.pure none) fun a => fixO g (f a) := by
  unfold fixO; rw [OptionT.run_bind, Option.elimM, fixed_bind₂]; congr 1; funext o; cases o <;> rfl
theorem fixO_pure (a : α) : fixO g (pure a) = .pure (some a) := rfl
theorem fixO_got (o : Option α) : fixO g (got o) = .pure o := rfl
theorem fixO_map (f : α → β) (p : Act T α) : fixO g (f <$> p) = (fixO g p).bind fun o => .pure (o.map f) := by
  rw [← bind_pure_comp, fixO_bind]; congr 1; funext o; cases o <;> rfl
theorem fixO_ask (z) (k : Below T z → Low T α) : fixO g (up (.ask z k)) = fixO g (up (k (g z))) := rfl
theorem fixO_ret (a : α) : fixO g (up (.ret a)) = .pure (some a) := rfl
theorem fixO_sample (q : PMF α) : fixO g (up (sample q)) = q.bind fun a => .pure (some a) := rfl
theorem fixed_map₂ (f : α → β) (p : Low T α) : fixed g (f <$> p) = (fixed g p).bind fun a => .pure (f a) := fixed_bind₂ g p _
theorem discard_eq' (p : Act T α) : discard p = (fun _ => ()) <$> p := rfl
theorem fixed_leaves {γ : Type} {P : α → Prop} {p : Low T α} (l : Leaves P p) {F F' : α → PMF γ} (e : ∀ a, P a → F a = F' a) :
    (fixed g p).bind F = (fixed g p).bind F' := by
  induction p with
  | ret a => exact (PMF.pure_bind a F).trans ((e a l).trans (PMF.pure_bind a F').symm)
  | draw q k ih => exact (PMF.bind_bind ..).trans ((congrArg _ (funext fun b => ih b (l b))).trans (PMF.bind_bind ..).symm)
  | ask z k ih => exact ih _ (l _)
theorem fix_step {γ : Type} {P : γ → Prop} {r : Act T γ} {f : γ → Act T α} {f' : γ → Act T β} {K : β → PMF (Option α)} (l : Ends' P r)
    (e : ∀ c, P c → fixO g (f c) = (fixO g (f' c)).bind fun o => o.elim (.pure none) K) :
    fixO g (r >>= f) = (fixO g (r >>= f')).bind fun o => o.elim (.pure none) K := by
  rw [fixO_bind, fixO_bind, PMF.bind_bind]
  refine fixed_leaves g l fun o ho => ?_
  cases o with
  | none => exact (PMF.pure_bind none fun o => o.elim (.pure none) K).symm
  | some c => exact e c (ho c rfl)
theorem ends_true {p : Act T α} : Ends' (fun _ => True) p := leaves_mono (leaves_true _) fun _ _ _ _ => trivial
theorem must_ends (c : Prop) : Ends' (fun _ => c) (must c : Act T Unit) := by
  unfold must; split
  · exact ends_pure ‹_›
  · exact ends_fail
theorem starOf_made (a : Party G) : Ends' (fun m => (s.made m).isSome) (starOf s a) := by
  refine ends_bind fun _ => ends_bind fun ms => ?_
  cases h : s.made (ms a) with
  | none => simp only [h]; exact fun _ e => nomatch e
  | some i => exact ends_bind fun _ => ends_pure (by simp [h])
theorem fixO_dealOf {lv m : ℕ} (h3 : 3 ≤ lv) (hm : (s.made m).isSome) (x : Deal G) :
    fixO g (dealOf lv s m x) = .pure (some (g (.inr (.deal m x)))) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hm
  simp only [dealOf, h3, if_true, discard_eq', fixO_bind, fixO_map, fixO_got, hi, PMF.pure_bind, Option.map_some, Option.elim_some,
    cell, call, fixO_ask, fixO_ret]
theorem fixO_seedsOf {lv m : ℕ} (h3 : 3 ≤ lv) (hm : (s.made m).isSome) (rest : PieceSet G → Key) (l : List (PieceSet G)) :
    fixO g (seedsOf C' lv s l (fun _ => m) rest) =
      .pure (some (l.map fun C => if C ∈ cover C' then g (.inr (.deal m (.seed C))) else rest C)) := by
  unfold seedsOf; dsimp only
  induction l with
  | nil => rfl
  | cons C l ih =>
    have hC : fixO g (if C ∈ cover C' then dealOf lv s m (.seed C) else pure (rest C)) =
        .pure (some (if C ∈ cover C' then g (.inr (.deal m (.seed C))) else rest C)) := by
      split_ifs; exacts [fixO_dealOf g h3 hm _, rfl]
    simp only [List.mapM_cons, fixO_bind, hC, PMF.pure_bind, Option.elim_some, ih, fixO_pure, List.map_cons]
theorem send_fixed (lo : 5 ≤ lv) (fin : Fin' G (Below T)) (a j v y)
    (e : ∀ m ct z, (s.made m).isSome → y.length = (sent a j).length →
      z = (sent a j).map (fun C => if C ∈ cover C' then g (.inr (.deal m (.seed C))) else fill (sent a j) y C) →
      fixO g (let s := mark s a j ct v; if 6 ≤ lv then do
          let x ← up (sample (unif (Fin G.width → Key))); pure (((ct, (List.ofFn x).take y.length), ← up (sample (unif Dig))), s)
        else do
          let p ← pairOf lv s a j v (number a)
          let y ← seedsOf C' lv s (sent a j) (fun _ => m) (fill (sent a j) y)
          let x := hide y (← up (base (.h (.pad p)))); pure (((ct, x), ← up (base (.h (.tag p x)))), s)) =
        (fixed g (fin a j v ct z)).bind fun x => .pure (some (((ct, x.1), x.2), mark s a j ct v))) :
    fixed g (answer C' ld lv (.send a j v y) s) = fixed g (sendBy C' call fin s a j v y) := by
  show fixed g (refuse C' ld lv s (.send a j v y)) = _
  unfold refuse sendBy; split; · rfl
  rw [via_self, fixed_map₂, fixed_bind₂]
  have main : fixO g (act C' ld lv s (.send a j v y)) = (fixO g (pre C' s a j y)).bind fun o => o.elim (.pure none) fun w =>
      (fixed g (fin a j v w.1 w.2)).bind fun x => .pure (some (((w.1, x.1), x.2), mark s a j w.1 v)) := by
    have k (m) : kemOf lv s m = kemOf 5 s m := by simp only [kemOf, show 3 ≤ lv by omega, Nat.reduceLeDiff, if_true]
    simp only [act, pre, k, show 3 ≤ lv by omega, show 4 ≤ lv by omega, if_true]
    refine fix_step g (starOf_made a) fun m hm => fix_step g ends_true fun _ _ => fix_step g ends_true fun _ _ =>
      fix_step g (must_ends _) fun _ hc => fix_step g ends_true fun _ _ => (e m _ _ hm hc.2.2.2 rfl).trans ?_
    simp only [fixO_bind, fixO_seedsOf g (show 3 ≤ 5 by decide) hm, fixO_pure, PMF.pure_bind, Option.elim_some]
  show (fixO g _).bind _ = (fixO g _).bind _
  rw [main, PMF.bind_bind]; congr 1; funext o; cases o with
  | none => exact PMF.pure_bind ..
  | some w => simp only [Option.elim_some, PMF.bind_bind, PMF.pure_bind, fixed_map₂]; rfl
theorem send_five (x : Op T) : fixed g (answer C' ld 5 x s) = fixed g (hostBy C' ld call 5 fin₅ x s) := by
  rcases send_or x with h | ⟨a, j, v, y, rfl⟩
  · rw [hostBy_eq x h, via_self]
  refine send_fixed g le_rfl fin₅ a j v y fun m ct z hm _ hz => ?_
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hm
  subst hz
  have hs := fixO_seedsOf g (C' := C') (s := mark s a j ct v) (lv := 5) (by decide) hm (fill (sent a j) y) (sent a j)
  simp only [mark] at hs
  simp only [hs, pairOf, dealOf, mark, hi, update_self, Nat.reduceLeDiff, if_true, if_false, discard_eq', fixO_bind, fixO_map, fixO_got,
    cell, base, call, fixO_ask, fixO_ret, fixO_pure, PMF.pure_bind, apply_ite (fixO g), Option.elim_some, Option.elim_none, Option.map_some, Option.map_none]
  have (z : List Key) : fixed g (fin₅ a j v ct z) = .pure (hide z (g (.inl (.h (.pad (g (.inr (.pair a j v (number a) ct))))))),
    g (.inl (.h (.tag (g (.inr (.pair a j v (number a) ct))) (hide z (g (.inl (.h (.pad (g (.inr (.pair a j v (number a) ct)))))))))))) := rfl
  simp only [PMF.pure_bind, this]
theorem hide_eq (y : List Key) (u : Fin G.width → Key) :
    hide y u = (List.ofFn fun i => xor (y.getD i 0) (u i)).take y.length := by
  refine List.ext_getElem (by simp [hide]) fun i h h' => ?_
  simp only [hide, List.length_zipWith, lt_min_iff] at h
  simp [hide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]
theorem send_six (x : Op T) : fixed g (hostBy C' ld call 6 fin₆ x s) = fixed g (answer C' ld 6 x s) := by
  rcases send_or x with h | ⟨a, j, v, y, rfl⟩
  · rw [hostBy_eq x h, via_self]
  refine (send_fixed g (by decide) fin₆ a j v y fun m ct z _ hy hz => ?_).symm
  have l : z.length = y.length := by subst hz; simp [hy]
  have f6 : fixed g (fin₆ a j v ct z) = (unif (Fin G.width → Key)).bind fun u => (unif Dig).bind fun t => .pure (hide z u, t) := rfl
  simp only [le_refl, if_true, fixO_bind, fixO_sample, fixO_pure, PMF.bind_bind, PMF.pure_bind, Option.elim_some, f6]
  conv_lhs => rw [← unif_map_invol (f := fun (u : Fin G.width → Key) i => xor (z.getD i 0) (u i))
    fun u => funext fun i => xor_invol_left _ _, PMF.bind_map]
  simp only [hide_eq, l]; rfl
end
theorem count_low (c : ∀ x, Countable (T.A x)) (z : Ora T ⊕ Cell G) : Countable (Below T z) := by
  rcases z with (x | _ | x | _) | x
  · cases x with
    | draw _ _ x | dealDraw _ x | mend _ _ x => cases x <;> infer_instance
    | _ => infer_instance
  · infer_instance
  · exact c x
  · infer_instance
  · cases x with
    | seed _ x | draw _ _ x | deal _ x | own _ x | both _ _ x | hid x _ => cases x <;> infer_instance
    | _ => infer_instance
end Rime.Estimates.Repair.Still.Keygen.NP
