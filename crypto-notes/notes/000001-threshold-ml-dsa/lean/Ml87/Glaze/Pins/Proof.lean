import Ml87.Glaze.Pins.Statement
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Norm
import Common.Hops.Game
-- A copy of `Glaze.Pins.Proof` at the constants of ML-DSA-87.
/-! # Networks that pin a game: what they win and what they count -/
noncomputable section
namespace Glaze.Pins
open Common hiding Vec
open Common.Threshold Function Classical
variable {τ : Types} {O Q Q' α β σ σ' : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type} {S : Scheme τ O RO}

/-- Each result of the run meets `P`, with the last state of the host. -/
def Sure (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop := ∀ r ∈ (lawWith h p s).support, P r.1 r.2
section Sure
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {P P' : α → σ → Prop}
theorem Sure.mono (a : Sure h p s P) (i : ∀ a s, P a s → P' a s) : Sure h p s P' := fun r hr => i _ _ (a r hr)
theorem sure_true : Sure h p s fun _ _ => True := fun _ _ => trivial
theorem sure_pure {a : α} : Sure h (pure a) s P ↔ P a s := by simp [Sure]
theorem sure_bind {f : α → Prog Q R β} {P : β → σ → Prop} : Sure h (p >>= f) s P ↔ Sure h p s fun a t => Sure h (f a) t P := by
  simp only [Sure, mem_lawWith_seq]
  exact ⟨fun a x hx r hr => a r ⟨x, hx, hr⟩, fun a r ⟨x, hx, hr⟩ => a x hx r hr⟩
theorem sure_map {f : α → β} {P : β → σ → Prop} : Sure h (f <$> p) s P ↔ Sure h p s fun a t => P (f a) t := by
  simp only [Sure, mem_lawWith_map]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem Sure.bind {f : α → Prog Q R β} {P' : β → σ → Prop} (a : Sure h p s P) (b : ∀ x t, P x t → Sure h (f x) t P') : Sure h (p >>= f) s P' :=
  sure_bind.2 (a.mono b)
theorem sure_sample {l : PMF α} (a : ∀ x ∈ l.support, P x s) : Sure h (sample l) s P := fun r hr => (mem_lawWith_sample.1 hr).2 ▸ a r.1 (mem_lawWith_sample.1 hr).1
theorem sure_call {x : Q} {P : R x → σ → Prop} : Sure h (call x) s P ↔ ∀ r ∈ (h x s).support, P r.1 r.2 := by rw [Sure, lawWith_call]
theorem sure_serve {g : (y : Q') → σ' → PMF (R' y × σ')} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {t : σ'} {P : α × σ → σ' → Prop} :
    Sure g (p.serve k s) t P ↔ Sure (Common.under g k) p (s, t) fun a u => P (a, u.1) u.2 := by
  simp only [Sure, lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sure_under {g : (y : Q') → σ' → PMF (R' y × σ')} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} {t : σ'} {P : R x → σ × σ' → Prop} :
    Sure (Common.under g k) (call x) (s, t) P ↔ Sure g (k x s) t fun a u => P a.1 (a.2, u) := by
  simp only [Sure, lawWith_call, Common.under, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sure_via {p : Prog Q' R' α} {k : (x : Q') → Prog Q R (R' x)} : Sure h (p.via k) s P ↔ Sure (fun x t => lawWith h (k x) t) p s P := by
  rw [Sure, lawWith_via, Sure]
end Sure
/-- A verdict that is fixed on all paths has the chance 1 or 0. -/
theorem pr_sure (E : Env Q R) {p : Prog Q R Prop} {b : Prop} [Decidable b] (h : ∀ s, Sure E.answer p s fun a _ => a ↔ b) : E.Pr p = if b then 1 else 0 := by
  rw [Env.Pr, Env.law_true, (mean_congr _ fun s _ => (mean_congr _ fun r hr => congrArg ind (propext (h s r hr))).trans (mean_const ..)).trans (mean_const ..)]
  split_ifs with c
  · rw [ind_pos c, ENNReal.toReal_one]
  · rw [ind_neg c, ENNReal.toReal_zero]
theorem making_calls {o : Q → Bool} {a : α} {l : List Q} {n : ℕ} (some : ∀ x ∈ l, Nonempty (R x)) : Law.Calls o (making (R := R) a l) n ↔ l.countP o ≤ n := by
  induction l generalizing n with
  | nil => exact ⟨fun _ => n.zero_le, fun _ => trivial⟩
  | cons x l ih =>
    have ih {n} := ih (n := n) fun y m => some y (List.mem_cons_of_mem _ m)
    change ((o x).toNat ≤ n ∧ ∀ _ : R x, Law.Calls o (making (R := R) a l) (n - (o x).toNat)) ↔ _
    rw [List.countP_cons]
    refine ⟨fun c => ?_, fun c => ⟨?_, fun _ => ih.2 ?_⟩⟩
    · have := ih.1 (c.2 (some x List.mem_cons_self).some); have := c.1
      cases e : o x <;> simp [e] at * <;> omega
    all_goals cases e : o x <;> simp [e] at * <;> omega
theorem replies (ν : (z : O) → PMF (RO z)) : (x : Move S) → Nonempty x.Reply
  | .oracle z => ⟨(ν z).support_nonempty.some⟩ | .step .. => ⟨none⟩ | .corrupt _ => ⟨none⟩ | .ideal .. => ⟨none⟩

theorem counts {I : Type} [Nonempty I] {a : α} {l : List Q} {o o' p p' : Q → Bool} {q m} (some : ∀ x ∈ l, Nonempty (R x)) (e : ∀ x, o x = p x ∧ o' x = p' x) :
    (∀ _ : I, Law.Calls o (making (R := R) a l) q ∧ Law.Calls o' (making (R := R) a l) m) ↔ l.countP p ≤ q ∧ l.countP p' ≤ m := by
  rw [forall_const, making_calls some, making_calls some, funext fun x => (e x).1, funext fun x => (e x).2]
/-- The log holds corruptions alone. -/
def Quiet (w : Log S) : Prop := ∀ e ∈ w.events, ∃ j, e = .corrupt j
theorem quiet_start {pub} {C : Finset τ.Id} : Quiet (S := S) ⟨pub, C.toList.map .corrupt⟩ := fun _ m => (List.mem_map.1 m).imp fun _ c => c.2.symm
theorem Quiet.map {τ' O' RO'} {S' : Scheme τ' O' RO'} {w : Log S} (q : Quiet w) {pub} {f : Event S → Event S'} (c : ∀ j, ∃ j', f (.corrupt j) = .corrupt j') : Quiet ⟨pub, w.events.map f⟩ := fun _ m => by
  obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
  obtain ⟨j, rfl⟩ := q e me
  exact c j
theorem Quiet.none {w : Log S} (q : Quiet w) (f : Event S → Option β) (c : ∀ j, f (.corrupt j) = none) : w.events.filterMap f = [] :=
  List.filterMap_eq_nil_iff.2 fun e m => by obtain ⟨j, rfl⟩ := q e m; exact c j

/-! ## The response zero -/
/-- The host keeps the answers of the hash in the table `tab`. -/
def Tabled (h : (x : Q) → σ → PMF (R x × σ)) (hash : Bytes → Prog Q R Out) (tab : σ → Bytes → Option Out) : Prop :=
  ∀ b s, Sure h (hash b) s fun o t => (∀ z v, tab s z = some v → tab t z = some v) ∧ tab t b = some o
theorem tabled_ro {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    Sure (ro ν) (call z) T fun o T' => (∀ y v, T y = some v → T' y = some v) ∧ T' z = some o := sure_call.2 fun r hr => by
  obtain ⟨a, b⟩ := mem_ro _ hr
  refine ⟨fun y v e => ?_, by rw [a, update_self]⟩
  rw [a]; by_cases c : y = z
  · subst c; rw [update_self, b v e]
  · rwa [update_of_ne c]
/-- The table holds the hashes that lead to this signature. -/
def Zero (k : PK) (m : Bytes) (g : Sig) (T : Bytes → Option Out) : Prop := ∃ a b c, T k.encode = some a ∧ T (take 64 a ++ m) = some b ∧
  T (take 64 b ++ w1Encode 0) = some c ∧ g = ⟨take 64 c, 0, fun _ => false⟩
section Zero
variable {h : (x : Q) → σ → PMF (R x × σ)} {hash : Bytes → Prog Q R Out} {tab : σ → Bytes → Option Out} (hh : Tabled h hash tab) {k : PK} {m : Bytes} {s : σ}
include hh
theorem sure_signed : Sure h (zeroSigned hash k m) s fun g t => Zero k m g (tab t) := by
  simp only [zeroSigned, digest, challengeOf, bind_assoc, pure_bind]
  exact (hh _ _).bind fun o₁ _ ⟨_, a₁⟩ => (hh _ _).bind fun o₂ _ ⟨k₂, a₂⟩ => (hh _ _).bind fun o₃ _ ⟨k₃, a₃⟩ =>
    (hh _ _).bind fun _ _ ⟨k₄, _⟩ => sure_pure.2 ⟨o₁, o₂, o₃, k₄ _ _ (k₃ _ _ (k₂ _ _ a₁)), k₄ _ _ (k₃ _ _ a₂), k₄ _ _ a₃, rfl⟩
theorem sure_accepts {g ω} (t : k.t1 = 0) (z : Zero k m g (tab s)) : Sure h (accepts hash ω k m g) s fun ok _ => ok := by
  obtain ⟨a, b, c, a₁, a₂, a₃, rfl⟩ := z
  have w (c : Fin 256 → ℤ) : (fun i => useHint false ((k.A.app 0 - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = (0 : Common.Vec 8 (ZMod 16)) := by
    rw [t, app_zero, show (fun i => (((0 : Common.Vec 8 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 from funext fun _ => by simp, scale_zero, sub_zero]
    exact funext fun _ => (by decide : useHint false 0 = 0)
  simp only [accepts, verify, recompute, digest, bind_assoc, pure_bind, w]
  have read {x o s'} (k : ∀ z v, tab s z = some v → tab s' z = some v) (e : tab s x = some o) :
      Sure h (hash x) s' fun o' s'' => o' = o ∧ ∀ z v, tab s z = some v → tab s'' z = some v := (hh x s').mono fun _ _ c =>
    ⟨Option.some.inj (c.2.symm.trans (c.1 _ _ (k _ _ e))), fun _ _ e => c.1 _ _ (k _ _ e)⟩
  refine (read (fun _ _ => id) a₁).bind fun _ _ c₁ => ?_
  rw [c₁.1]
  refine (read c₁.2 a₂).bind fun _ _ c₂ => ?_
  rw [c₂.1]
  refine (hh _ _).bind fun _ _ c₃ => (read (fun _ _ e => c₃.1 _ _ (c₂.2 _ _ e)) a₃).bind fun _ _ c₄ => ?_
  rw [c₄.1]
  exact sure_pure.2 ⟨⟨by simp [centred_zero, size_zero], rfl⟩, by simp [Common.weight]⟩
end Zero
theorem high_zero : high 0 = 0 := by funext k; simp [high_form, modpm]

/-! ## The probe -/
theorem serve_oracles (M : Model S) (p : Prog O RO α) (g : Config S) :
    (p.via fun z => call (Q := Move S) (R := Move.Reply) (.oracle z)).serve M.answer g = (·, g) <$> p := by
  induction p with
  | ret => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
/-- The log after the two steps of the probe, where `b` says whether the first was served. -/
def Probed (C : Finset τ.Id) (i : τ.Id) (x : S.In) (r : Request τ) (b : Prop) (w : Log S) : Prop := ∃ o n o' n',
  w.events = .step i 0 (.inl (.sign r)) o n :: ((if b then [.step i 1 (.inr x) o' n'] else []) ++ C.toList.map .corrupt)
section Probe
variable {h : (x : O) → σ → PMF (RO x × σ)} {M : Model S} {C : Finset τ.Id} {i : τ.Id} {x : S.In} {r : τ.Pub → Request τ} {m : τ.Msg} {b : Prop}
theorem Probed.corrupt {r w} (p : Probed (S := S) C i x r b w) (j) : w.Corrupt j ↔ j ∈ C := by
  obtain ⟨o, n, o', n', e⟩ := p
  rw [Log.Corrupt, e]; split_ifs <;> simp
theorem Probed.started {r w} (p : Probed (S := S) C i x r b w) (j run t) : w.Started j run t ↔ j = i ∧ run = 0 ∧ t = .sign r := by
  obtain ⟨o, n, o', n', e⟩ := p
  rw [Log.Started, e]; split_ifs <;> simp
theorem Probed.unasked {r w m'} {U : Prop} (_ : Probed (S := S) C i x r b w) (msg : r.msg = m') (u : U ↔ r.msg ≠ if b then m else r.msg) : U ↔ b ∧ m' ≠ m := by
  rw [u, msg]; split_ifs with c <;> simp [c]
/-- The probe runs `last` on this log. -/
theorem sure_probing {last : τ.Pub → τ.Msg → Prog O RO α} {pub state shared s} {P : α × Config S → σ → Prop} (hi : i ∉ C) (signs : ∀ w r, M.allows w i 0 (.inl (.sign r)))
    (first : M.allows ⟨pub, C.toList.map .corrupt⟩ i 1 (.inr x) ↔ b) {st}
    (ends : ∀ g t, g.log.pub = pub → Probed C i x (r pub) b g.log → Sure h (last pub (if b then m else (r pub).msg)) t fun a u => P (a, g) u) :
    Sure h ((probing i x r m last (pub, st)).serve M.answer ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩) s P := by
  have two (g : Config S) (t) (c : Bool) (o' n') (p : g.log.pub = pub) (e : g.log.events = (if b then [.step i 1 (.inr x) o' n'] else []) ++ C.toList.map .corrupt) (cb : c ↔ b) :
      Sure (Common.under h M.answer) (call (Q := Move S) (R := Move.Reply) (.step i 0 (.inl (.sign (r pub)))) >>= fun _ =>
        (last pub (if c then m else (r pub).msg)).via fun z => call (Q := Move S) (R := Move.Reply) (.oracle z)) (g, t) fun a u => P (a, u.1) u.2 := by
    refine sure_bind.2 (sure_under.2 ?_)
    rw [Model.answer, if_pos ⟨by rw [Log.Corrupt, e]; split_ifs <;> simp [hi], signs .., fun _ _ ⟨_, _, d⟩ => by rw [e] at d; split_ifs at d <;> simp at d⟩]
    refine sure_true.bind fun _ _ _ => sure_true.bind fun y _ _ => sure_pure.2 (sure_serve.1 ?_)
    rw [serve_oracles, if_congr cb rfl rfl]
    exact sure_map.2 (ends _ _ p ⟨_, _, o', n', congrArg _ e⟩)
  refine sure_serve.2 (sure_bind.2 (sure_under.2 ?_))
  rw [Model.answer]
  by_cases c : b
  · rw [if_pos ⟨by simp [Log.Corrupt, hi], first.2 c, nofun⟩]
    exact sure_true.bind fun _ _ _ => sure_true.bind fun y _ _ => sure_pure.2 (two _ _ _ y.1.1.1 y.1.1.2 rfl (by simp [Log.add, c]) (by simp [c]))
  · rw [if_neg fun d => c (first.1 d.2.1)]
    refine sure_pure.2 fun a ha => ?_
    obtain ⟨o⟩ : Nonempty S.Out := by
      obtain ⟨k, -⟩ := S.coins.support_nonempty
      obtain ⟨y, -⟩ := (lawWith h ((S.step i 0 (.inr x) k (state i)).serve (S.link (fun _ => True) i) shared) s).support_nonempty
      exact ⟨y.1.1.1.1⟩
    exact two _ _ false o [] rfl (by simp [c]) (by simp [c]) a ha
/-- **The win at level 0**, on each log. -/
theorem win_eq {g : Config S} {f : Forgery τ} (born : S.given g.log.pub f.origin) (all : ∀ i, S.card g.log.pub i ∈ f.origin.com.parties) (fit : M.Fit g.log f.origin) (still : Unmoved g.log) :
    M.unapproved 0 f g = (· ∧ Unasked g.log f.origin f.msg) <$> S.verify g.log.pub f.origin.key f.msg f.sig := by
  simp only [Model.unapproved, Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind]
  refine bind_congr fun ok => congrArg pure (propext ?_)
  have no {h new} : ¬ M.Agreed g.log (strictAt 0) h new := fun ⟨_, _, _, _, _, _, d⟩ => still _ _ _ _ _ d
  refine ⟨fun w => ⟨w.1.1, fun i run r s e c => w.2 _ .first ⟨r, ⟨e, c⟩, _, all i, i, rfl, run, s⟩⟩, fun w => ⟨⟨w.1, .inl born, fun h d => ?_⟩, fun h d t => ?_⟩⟩
  · cases d with
    | first => exact fit
    | next _ a => exact (no a).elim
  · obtain ⟨r, ⟨e, c⟩, _, -, i, -, run, s⟩ := t
    cases d with
    | first => exact w.2 i run r s e c
    | next _ a => exact no a
/-- **The probe at level 0.** It wins exactly if the first step was served and the message is not the approved one. -/
theorem sure_unapproved {sign : τ.Pub → τ.Msg → Prog O RO τ.Sig} {Weak : τ.Pub → Prop} {s} (hi : i ∉ C) (signs : ∀ w r, M.allows w i 0 (.inl (.sign r)))
    (first : ∀ pub, M.allows ⟨pub, C.toList.map .corrupt⟩ i 1 (.inr x) ↔ b) (weak : Sure h S.setup s fun y _ => Weak y.1)
    (wins : ∀ (g : Config S) m t, Weak g.log.pub → (∀ j, g.log.Corrupt j ↔ j ∈ C) → Unmoved g.log →
      Sure h (sign g.log.pub m >>= fun σ => M.unapproved 0 ⟨(r g.log.pub).share, m, σ⟩ g) t fun a _ => a ↔ Unasked g.log (r g.log.pub).share m)
    {m'} (msg : ∀ pub, (r pub).msg = m') :
    Sure h (M.game C (M.unapproved 0) (probing i x r m fun pub m => (⟨(r pub).share, m, ·⟩) <$> sign pub m)) s fun a _ => a ↔ b ∧ m' ≠ m := by
  refine sure_bind.2 (weak.bind fun y t wk => ?_)
  obtain ⟨pub, state, shared⟩ := y
  refine sure_probing hi signs (first pub) fun g u e p => sure_map.2 ?_
  subst e
  refine (sure_bind.1 (wins g _ u wk p.corrupt fun _ _ _ _ _ d => nomatch ((p.started ..).1 d).2.2)).mono fun _ _ w => w.mono fun _ _ w => w.trans ?_
  exact p.unasked (msg _) ⟨fun u => u _ _ _ ((p.started ..).2 ⟨rfl, rfl, rfl⟩) rfl, fun u _ _ _ d _ => by cases ((p.started ..).1 d).2.2; exact u⟩
theorem probing_within {last : τ.Pub → τ.Msg → Prog O RO α} {a} {ok : Move S → Prop} (o : ∀ z, ok (.oracle z)) (s : ∀ i run x, ok (.step i run x)) :
    Within ok (probing i x r m last a) := by
  refine ⟨s .., fun y => ⟨s .., fun _ => ?_⟩⟩
  change Within _ (Prog.via _ _)
  generalize last _ _ = p
  induction p with
  | ret => trivial
  | draw μ k ih => exact ih
  | ask y k ih => exact ⟨o _, ih⟩
end Probe
theorem serve_within {ok : Q → Prop} {p : Prog Q R α} (w : Within ok p) {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, ok x → k x s = k' x s) (s : σ) :
    p.serve k s = p.serve k' s := by
  induction p generalizing s with
  | ret => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext fun b => ih b (w b) s)
  | ask y f ih => exact congrArg₂ (· >>= ·) (e y s w.1) (funext fun r => ih r.1 (w.2 r.1) r.2)
/-- A game in three parts that starts, answers and ends as the common game. -/
theorem play_eq (M : Model S) (C : Finset τ.Id) [∀ i, Decidable (i ∈ C)] (win : Goal S α) (A : Adversary S α) {ok : Move S → Prop} (only : ∀ x, Within ok (A x))
    {k : (x : Move S) → Config S → Prog O RO (x.Reply × Config S)} (e : ∀ x s, ok x → k x s = M.answer x s) :
    (· = true) <$> Hop.play ((fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> S.setup) k
      (fun f g => (decide ·) <$> win f g) A = M.game C win A := by
  simp only [Hop.play, Model.game, Model.play, bind_map_left, map_bind, bind_assoc, Functor.map_map, decide_eq_true_eq, id_map']
  exact bind_congr fun x => by rw [serve_within (only _) e]; congr!

/-! ## Caps -/
section Caps
open Finset
variable {l : List α} {f : α → Option β} {g : β → ℕ} {h : α → ℕ} (le : ∀ e a, f e = some a → g a ≤ h e)
include le
theorem sum_filter_le : ((l.filterMap f).map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.filterMap_cons]
    cases c : f e with
    | none => exact ih.trans (by simp)
    | some a => simpa using add_le_add (le e a c) ih
theorem sum_insert_le [DecidableEq β] (y : β) : ∑ p ∈ insert y (l.filterMap f).toFinset, g p ≤ g y + (l.map h).sum := by
  refine le_trans ?_ (add_le_add_right (sum_filter_le le) _)
  rw [← List.toFinset_cons, ← List.sum_cons, ← List.map_cons]
  generalize y :: l.filterMap f = k
  induction k with
  | nil => simp
  | cons a k ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases c : a ∈ k.toFinset
    · rw [insert_eq_of_mem c]; exact ih.trans (Nat.le_add_left ..)
    · rw [sum_insert c]; exact add_le_add_right ih _
end Caps
theorem card_insert_le [DecidableEq β] {l : List α} {f : α → Option β} {h : α → ℕ} (le : ∀ e a, f e = some a → 1 ≤ h e) (y : β) :
    (insert y (l.filterMap f).toFinset).card ≤ 1 + (l.map h).sum := (Finset.card_eq_sum_ones _).trans_le (sum_insert_le (g := fun _ => 1) le y)
theorem length_filter_le {l : List α} {f : α → Option β} {h : α → ℕ} (le : ∀ e a, f e = some a → 1 ≤ h e) : (l.filterMap f).length ≤ (l.map h).sum :=
  le_trans (by simp) (sum_filter_le (g := fun _ => 1) le)

end Glaze.Pins
