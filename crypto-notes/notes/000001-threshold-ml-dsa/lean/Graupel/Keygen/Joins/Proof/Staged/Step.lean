import Graupel.Keygen.Joins.Proof.Shares
import Graupel.Keygen.Joins.Proof.Staged.Over
import Graupel.Proof.IdealKeygen.Seeds
import Graupel.Turns.Keys.Proof.Run
/-! # Forms after key generation: from single stores to the game with stages -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Tamper (Change away Short)
open Tamper.Release (Test Opens)
open IdealKeygen (fill Blind bodies)
open IdealKeygen.Seeding (liftKeys)
open IdealKeygen.Written (keysAt)
open Turns.Keys (terms Dealt Stage staged_live)
open Links.Trim (Calm Near leaves_via leaves_seq leaves_all)
open Whole (honest)
attribute [local irreducible] Short

/-! ## Keys and tests -/
theorem keys_turn (ρ s u : Key) : (keysAt ρ s).via (turn s u) = liftKeys s <$> keysAt ρ u := by
  simp only [keysAt, via_bind, via_call, via_sample, via_pure, turn, _root_.map_bind, map_pure]
  rw [show Equiv.swap s u s = u from Equiv.swap_apply_left ..]; rfl
theorem keys_seeds (ρ u : Key) : Leaves (fun κ => κ.table.ρ = ρ ∧ κ.table.seed = u) (keysAt ρ u) :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
theorem draw_lift (s : Key) (c : IdealKeygen.Choice) (κ : Keys) : c.draw (liftKeys s κ) = (c.draw κ).map (liftKeys s) := by
  simp only [IdealKeygen.Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]; rfl
theorem fill_lift (s : Key) (κ : Keys) : fill 0 (liftKeys s κ).table = IdealKeygen.seeded s (fill 0 κ.table) := (rfl)
theorem carrying_ok (x : RQ) : ringElement (carrying x).ok = x := by
  have back : coefficientElement (coefficients x) = x := by
    have := coefficients.symm_apply_apply x
    rwa [coefficients, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, ← coefficients] at this
  exact (coefficientElement_eq (coefficients x)).symm.trans back
variable {E : Evaluator} {T N : ℕ} {C : Finset Party} {D : Type}
/-- If the named shares give the opening key, the test on the record of shares is the test under this key. -/
theorem Count.test_eq (blind : Blind E) {c : Count} (fit : c.Fits T N C) {d : Naming D} {κ κ₀ κ' : Keys} (ok : κ'.ok = κ.ok)
    (key : ∀ x ∈ (d.formed N C κ).key T N C, x = ringElement κ.ok) (s p) :
    c.test (E := E) T N C (d.formed N C κ) κ₀ (recut N s p) = c.ideal.test κ' p := by
  cases c
  · rfl
  have all : ∀ j ∈ least T N C, (d.formed N C κ j).isSome := fun j m => by rw [Naming.formed, if_pos (mem_filter.1 m).1]; rfl
  obtain ⟨x, e⟩ : ∃ x, (d.formed N C κ).key T N C = some x := ⟨_, if_pos ⟨fit, all⟩⟩
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, -⟩ := rest p.id
  funext a k v
  simp only [Count.test, Count.ideal, Turns.Keys.Count.test, e, Option.mem_def, Option.some.injEq, exists_eq_left', Opens, phase,
    carrying_ok, key x e, ok, recut, inside, va, re]

/-! ## One step of a party -/
variable {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO}
def bare [IsEmpty S.Ask] : (y : O ⊕ S.Ask) → Prog O RO (Two RO S.Ans y) | .inl z => call z | .inr a => isEmptyElim a
def Free (M : Model S) (w : Log S) (i : Party) (run : ℕ) (x : Command (terms Aux Mark) ⊕ S.In) : Prop :=
  ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def after (g : Config S) (i : Party) (run : ℕ) (x : Command (terms Aux Mark) ⊕ S.In) (y : (S.Out × List (Note (terms Aux Mark))) × S.State) : Config S :=
  ⟨g.log.add (.step i run x y.1.1 y.1.2), update g.state i y.2, g.shared⟩
theorem answer_form [IsEmpty S.Ask] (M : Model S) (i run x) (g : Config S) : M.answer (.step i run x) g = if Free M g.log i run x then
    sample S.coins >>= fun c => (fun y => (some y.1, after g i run x y)) <$> (S.step i run x c (g.state i)).via bare else pure (none, g) := by
  refine if_congr Iff.rfl (bind_congr fun c => ?_) rfl
  have e : S.link g.log.Corrupt i = fun y z => (·, z) <$> bare y := by
    funext y z; rcases y with y | a; exacts [rfl, isEmptyElim a]
  show (S.step i run x c (g.state i)).serve _ _ >>= _ = _
  rw [e, serve_still, bind_map_left]
  exact bind_congr fun y => congrArg (fun f => pure (some y.1, (⟨_, f, _⟩ : Config S))) (by congr!)

/-! ## The two runs -/
namespace Form
variable {P : Form E S X Y α} (h : P.Fits T N C) (c : Count) (s : Key) (κ₀ : Keys) (K : Party × Party → Key) (e : h.β)
theorem calm_via {β : Type} {p : Prog O RO β} (q : Calm h.sound.calm p) (u) : p.via (h.sound.τ s u) = p :=
  (Near.via q (h.sound.still s u)).trans (via_self p)
variable (P T N C D) in
abbrev Left := Ideal.Stage D × (P.signing T N C c D).S
variable (S Y) in
abbrev Right := (Stage × Finset Party) × Turns.Keys.Staged (Dealt.Held S Unit Y)
def start : Config S := ⟨⟨κ₀.table, C.toList.map .corrupt⟩, h.first κ₀ K e, P.shared⟩
variable (T N C) in
/-- What party i holds after the change. -/
def full (κ : Keys) (d : Naming D) (i : Party) : Secrets := ⟨i, T, N, d.change.table κ.table, d.handle, d.share C κ i,
  fun j => if j ∈ C then d.keys (min i j, max i j) else K (min i j, max i j)⟩
/-- After the change: parties that have stored agree up to the seed and the cut keys, and the others wait. -/
structure Tied (κ : Keys) (d : Naming D) (U : Finset Party) (f : Formed) (g g' : Config S) (l l' : List Y) : Prop where
  events : g.log.events = g'.log.events
  pub : g'.log.pub = d.change.table κ.table
  live : U.Nonempty → g.log.pub = IdealKeygen.seeded s g'.log.pub ∧ f = d.formed N C (liftKeys s κ)
  shared : g.shared = g'.shared
  done : ∀ i ∈ U, i ∈ honest N C ∧ g.state i = P.lift N s (g'.state i) ∧ h.Inv i (g'.state i)
  wait : ∀ i ∈ honest N C, i ∉ U → g'.state i = P.load (full T N C K κ d i)
  record : (∀ x ∈ (d.formed N C (liftKeys s κ)).key T N C, x = ringElement κ.ok) → l = l'
inductive Rel : Left T N C D P c → Right Y S → Prop
  | choosing : Rel (.choosing (liftKeys s κ₀), (P.signing T N C c D).init) ((.choosing, ∅), some (), none, (κ₀, start h κ₀ K e, ()), [])
  | naming (κ : Keys) (m : κ.table = fill (bodies κ) κ₀.table) : Rel (.naming (liftKeys s κ), (P.signing T N C c D).init)
      ((.changing, ∅), none, none, (κ, P.dealt.filled (bodies κ) (start h κ₀ K e), ()), [])
  | storing (κ d U f sp g g' l l') (no : ¬ sp) (t : Tied h s K κ d U f g g' l l') : Rel (.storing (liftKeys s κ) d U, (U, f, sp), g, l)
      ((.signing, U), none, some (decide (Short (d.change.moved κ))), (d.change.moved κ, g', ()), l')
variable (P) in
abbrev staging := P.dealt.answering .ideal P.model (P.note c.ideal.test)
def leftHost (u : Key) (x : Ideal.Call (P.later T N C c D)) (a : Left T N C D P c) : Prog O RO (x.Ans × Left T N C D P c) :=
  ((unover _ P.oracles x).serve (Ideal.answer T N C (P.signing T N C c D) P.oracles.up K) a).via (h.sound.τ s u)
variable (P T N C) in
def rightHost (u : Key) (x : Ideal.Call (P.later T N C c D)) (b : Right Y S) : Prog O RO (x.Ans × Right Y S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (P.relay T N C c s u x b.1).serve (staging P c) b.2
include h in
theorem serve_ora {β : Type} (p : Prog O RO β) (b) : (ora (S := S) (X := X) p).serve (staging P c) b = (·, b) <$> p := by
  rw [ora, serve_via, ← congrArg ((·, b) <$> ·) (via_self p), ← serve_still]
  have (p : Prog O RO β) : p.serve (fun z t => (call (Sum.inl (Sum.inl (Move.oracle z))) : Moves (S := S) (X := X) _).serve (staging P c) t) b =
      p.serve (fun z t => (·, t) <$> call z) b := by
    refine congrArg (p.serve · b) (funext₂ fun z t => (serve_call ..).trans ((staged_live (.inr rfl)).trans ?_))
    simp only [Dealt.kept, Dealt.plain, Model.answer, Functor.map_map, h.silent, List.nil_append]
  exact this p
theorem left_later (u x σ v) : leftHost (D := D) h c s K u (.later x) (σ, v) =
    (fun r => (r.1, σ, r.2)) <$> ((P.signing T N C c D).answer x v).via (h.sound.τ s u) :=
  (congrArg (Prog.via (h.sound.τ s u)) (serve_call ..)).trans (via_map ..)
theorem left_no (u σ) {i run x U f g l} (m : i ∉ U) : leftHost (D := D) h c s K u (.later (.inl (i, run, x))) (σ, (U, f), g, l) =
    pure (none, σ, (U, f), g, l) := (left_later ..).trans (congrArg (_ <$> Prog.via _ ·) (if_neg m))
theorem left_yes (u σ) {i run x U f sp g l} (m : i ∈ U) : leftHost (D := D) h c s K u (.later (.inl (i, run, x))) (σ, (U, f, sp), g, l) =
    (fun r => (r.1, σ, (U, f, sp), r.2, P.note (c.test T N C f) (carrying 0) g (.step i run x) r.1 ++ l)) <$>
      (P.model.answer (.step i run x) g).via (h.sound.τ s u) :=
  (left_later ..).trans ((congrArg (_ <$> Prog.via _ ·) (if_pos m)).trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..)))
theorem right_no (u k b) {i run x U} (m : i ∉ U) : rightHost T N C P c s u (D := D) (.later (.inl (i, run, x))) ((k, U), b) =
    pure (none, (k, U), b) := congrArg (fun p => _ <$> Prog.serve (staging P c) (_ <$> p) b) (if_neg m)
theorem right_yes (u b κ g l) {i run x U} (m : i ∈ U) : rightHost T N C P c s u (D := D) (.later (.inl (i, run, x)))
    ((.signing, U), none, some b, (κ, g, ()), l) = (fun r => (r.1, (.signing, U), none, some b, (κ, r.2, ()),
      P.note c.ideal.test κ g (.step i run x) r.1 ++ l)) <$> P.model.answer (.step i run x) g :=
  (congrArg (fun p => _ <$> Prog.serve (staging P c) (_ <$> p) _) (if_pos m)).trans ((congrArg _ ((serve_map ..).trans (congrArg _
    ((serve_call ..).trans (staged_live (.inl ⟨rfl, rfl⟩)))))).trans (by simp only [Dealt.kept, Dealt.plain, Functor.map_map]; rfl))
theorem step_below (u) {i run x} {g g' : Config S} (hi : i.val < N) (log : g.log = reseed s g'.log) (st : g.state i = P.lift N s (g'.state i))
    (inv : h.Inv i (g'.state i)) {ψ ψ' : Option (S.Out × List (Note (terms Aux Mark))) × Config S → Prog O RO Prop}
    (no : (ψ (none, g)).Below (ψ' (none, g'))) (yes : ∀ y, h.Inv i y.2 →
      (ψ (some y.1, after g i run x (y.1, P.lift N s y.2))).Below (ψ' (some y.1, after g' i run x y))) :
    ((P.model.answer (.step i run x) g).via (h.sound.τ s u) >>= ψ).Below (P.model.answer (.step i run x) g' >>= ψ') := by
  have := h.noAsk
  have free : Free P.model g.log i run x ↔ Free P.model g'.log i run x := by
    rw [log]; exact and_congr Iff.rfl (and_congr (h.allows ..) Iff.rfl)
  rw [answer_form, answer_form]
  by_cases ok : Free P.model g'.log i run x
  swap; · rw [if_neg ok, if_neg (mt free.1 ok)]; exact no
  rw [if_pos ok, if_pos (free.2 ok), via_bind, via_sample, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine .right _ fun k => ?_
  obtain ⟨lift, keep, calm⟩ := h.step i run x k _ hi inv
  have quiet : ((S.step i run x k (g'.state i)).via bare).via (h.sound.τ s u) = (S.step i run x k (g'.state i)).via bare := by
    rw [via_via]
    refine Near.via calm ?_
    rintro (z | a) q
    exacts [(via_call ..).trans (h.sound.still s u z q), isEmptyElim a]
  rw [st, lift, via_map, via_map, via_map, quiet, Functor.map_map, bind_map_left, bind_map_left]
  exact below_leaves (leaves_via keep _) yes
variable {h c s κ₀ K e}
theorem Tied.log {κ} {d : Naming D} {U f g g' l l'} (t : Tied h s K κ d U f g g' l l') (n : U.Nonempty) : g.log = reseed s g'.log := by
  obtain ⟨⟨_, _⟩, _⟩ := g
  cases t.events; cases (t.live n).1; rfl
theorem along (blind : Blind E) (fit : c.Fits T N C) (u : Key) :
    Along (leftHost (D := D) h c s K u) (rightHost T N C P c s u) (Rel h c s κ₀ K e) := by
  intro x a b φ φ' r next
  have still {v} (l : leftHost h c s K u x a = pure (v, a)) (l' : rightHost T N C P c s u x b = pure (v, b)) :
      (leftHost h c s K u x a >>= φ).Below (rightHost T N C P c s u x b >>= φ') := by rw [l, l']; exact next v a b r
  have same {p : Prog O RO x.Ans} (l : leftHost h c s K u x a = (·, a) <$> p) (l' : rightHost T N C P c s u x b = (·, b) <$> p) :
      (leftHost h c s K u x a >>= φ).Below (rightHost T N C P c s u x b >>= φ') := by
    rw [l, l', bind_map_left, bind_map_left]; exact .right _ fun v => next v a b r
  rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i
  · cases r with
    | choosing | naming => exact still (left_no h c s K u _ (notMem_empty _)) (right_no c s u _ _ (notMem_empty _))
    | storing κ d U f sp g g' l l' no t =>
      by_cases m : i ∈ U
      swap; · exact still (left_no h c s K u _ m) (right_no c s u _ _ m)
      obtain ⟨hi, st, inv⟩ := t.done i m
      have log := t.log ⟨i, m⟩
      have noted (y) (k : ∀ x ∈ (d.formed N C (liftKeys s κ)).key T N C, x = ringElement κ.ok) :
          P.note (c.test T N C f) (carrying 0) g (.step i run x) y ++ l =
            P.note c.ideal.test (d.change.moved κ) g' (.step i run x) y ++ l' := by
        rw [t.record k, h.note _ c.ideal.test _ (d.change.moved κ) s g g' i run x y ?_ log st]
        rw [(t.live ⟨i, m⟩).2]
        exact Count.test_eq blind fit (κ := liftKeys s κ) (κ' := d.change.moved κ) rfl k s
      rw [left_yes h c s K u _ m, right_yes c s u _ _ _ _ m]
      refine below_of (.of_eq (bind_map_left ..)) (.of_eq (bind_map_left ..)) (step_below h s u (mem_filter.1 hi).2.1 log st inv
        (next _ _ _ (.storing _ _ _ _ _ _ _ _ _ no { t with record := noted none })) fun y q => next _ _ _ (.storing _ _ _ _ _ _ _ _ _ no
        ⟨congrArg (List.cons _) t.events, t.pub, t.live, t.shared, fun j n => ?_, fun j hj n => ?_, noted _⟩))
      · rcases eq_or_ne j i with rfl | ne
        · exact ⟨hi, by simp [after], by simpa [after] using q⟩
        · simpa [after, ne] using t.done j n
      · exact (update_of_ne (fun q : j = i => n (q ▸ m)) ..).trans (t.wait j hj n)
  · refine same (p := P.oracles.down z) ?_ ?_
    · obtain ⟨σ, v⟩ := a
      exact (left_later ..).trans ((congrArg _ ((via_map ..).trans (congrArg _ (h.sound.down ..)))).trans (Functor.map_map ..))
    · exact (congrArg _ ((serve_map ..).trans (congrArg _ (serve_ora h ..)))).trans ((Functor.map_map ..).trans (Functor.map_map ..))
  · refine same (p := (turn s u z).via P.oracles.up) ?_ ?_
    · simp only [leftHost, unover, serve_call, Ideal.answer, via_map, h.sound.up]
    · simp only [rightHost, relay, serve_map, serve_ora h, Functor.map_map]
  · cases r with
    | choosing =>
      refine below_of (p' := sample (ch.draw κ₀) >>= fun κ => φ (some (bodies κ), .naming (liftKeys s κ), (P.signing T N C c D).init))
        (.trans (.of_eq ?_) (Prog.Same.sample_map _ (liftKeys s) fun κ => φ (some (bodies κ), .naming κ, (P.signing T N C c D).init))) (.refl _) (below_draw _ fun κ m => next _ _ _ (.naming κ ?_))
      · rw [← draw_lift]; rfl
      · obtain ⟨b, Γ, w, -, rfl⟩ := IdealKeygen.of_draw m; rfl
    | naming | storing => exact still (v := none) rfl rfl
  · cases r with
    | choosing | storing => exact still (v := ()) rfl rfl
    | naming κ m =>
      have l₂ : rightHost T N C P c s u (D := D) (.name d) ((.changing, ∅), none, none, (κ, P.dealt.filled (bodies κ) (start h κ₀ K e), ()), []) =
          pure ((), (.signing, ∅), none, some (decide (Short (d.change.moved κ))), (d.change.moved κ,
            P.dealt.changed (P.change d.change) κ (P.dealt.filled (bodies κ) (start h κ₀ K e)), ()), []) := by
        rw [← congrArg (fun y => Change.moved y κ) (h.base d.change)]; rfl
      rw [l₂]
      refine next () _ _ (.storing κ d ∅ _ _ _ _ _ _ not_false ⟨rfl, ?_, fun n => absurd n not_nonempty_empty, rfl, fun _ n => absurd n (notMem_empty _),
        fun i hi _ => ?_, fun _ => rfl⟩)
      · rw [m]; exact congrArg (Change.table · _) (h.base _)
      · refine (h.change κ₀ K e _ κ d.change d.handle i (mem_filter.1 hi).2.2 rfl rfl).trans ?_
        rw [← m]; rfl
  · cases r with
    | choosing | naming => exact still (v := ()) rfl rfl
    | storing κ d U f sp g g' l l' no t =>
      by_cases m : i ∈ honest N C ∧ i ∉ U
      swap
      · refine still (v := ()) ?_ ?_
        · simp only [leftHost, unover, serve_call, Ideal.answer, if_neg m, via_pure]
        · have : (if i ∈ honest N C then insert i U else U) = U := by
            split_ifs with q
            exacts [insert_eq_of_mem (not_not.1 fun n => m ⟨q, n⟩), rfl]
          simp only [rightHost, relay, this, serve_pure, map_pure]
      simp only [leftHost, rightHost, unover, relay, serve_call, Ideal.answer, if_pos m, if_pos m.1, via_pure, serve_pure, map_pure, pure_bind]
      have tab : (d.stored T N C (liftKeys s κ) K i).secrets.table = IdealKeygen.seeded s g'.log.pub := by rw [t.pub]; rfl
      refine next () _ _ (.storing κ d _ _ _ _ _ _ _ (not_or.2 ⟨no, fun q => q.2 (tab.trans (t.live q.1).1.symm)⟩)
        ⟨t.events, t.pub, fun _ => ⟨tab, rfl⟩, t.shared, fun j n => ?_, fun j hj n => t.wait j hj fun q => n (mem_insert_of_mem q), t.record⟩)
      rcases eq_or_ne j i with rfl | ne
      · rw [t.wait j m.1 m.2, h.load]
        exact ⟨m.1, update_self .., h.fresh (full T N C K κ d j) rfl⟩
      · have := t.done j ((mem_insert.1 n).resolve_left ne)
        exact ⟨this.1, (update_of_ne ne ..).trans this.2.1, this.2.2⟩
theorem last_below (u : Key) (v : α) {a : Left T N C D P c} {b : Right Y S} (r : Rel h c s κ₀ K e a b) :
    (((a.1.Passes T N C ∧ ·) <$> (P.signing T N C c D).last v a.2).via (h.sound.τ s u)).Below (Dealt.verdict P.win (P.out v) b.2) := by
  rw [via_map]
  cases r with
  | choosing | naming => exact below_false (fun _ q => q.1) _
  | storing κ d U f sp g g' l l' no t =>
    by_cases ok : Ideal.Stage.Passes T N C (.storing (liftKeys s κ) d U)
    swap; · exact below_false (fun _ q => ok q.1) _
    have short : Short (d.change.moved κ) := (show Short (d.change.moved (liftKeys s κ)) = Short (d.change.moved κ) by unfold Short; rfl) ▸ ok.2.1
    simp only [signing, via_map, Functor.map_map, calm_via h s (h.quiet ..), Dealt.verdict, t.record ok.key,
      h.win l' _ s g g' (t.log ok.1)]
    exact .map _ fun w q => ⟨by simp [short], q.2.resolve_left no⟩
theorem run_below (blind : Blind E) (fit : c.Fits T N C) (u : Key) (p : Prog (Ideal.Call (P.later T N C c D)) (Ideal.Call.Ans _) α) :
    let F := P.signing T N C c D
    ((p.serve (fun x a => (unover F P.oracles x).serve (Ideal.answer T N C F P.oracles.up K) a) (.choosing (liftKeys s κ₀), F.init)).via
        (h.sound.τ s u) >>= fun r => ((r.2.1.Passes T N C ∧ ·) <$> F.last r.1 r.2.2).via (h.sound.τ s u)).Below
      (p.serve (rightHost T N C P c s u) ((.choosing, ∅), some (), none, (κ₀, start h κ₀ K e, ()), []) >>= fun r =>
        Dealt.verdict P.win (P.out r.1) r.2.2) := by
  intro F
  erw [via_serve]
  exact (along blind fit u).serve p .choosing fun v _ _ r => last_below u v r
variable (h c)
include h
theorem chance_le (blind : Blind E) (fit : c.Fits T N C) (B : Ideal.Adversary (P.later T N C c D)) :
    Ideal.chance T N C _ B ≤ P.chance C c (P.staged B) := by
  let F := P.signing T N C c D
  let rest (κ : Keys) : Prog O RO Prop := sample (unif (Party × Party → Key)) >>= fun K =>
    (B (fill 0 κ.table)).serve (fun x a => (unover F P.oracles x).serve (Ideal.answer T N C F P.oracles.up K) a) (.choosing κ, F.init) >>=
      fun r => (r.2.1.Passes T N C ∧ ·) <$> F.last r.1 r.2.2
  let rest' (κ : Keys) : Prog O RO Prop := sample (unif (Party × Party → Key)) >>= fun K => sample h.μ >>= fun e =>
    let s := spread κ.table.ρ κ.table.seed
    (B (IdealKeygen.seeded s (fill 0 κ.table))).serve (rightHost T N C P c s κ.table.seed) ((.choosing, ∅), some (), none, (κ, start h κ K e, ()), []) >>=
      fun r => Dealt.verdict P.win (P.out r.1) r.2.2
  have left : (Ideal.game T N C F P.oracles.up seeds (Ideal.Adversary.unover B)).Same
      (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => (keysAt ρ (spread ρ u)).via P.oracles.up >>= rest) := by
    refine .trans (.of_eq ?_) (.right (sample (unif Key)) fun ρ => Prog.Same.sample_map _ (spread ρ) fun s => (keysAt ρ s).via P.oracles.up >>= rest)
    rw [Ideal.game, Ideal.play, show IdealKeygen.tiedKeys seeds = sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= keysAt ρ from rfl]
    simp only [via_bind, via_sample, LawfulMonad.bind_assoc, Ideal.Adversary.unover, rest, seeds]
    iterate 4 refine bind_congr fun _ => ?_
    exact congrArg (· >>= _) (serve_via ..)
  have right : (Hop.play (P.dealt.begun C call ()) (staging P c) (Dealt.verdict P.win) (P.staged B)).Same
      (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => (keysAt ρ u).via P.oracles.up >>= rest') := by
    simp only [Hop.play, Dealt.begun, Dealt.opening, via_self, bind_map_left]
    refine (h.deal.left _).trans (.of_eq ?_)
    rw [show keyGen = sample (unif Key) >>= fun ρ => sample (unif Key) >>= keysAt ρ from rfl]
    simp only [via_bind, via_sample, LawfulMonad.bind_assoc, pure_bind, rest', staged, serve_map, serve_serve_pair, bind_map_left]
    rfl
  refine (h.sound.chance T N C B).trans_le (le_of_le_of_eq ?_ (Dealt.chance_eq ..).symm)
  rw [left.pr, right.pr]
  refine pr_draw_le _ _ fun ρ => pr_draw_le _ _ fun u => ?_
  rw [← h.sound.turned (spread ρ u) u, via_bind, via_via, funext (h.sound.up _ u), ← via_via, keys_turn, via_map, bind_map_left]
  refine Prog.Below.pr (below_leaves (leaves_via (keys_seeds ρ u) _) ?_) _
  rintro κ ⟨rfl, rfl⟩
  simp only [rest, rest', via_bind, via_sample]
  refine .right _ fun K => below_of (Prog.Same.sample_const h.μ _).symm (.refl _) (.right _ fun e => ?_)
  rw [fill_lift]
  exact run_below (h := h) (s := spread κ.table.ρ κ.table.seed) (κ₀ := κ) (K := K) (e := e) blind fit κ.table.seed _
theorem counted {B : Ideal.Adversary (P.later T N C c D)} {qH M} (b : Ideal.Counted B qH M) : Turns.Keys.Bounded .ideal (P.staged B) qH M := by
  have one {β : Type} {p : Prog O RO β} (q : Law.Calls (fun _ => true) p 1) :
      Law.Calls (Turns.Keys.isOracle .ideal) (ora (S := S) (X := X) p) 1 ∧ Law.Calls (!Turns.Keys.isOracle .ideal ·) (ora (S := S) (X := X) p) 0 :=
    ⟨Hop.calls_via (k := 1) q fun _ => Hop.calls_call _ le_rfl, Hop.calls_via (k := 0) q fun _ => Hop.calls_call _ le_rfl⟩
  have up (s u z) : Law.Calls (fun _ => true) ((turn s u z).via P.oracles.up) 1 := Hop.calls_via (k := 1) (calls_turn s u z) h.sound.calls_up
  refine fun y => ⟨Law.calls_map.2 (one_mul qH ▸ OnRequest.calls_serve (k := 1) ?_ (b _).1 _),
    Law.calls_map.2 (one_mul M ▸ OnRequest.calls_serve (k := 1) ?_ (b _).2 _)⟩
  all_goals
    rintro ((⟨i, run, x⟩ | z) | z | ch | d | i) ⟨k, l⟩
    · refine Law.calls_map.2 ?_
      by_cases m : i ∈ l
      · exact (congrArg (Law.Calls _ · _) (if_pos m)).mpr ⟨le_rfl, fun _ => trivial⟩
      · exact (congrArg (Law.Calls _ · _) (if_neg m)).mpr trivial
    · first | exact Law.calls_map.2 (one (h.sound.calls_down z)).1 | exact Law.calls_map.2 (one (h.sound.calls_down z)).2
    · first | exact Law.calls_map.2 (one (up ..)).1 | exact Law.calls_map.2 (one (up ..)).2
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases k <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    · cases k <;> trivial
/-- **The step to the game with stages**, for each form that fits. -/
theorem Fits.staged (blind : Blind E) (fit : c.Fits T N C) : P.Staged T N C c := fun _ B => ⟨chance_le h c blind fit B, fun _ _ => counted h c⟩
omit h in
/-- A bound on the game with stages carries over to all rounds of key generation. -/
theorem secure_of (carries : Links.Joins.Own.Carries) (step : P.Staged T N C c) {b : Turns.Keys.Player .ideal S X α → ℕ → ℕ → ℝ}
    (le : Program.Sized T N C → ∀ D (B : Ideal.Adversary (P.later T N C c D)) qH M, Turns.Keys.Bounded .ideal (P.staged B) qH M →
      P.chance C c (P.staged B) ≤ b (P.staged B) qH M) : P.Secure T N C c b := fun R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ sized =>
  carries T N C R J loads α _ _ (fun B qH M w => (step _ B).1.trans (le sized _ B qH M ((step _ B).2 qH M w)))
    Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ sized
omit h in
theorem leaves_staged {p : α → Prop} (out : ∀ a, p (P.out a)) (B : Ideal.Adversary (P.later T N C c D)) (y) : Leaves p (P.staged B y) :=
  leaves_seq (leaves_all _) fun _ _ => out _
end Form
end Graupel.Keygen.Joins
