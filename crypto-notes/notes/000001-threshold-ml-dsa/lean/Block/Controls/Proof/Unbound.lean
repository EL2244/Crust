import Block.Controls.Statement.Unbound
import Block.Controls.Proof.Steals
/-! # Without the binding of the message the relay forges -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit row)
open IdealSigner (Oracle)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m] {R : Resource} {msg asked : Bytes} {α : Type}

/-! ## The two games go in step -/
variable (msg asked) in
def retold (c : Config (upon caps R)) : Config (unbound R msg) :=
  ⟨⟨c.log.pub, c.log.events.map fun | .step i n x o l => .step i n (reworded asked x) o l | .corrupt i => .corrupt i⟩, c.state, c.shared⟩
variable {c : Config (upon caps R)}
theorem retold_corrupt : (retold msg asked c).log.Corrupt = c.log.Corrupt := funext fun i => propext (by
  simp only [Log.Corrupt, retold, List.mem_map]
  exact ⟨fun ⟨e, h, x⟩ => by cases e <;> cases x; exact h, fun h => ⟨_, h, rfl⟩⟩)
theorem retold_started {i n t} : (retold msg asked c).log.Started i n t ↔ ∃ t', c.log.Started i n t' ∧ reworded asked (.inl t') = .inl t := by
  simp only [Log.Started, retold, List.mem_map]
  constructor
  · rintro ⟨o, l, ⟨_, _, x, _, _⟩ | _, h, e⟩
    · obtain ⟨rfl, rfl, e', rfl, rfl⟩ := Event.step.inj e
      clear e; rename' e' => e
      cases x
      · exact ⟨_, ⟨_, _, h⟩, e⟩
      · cases e
    · cases e
  · rintro ⟨t', ⟨o, l, h⟩, e⟩; exact ⟨o, l, _, h, by dsimp only; rw [e]⟩
theorem retold_noted {i n y} : (retold msg asked c).log.Noted i n y ↔ c.log.Noted i n y := by
  simp only [Log.Noted, retold, List.mem_map]
  constructor
  · rintro ⟨x, o, l, ⟨⟨_, _, x, _, _⟩ | _, h, e⟩, m⟩ <;> cases e
    exact ⟨_, _, _, h, m⟩
  · rintro ⟨x, o, l, h, m⟩; exact ⟨_, o, l, ⟨_, h, rfl⟩, m⟩
theorem reworded_sign {x h S m a} : reworded asked x = .inl (.sign ⟨h, S, m, a⟩) ↔ m = asked ∧ ∃ m', x = .inl (.sign ⟨h, S, m', a⟩) := by
  constructor
  · rcases x with (_ | _ | _ | _ | _) | _ <;> intro e <;> cases e
    exact ⟨rfl, _, rfl⟩
  · rintro ⟨rfl, _, rfl⟩; rfl
/-- The move gives no command to sign another message. -/
def OnMsg (msg : Bytes) : Move (upon caps R) → Prop | .step _ _ x => reworded msg x = x | _ => True
theorem asking_serve (x : Move (upon caps R)) (h : OnMsg msg x) : (asking msg asked x).serve (capped _ caps).answer (retold msg asked c) =
    (fun r => (r.1, retold msg asked r.2)) <$> (capped _ caps).answer x c := by
  cases x with
  | oracle z => rfl
  | corrupt i => exact (serve_call ..).trans (by simp only [Model.answer, capped, Model.static, false_and, if_false]; rfl)
  | ideal i x =>
    refine (serve_call ..).trans ?_
    simp only [Model.answer, retold_corrupt]
    split_ifs
    · rw [Functor.map_map]; rfl
    · rfl
  | step i n x =>
    have e : reworded msg (reworded asked x) = x := by
      rw [← show reworded msg x = x from h]; rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    have a : (capped _ caps).allows (retold msg asked c).log i n (reworded asked x) ↔ (capped _ caps).allows c.log i n x := by
      refine Eq.to_iff (congrArg (fun s : Set _ => s.encard ≤ _) (Set.ext fun y => ⟨?_, ?_⟩))
      · rintro ⟨h', S, m, e | ⟨j, k, e⟩⟩
        · obtain ⟨-, m', e⟩ := reworded_sign.1 e; exact ⟨h', S, m', .inl e⟩
        · obtain ⟨t, s, e⟩ := retold_started.1 e
          obtain ⟨-, m', e⟩ := reworded_sign.1 e
          cases e; exact ⟨h', S, m', .inr ⟨j, k, s⟩⟩
      · rintro ⟨h', S, m, rfl | ⟨j, k, e⟩⟩
        exacts [⟨h', S, asked, .inl rfl⟩, ⟨h', S, asked, .inr ⟨j, k, retold_started.2 ⟨_, e, rfl⟩⟩⟩]
    have b : ((reworded asked x).isLeft → ∀ t, ¬ (retold msg asked c).log.Started i n t) ↔ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
      refine imp_congr (by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl) ⟨fun H t s => ?_, fun H t s => ?_⟩
      · exact H ((reworded asked (.inl t)).getLeft (by cases t <;> rfl)) (retold_started.2 ⟨t, s, (Sum.inl_getLeft ..).symm⟩)
      · obtain ⟨t', s, -⟩ := retold_started.1 s; exact H t' s
    refine (serve_call ..).trans ?_
    simp only [Model.answer, retold_corrupt, a, b, e]
    split_ifs
    · have l : (unbound R msg).link c.log.Corrupt i = (upon caps R).link c.log.Corrupt i := funext fun | .inl _ => rfl | .inr _ => rfl
      simp only [_root_.map_bind, map_pure, l]; rfl
    · rfl
theorem via_asking {p : Prog (Move (upon caps R)) Move.Reply α} (h : p.Calls (¬ OnMsg msg ·) 0) :
    (p.via (asking msg asked)).serve (capped _ caps).answer (retold msg asked c) =
      (fun r => (r.1, retold msg asked r.2)) <$> p.serve (capped _ caps).answer c := by
  induction p generalizing c with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    show (asking msg asked x >>= _).serve _ _ = _ <$> (_ >>= _)
    rw [serve_seq, asking_serve x (by simpa using h.1), bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 ((h.2 _).mono (Nat.sub_le ..)))
theorem on_msg (i) : (gatherer (R := R) msg i).Calls (¬ OnMsg msg ·) 0 := by
  let T {α : Type} (p : Net R α) : Prop := p.run.Calls (¬ OnMsg msg ·) 0
  have bd {α β : Type} {p : Net R α} {f : α → Net R β} (h : T p) (h' : ∀ x, T (f x)) : T (p >>= f) :=
    Prog.Calls.bind (a := 0) (b := 0) h fun | none => trivial | some x => h' x
  have mv (x) (h : OnMsg msg x) : T (move x) := ⟨by simpa using h, fun _ => trivial⟩
  have g (i n x) (h : reworded msg x = x) : T (go i n x) := bd (mv _ h) fun _ => trivial
  have r (i n x p) (h : reworded msg x = x) : T (round i n x p) :=
    bd (g _ _ _ h) fun _ => bd (mv _ trivial) fun | some (some _) | some none | none => trivial
  have v (i n x p) : T (vow i n x p) := bd (g _ _ _ rfl) fun _ => bd (bd (mv _ trivial) fun _ => trivial) fun _ => bd (g _ _ _ rfl) fun _ => trivial
  have nm (s t) : T (name s t) := bd (mv _ trivial) fun _ => trivial
  have pu {α : Type} (x : α) : T (pure x) := trivial
  have pk (k w) : T (OptionT.mk ((Core.pickOn call k msg w).via fun z => call (Move.oracle (S := upon caps R) z))) :=
    Prog.Calls.via (k := 0) (o := fun _ => false) (fun _ => .call_zero (by simp [OnMsg]) _) (.none _ 0)
  have kg : T keygen := bd (nm ..) fun _ => bd (bd (r _ _ _ _ rfl) fun _ => bd (r _ _ _ _ rfl) fun _ => bd (v ..) fun _ => bd (pu _) fun _ =>
    bd (r _ _ _ _ rfl) fun _ => bd (v ..) fun _ => bd (g _ _ _ rfl) fun _ => pu _) fun _ => pu _
  have ts : T (toss 0 0) := bd (g _ _ _ rfl) fun _ => bd (mv _ trivial) fun _ => trivial
  have sg (κ k d) : T (signOn κ 0 0 k 0 d msg 0) := bd (nm ..) fun _ => bd (r _ _ _ _ rfl) fun _ => bd (v ..) fun _ => bd (g _ _ _ rfl) fun _ =>
    bd (r _ _ _ _ rfl) fun _ => bd (r _ _ _ _ rfl) fun _ => bd (r _ _ _ _ rfl) fun _ => bd (r _ _ _ _ rfl) fun _ => bd (pk ..) fun _ => pu _
  exact Prog.Calls.map (bd kg fun _ => bd (bd ts fun _ => sg ..) fun _ => bd (mv _ trivial) fun _ => bd (pk ..) fun _ => pu _)
theorem game_retold (win : Goal (unbound R msg) (Forgery τ)) :
    (capped (unbound R msg) caps).game {1, 3} win (fun i => (gatherer (R := R) msg i).via (asking msg asked)) =
      (capped (upon caps R) caps).game {1, 3} (fun a c => win a (retold msg asked c)) (gatherer msg) := by
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc]
  refine congrArg (_ >>= ·) (funext fun ⟨pub, st, sh⟩ => ?_)
  have := via_asking (asked := asked) (c := ⟨⟨pub, ({1, 3} : Finset ℕ).toList.map .corrupt⟩, st, sh⟩)
    (on_msg (R := R) (msg := msg) (pub, fun i => if i ∈ ({1, 3} : Finset ℕ) then some (st i) else none))
  simp only [retold, List.map_map] at this
  exact (congrArg (· >>= _) this).trans (bind_map_left ..)

/-! ## The run -/
variable {g : Table} {s : Pair}
variable (g msg) in
/-- The signature that the relay builds. -/
def built (s : Pair) (x : Keying) (b : Batch) (p : Pick) : Sig := let k := key g s x; let z := reduce (sumOf true x.M 0 b x 0 p.c) + offsetVec p.offset
  ⟨p.ct, z, hintsFor ⟨k.1, A0 g x, k.2⟩ p.c z (bucket (offsetBy (A0 g x) (unpack (wOf g k b 0)) p.offset))⟩
abbrev told [Drew] (k : Key) (msg : Bytes) : List (ℕ × ℕ × Command τ) := [(0, 3, .sign (request 0 k msg)), (0, 2, cmd₂ 0 0), (0, 5, cmd₅ 0), cmd₀]
abbrev heard (k : Key) : List (ℕ × ℕ × Note τ) := [(0, 3, .release []), (0, 5, .token ()), (0, 0, .key k)]
attribute [local irreducible] pickOf in
theorem mix_gather : Mix g ((law₀ s).bind fun x => blocks.map (x, ·)) (gathering msg : Relay (edit true true) _) (start s) fun ω o c =>
    (o = none ∧ ¬ (Stores true true g s ω.1 ∧ (pickOf g (key g s ω.1) ω.2.2 msg).isSome)) ∨ ∃ p m z, pickOf g (key g s ω.1) ω.2.2 msg = some p ∧
      o = some ⟨⟨key g s ω.1, com 0⟩, msg, built g s ω.1 ω.2.2 p⟩ ∧ At c (@told _ _ ⟨ω.2.1⟩ (key g s ω.1) msg) (heard (key g s ω.1)) 0 m .init z := by
  refine Mix.bind ((mix_keygen (at_start s)).mono fun x hx o c ⟨e, m, B, z, F, K, I, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores true true g s x
  swap
  · rw [if_neg ok] at A
    exact Must.mix ((must_unheld A.2 K A.1 (by simp)).stop fun _ _ _ _ => .inl ⟨rfl, fun w => ok w.1⟩)
  rw [if_pos ok] at A
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  refine Mix.must ((mix_sign (K := x.M) A.2 (F.mono (by decide)) two_pos K I A.1 (add_zero _) fun n t h => by simp; omega).mono fun ω _ o c h => ?_)
  obtain ⟨κ, b⟩ := ω
  dsimp only at h ⊢
  cases hp : pickOf g (key g s x) b msg with
  | none => obtain ⟨rfl, -⟩ := h.2 (.inr hp); exact .inl ⟨rfl, fun w => nomatch w.2⟩
  | some p =>
    obtain ⟨rfl, m, z, B, -, -, A⟩ := h.1 p (hM ▸ loadCheck_true b) hp
    simp only [Option.elim_some]
    refine (yields_matrix _ c).bind ?_
    rintro _ rfl
    refine Yields.bind (a := p) (hp ▸ yields_pick) ?_
    rintro _ rfl
    exact Must.pure (.inr ⟨p, m, _, rfl, rfl, A⟩)
theorem fixed_unanswered {S : Scheme τ Oracle Oracle.Answer} (M : Model S) (c : Config S) (f : Forgery τ) {v : Prop}
    (h : fixed g (S.verify c.log.pub f.origin.key f.msg f.sig) = .pure v) :
    fixed g (M.unanswered 4 f c) True = ind ((v ∧ M.Protects c.log true f.origin) ∧ M.New c.log c.log.Answered true 4 f) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · ind) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) h))))).trans ?_
  rw [PMF.pure_bind]
  exact (congrArg (mean · ind) (PMF.pure_bind ..)).trans (mean_pure ..)
theorem fixed_verify (k : Key) (m σ) : fixed g ((upon caps R).verify () k m σ) =
    .pure (KeyOnly.acc (fun y => g (.hash y)) ⟨k.1, g (.expandA k.1), k.2⟩ m σ) :=
  KeyOnly.fixed_accepts' (g := g) (h := (call <| Oracle.hash ·)) (fun _ => rfl) ..
theorem never : forgery caps {1, 3} (gatherer msg) = 0 := by
  suffices ∀ R, R = edited caps (edit true true) → forgeryOn R (gatherer msg) = 0 from this _ ideal_eq
  rintro _ rfl
  refine le_antisymm ((random_le_const (ε := 0) ENNReal.zero_ne_top fun g => ?_).trans_eq rfl) ENNReal.toReal_nonneg
  refine (game_eq' (gathering msg) _ _).trans_le (mean_le _ fun s _ => ?_)
  refine (Mixes.mean_le (ψ := fun _ => 0) (Mixes.mono (mix_gather (g := g) (s := s) (msg := msg)) ?_)).trans_eq (mean_const ..)
  rintro ω - ⟨o, c⟩ (⟨rfl, -⟩ | ⟨p, m, z, -, rfl, A⟩)
  · refine ((fixed_unanswered _ _ _ (fixed_verify ..)).trans (ind_neg fun w => ?_)).le
    have := congrArg List.length w.1.1.1.2
    rw [length_take48] at this; cases this
  · refine ((fixed_unanswered _ _ _ (fixed_verify ..)).trans (ind_neg fun w => w.2 _ .first ?_)).le
    have did : c.log.Answered 0 (request 0 (key g s ω.1) msg) :=
      ⟨[], party.2 ⟨3, (A.started ..).2 List.mem_cons_self, (A.noted ..).2 List.mem_cons_self⟩⟩
    have off {h} : ¬ (capped _ caps).Honest c.log h 1 := fun e => e.2 (party.2 ⟨A.corrupt ▸ .inl rfl, fun x => x.1⟩)
    refine ⟨request 0 (key g s ω.1) msg, ⟨rfl, rfl⟩, le_trans (show 2 ≤ #({0, 1} : Finset ℕ) by decide) (card_le_card fun j hj => mem_filter.2 ⟨hj, ?_⟩),
      fun j hj hon => ?_, fun _ j _ ⟨_, q⟩ => ⟨?_, nofun⟩⟩
    · rcases mem_insert.1 hj with rfl | hj
      exacts [.inl did, .inr (mem_singleton.1 hj ▸ off)]
    · rcases mem_insert.1 hj with rfl | hj
      exacts [did, absurd (mem_singleton.1 hj ▸ hon) off]
    · obtain ⟨n, q, -⟩ := party.1 q
      have : j = 0 := by have := (A.started ..).1 q; simp at this; exact this.1
      exact this ▸ mem_insert_self ..
theorem forged [Drew] {c : Cfg (edit true true)} {k m z σ} (A : At c (told k msg) (heard k) 0 m .init z) (ne : asked ≠ msg) :
    let M := capped (unbound (edited caps (edit true true)) msg) caps; let w := (retold msg asked c).log
    M.Protects w true ⟨k, com 0⟩ ∧ M.New w w.Answered true 4 ⟨⟨k, com 0⟩, msg, σ⟩ := by
  intro M w
  have party {j : ℕ} {P : ℕ → Prop} : w.Party j P ↔ P j := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨j, rfl, p⟩⟩
  have hon {h j} (b : ¬ bad j) : M.Honest w h j := ⟨party.2 trivial, fun q => b (A.corrupt ▸ retold_corrupt (c := c) ▸ (party.1 q).1)⟩
  have few {h} {P : ℕ → Prop} (e : h.com = com 0) (hP : ∀ j, ¬ P j) : ¬ M.Enough w h P := by
    unfold Model.Enough
    rw [e]
    exact not_le.2 (bears (e := id) good0 fun j p => by_contra fun b => p.elim (hP j) (· (hon b))).1
  have stay {new} : ¬ M.Agreed w true ⟨k, com 0⟩ new := fun ⟨_, a⟩ => few rfl (fun j p => by
    obtain ⟨n, e⟩ := party.1 p
    obtain ⟨t, e, e'⟩ := retold_started.1 e
    have := (A.started ..).1 e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> cases e') a
  refine ⟨⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, retold_started.2 ⟨cmd₀.2.2, (A.started ..).2 (by simp), rfl⟩,
    retold_noted.2 ((A.noted ..).2 (by simp))⟩⟩, fun h r => ?_⟩, fun h l => ?_⟩
  · obtain rfl : h = ⟨k, com 0⟩ := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd (ih ▸ a) stay
    exact bears (e := id) good0 fun j p => by_contra fun b => p (hon b)
  · obtain rfl : h = ⟨k, com 0⟩ := by
      induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) stay
    rintro ⟨⟨_, _, _, _⟩, ⟨-, rfl⟩, e, -⟩
    refine few rfl (fun j ⟨y, p⟩ => ?_) e
    obtain ⟨n, e, -⟩ := party.1 p
    obtain ⟨t, -, e⟩ := retold_started.1 e
    exact ne (reworded_sign.1 e).1.symm
attribute [local irreducible] pickOf in
theorem often_forged (ne : asked ≠ msg) : chance msg Trial.Passes ≤ (capped (unbound (edited caps (edit true true)) msg) caps).adv (.random Oracle.law) {1, 3}
    ((capped _ caps).unanswered 4) fun i => (gatherer (R := edited caps (edit true true)) msg i).via (asking msg asked) := by
  rw [Model.adv, game_retold]
  refine (random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul])
  rw [Nat.cast_one, one_mul, trial_eq]
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq' (gathering msg) _ _).ge
  refine le_trans ?_ (Mixes.le_mean (ψ := fun ω : Keying × kit.Pub × Batch => mean law₁ fun x' => ind (tr g msg s ω.1 x' ω.2.2).Passes)
    (Mixes.mono (mix_gather (g := g) (s := s) (msg := msg)) fun ω hω ⟨o, c⟩ h => mean_le _ fun x' _ => le_of_ind fun P => ?_))
  · simp only [blocks, mean_bind, mean_map]
    refine mean_mono _ fun x _ => le_of_eq ((mean_comm ..).trans (mean_congr _ fun κ _ => mean_comm ..))
  obtain ⟨x, κ, b⟩ := ω
  obtain ⟨⟨K, -⟩, p, hp, acc, bd⟩ := P
  have hx : x ∈ (law₀ s).support := by
    obtain ⟨x, hx, e⟩ := (PMF.mem_support_bind_iff ..).1 hω
    obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 e
    cases e; exact hx
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  replace hp : pickOf g (key g s x) b msg = some p := hp
  rcases h with ⟨-, no⟩ | ⟨p', m, z, hp', rfl, A⟩
  · exact absurd ⟨stores hs hx K, by rw [hp]; rfl⟩ no
  cases hp.symm.trans hp'
  have cv : coverOf true x.M 0 b p.c = 0 := cover_zero (by rw [hM, vOf_true]; exact acc)
  have ok := @accepted _ _ g msg s x x' b p hs K hp bd _ _ g (call <| Oracle.hash ·) fun _ => rfl
  rw [← reduce_sum (x := x) (D := 0) cv (Stock.key_short hs).1 (by rw [hM]; exact add_zero _) K.2] at ok
  have v : fixed g ((upon caps (edited caps (edit true true))).verify () (key g s x) msg (built g s x b p)) = .pure True :=
    (Hop.fixed_eval g (p := (upon caps (edited caps (edit true true))).verify () (key g s x) msg (built g s x b p)) fun _ _ _ _ _ => trivial).trans
      (congrArg _ (eq_true ((Hop.eval_bind g (call (Oracle.expandA _)) _).mpr ok)))
  exact (fixed_unanswered _ _ _ v).trans (ind_pos ⟨⟨trivial, (@forged _ _ _ _ ⟨κ⟩ _ _ _ _ (built g s x b p) A ne).1⟩, (@forged _ _ _ _ ⟨κ⟩ _ _ _ _ _ A ne).2⟩)
theorem bindingNeeded : BindingNeeded := fun _ => ⟨fun _ ne => ideal_eq ▸ often_forged ne, never⟩
end Block.Controls
