import MoulinUnaided.Witness.KeysFirst
import MoulinUnaided.Proof.Active.Played
/-! # The path of the forger, at the keys that were drawn -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels MoulinUnaided.Played
open KeyChain (Plan Context InnerAns)
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} {o : (z : O) → RO z} {hashed : π.H → X} {s : π.S} {a b : Fin σ.n}
  [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] {party : Fin σ.U → π.Id}
theorem walk_at (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) {D : Reader π κ σ O RO Z K Y}
    (ha : party (σ.host a) = (π.ends (π.origin s)).2) (hb : party (σ.host b) = (π.ends (π.origin s)).1) (ne : σ.host a ≠ σ.host b)
    (w : KeysFirst.Drawn κ σ) (da : κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2) (db : κ.decaps (w.1 (σ.host b)).2 (w.2 b).1 = (w.2 b).2)
    (walk : ∀ ct g, ∃ u, Walk (onPath o hashed s a b ct g) D 0 True u) :
    Walk (still o) ((gated party D).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2)) () True () := by
  let ct (t) := (w.2 t).1
  let k := F₀ (w.2 a).2 (.inr (.inr (π.origin s, false, ct a, ct b))) + F₀ (w.2 b).2 (.inr (.inr (π.origin s, true, ct a, ct b)))
  obtain ⟨u, r⟩ := walk ct fun d x => (F (if d then (F k (.inr (π.label s))).2 else k) (.inl x)).1
  let below : Host (InnerAns κ σ RO Z K (Use π κ σ) Y) Unit := fun y t r t' =>
    Walk (still o) (keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t'
  obtain ⟨f₀, f₁⟩ := free_path ha hb ne ct
  obtain ⟨⟨T, _⟩, r, l, -⟩ := r.sim (h' := atop below (gate party)) (I := fun u T => ¬ T.1.2 ∧ T.1.1 = after s a b ct u)
    (fun y u r u₁ ⟨⟨T, lost⟩, _⟩ ⟨l, sl⟩ m => by
      dsimp only at l sl; subst sl
      rcases y with (z | (_ | t | _) | y) | ⟨c, x⟩
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.call rfl) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · exact m.elim
      · rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f₀]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
        · exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f₁]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · obtain ⟨rfl, rfl, d, root, rfl⟩ := m
        refine ⟨((after s a b ct 2, lost), ()), ?_, l, rfl⟩
        cases c
        · have e : after s a b ct 2 (s, false) = some ⟨a, σ.host b, ct a, ct b⟩ := by simp [after]
          simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
          refine Walk.ask (h := below) _ () ?_ (.ret _ _)
          show Walk _ (pure (stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host b)).2 (w.2 b).1) _) s d x)) _ _ _
          rw [db]; exact .ret _ _
        · have e : after s a b ct 2 (s, true) = some ⟨b, σ.host a, ct a, ct b⟩ := by simp [after]
          simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
          refine Walk.ask (h := below) _ () ?_ (.ret _ _)
          show Walk _ (pure (stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host a)).2 (w.2 a).1) _) s d x)) _ _ _
          rw [da, add_comm]; exact .ret _ _) ((fun _ => none, False), ()) ⟨id, rfl⟩
  have g : Walk below (gated party D) () True () := by
    have := (Walk.serve r).map fun r => r.1 ∧ ¬ r.2.2
    rwa [show (True ∧ ¬ T.2) = True from eq_true ⟨trivial, l⟩] at this
  exact g.via
end MoulinUnaided.Crossed
namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools keyFor opened)
open OneKey.Played (G₃ trio caps limits made Moves Codes relay forger Reaches first stored isStored rel walk_free paths fine0 origin0)
open EngineWire.Played (nonces Plays)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem active_walk (hF : EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] {a b : Fin σ.n}
    {win : Goal (heard caps T limits 4).onBoard α} {win' : Goal (opened caps T limits 4).onBoard α}
    (e : ∀ a w, (logged win a w).via (forget T) = OneKey.logged win' a (across w)) {p : Moves T α}
    (h : Reaches table (OneKey.logged win').onWire p) (ct G) : Walk (Crossed.onPath (π := plan T) (Z := X) (K := Octets 32) table (flat T)
      ((made, nonces made 0), 0, 1) a b ct G) (game (κ := κ) win (handing a b p)) 0 True 2 := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) hF hR e g fun _ => p
  replace w := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) ((hR τ _ _ _ _ _ rounds _ T.suite (board caps T limits 4) {2} _).2 _)) no_extra
  have root {k : OneKey.PairKey T} (q : k = .inl first ∨ k = .inl (stored old)) : (MadeKeys.plan T).root k = some (s, isStored k) := by
    rcases q with rfl | rfl
    exacts [rfl, by show some ((T.name old, _), true) = _; rw [name]; rfl]
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
      .ask (.inr ((s, true), b, σ.host a, c)) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (board caps T limits 4) {2} (logged win) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => p.via up) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
  · refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun _ => ?_))))
    show (p.via _).via _ = (p.via _).via _
    rw [via_via, via_via]
    exact congrArg p.via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact .ask (ct a) 0 (.call ⟨rfl, rfl⟩) (.ask (ct b) 0 (.call ⟨rfl, rfl⟩) (.ask () 1 (.call (.inl ⟨rfl, rfl, rfl⟩))
      (.ask () 2 (.call (.inr ⟨rfl, rfl, rfl⟩)) (.ret _ _))))
  suffices ∃ u, Walk _ _ 2 True u ∧ u = 2 by obtain ⟨_, m, rfl⟩ := this; exact m
  refine w.sim (I := fun _ u => u = 2) ?_ 2 rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨2, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ 2 ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root (ok.imp (congrArg _) (congrArg _)), rfl⟩ (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root ok, rfl⟩ (.ret _ _)
end MoulinUnaided.Active.Played
namespace MoulinUnaided.KeysFirst.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools)
open OneKey.Played (G₃ trio caps limits made paths fine0 origin0)
open EngineWire.Played (nonces Plays)
open MoulinUnaided.Witness (table mem_unif)
attribute [local irreducible] Active.game in
theorem passes (hF : EngineWire.Forgets) (hR : Readers) (hP : Plays) : Passes := by
  intro K₀ X X' κ σ _ _ _ T num msg party tag F₀ Ψ a b c ha hb hf
  obtain ⟨w, hw, da, db⟩ := Crossed.right_of a b hf
  constructor
  on_goal 1 => have r := Crossed.walk_at (π := Active.plan (T (Drawn.keys w))) (party := party) (s := ((made, nonces made 0), 0, 1))
                (fun k x => F₀ k (carry (P := plans T) tag (Drawn.keys w) x)) Ψ.prf ha hb (fun q => by rw [q, hb] at ha; cases ha) w da db fun ct G =>
                  ⟨2, Active.Played.active_walk hF hR (fun a w => Active.delivered_eq w a) (paths hP (c _) (fine0 msg) OneKey.Played.values origin0).1.2.1 ct G⟩
  on_goal 2 => have r := Crossed.walk_at (π := Active.plan (T (Drawn.keys w))) (party := party) (s := ((made, nonces made 0), 0, 1))
                (fun k x => F₀ k (carry (P := plans T) tag (Drawn.keys w) x)) Ψ.prf ha hb (fun q => by rw [q, hb] at ha; cases ha) w da db fun ct G =>
                  ⟨2, Active.Played.active_walk hF hR (fun a w => Active.unanswered_eq w a) ((paths hP (c _) (fine0 msg) OneKey.Played.values origin0).2 rfl) ct G⟩
  all_goals
    refine Walk.pos (fun z => by cases z <;> exact mem_unif _) (.draw w hw (Eq.mp (congrArg (fun g => Walk _ (Prog.via g _) _ _ _) (funext fun y => ?_)) r))
    rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
/-- A KEM whose ciphertext is its secret, with a bit as its public key. -/
def flagged : Capsule (Octets 32) :=
  ⟨Bool, Unit, Octets 32, (unif Bool).map (·, ()), fun _ => (unif (Octets 32)).map fun k => (k, k), fun _ c => c⟩
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨h₁, -, -, h₄, ⟨T, num, c, ⟨Ψ⟩⟩, -, h₆⟩ := Active.Played.meets
  let mark (e : Fin 2 → Bool) : Octets 64 := fun i => if h : i.val < 2 then if e ⟨i, h⟩ then 1 else 0 else 0
  refine ⟨h₁, h₄, flagged, ⟨2, 2, id, Fin.rev, Fin.rev_rev, by decide⟩, Fin.castLE (by decide), (1 : Fin 2), (0 : Fin 2),
    fun e => { T with hash := fun _ => T.bytes.symm (mark e) }, num, ⟨Ψ.prf, fun _ => Ψ.agrees⟩, Fin.castLE_injective _, by decide, rfl, rfl, by norm_num, ?_,
    fun _ k => ?_, ⟨(true, ()), ?_, (false, ()), ?_, nofun⟩, fun _ e e' q => funext fun j => ?_, fun e => ⟨c, fun X msg => h₆ ..⟩⟩
  · refine le_of_eq_of_le ?_ (by positivity)
    refine (congrArg ENNReal.toReal ((PMF.apply_eq_zero_iff _ _).2 fun m => ?_)).trans ENNReal.toReal_zero
    obtain ⟨k, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨c, hc, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact cast ((PMF.mem_support_pure_iff ..).1 m) trivial rfl
  · show (((unif (Octets 32)).map fun k => (k, k)).map (·.2) k).toReal ≤ _
    rw [PMF.map_comp, show ((·.2) ∘ fun k : Octets 32 => (k, k)) = id from rfl, PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  · exact (PMF.mem_support_map_iff ..).2 ⟨true, mem_unif _, rfl⟩
  · exact (PMF.mem_support_map_iff ..).2 ⟨false, mem_unif _, rfl⟩
  · have j2 : j.val < 2 := j.2
    have := congrFun (T.bytes.symm.injective q) ⟨j, by omega⟩
    simp only [mark, j2, dif_pos, Fin.eta] at this
    revert this
    cases e j <;> cases e' j <;> first | exact fun _ => rfl | simp
open Crossed.Witness (fourSlots pr_sure) in
open scoped ENNReal in
theorem merged : Merged := by
  intro K₀ K X Y κ _ _ _ _ F₀ F hashed tag
  refine ⟨(pr_sure True ?_).trans (if_pos trivial), ?_⟩
  · exact fun w => eq_true ⟨rfl, id⟩
  have c : Env.closed.law (ideal (P := pair _) (Y := Y) tag id F₀ (twoLabels κ)) True ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
    rw [ideal, law_sample]
    refine mean_le _ fun w _ => ?_
    obtain ⟨s, hs⟩ : ∃ s, Channels.slotOf (σ := fourSlots) (fun s => (w.2 s).1) (1 : Fin 2) (w.2 (1 : Fin 4)).1 none = some s := by
      unfold Channels.slotOf; rw [if_neg (by simp), dif_pos ⟨(1 : Fin 4), rfl, rfl⟩]; exact ⟨_, rfl⟩
    simp only [judgedAt, twoLabels, Prog.serve, Crossed.judge, Prog.bind, Prog.map_eq, KeyChain.siding, KeyChain.publicSide, byOrigin, Prog.pure_eq, hs,
      Option.elim, Prog.bind_assoc]
    refine (law_sample (E := Env.closed) (unif K) _).trans_le (mean_le _ fun k _ => ?_)
    simp only [comp, Prog.bind]
    rw [Exchanges.lookup_none (by simp [Function.update])]
    refine (law_sample (E := Env.closed) (unif K) _).trans_le ((mean_mono _ fun y _ => ?_).trans_eq ((mean_ind_eq _ (b := k)).trans (unif_apply ..)))
    rw [← Env.ofReal_pr, pr_sure (y = k) (by exact propext ⟨fun q => q.1.symm, fun q => ⟨q.symm, id⟩⟩)]
    by_cases e : y = k <;> simp [e, ind]
  have d := ENNReal.toReal_mono (by simp) c
  rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at d
end MoulinUnaided.KeysFirst.Played
