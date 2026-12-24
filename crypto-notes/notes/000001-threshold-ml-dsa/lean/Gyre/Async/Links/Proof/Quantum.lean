import Gyre.Async.Links.Statement.Quantum
import Gyre.Async.Links.Proof.Around
import Gyre.Async.Links.Proof.StrayHashed
import Gyre.Async.Links.Proof.Top
import Gyre.Async.Quantum.HashedSeeded
import Gyre.Async.Quantum.Proof.Hashed.Loc
import Gyre.Async.Quantum.Seeded
import Common.Hops.Proof.LawComp
import Common.OracleGames.Proof.RelayComp
/-! # The three layers around a quantum adversary, and the game with hashed digests -/
open Gyre.Async.Game Common Quantum Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Gyre.Async.Quantum Classical
section
variable {L : Type} {G : Arena L} {κ : Code G}

theorem serve_left {Q Z β : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (q : Prog Q R β) (T) :
    (left q : Prog (Q ⊕ Z) (Two R V) β).serve (keeps ν) T = (·, T) <$> q := by
  induction q with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem front_run (B : OnFrames κ) : front.run B = translate B := by
  funext v
  have e : (B v).serve (fun x k => (left (relay x k) : Prog (_ ⊕ Empty) (Two G.R fun _ => Unit) _)) ([], []) =
      left ((B v).serve relay ([], [])) := (via_serve ..).symm
  have all (q : Prog G.Q G.R (Forgery × Kept L)) : aside (fun _ : Empty => PMF.pure ())
      ((Net.left q : Prog (_ ⊕ Empty) (Two G.R fun _ => Unit) _) >>= fun r => pure r.1) = Prod.fst <$> q := by
    rw [aside, serve_seq, serve_left, bind_map_left, _root_.map_bind]
    exact bind_pure_comp ..
  exact (congrArg (fun q => aside _ (Prog.bind q fun r : Forgery × Kept L => .ret r.1)) e).trans (all _)
theorem front_pointwise {o : (net κ).Ideal → Bool} (ho : ∀ x, o x = asks x) :
    Law.Pointwise o (Sum.elim (queries G) fun _ => true) 1 (front (κ := κ)).host := by
  rintro ((x | _ | _ | _) | _ | _) s e <;> rw [ho] at e <;> try cases e
  refine ⟨left ((G.refusal x).elim (call x) pure), ?_, via_map ..⟩
  rcases e : G.refusal x with _ | r
  exacts [⟨by simp [queries, e], one_pos, fun _ => trivial⟩, trivial]
theorem comp_pointwise {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    {M : Layer I R α I' R' α'} {M' : Layer I' R' α' I'' R'' α''} {o o' o'' k} (l : 1 ≤ k) (a : Law.Pointwise o (Sum.elim o' fun _ => true) 1 M.host)
    (a' : Law.Pointwise o' (Sum.elim o'' fun _ => true) k M'.host) : Law.Pointwise o (Sum.elim o'' fun _ => true) k (M.comp M').host := by
  refine (Law.Pointwise.nest a (k' := k) ?_).mono (Nat.one_mul k).le
  rintro (y | z) t hy
  · obtain ⟨f, u, e⟩ := a' y t hy
    exact ⟨right f, plain_right u, (congrArg right e).trans (right_map ..)⟩
  · exact ⟨.ask (.inr (.inl z)) .ret, ⟨rfl, l, fun _ => trivial⟩, rfl⟩
theorem stems_plain {Q β : Type} {R : Q → Type} {o : Q → Bool} {stem} {f : Prog Q R β} (h : Law.Plain o f 1) : Stems o stem f [] 1 := by
  rcases f with a | _ | ⟨x, k⟩
  · trivial
  · exact h.elim
  · refine ⟨h.1, (if_neg (by simp)).mpr ⟨one_pos, fun r => ?_⟩⟩
    have := h.2.2 r
    rcases e : k r with _ | _ | _ <;> rw [e] at this
    exacts [trivial, this.elim, absurd this.2.1 (lt_irrefl 0)]
theorem plain_unmarked {Q β : Type} {R : Q → Type} {o c : Q → Bool} (e : ∀ x, o x → c x = false) {f : Prog Q R β} {j}
    (h : Law.Plain o f j) : Law.Calls c f 0 := by
  induction f generalizing j with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨by simp [e x h.1], fun r => by simpa using ih r (h.2.2 r)⟩
variable {K C T : Type} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] {Λ : Link (net κ) K C T}
theorem stack_run (B) : (stack Λ).run B = translate ((simulator 0).run ((Λ.relayFor (Λ.hidden {j | G.cor j})).run B)) := by
  exact (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ front B).trans ((congrArg _ (Hop.composes ..)).trans (front_run _))
theorem calls_right {X Z Z₀ β : Type} {RX : X → Type} {W : Z → Type} {W₀ : Z₀ → Type} {q : Prog (X ⊕ Z) (Two RX W) β} {n}
    (h : q.Calls Sum.isRight n) : (right (V₀ := W₀) q).Calls Sum.isRight n := by
  induction q generalizing n with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_left {X Z β : Type} {RX : X → Type} {W : Z → Type} (q : Prog X RX β) :
    (Net.left q : Prog (X ⊕ Z) (Two RX W) β).Calls Sum.isRight 0 := by
  induction q with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x f ih => exact ⟨le_rfl, ih⟩
/-- The calls that may read a private table. -/
abbrev celled {X I α Z : Type} {RX : X → Type} {N : Net X RX I α} : N.Real C T ⊕ Z → Bool := Sum.elim (fun y => !y matches .pub _) fun _ => true
omit [Fintype K] [Nonempty K] in
theorem held_reads {X I α : Type} {RX : X → Type} {N : Net X RX I α} {Λ : Link N K C T} (x : Λ.Call) (s : Λ.Held) :
    (Link.Held.host x s).Calls celled (2 * (Link.keyed x).toNat) := by
  have rd (s : Λ.Held) (p ct z) : (s.read p ct z).Calls celled 1 := by
    unfold Link.Held.read; split
    exacts [.map (.call (Sum.inl (Real.peek z))), .map (.call (Sum.inr _))]
  have st (s : Λ.Held) (y : N.Real C T) : (s.step y).Calls celled
      (!y matches .pub _).toNat :=
    Prog.Calls.bind_le (.call (Sum.inl y)) (fun _ => .bind (.call_zero (x := Sum.inl (Real.pub .look)) rfl 0) fun _ => .pure _ 0) le_rfl
  have rn {β} (q : Prog Λ.Aux (Link.Aux.Reply Λ) β) : (s.run q).Calls celled 0 := by
    refine .map (Prog.Calls.serve (k := 0) (m := 0) (fun y t => ?_) (Prog.Calls.none q 0) _)
    rcases y with (_ | _ | _ | _) | _ | _ <;> first | exact .pure _ _ | exact .map (.pure _ _) | exact .map (.map (.sample _ _))
  rcases x with x | ⟨_, ct, z⟩ | x | ⟨x, u, i, j⟩ | ⟨x, u, p, j, t, y⟩
  · rcases x with y | a | ⟨p, q, m⟩ | _
    · exact .map (.call_zero (x := Sum.inl (Real.pub (.ask y))) rfl _)
    all_goals exact st _ _
  · exact .map ((rd ..).mono one_le_two)
  · exact rn _
  · refine .ite (.bind_le (rn _) (fun w => ?_) (Nat.zero_add _).le) (.pure _ _)
    rcases w with ⟨_ | w, s'⟩
    · exact .pure _ _
    · refine .ite ?_ (.map ((Prog.Calls.call (Sum.inl (Real.seal i j))).mono one_le_two))
      generalize Net.pick _ = b
      rcases b with _ | b
      exacts [.pure _ _, .map (.bind_le (rd ..) (fun _ => .bind (rd ..) fun _ => .pure _ 0) le_rfl)]
  · refine .ite (.bind_le (rn _) (fun w => ?_) (Nat.zero_add _).le) (.pure _ _)
    rcases w with ⟨_ | w, s'⟩
    · exact .pure _ _
    · refine .ite (.bind_le (a := 2) (b := 0) (.bind (rd ..) fun _ => .bind (rd ..) fun _ => .pure _ 0) (fun b => ?_) le_rfl)
        ((st _ _).mono one_le_two)
      rcases b with _ | b
      exacts [.pure _ _, st _ _]
theorem sim_reads {W : Λ.relay.Z → Type} (y) (t) : ((simulator (N := net κ) (S := C) (T := T) 0).inner W y t).Calls Sum.isRight
    (2 * (celled y).toNat) := by
  have fr (x) := ((frugal _ _ _ C T _ (net κ) 0 fun _ => .ret ⟨[], [], 0, fun _ => false⟩).2.1 x t).1
  rcases y with ((y | y | y | y) | ⟨i, k⟩ | ⟨a, b, c, d⟩ | z) | z
  iterate 4 exact calls_right ⟨le_rfl, fun _ => by first | trivial | exact ⟨le_rfl, fun _ => trivial⟩⟩
  exacts [calls_right (fr (.seal i k)), calls_right (fr (.open a b c d)), calls_right (fr (.peek z)), ⟨one_le_two, fun _ => trivial⟩]
omit [Fintype T] [Nonempty T] in
theorem front_reads {Z : Type} {W : Z → Type} (y) (t) : ((front (κ := κ)).inner W y t).Calls Sum.isRight (1 * y.isRight.toNat) := by
  rcases y with y | z
  exacts [calls_right (calls_left _), ⟨le_rfl, fun _ => trivial⟩]
theorem stack_reads (x : Λ.Call) (σ) : ((stack Λ).host x σ).Calls Sum.isRight (4 * (Link.keyed x).toNat) :=
  .map ((Prog.Calls.serve front_reads (.map (Prog.Calls.serve sim_reads (held_reads x _) _)) _).mono (by omega))
theorem stack_first (v) : ((stack Λ).first v).Calls Sum.isRight 0 := by
  have one (k) : (((Λ.relayFor (Λ.hidden {j | G.cor j})).first v).serve ((simulator 0).inner _) k).Calls Sum.isRight (2 * 0) :=
    Prog.Calls.serve sim_reads (show Prog.Calls celled _ 0 from fun _ _ => ⟨le_rfl, fun _ => trivial⟩) k
  have two : (((Λ.relayFor (Λ.hidden {j | G.cor j})).comp (simulator 0)).first v).Calls Sum.isRight 0 :=
    ⟨le_rfl, fun _ => .map (one _)⟩
  exact .map (Prog.Calls.serve front_reads two _)
variable {A : Λ.Foe} {s d h m : ℕ} {E a₀} (f : Link.Fits E A a₀ s d h m)
include f
theorem stack_pointwise : Law.Pointwise Link.queried (Sum.elim (queries G) fun _ => true) 1 (stack Λ).host :=
  comp_pointwise le_rfl (comp_pointwise le_rfl (M := Λ.relayFor (Λ.hidden {j | G.cor j})) (thrifty _ _ _ _ _ _ _ _ Λ _ 0 A _ s d h m f).2.2
    (frugal _ _ _ C T _ (net κ) 0 (Λ.relay.run A.shadow)).2.2) (front_pointwise (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl))
theorem stack_calls (so : Sound G) (B : Λ.Input → Prog Λ.Call Link.Call.Reply Forgery) (v) :
    (∀ n, (∀ j, Law.Calls asks'' (B j) n) → Law.Calls (queries G) ((stack Λ).run B v) n) ∧
    (∀ n, (∀ j, Law.Calls moves'' (B j) n) → Law.Calls (!queries G ·) ((stack Λ).run B v) n) ∧
    Law.Calls (strange κ) ((stack Λ).run B v) 0 := by
  have th := (thriftyFixed _ _ _ _ _ _ _ _ Λ _ 0 A _ s d h m f (Λ.hidden {j | G.cor j})).2 B v
  have fr := (frugal _ _ _ C T _ (net κ) 0 ((Λ.relayFor (Λ.hidden {j | G.cor j})).run B)).1 v
  rw [stack_run]
  exact ⟨fun n hn => Law.calls_map.2 ((translated_calls so).1 _ (remark ((fr n).1 (fun _ => true) ((th n).1 (fun _ => true) fun j =>
      remark (hn j) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> rfl))) (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl))),
    fun n ha => Law.calls_map.2 ((translated_calls so).2.1 _ (remark ((fr n).2.1 ((th n).2 fun j =>
      remark (ha j) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> rfl))) (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl))),
    Law.calls_map.2 (translated_calls so).2.2⟩
omit f
theorem carried (so : Sound G) (S₀ : G.Inp) {n a : ℕ} (hc : Counted A s d h n a m) (last : Last G) {claim extra : Adversary G → Prop}
    {counts : Attacker Input G.Q G.R Forgery → Prop}
    (hcounts : ∀ F : Attacker Input G.Q G.R Forgery, F.Meets (queries G) (Law.Plain (queries G) · 1) s d n →
      F.Meets (!queries G ·) (Law.Plain (queries G) · 1) s d a → counts F)
    (join : ∀ F, counts F → F.Joined (queries G) 1 s d n a claim)
    (hextra : ∀ c : Adversary G, (∀ v, (c v).Calls (!queries G ·) a ∧ (c v).Calls (strange κ) 0) → extra c) :
    counts (around (stack Λ) A) ∧ Carried A s d h n a m last fun c => claim c ∧ extra c := by
  obtain ⟨hA, hn, ha, hm⟩ := hc
  have hm' (v) : Law.Calls opens'' (A.shadow v) m := calls_shadow_skel (hA.2 v)
    (fun _ => plain_unmarked (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) e <;> first | rfl | cases e)) (hm.2 v).skel _
  have ft := fits hA hm' last
  obtain ⟨s₁, m₁, -, c₁⟩ := absorbs _ _ _ _ _ _ _ _ (stack Λ) A _ _ _ s d h (stack_pointwise (ft S₀)) hA
  have asked (v) := c₁ (queries G) n v ((stack_calls (ft S₀) so _ v).1 n fun j => (hn.2 j).skel)
  have moved (v) := c₁ (!queries G ·) a v ((stack_calls (ft S₀) so _ v).2.1 a fun j => (ha.2 j).skel)
  have lawful (v) := c₁ (strange κ) 0 v (stack_calls (ft S₀) so _ v).2.2
  clear c₁
  unfold Carried
  dsimp only
  generalize around (stack Λ) A = foe at *
  have meets {c n} (h : ∀ v, Law.Calls c (foe.tree v).skel n) : foe.Meets c (Law.Plain (queries G) · 1) s d n :=
    ⟨m₁.1, fun u => caps_of_skel (m₁.2 u) (h u)⟩
  have cnt := hcounts foe (meets asked) (meets moved)
  refine ⟨cnt, ft, ⟨hA.1, fun v => ?_⟩, fun X β RX U w mark k hw => ?_, fun η hη => ?_⟩
  · exact caps_after.2 (Law.spends_of_calls (stack_first v).law (Nat.zero_le _) fun y _ l => (caps_counted (fin := (stack Λ).last) stack_reads (fun _ _ => True.intro)
      (hA.2 _) (fun f σ u => plain_served (stack_pointwise (ft S₀)) u σ) _).mono (fun _ => id) le_rfl le_rfl l)
  · have pw : Law.Pointwise Link.queried (Sum.elim mark fun _ => true) (k + 1) ((stack Λ).comp (layer w)).host :=
      comp_pointwise (Nat.le_add_left ..) (stack_pointwise (ft S₀)) fun x σ e => ⟨_, (hw σ x e).2.mono (Nat.le_succ k), (hw σ x e).1⟩
    refine ⟨(builds _ _ _ _ _ _ _ U w foe _ _ mark 1 k s d n hw (meets asked) fun _ => .refl _).1.symm.trans
      ((Same.aside _ ((Same.refl _).bind fun _ => ((s₁ _).1.serve _ _).bind fun _ => .refl _)).trans ?_),
      hA.1, fun _ => caps_after_none fun y => caps_serve _ (hA.2 _) (fun f σ u => (plain_served pw u σ).mono (Nat.one_mul _).le) _⟩
    refine (Same.of_eq (congrFun (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ (stack Λ) (layer w) A.shadow) ()).symm).trans ?_
    exact through_same pw hA ()
  obtain ⟨B, c, stands, holds⟩ := join foe cnt η hη
  have law (v) : (c v).Calls (strange κ) 0 := by
    obtain ⟨st, tr, rfl, keep⟩ := stands.like
    have := keep _ _ _ _ _ (meets lawful)
    refine stands.plays.calls (calls_shadow_skel (this.2 v) (fun _ => plain_unmarked fun x e => ?_) (this.2 v).skel _)
    exact decide_eq_false fun ⟨b, e', _⟩ => (so.named x).2 ⟨b, e'⟩ (by simpa [queries] using e)
  refine ⟨B, c, stands, ⟨holds, hextra c fun v => ⟨stands.sends v, law v⟩⟩, law, fun S => linked_of (ft S) ?_⟩
  refine carries so κ _ S _ c η (fun v => remark ((frugal _ _ _ C T _ (net κ) 0 _).1 v 0).2.2 (by rintro (_ | _ | _) <;> rfl))
    fun v σ g t E => ?_
  rw [← stack_run, ← (s₁ v).1]
  exact stands.near v σ g t E
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {p : Game.Setup L} {H : Bytes → Common.Out} {Ex : Game.Rho → Arith.Mat}
theorem joined {A : Seeded.Foe L} {j s d n a passes} (ok : p.Ok) (blind : Digests.Blind p) (six : 6 ≤ passes) (c : Seeded.Counts A j s d n a) (strong) :
    A.Joined Solvers.calls j s d n a fun c => Ideal.Holds p H Ex s d n a passes (seeded c) ∧ Rooted p H Ex s d n a passes strong c :=
  A.joined (Stream Solvers.calls (Sum.map Rule.stem id) j) c (fun _ _ v => v.2) fun B c _ nB plays =>
    have pl : (Seeded.whole' B).Plays (seeded c) := fun u => by
      rw [Seeded.coins_seeded]
      exact (Seeded.alike_drop _ (plays _)).trans (by rw [show (Seeded.whole' B).shadow u = _ from Seeded.shadow_drop _ _ _]; exact .refl _)
    have nB := Seeded.counts_whole nB
    ⟨ideal_claims.1 p H Ex _ _ j s d n a passes ok blind six nB pl,
      Wide.close_broken ok blind (Ideal.bounded nB pl) six (Ideal.resists hideOn nB pl) strong⟩
theorem quantumly : Quantumly L := by
  intro p H Ex κ strong K C T _ _ _ _ Λ A ℓ s d h n a m passes ok blind six short hc
  have e : queries (digests p H Ex) = Solvers.calls := by funext x; rcases x with ((_ | _ | _ | _) | _ | _) | _ <;> rfl
  refine carried digests_sound ⊥ hc _ (counts := fun F => Seeded.Counts F 1 s d n a) (fun F x y => ?_) (fun F c => ?_) fun c => brief short
  · rw [e] at x y
    exact ⟨x.weaken fun _ f => ⟨stems_plain f, f⟩, y.weaken fun _ f => ⟨stems_plain f, f⟩⟩
  · rw [e]; exact joined ok blind six c strong
theorem hashed_sound : Sound (hashed p H Ex) where
  act t a σ := by
    simp only [acts, Hashed.reply]
    rcases e : Hashed.move p t.τ t.ς (Hashed.step (Hashed.digs p t.h t.h) (Hashed.game p t.u H t.h t.τ t.π) a.2) a.1 σ with _ | σ'
    · exact .inl rfl
    · refine .inr ⟨_, σ', rfl, rfl, ?_⟩
      obtain ⟨e, -⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨b, h₁, e⟩ := Option.bind_eq_some_iff.1 e
      have : born b = born a.1 := by
        unfold Hashed.named at h₁
        split at h₁
        · next e' => rw [e']; exact born_named h₁
        · next e' => cases h₁; rw [e']; rfl
        · exact born_resolve h₁
      rw [← this]
      unfold Hashed.step at e
      split at e
      · obtain ⟨x, r, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ⟨List.prefix_append .., by simp only [born, List.append_nil]; exact parties_set r rfl⟩
      · exact step_keeps e
  query t x σ h := by rcases x with (_ | _ | _ | _) | _ <;> first | rfl | cases h
  named := by rintro ((_ | _ | _ | ⟨a, w⟩) | _) <;> simp
  inj a b e := by simpa [Prod.ext_iff] using e
  ends := fun ⟨a, b, c, m⟩ => by
    simp only [Hashed.see, List.map_cons, List.map_nil, List.headD_cons]
    split <;> simp
  arrive t σ pid i y hy own := by
    simp only [← step_arrive (c := t.ctx p H) hy (Option.filter_eq_some_iff.1 own).1]; rfl
  absent t σ i j b := by
    change (((t.ctx p H).step .none (.arrive i j) σ).filter p.Capped).getD σ = σ
    rw [step_absent b]; rfl
  finite a σ := by
    let X : Hashed.In (V L) ⊕ Place (V L) ⊕ SaltName (V L) ⊕ PadName L → Type :=
      fun | .inl _ => Hashed.Ans L | .inr (.inl _) => V L | .inr (.inr (.inl _)) => Fin (2 ^ 256) | .inr (.inr (.inr _)) => V L
    have : ∀ i, Finite (X i) := by rintro (_ | _ | _ | _) <;> (dsimp only [X]; infer_instance)
    let tb (u : Com × (Omega → Game.Rho)) (z : (i : _) → X i) : Hashes L := ⟨(u.1, u.2, Ex), fun x => z (.inl x),
      fun x => z (.inr (.inl x)), fun x => (z (.inr (.inr (.inl x)))).val, fun x => z (.inr (.inr (.inr x)))⟩
    refine (Set.finite_iUnion fun u => Cover.finite_range (f := fun z => (acts (hashed p H Ex) (tb u z) a σ).2) fun z => ?_).subset ?_
    · exact (Hashed.Near.reply_loc (H := H) p (u.1, u.2, Ex) (fun x => Cover.read_near z (.inl x)) (fun x => Cover.read_near z (.inr (.inl x)))
        (fun x => (Cover.read_near z (.inr (.inr (.inl x)))).comp Fin.val) (fun x => Cover.read_near z (.inr (.inr (.inr x))))
        (.act a.1 a.2) σ).comp Prod.snd
    · rintro _ ⟨S, t, h, rfl⟩
      have r : t.u.2.2 = Ex ∧ ∀ x, t.ς x < 2 ^ 256 := by
        iterate 6 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
        obtain rfl := (PMF.mem_support_pure_iff ..).1 h
        exact ⟨rfl, fun x => Fin.isLt _⟩
      obtain ⟨⟨c, g, _⟩, τ, υ, ς, π⟩ := t
      obtain ⟨rfl, b⟩ := r
      exact Set.mem_iUnion.2 ⟨(c, g), (fun | .inl x => τ x | .inr (.inl x) => υ x | .inr (.inr (.inl x)) => ⟨ς x, b x⟩
                                           | .inr (.inr (.inr x)) => π x), rfl⟩
theorem law_hashed (t : Hashes L) (c : Coin.Prog (Hashed.Call (V L) ⊕ Omega) HashedSeeded.Reply Forgery)
    {K : Forgery × State ℕ (V L) → Coin.P Bool} {F : Forgery × State ℕ (V L) → Prop}
    (h : ∀ r, ∃ b, K r = pure b ∧ (b = true ↔ F r)) (σ T) : Coin.law (((Prod.fst <$> c.serve (fun
        | .inl x, _ => (·, ()) <$> Coin.call x
        | .inr ω, _ => pure (t.u.2.1 ω, ())) () : Coin.Prog (Hashed.Call (V L)) Hashed.Call.Reply Forgery).serve
      (fun x σ => pure (Hashed.reply p t.u H t.h t.τ t.ς t.π x σ)) σ) >>= K) T true =
    Common.mean (lawWith (host (hashed p H Ex) t) (ofCoins c) σ) fun r => ind (F r) := by
  induction c generalizing σ with
  | ret a => exact (law_last (h (a, σ)) T).trans (mean_pure (a, σ) fun r => ind (F r)).symm
  | coin n f ih =>
    simp only [ofCoins, lawWith, Common.mean_bind]
    exact (PMF.bind_apply ..).trans (tsum_congr fun i => congrArg _ (ih i _))
  | ask x f ih =>
    simp only [ofCoins, lawWith, PMF.pure_bind]
    rcases x with x | ω <;> exact ih _ _
theorem chance_unbacked (S) (c : HashedSeeded.Adversary L) : chance _ (unbacked p H Ex) S c = Coin.Pr (Coin.unif Com >>= fun B =>
    Coin.unif (Omega → Game.Rho) >>= fun k => WideH.rest p H S (HashedSeeded.seeded c) (B, k, Ex)) := by
  rw [chance_eq]
  refine congrArg ENNReal.toReal (.symm ?_)
  iterate 6 refine law_draw fun _ => ?_
  refine .trans ?_ (mean_pure ..).symm
  exact law_hashed ⟨_, _, _, _, _⟩ _ (fun ⟨f, σ⟩ => ⟨_, rfl, decide_eq_true_iff⟩) _ _
theorem hashed_joined {A : HashedSeeded.Foe L} {j s d n a passes} (ok : p.Ok) (six : 6 ≤ passes) (c : HashedSeeded.Counts A j s d n a) :
    A.Joined HashedSeeded.calls j s d n a fun c =>
      Real.Holds p H Ex s d n a passes (HashedSeeded.seeded c) ∧ HashedRooted p H Ex s d n a passes c :=
  A.joined (fun f => Stream HashedSeeded.calls (Sum.map Hashed.stem id) j f ∧ Marked (HashedSeeded.calls (L := L)) (· matches .inl (.hash _)) f) c
    (fun _ _ v => v.1.2) fun B c _ nB plays => by
    have pl : (HashedSeeded.whole' B).Plays (HashedSeeded.seeded c) := fun u => by
      rw [HashedSeeded.coins_seeded]
      exact (HashedSeeded.alike_drop _ (plays _)).trans
        (by rw [show (HashedSeeded.whole' B).shadow u = _ from HashedSeeded.shadow_drop _ _ _]; exact .refl _)
    have nB := HashedSeeded.counts_whole nB
    have hq : (0 : ℝ) < 6 * (Common.q : ℝ) ^ 16 := by
      have : (0 : ℝ) < Common.q := by norm_num [Common.q]
      positivity
    refine ⟨real_claims.1 p H Ex _ _ j s d n a passes ok six nB pl, (WideH.close (H := H) (Ex := Ex) ok (Real.bounded nB pl) six
      ⟨outer_nonneg _ _ _, inner_nonneg _ (by positivity), le_min (link_nonneg ..) (link_nonneg ..), fun u =>
        ⟨(hideOn.stems (nB.1.weaken fun _ u => u.1.1) pl u _).1,
          looks_rules.2.1.at (nB.1.weaken fun _ u => u.2) pl u _ _ _ (by positivity) fun i _ => ?_⟩⟩).mono fun S h => (chance_unbacked S c).symm ▸ h⟩
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hq.le
    split <;> norm_num
omit [Field L] [Algebra Fq L] [Fintype L] in
theorem stood {G : Arena L} {A : Attacker Input G.Q G.R Forgery} {j s d n a} (last : Last G) {claim : Adversary G → Prop}
    {extra : ℕ → Adversary G → Prop} {long : ℕ → G.Q → Bool} (h : A.Joined (queries G) j s d n a claim) (off : ∀ ℓ x, queries G x → long ℓ x = false)
    (hextra : ∀ ℓ (c : Adversary G), (∀ v, (c v).Calls (!queries G ·) a ∧ (c v).Calls (long ℓ) 0) → extra ℓ c) :
    Stood A j s d n a last fun c => claim c ∧ ∀ ℓ, A.Meets (long ℓ) (Law.Plain (queries G) · j) s d 0 → extra ℓ c := fun η hη => by
  obtain ⟨B, c, st, holds⟩ := h η hη
  refine ⟨B, c, st, ⟨holds, fun ℓ m => hextra ℓ c fun v => ⟨st.sends v, ?_⟩⟩, fun S => ?_⟩
  · obtain ⟨a, tr, rfl, keep⟩ := st.like
    have := keep _ _ _ _ _ m
    exact st.plays.calls (calls_shadow_skel (this.2 v) (fun _ => plain_unmarked (off ℓ)) (this.2 v).skel _)
  have e : chanceOf last S A.shadow = (Common.mean (G.tables S) fun t =>
      Common.mean (lawWith (host G t) (A.shadow (G.input t)) .init) fun r => ind (last t r.2 r.1)).toReal := by
    rw [chanceOf, ← mean_ind_eq, Common.mean_bind]; simp only [Common.mean_map, eq_iff_iff, iff_true]
  rw [e, chance_eq]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_ind_le_one ..) hη.le ?_
  rw [← mean_add_const]
  refine Common.mean_mono _ fun y _ => ?_
  have := st.near (G.input y) _ (host G y) .init {r | last y r.2 r.1}
  rw [← mean_ind, ← mean_ind] at this
  have close {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ η) : a ≤ b + .ofReal η := by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])
  exact close (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) this
theorem framewise : Framewise L := by
  refine ⟨Bind.unbound_le, fun p H Ex j s d n a passes ok six => ⟨fun t x σ e => digests_sound.query t x σ (Option.isNone_iff_eq_none.1 e),
    fun t x σ e => hashed_sound.query t x σ (Option.isNone_iff_eq_none.1 e), fun blind strong A c => ?_, fun A c => ?_⟩⟩
  · have e : queries (digests p H Ex) = Solvers.calls := by funext x; rcases x with ((_ | _ | _ | _) | _ | _) | _ <;> rfl
    have := stood (G := digests p H Ex) (broken p H Ex strong) (extra := fun ℓ c => Solvers.Brief a ℓ c)
      (long := long (digests p H Ex))
      (claim := Rooted p H Ex s d n a passes strong) (by
        rw [e]; exact fun η hη => let ⟨B, c, st, h⟩ := joined ok blind six c strong η hη; ⟨B, c, st, h.2⟩)
      (fun ℓ x h => decide_eq_false fun ⟨b, e', _⟩ => (digests_sound.named x).2 ⟨b, e'⟩ (by simpa [queries] using h))
      fun ℓ c h v => ⟨e ▸ (h v).1, coin_of_le (h v).2 (by
        rintro (((_ | _ | _ | b) | _ | _) | _) k <;> try cases k
        exact decide_eq_true ⟨b, rfl, by simpa using k⟩)⟩
    rwa [e] at this
  · have e : queries (hashed p H Ex) = HashedSeeded.calls := by funext x; rcases x with (_ | _ | _ | _) | _ <;> rfl
    have := stood (G := hashed p H Ex) (unbacked p H Ex) (extra := fun ℓ c => HashedSeeded.Brief a ℓ c)
      (long := long (hashed p H Ex))
      (claim := HashedRooted p H Ex s d n a passes) (by
        rw [e]; exact fun η hη => let ⟨B, c, st, h⟩ := hashed_joined ok six c η hη; ⟨B, c, st, h.2⟩)
      (fun ℓ x h => decide_eq_false fun ⟨b, e', _⟩ => (hashed_sound.named x).2 ⟨b, e'⟩ (by simpa [queries] using h))
      fun ℓ c h v => ⟨e ▸ (h v).1, coin_of_le (h v).2 (by
        rintro ((_ | _ | _ | ⟨b, w⟩) | _) k <;> try cases k
        exact decide_eq_true ⟨(b, w), rfl, by simpa using k⟩)⟩
    rwa [e] at this
theorem hashedly : Hashedly L := by
  refine fun p H Ex => ⟨framed hashed_sound, fun S 𝒜 => ?_, fun t σ f w => ?_, ?_⟩
  · rw [chance_eq]
    refine congrArg ENNReal.toReal (.symm ?_)
    iterate 6 refine law_draw fun _ => ?_
    refine .trans ?_ (mean_pure ..).symm
    refine law_hashed ⟨_, _, _, _, _⟩ _ (fun ⟨f, σ⟩ => ?_) _ _
    obtain ⟨b, e, -⟩ := Coupling.forged_iff H f _
    exact ⟨b, e, by rw [unheld, Hashes.ctx, e]; exact ⟨congrArg _, fun h => by cases h; rfl⟩⟩
  · obtain ⟨b, e, k⟩ := Coupling.forged_iff H f (Hashed.keysIn p t.u (t.ctx p H) σ)
    obtain ⟨y, hy, ⟨h₁, h₂⟩, h₃⟩ := k.1 (Coin.Prog.ret.inj (e.symm.trans w))
    exact .inl ⟨y, hy, h₁, h₂, .inl h₃⟩
  intro κ K C T _ _ _ _ Λ A ℓ s d h n a m passes ok six short hc
  have e : queries (hashed p H Ex) = HashedSeeded.calls := by funext x; rcases x with (_ | _ | _ | _) | _ <;> rfl
  have mk {β : Type} (f : Prog _ (HashedSeeded.Reply (L := L)) β) (u : Law.Plain HashedSeeded.calls f 1) :
      Marked (HashedSeeded.calls (L := L)) (· matches .inl (.hash _)) f := ⟨⟨1, u⟩, by
    rcases f with _ | _ | ⟨x, k⟩
    exacts [trivial, u.elim, ⟨Bool.toNat_le _, fun r => by
      have := u.2.2 r
      rcases e : k r with _ | _ | _ <;> rw [e] at this
      exacts [trivial, this.elim, absurd this.2.1 (lt_irrefl 0)]⟩]⟩
  refine carried hashed_sound ⊥ hc _ (counts := fun F => HashedSeeded.Counts F 1 s d n a) (fun F x y => ?_) (fun F c => ?_) fun c hc v => ?_
  · rw [e] at x y
    exact ⟨x.weaken fun _ f => ⟨⟨stems_plain f, f⟩, mk _ f⟩, y.weaken fun _ f => ⟨⟨stems_plain f, f⟩, mk _ f⟩⟩
  · rw [e]; exact hashed_joined ok six c
  · refine ⟨e ▸ (hc v).1, coin_of_le (hc v).2 ?_⟩
    rintro ((_ | _ | _ | ⟨b, w⟩) | _) e <;> try cases e
    exact decide_eq_true ⟨(b, w), rfl, fun a => by simp [short _ a] at e, by rintro i j ⟨⟩; cases e⟩
end Gyre.Async.Links
