import OutsideTables.Proof.Engine.Over.SimFrame
import SeedEngine.Lemmas.Main
import Common.KeyOnly.Proof.Fixed

/-! # The adversary's calls of the functionality: both sides agree -/
noncomputable section
namespace OutsideTables.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores (coupled_maps)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {key : Key} {ε ε' : ℝ}
variable {g : (z : Z F C C') → ZV F C C' z} {s₁ : Pair} {f f' : (F.setting C C').Func} {ρ : F.Dg → Option F.Rounds}
variable {rid : F.Dg} {B : (F.setting C C').Record}

/-! ## Roles -/
theorem role_cases (o : F.Order) (L : F.Layout C C') (y : F.Spot) : (o.program L).role y = .idle ∨ (∃ S φ, (o.program L).role y = .kept S φ) ∨
    ∃ S φ, (o.program L).role y = .opened S φ .fixed ∨ (o.program L).role y = .opened S φ .covered := by
  show o.role L y = _ ∨ (∃ S φ, o.role L y = _) ∨ ∃ S φ, o.role L y = _ ∨ o.role L y = _
  unfold Order.role
  split_ifs
  · cases y <;> first | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr ⟨_, _, .inl rfl⟩) | exact .inr (.inr ⟨_, _, .inr rfl⟩)
  · exact .inl rfl
theorem sealed (o : F.Order) (L : F.Layout C C') : (o.program L).Sealed := fun y => by
  rcases role_cases o L y with h | ⟨_, _, h⟩ | ⟨_, _, h | h⟩ <;> rw [h] <;> trivial
/-- An entry shows nothing, and notes the public values alone. -/
theorem enter_eq {o L} (q : B.req.prog = Order.program o L) (t x i r e y a u) :
    B.enter t x i r e y a u = (0, { B with given := put B.given i r (some e) }) := by
  unfold Record.enter
  rw [q]
  refine Prod.ext (funext fun z => ?_) ?_
  · rcases role_cases o L z with h | ⟨_, _, h⟩ | ⟨_, _, h | h⟩ <;> simp only [h] <;> split_ifs <;> rfl
  · dsimp only
    congr 1 <;> funext z <;> rcases role_cases o L z with h | ⟨_, _, h⟩ | ⟨_, _, h | h⟩ <;> simp only [h] <;> split_ifs <;> rfl

/-! ## What shows -/
theorem pub_before {G : Setting} (P : G.Program) (r e) : P.pub (P.before r e) = P.before r (P.pub e) := funext fun y => by
  simp only [Program.pub, Program.before]; split <;> simp
theorem values (vs : ValuesShown) (G : Given X ε ε') (S : Sound X s₁ f ρ) (e : f.records rid = some B) (t x) : let P := B.req.prog
    (∀ y how, P.Opens y how → P.round y ≤ B.stage + 1 → P.truth (B.hand t) (B.privs x) (B.run t x) y = shown t s₁ y) ∧ (∀ y, ¬ P.Loose y) ∧
    ∀ y, P.pub (B.run t x) y = if P.round y ≤ B.stage ∧ ∃ how, P.Opens y how then shown t s₁ y else 0 := by
  obtain ⟨-, o, -, -, q, -, fair, -⟩ := S.request rid B e
  have := vs p F C C' (X.layout o) o s₁ (B.hand t) (B.privs x) B.named B.stage G.frame fun _ => fair t
  unfold Record.run
  rw [q]; exact this
/-- `Allows`, in public values. -/
def Lets (B : (F.setting C C').Record) (sh : F.Values) (e : F.Values) : Prop :=
  let P := B.req.prog; let v : F.Values := fun y => if P.round y ≤ B.stage ∧ ∃ how, P.Opens y how then sh y else 0
  P.span ≤ B.stage ∧ P.pub e = v ∧
  (∀ j ∈ P.preparers, j ∉ C → ∀ r, 1 ≤ r → r ≤ P.depth + 1 → ∃ e', B.given j r = some e' ∧ P.pub (P.before r e') = P.before r v) ∧
  ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.before (r + 1) v)
theorem allows_iff (vs : ValuesShown) (G : Given X ε ε') (S : Sound X s₁ f ρ) (e : f.records rid = some B) (t x v) :
    B.Allows t x v ↔ Lets B (shown t s₁) v := by
  have pr := funext (values vs G S e t x).2.2
  obtain ⟨-, o, -, -, q, sp, -, own, -⟩ := S.request rid B e
  have nl : ¬ B.req.prog.Linked := by rw [q]; exact not_nonempty_empty
  unfold Record.Allows Lets
  simp only [pub_before _ _ (B.run t x), pr, sp, own, nl, not_false_eq_true, true_and, reduceCtorEq, false_imp_iff, implies_true, IsEmpty.forall_iff]

/-! ## Twins -/
theorem shown_eq (S : Sound X s₁ f ρ) (S' : Sound X 0 f' ρ) (t : Twin s₁ f f' ρ) (e : f.records rid = some B) (P) :
    shown (f.streams P rid) s₁ = shown (f'.streams P rid) 0 := by
  rw [S.even, S'.even]; exact (t.link rid (S.request rid B e).1).2
theorem _root_.OutsideTables.Run.Over.Twin.record (t : Twin s₁ f f' ρ) (e : f.records rid = some B) :
    ∃ l, f'.records rid = some { B with las := l } := by
  have := t.records rid
  rw [e] at this
  generalize f'.records rid = z at this
  cases this with | some h => exact ⟨_, congrArg some h⟩
theorem _root_.OutsideTables.Run.Over.Twin.record_none (t : Twin s₁ f f' ρ) (e : f.records rid = none) : f'.records rid = none := by
  have := t.records rid
  rw [e] at this
  generalize f'.records rid = z at this
  cases this; rfl
theorem twin_stand (t : Twin s₁ f f' ρ) {i n st st'} (h : StandRel st st') (j m) :
    StandRel (put f.stand i n st j m) (put f'.stand i n st' j m) := by
  rw [put_apply (G := F.setting C C'), put_apply (G := F.setting C C')]; split_ifs
  exacts [h, t.stand j m]
theorem twin_note (t : Twin s₁ f f' ρ) (D : (F.setting C C').Record) (l rid') :
    Option.Rel (fun B B' => B' = { B with las := B'.las }) ((f.note rid D).records rid') ((f'.note rid { D with las := l }).records rid') := by
  rw [note_records, note_records]; split_ifs
  exacts [.some rfl, t.records rid']
theorem turns_put {f₁ : (F.setting C C').Func} {i n st} (e : f₁.stand = put f.stand i n st) (h : Turns f f₁ i n) (j m) :
    f₁.stand j m = f.stand j m ∨ Turns f f₁ j m := by
  by_cases c : j = i ∧ m = n
  · exact .inr (c.1 ▸ c.2 ▸ h)
  · exact .inl (by rw [e, put_apply (G := F.setting C C'), if_neg c])
theorem put_self {β : Type} (s : p.Helper → ℕ → β) (i n b) : put (G := F.setting C C') s i n b i n = b := by
  rw [put_apply (G := F.setting C C'), if_pos ⟨rfl, rfl⟩]

/-! ## The moves -/
variable {s : F.Home} {c : F.Copy C C'} {W : Desk F.R} {V : Vault p}
/-- The state in which the call is answered. -/
def ready (f : (F.setting C C').Func) : (F.setting C C').Adv → (F.setting C C').Func
  | .enter j n .. => { f with entry := put f.entry j n (some id) } | _ => f
theorem left_engine (z : (F.setting C C').Adv) (hz : ∀ k, z ≠ .fix k) : lateLeft Cs cap X key (.engine z) (s, f, ρ) =
    (fun r => (r.1, s, r.2, ρ)) <$> port (adversary matching z (ready f z)) := by
  have : serveRuns X (port ((F.runPorts C C').pass z)) f = port (adversary matching z (ready f z)) := by
    cases z
    case fix k => exact (hz k rfl).elim
    case enter j m e o =>
      show serveRuns X (port (call (R := Both.Ans _) (Sum.inl (User.give j m id)) >>= fun _ => call (R := Both.Ans _) (Sum.inr _))) f = _
      rw [port_bind, serveRuns_bind, serveRuns_user]
      exact serveRuns_adversary _ _
    all_goals exact serveRuns_adversary _ _
  simp only [lateLeft, left, trimmed, turnBy, turn, serveRuns_map, Functor.map_map, this]
theorem right_engine (z : (F.setting C C').Adv) (hz : ∀ k, z ≠ .fix k) : right Cs cap X key (.engine z) (c, W, V) =
    (fun r => (r.1, { c with func := r.2 }, W, V)) <$> port (adversary matching z (ready c.func z)) := by
  have : Copy.move X (.engine z) c = (fun r => (r.1, { c with func := r.2 })) <$> Frame.inner (adversary matching z (ready c.func z)) := by
    cases z <;> first | exact (hz _ rfl).elim | rfl
  simp only [right, this, serveWire_map, serveWire_inner, Functor.map_map]
theorem agree_of {z : (F.setting C C').Adv} (hz : ∀ k, z ≠ .fix k) (h : ∀ s f ρ c W V, Rel X g key (s, f, ρ) (c, W, V) →
    Coupled (fun a b => a.1 = b.1 ∧ Rel X g key (s, a.2, ρ) ({ c with func := b.2 }, W, V)) 1 0
      (fixed g (port (adversary matching z (ready f z)))) (fixed g (port (adversary matching z (ready c.func z))))) : Agree Cs cap X g key (.engine z) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  rw [left_engine z hz, right_engine z hz, fixed_map, fixed_map]
  exact Coupled.map ((h s f ρ c W V R).mono (fun _ _ e => .inr e) le_rfl le_rfl)
theorem agree_pure {z : (F.setting C C').Adv} (hz : ∀ k, z ≠ .fix k) (h : ∀ s f ρ c W V, Rel X g key (s, f, ρ) (c, W, V) →
    ∃ a f₁ g₁, adversary matching z (ready f z) = pure (a, f₁) ∧ adversary matching z (ready c.func z) = pure (a, g₁) ∧
      Rel X g key (s, f₁, ρ) ({ c with func := g₁ }, W, V)) : Agree Cs cap X g key (.engine z) :=
  agree_of hz fun s f ρ c W V R => by
    obtain ⟨a, f₁, g₁, e, e', r⟩ := h s f ρ c W V R
    rw [e, e']; exact Coupled.pure ⟨rfl, r⟩
theorem move_stand {i n st} (v) (h : ∃ rid, (f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) ∧ (st = .over ∨ ∃ r, st = .going rid r)) :
    Move f { f with stand := put f.stand i n st, went := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_all f, turns_put rfl (h.imp fun _ h => ⟨h.1, h.2.elim (fun e => .inl ((put_self ..).trans e))
    fun ⟨r, e⟩ => .inr (.inl ⟨r, (put_self ..).trans e⟩)⟩)⟩
theorem both_stand (R : Rel X g key (s, f, ρ) (c, W, V)) {i n st rid} (v v') (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r)
    (e : c.func.stand i n = f.stand i n) (hs : st = .over ∨ ∃ r, st = .going rid r) : Rel X g key (s, { f with stand := put f.stand i n st, went := v }, ρ)
      ({ c with func := { c.func with stand := put c.func.stand i n st, went := v' } }, W, V) :=
  rel_move R (move_stand v ⟨rid, h, hs⟩) (move_stand v' ⟨rid, e ▸ h, hs⟩) R.twin.stood
    (twin_stand R.twin (by rcases hs with rfl | ⟨_, rfl⟩ <;> rfl)) R.twin.records R.twin.made

theorem agree_hash (z) : Agree Cs cap X g key (.engine (.hash z)) := agree_of nofun fun s f ρ c W V R => by
  simp only [adversary, ready, port_map, fixed_map]
  exact coupled_maps _ fun _ _ => ⟨rfl, R⟩
theorem agree_fix (k) : Agree Cs cap X g key (.engine (.fix k)) := fun _ _ R => Coupled.pure (.inr ⟨rfl, R⟩)
theorem store_points (G : Given X ε ε') (ring) {j} (hj : j ∈ C) (k l) :
    Store.at (G := F.setting C C') (storeOf 0 ring) (some j) k l = Store.at (G := F.setting C C') (storeOf s₁ ring) (some j) k l := by
  cases k with
  | ring n =>
    have z (v) := (fills _ _ F.words.pts _ (F.words.isSlot l.1) C'.1 v (ring l)).2.1 j (G.within hj)
    by_cases e : n = 16 <;> simp only [Store.at, storeOf, e, if_true, if_false, Option.map_some, Option.getD_some, Option.map_none, z]
  | _ => exact l.elim
theorem agree_points (G : Given X ε ε') : Agree Cs cap X g key (.engine .points) := agree_pure nofun fun s f ρ c W V R => by
  refine ⟨_, f, c.func, rfl, congrArg (fun a => pure (a, c.func)) (funext fun j => ?_), R⟩
  split_ifs with hj
  · rcases R.twin.store with ⟨a, b⟩ | ⟨ring, a, b⟩
    · exact congrArg (Store.at · (some j)) (b.trans a.symm)
    · show Store.at c.func.store (some j) = Store.at f.store (some j)
      rw [show c.func.store = _ from b, show f.store = _ from a]
      exact funext₂ (store_points G ring hj)
  · rfl
theorem agree_go (i n) : Agree Cs cap X g key (.engine (.go i n)) := agree_pure nofun fun s f ρ c W V R => by
  refine ⟨(), _, _, rfl, rfl, ?_⟩
  have st := R.twin.stand i n
  dsimp only [ready] at st ⊢
  rcases e : f.stand i n with _ | rid | _ | _ | _ <;> rcases e' : c.func.stand i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at st <;>
    first | exact R | cases st | skip
  dsimp only
  rcases a : f.records rid with _ | B
  · rw [show c.func.records rid = none from R.twin.record_none a]; exact R
  obtain ⟨l, a'⟩ := R.twin.record a
  rw [show c.func.records rid = _ from a']
  dsimp only
  by_cases J : B.Joined
  · rw [if_pos J, if_pos (show Record.Joined { B with las := l } from J)]
    exact both_stand R _ _ (.inl e) (e'.trans e.symm) (.inr ⟨1, rfl⟩)
  · rw [if_neg J, if_neg (show ¬ Record.Joined { B with las := l } from J)]; exact R
theorem keep_named (S : Sound X s₁ f ρ) (e : f.records rid = some B) (h : B.stage < B.req.prog.span) (v) :
    Keep B { B with named := v, stage := B.stage + 1 } := by
  obtain ⟨-, o, -, -, q, -⟩ := S.request rid B e
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun z u => ?_, fun _ => .inl⟩
  have := S.first rid B z.1 z.2 e u
  rw [q] at h; exact absurd h (not_lt.2 this)
theorem move_note {D} (e : f.records rid = some B) (k : Keep B D) : Move f (f.note rid D) :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_note e k, fun _ _ => .inl rfl⟩
theorem agree_name (rid v) : Agree Cs cap X g key (.engine (.name rid v)) := agree_pure nofun fun s f ρ c W V R => by
  refine ⟨(), _, _, rfl, rfl, ?_⟩
  dsimp only [ready]
  rcases a : f.records rid with _ | B
  · rw [show c.func.records rid = none from R.twin.record_none a]; exact R
  obtain ⟨l, a'⟩ := R.twin.record a
  rw [show c.func.records rid = _ from a']
  dsimp only
  by_cases h : B.Joined ∧ B.stage < B.req.prog.span
  · rw [if_pos h, if_pos (show Record.Joined { B with las := l } ∧ _ from h)]
    exact rel_move R (move_note a (keep_named R.sound a h.2 _)) (move_note a' (keep_named R.copy a' h.2 _)) R.twin.stood R.twin.stand
      (twin_note R.twin _ l) R.twin.made
  · rw [if_neg h, if_neg (show ¬ (Record.Joined { B with las := l } ∧ _) from h)]; exact R
theorem agree_show (vs : ValuesShown) (G : Given X ε ε') (rid places) : Agree Cs cap X g key (.engine (.show rid places)) :=
  agree_pure nofun fun s f ρ c W V R => by
  refine ⟨_, f, c.func, rfl, congrArg (fun a : F.Values => pure (a, c.func)) (funext fun y => ?_), R⟩
  dsimp only [ready]
  rcases a : f.records rid with _ | B
  · rw [show c.func.records rid = none from R.twin.record_none a]
  obtain ⟨l, a'⟩ := R.twin.record a
  rw [show c.func.records rid = _ from a']
  dsimp only
  split_ifs with h' h h
  · obtain ⟨u, nl, -⟩ := values vs G R.sound a (f.streams B.req.prog rid) ()
    obtain ⟨how, op⟩ := h.2.2.2.1.resolve_left (nl y)
    exact ((values vs G R.copy a' (c.func.streams B.req.prog rid) ()).1 y how op h.2.2.1).trans
      (.trans (congrFun (shown_eq R.sound R.copy R.twin a _) y).symm (u y how op h.2.2.1).symm)
  · exact absurd h' h
  · exact absurd h h'
  · rfl
theorem spoil_none (S : Sound X s₁ f ρ) (rid) : adversary matching (.spoil rid) f = pure (none, f) := by
  simp only [adversary]
  rcases a : f.records rid with _ | B
  · rfl
  · obtain ⟨-, o, -, -, q, -⟩ := S.request rid B a
    dsimp only
    rw [if_neg fun h => h.1 (by rw [q]; exact sealed _ _)]
theorem move_entry (v) : Move f { f with entry := v } := ⟨rfl, rfl, rfl, rfl, rfl, keep_all f, fun _ _ => .inl rfl⟩
theorem move_enter {i n r} (st : f.stand i n = .going rid r) (a : f.records rid = some B) (v w) :
    Move f { f.note rid { B with given := v } with stand := put f.stand i n (.going rid (r + 1)), entry := w } :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_note a ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ h => ⟨h, rfl, rfl⟩, fun _ => .inl⟩,
    turns_put rfl ⟨rid, .inr ⟨r, st⟩, .inr (.inl ⟨_, put_self ..⟩)⟩⟩
theorem enter_goes {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid r y} {B : G.Record} {x} (st : f.stand i n = .going rid r) (en : f.entry i n = some y) (a : f.records rid = some B) (b : B.priv i = some x) (e o) :
    adversary M (.enter i n e o) f = if i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 then
      (fun u => let z := B.enter (f.streams B.req.prog rid) x i r (B.extend i r e) (y (B.req.prog.early i (Program.held i (f.streams B.req.prog rid)))) o u
        (z.1, { f.note rid z.2 with stand := put f.stand i n (.going rid (r + 1)), entry := put f.entry i n none })) <$> sample (unif G.Replies)
    else pure (0, f) := by simp only [adversary, st, en, a, b]
theorem enter_stays {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n} (h : ∀ rid r B, f.stand i n = .going rid r → f.records rid = some B → B.priv i = none) (e o) :
    adversary M (.enter i n e o) f = pure (0, f) := by
  simp only [adversary]
  split
  · rename_i rid r _ st _
    split
    · rename_i B a; rw [h rid r B st a]
    · rfl
  · rfl
theorem StandRel.going {r} {a b : (F.setting C C').Stand} (h : StandRel a b) (e : a = .going rid r ∨ b = .going rid r) : a = b := by
  rcases e with rfl | rfl
  · cases b <;> first | exact h | exact h.elim
  · cases a <;> first | exact h | exact h.elim
theorem agree_enter (i n v o) : Agree Cs cap X g key (.engine (.enter i n v o)) := agree_of nofun fun s f ρ c W V R => by
  have same : Rel X g key (s, ready f (.enter i n v o), ρ) ({ c with func := ready c.func (.enter i n v o) }, W, V) :=
    rel_move R (move_entry _) (move_entry _) R.twin.stood R.twin.stand R.twin.records R.twin.made
  have st : StandRel (f.stand i n) (c.func.stand i n) := R.twin.stand i n
  by_cases h : ∀ rid r B, f.stand i n = .going rid r → f.records rid = some B → B.priv i = none
  · rw [enter_stays (f := ready f (.enter i n v o)) _ h, enter_stays (f := ready c.func (.enter i n v o)) _ fun rid r D e a => ?_]
    · exact Coupled.pure ⟨rfl, same⟩
    rcases u : f.records rid with _ | B
    · cases (R.twin.record_none u).symm.trans a
    · obtain ⟨l, a'⟩ := R.twin.record u
      obtain rfl := Option.some.inj (a'.symm.trans a)
      exact h rid r B ((StandRel.going st (.inr e)).trans e) u
  push Not at h
  obtain ⟨rid, r, B, e, a, b⟩ := h
  obtain ⟨x, b⟩ := Option.ne_none_iff_exists'.1 b
  have e' : c.func.stand i n = .going rid r := (StandRel.going st (.inl e)).symm.trans e
  obtain ⟨l, a'⟩ := R.twin.record a
  obtain ⟨-, od, -, -, q, -⟩ := R.sound.request rid B a
  rw [enter_goes (f := ready f (.enter i n v o)) _ e (put_self ..) a b, enter_goes (f := ready c.func (.enter i n v o)) _ e' (put_self ..) a' b]
  by_cases h : i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1
  · rw [if_pos h, if_pos h, port_map, port_map, port_sample, fixed_map, fixed_map, fixed_sample]
    refine coupled_maps _ fun u _ => ?_
    dsimp only
    rw [enter_eq q, enter_eq (B := { B with las := l }) q]
    exact ⟨rfl, rel_move R (move_enter e a _ _) (move_enter e' a' _ _) R.twin.stood (twin_stand R.twin rfl) (twin_note R.twin _ l) R.twin.made⟩
  · rw [if_neg h, if_neg h]; exact Coupled.pure ⟨rfl, same⟩
theorem move_pass {i n r d y v got} (vs : ValuesShown) (G : Given X ε ε') (S : Sound X s₁ f ρ) (st : f.stand i n = .going rid r) (a : f.records rid = some B)
    (b : B.priv i = some ()) (h : B.Allows (f.streams B.req.prog rid) () v ∧ B.first.elim (f.made d = none) fun a => a.1 = d) (m w) :
    let y := (B.first.map (·.2)).getD y
    Move f { f.note rid { B with first := some (d, y) } with
      stand := put f.stand i n (.passed (B.result (f.streams B.req.prog rid) () rid i d got y)), made := m, holds := w } := by
  obtain ⟨-, o, -, -, q, -⟩ := S.request rid B a
  have dp : F.depth ≤ B.stage := by have := ((allows_iff vs G S a ..).1 h.1).1; rwa [q] at this
  refine ⟨rfl, rfl, rfl, rfl, rfl, keep_note a ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun z u => ⟨?_, rfl, rfl⟩, fun _ _ => .inr dp⟩,
    turns_put rfl ⟨rid, .inr ⟨r, st⟩, .inr (.inr ⟨_, _, _, got, (note_records ..).trans (if_pos rfl), put_self .., rfl, by simp [b], rfl⟩)⟩⟩
  have := h.2
  rw [u] at this ⊢
  exact congrArg some (Prod.ext this.symm rfl)
theorem judge_goes {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid r} {B : G.Record} {x}
    (st : f.stand i n = .going rid r) (a : f.records rid = some B) (b : B.priv i = some x) (d v got y) :
    adversary M (.judge i n (some (d, v, got, y))) f = pure ((), if B.Allows (f.streams B.req.prog rid) x v ∧ (B.first.elim (f.made d = none) fun a => a.1 = d) then
      { f.note rid { B with first := some (d, (B.first.map (·.2)).getD y) } with
        stand := put f.stand i n (.passed (B.result (f.streams B.req.prog rid) x rid i d got ((B.first.map (·.2)).getD y)))
        made := update f.made d (some (B.outputs (f.streams B.req.prog rid) x rid)), holds := fun j g' => f.holds j g' ∨ (j = i ∧ g' = d) }
      else { f with stand := put f.stand i n .over }) := by simp only [adversary, st, a, b]
theorem judge_fails {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid v}
    (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r ∧ (v = none ∨ ∀ B, f.records rid = some B → B.priv i = none)) :
    adversary M (.judge i n v) f = pure ((), { f with stand := put f.stand i n .over }) := by
  rcases h with h | ⟨r, h, rfl | u⟩
  · simp only [adversary, h]
  · simp only [adversary, h]
  · rcases v with _ | ⟨d, v, got, y⟩ <;> simp only [adversary, h]
    rcases a : f.records rid with _ | B
    · rfl
    · simp only [u B a]
theorem judge_still {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n}
    (h : f.stand i n = .idle ∨ f.stand i n = .over ∨ ∃ u, f.stand i n = .passed u) (v) : adversary M (.judge i n v) f = pure ((), f) := by
  rcases h with h | h | ⟨_, h⟩ <;> simp only [adversary, h]
theorem agree_judge (vs : ValuesShown) (G : Given X ε ε') (i n v) : Agree Cs cap X g key (.engine (.judge i n v)) :=
  agree_pure nofun fun s f ρ c W V R => by
  have st := R.twin.stand i n
  dsimp only [ready] at st ⊢
  rcases e : f.stand i n with _ | rid | ⟨rid, r⟩ | _ | _ <;> rcases e' : c.func.stand i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at st <;>
    first
      | exact ⟨(), f, c.func, judge_still _ (.inl e) v, judge_still _ (.inl e') v, R⟩
      | exact ⟨(), f, c.func, judge_still _ (.inr (.inl e)) v, judge_still _ (.inr (.inl e')) v, R⟩
      | exact ⟨(), f, c.func, judge_still _ (.inr (.inr ⟨_, e⟩)) v, judge_still _ (.inr (.inr ⟨_, e'⟩)) v, R⟩
      | cases st | skip
  · exact ⟨(), _, _, judge_fails _ (.inl e), judge_fails _ (.inl e'), both_stand R f.went c.func.went (.inl e) (e'.trans e.symm) (.inl rfl)⟩
  have fail := both_stand R f.went c.func.went (.inr ⟨r, e⟩) (e'.trans e.symm) (.inl rfl)
  rcases v with _ | ⟨d, v, got, y⟩
  · exact ⟨(), _, _, judge_fails _ (.inr ⟨r, e, .inl rfl⟩), judge_fails _ (.inr ⟨r, e', .inl rfl⟩), fail⟩
  by_cases h : ∀ B, f.records rid = some B → B.priv i = none
  · refine ⟨(), _, _, judge_fails _ (.inr ⟨r, e, .inr h⟩), judge_fails _ (.inr ⟨r, e', .inr fun D a => ?_⟩), fail⟩
    rcases u : f.records rid with _ | B
    · cases (R.twin.record_none u).symm.trans a
    · obtain ⟨l, a'⟩ := R.twin.record u
      obtain rfl := Option.some.inj (a'.symm.trans a)
      exact h B u
  push Not at h
  obtain ⟨B, a, b⟩ := h
  obtain ⟨x, b⟩ := Option.ne_none_iff_exists'.1 b
  obtain ⟨l, a'⟩ := R.twin.record a
  have md : c.func.made d = none ↔ f.made d = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, show (f.made d).isSome = _ from R.twin.made d]
  have al : Record.Allows { B with las := l } (c.func.streams B.req.prog rid) x v ↔ B.Allows (f.streams B.req.prog rid) x v := by
    rw [allows_iff vs G R.sound a, allows_iff vs G R.copy a', shown_eq R.sound R.copy R.twin a]; rfl
  have iff : (Record.Allows { B with las := l } (c.func.streams B.req.prog rid) x v ∧ B.first.elim (c.func.made d = none) fun a => a.1 = d) ↔
      B.Allows (f.streams B.req.prog rid) x v ∧ B.first.elim (f.made d = none) fun a => a.1 = d := by rw [al, md]
  by_cases h : B.Allows (f.streams B.req.prog rid) x v ∧ B.first.elim (f.made d = none) fun a => a.1 = d
  · refine ⟨(), _, _, (judge_goes _ e a b ..).trans (congrArg (fun z => pure ((), z)) (if_pos h)),
      (judge_goes _ e' a' b ..).trans (congrArg (fun z => pure ((), z)) (if_pos (iff.2 h))),
      rel_move R (move_pass vs G R.sound e a b h _ _) (move_pass vs G R.copy e' a' b (iff.2 h) _ _) R.twin.stood (twin_stand R.twin rfl)
        (twin_note R.twin _ l) fun d' => ?_⟩
    simp only [update_apply]; split_ifs
    exacts [rfl, R.twin.made d']
  · exact ⟨(), _, _, (judge_goes _ e a b ..).trans (congrArg (fun z => pure ((), z)) (if_neg h)),
      (judge_goes _ e' a' b ..).trans (congrArg (fun z => pure ((), z)) (if_neg (mt iff.1 h))), fail⟩
end OutsideTables.Run.Over.Quiet

namespace OutsideTables.Run
open Over.Quiet
theorem simEngine [Draws] (vs : ValuesShown) : SimEngine := fun _ _ _ _ _ _ _ _ _ _ _ x G h => by
  cases x <;> try exact h.elim
  rename_i z
  cases z with
  | hash z => exact agree_hash z
  | fix k => exact agree_fix k
  | points => exact agree_points G
  | go i n => exact agree_go i n
  | name rid v => exact agree_name rid v
  | «show» rid places => exact agree_show vs G rid places
  | enter i n v o => exact agree_enter i n v o
  | spoil rid => exact agree_pure nofun fun s f ρ c W V R => ⟨none, f, c.func, spoil_none R.sound rid, spoil_none R.copy rid, R⟩
  | judge i n v => exact agree_judge vs G i n v
end OutsideTables.Run
